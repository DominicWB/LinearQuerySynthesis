import LinearQuerySynthesis.RandomSubcubic.WiredProductKernel

/-! The output maps used in the specification are not evaluated independently
for each matrix entry. Both compiler passes accumulate their destination
tables in indexed arrays as they generate the instruction and gate streams.
The final two array reads recover each output word. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredProductTables
open SLC Exec Gen

/-- Lazy fallback: a valid lookup does not evaluate its default. -/
def view {α : Type} (a : Array α) (f : ℕ → α) (i : ℕ) : α :=
  match a[i]? with | some x => x | none => f i

theorem view_push {α : Type} (a : Array α) (f : ℕ → α) (x : α) :
    view (a.push x) f = Function.update (view a f) a.size x := by
  funext i
  by_cases hi : i = a.size <;> simp [view,Array.getElem?_push,hi]

/-- Explicit indexed-storage charge. This model charges arithmetic rather than the
implementation of the host language's array allocator. Z is the reserved
identifier width in this indexed model. -/
def save {α : Type} (Z : ℕ) (a : Array α) (v : α) (units : ℕ) : Cnt (Array α) :=
  ⟨a.push v, units*cB Z⟩

/-- Array-backed let compiler. Each expression emits its output number once.
Charging its variables and the store conservatively uses `2*(size+1)`
indexed operations (the number of leaf variables is at most `size+1`).
Scope note: in this `Exec.Cnt` accounting model, uncharged host operations passed directly as
arguments (`r.toArray` passed to `exprs` at `:144`, and `zs ++ rs` passed to `addWC`/`addSumC` at
`Gen/Compile.lean:145-146`) as well as list/array steps inside explicit `pure` returns
(`pure (r.1 ++ s.1, s.2)` in `exprs`/`gates`, `pure (a.push w)`, and `compEC` / `compInsC`
list constructions in `Gen/Compile.lean`) are not charged in `.cost`. -/
def exprs (Z : ℕ) (f : ℕ → ℕ) :
    List WExp → Array ℕ → ℕ → ℕ → Cnt (List WIns × Array ℕ)
  | [], a, _, _ => pure ([], a)
  | e::es, a, t, n => do
    let r ← compEC (view a f) e n
    let t' ← addN t 1
    let a' ← save Z a r.2.1 (2*(e.size+1))
    let s ← exprs Z f es a' t' r.2.2
    pure (r.1 ++ s.1,s.2)

/-- The input/output program, output register mapping and extra indexed
access charges all refer to the same invocation of the pass. -/
theorem exprs_spec (Z : ℕ) (f : ℕ → ℕ) (es : List WExp) (a : Array ℕ) (t n : ℕ)
    (ht : t=a.size) :
    let old := letsCompC es (view a f) t n
    let new := exprs Z f es a t n
    new.val.1=old.val.1 ∧ view new.val.2 f=old.val.2.1 ∧
    new.cost=old.cost+2*(letsSize es+es.length)*cB Z := by
  induction es generalizing t n a with
  | nil => simp [exprs,letsCompC,letsSize]
  | cons e es ih =>
    let r := compEC (view a f) e n
    have hn : t+1=(a.push r.val.2.1).size := by simp [ht]
    obtain ⟨h1,h2,h3⟩ := ih (a.push r.val.2.1) _ r.val.2.2 hn
    rw [view_push, ←ht] at h1 h2 h3
    dsimp only [exprs,letsCompC,val_bind,cost_bind,val_pure,cost_pure,addN_val,save]
    refine ⟨?_,h2,?_⟩
    · rw [show (exprs Z f es (a.push r.val.2.1) (t+1) r.val.2.2).val.1 = _ from h1]
    · simp only [letsSize,List.length_cons,List.map_cons,List.sum_cons] at h3 ⊢
      change _ + (_ + (2*(e.size+1)*cB Z + ((exprs Z f es (a.push r.val.2.1) (t+1) r.val.2.2).cost+0))) = _
      rw [h3]
      ring

/-- The array of word-register outputs. A word instruction reads up to two
operands in each of the gate and output-map computations, and appends one
result pointer. There is no linear scan of previous registers. -/
def gates (Z W z0 z1 pW : ℕ) (f : ℕ → List ℕ) :
    List WIns → Array (List ℕ) → ℕ → ℕ → Cnt (List Gt × Array (List ℕ))
  | [], a, _, _ => pure ([], a)
  | ins::is, a, k, n => do
    let r ← compInsC W z0 z1 pW k (view a f) ins
    let l ← lenC r.1
    let k' ← addN k l
    let n' ← addN n 1
    let a' ← save Z a r.2 5
    let s ← gates Z W z0 z1 pW f is a' k' n'
    pure (r.1 ++ s.1,s.2)

theorem gates_spec (Z W z0 z1 pW : ℕ) (f : ℕ → List ℕ) (is : List WIns)
    (a : Array (List ℕ)) (k n : ℕ) (hn : n=a.size) :
    let old := compWC W z0 z1 pW k (view a f) n is
    let new := gates Z W z0 z1 pW f is a k n
    new.val.1=old.val.1 ∧ view new.val.2 f=old.val.2 ∧
    new.cost=old.cost+is.length*(5*cB Z) := by
  induction is generalizing k n a with
  | nil => simp [gates,compWC]
  | cons ins is ih =>
    let r := compInsC W z0 z1 pW k (view a f) ins
    let k' := k + r.val.1.length
    have ht : n+1=(a.push r.val.2).size := by simp [hn]
    obtain ⟨h1,h2,h3⟩ := ih (a.push r.val.2) k' _ ht
    rw [view_push,←hn] at h1 h2 h3
    dsimp only [gates,compWC,val_bind,cost_bind,val_pure,cost_pure,addN_val,save]
    simp only [lenC_val]
    refine ⟨?_,h2,?_⟩
    · rw [show (gates Z W z0 z1 pW f is (a.push r.val.2) k' (n+1)).val.1 = _ from h1]
    · change _ + (_ + (_ + (_ + (5*cB Z + ((gates Z W z0 z1 pW f is (a.push r.val.2) k' (n+1)).cost+0))))) = _
      rw [h3,List.length_cons,Nat.add_mul,Nat.one_mul]
      dsimp only [k',r]
      omega

/-- The tables and the emitted gate list are returned together. -/
structure Result where
  code : List Gt
  ids : Array ℕ
  wires : Array (List ℕ)

/-- Linear assembly of an input table, caching one little-endian wire list
per scalar (no repeated list-prefix append). -/
def inputs (W : ℕ) : ℕ → Cnt (Array (List ℕ))
  | 0 => pure #[]
  | t+1 => do
    let a ← inputs W t
    let base ← mulN t W
    let w ← rangeC base W
    pure (a.push w)

theorem inputs_spec (W t : ℕ) :
    (inputs W t).val=(List.ofFn (fun i : Fin t => inWords W i.val)).toArray ∧
    (inputs W t).cost=(inTabC W t).cost := by
  induction t with
  | zero => simp [inputs,inTabC]
  | succ t ih =>
    simp only [inputs,inTabC,val_bind,cost_bind,cost_pure,val_pure,ih.1,ih.2,mulN_val,rangeC_val]
    rw [List.ofFn_succ']
    simp only [List.push_toArray,inWords, Fin.val_castSucc,Fin.val_last,List.concat_eq_append,and_true]

theorem init_word (W n : ℕ) : view (inputs W n).val (inWords W) = inWords W := by
  funext i; rw [(inputs_spec W n).1]
  by_cases hi : i<n
  · simp [view,hi]
  · simp [view,hi]

theorem init_id (n : ℕ) : view (List.range n).toArray id = id := by
  funext i
  by_cases hi : i<n
  · simp [view,hi]
  · simp [view,hi]

def lower (Z W base : ℕ) (es : List WExp) : Cnt Result := do
  let r ← rangeC 0 base
  let p ← exprs Z id es r.toArray base base
  let pow ← pow2C W
  let k ← mulN base W
  let z₁ ← addN k 1
  let k' ← addN k 2
  let a ← inputs W base
  let g ← gates Z W k z₁ pow (inWords W) p.1 a k' base
  pure ⟨Gt.const 0 :: Gt.const 1 :: g.1,p.2,g.2⟩

theorem lower_spec (Z W base : ℕ) (es : List WExp) :
    let r := lower Z W base es
    r.val.code = wcirc W base (letsProg base es) ∧
    (∀ i, view r.val.wires (inWords W) (view r.val.ids id i) =
      wout W base (letsProg base es) (letsReg base es i)) ∧
    r.cost = (PhysicalEmission.emit W base es).cost +
      ((rangeC 0 base).cost + (2*(letsSize es+es.length)*cB Z + (letsSize es)*(5*cB Z))) := by
  let E := exprs Z id es (List.range base).toArray base base
  have ht : base=(List.range base).toArray.size := by simp
  obtain ⟨he,he',ce⟩ := exprs_spec Z id es (List.range base).toArray base base ht
  rw [init_id] at he he' ce
  have hw := (letsCompC_val es id base base).1
  have hr := (letsCompC_val es id base base).2
  have hp : E.val.1=letsProg base es := he.trans hw
  let k := base*W
  have hb : base=(inputs W base).val.size := by rw [(inputs_spec W base).1]; simp
  obtain ⟨hg,hg',cg⟩ := gates_spec Z W k (k+1) (2^W) (inWords W)
    (letsProg base es) (inputs W base).val (k+2) base hb
  rw [init_word] at hg hg' cg
  have hbase : List.range' 0 base = List.range base := List.range_eq_range'.symm
  dsimp only [lower,val_bind,cost_bind,val_pure,cost_pure,pow2C_val,mulN_val,rangeC_val,addN_val]
  rw [rangeC_val,hbase,pow2C_val]
  constructor
  · rw [show E.val.1=letsProg base es from hp,hg,compWC_val]
    rfl
  constructor
  · intro i; rw [show E.val.1=letsProg base es from hp,hg',compWC_val,he',hr]
    rfl
  · change _ + ((E.cost) + _) = _
    rw [ce,show E.val.1=letsProg base es from hp,cg]
    simp only [PhysicalEmission.emit,letsProgC,wcircC,cost_bind,cost_pure,pow2C_val,
      mulN_val,addN_val,inTabC_val,inTab_get,(inputs_spec W base).2, val_bind,val_pure,
      hw]
    have hl : (letsProg base es).length=letsSize es := length_letsComp es id base base
    rw [hl]
    dsimp only [k,letsProg]
    ring

end LinearQuerySynthesis.RandomSubcubic.WiredProductTables
