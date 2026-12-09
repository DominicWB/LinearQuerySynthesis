/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Basic
import LinearQuerySynthesis.SLExpr

/-!
# Counted generation: the compiler

The counted versions of the two compilers of a let-program: `SLExpr` (expressions to word
instructions, `letsProg`) and `SLWord` (word instructions to gates, `wcirc`), with the counted
gadgets of `SLCircuit` and `SLWord` (full adders, adders, negation, subtraction, the schoolbook
multiplier, the bits of a constant, the arithmetic shift).

Scope note: in `wcircC` (declared at `:315`, lookup at `:321`), `tab.getD i (inWords W i)` traverses the list `tab` up to index `i`
without assigning the index-decrement charge of `getDC` (`:49`) on hits, and supplies the fallback
`inWords W i = List.range' (i * W) W` eagerly as an ordinary argument (`inTab_get` establishes only
value equality on well-formed inputs and gives no execution-cost or laziness guarantee); likewise,
host list concatenations such as `zs ++ rs` passed directly to `addWC`/`addSumC` (`:145-146`) are
uncharged host operations (distinct from explicit `pure` returns). Along the charged `Exec.Cnt` path,
every wire and register number computed is charged (`addN`), so are the bits of the
constants (`modN`, `divN`), the lengths of the emitted lists (`lenC`, one increment per cell) and the
numeric arguments of `take`, `drop` and `replicate` (one decrement per step). The arithmetic shift
`sarWC` computes `sarW as c` as `as.drop m ++ replicate m (top as)` with `m = min c |as|`
(`sarW_eq`).

* `letsProgC`, `letsProgC_val`: the counted expression compiler emits `letsProg`.
* `wcircC`, `wcircC_val`: the counted gate compiler emits `wcirc`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC

universe u

/-! ### Counted list operations with a numeric argument -/

/-- `l.drop m`: one decrement per step. -/
def dropC {α : Type u} (m : ℕ) (l : List α) : Cnt (List α) := ⟨l.drop m, m * cN m 1⟩
/-- `l.take m`: one decrement per step. -/
def takeC {α : Type u} (m : ℕ) (l : List α) : Cnt (List α) := ⟨l.take m, m * cN m 1⟩
/-- `replicate m x`: one decrement per step. -/
def repC {α : Type u} (m : ℕ) (x : α) : Cnt (List α) := ⟨List.replicate m x, m * cN m 1⟩
/-- `l.getD i d`: one decrement per step. -/
def getDC {α : Type u} (l : List α) (i : ℕ) (d : α) : Cnt α := ⟨l.getD i d, i * cN i 1⟩

@[simp] theorem dropC_val {α : Type u} (m : ℕ) (l : List α) : (dropC m l).val = l.drop m := rfl
@[simp] theorem takeC_val {α : Type u} (m : ℕ) (l : List α) : (takeC m l).val = l.take m := rfl
@[simp] theorem repC_val {α : Type u} (m : ℕ) (x : α) :
    (repC m x).val = List.replicate m x := rfl
@[simp] theorem getDC_val {α : Type u} (l : List α) (i : ℕ) (d : α) :
    (getDC l i d).val = l.getD i d := rfl

/-! ### Counted gadgets -/

/-- The full adder at the first free wire `k`. -/
def fullAddC (k a b c : ℕ) : Cnt (List Gt) := do
  let k2 ← addN k 2
  let k3 ← addN k 3
  pure [.xor a b, .xor k c, .and a b, .and k c, .xor k2 k3]

theorem fullAddC_val (k a b c : ℕ) : (fullAddC k a b c).val = fullAdd k a b c := rfl

/-- The ripple-carry adder. -/
def addWC : ℕ → List ℕ → List ℕ → ℕ → Cnt (List Gt)
  | k, a :: as, b :: bs, c => do
    let g ← fullAddC k a b c
    let k5 ← addN k 5
    let k4 ← addN k 4
    let r ← addWC k5 as bs k4
    pure (g ++ r)
  | _, _, _, _ => pure []

theorem addWC_val : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ), (addWC k as bs c).val = addW k as bs c
  | k, a :: as, b :: bs, c => by
    simp only [addWC, val_bind, addN_val, val_pure, fullAddC_val, addWC_val (k + 5) as bs (k + 4),
      addW]
  | _, [], _, _ => by simp [addWC, addW]
  | _, _ :: _, [], _ => by simp [addWC, addW]

/-- The sum wires of the adder. -/
def addSumC : ℕ → List ℕ → List ℕ → ℕ → Cnt (List ℕ)
  | k, _ :: as, _ :: bs, _ => do
    let k1 ← addN k 1
    let k5 ← addN k 5
    let k4 ← addN k 4
    let r ← addSumC k5 as bs k4
    pure (k1 :: r)
  | _, _, _, _ => pure []

theorem addSumC_val : ∀ (k : ℕ) (as bs : List ℕ) (c : ℕ),
    (addSumC k as bs c).val = addSum k as bs c
  | k, a :: as, b :: bs, c => by
    simp only [addSumC, val_bind, addN_val, val_pure, addSumC_val (k + 5) as bs (k + 4), addSum]
  | _, [], _, _ => by simp [addSumC, addSum]
  | _, _ :: _, [], _ => by simp [addSumC, addSum]

/-- The negation of a word. -/
def notWC : ℕ → List ℕ → Cnt (List Gt)
  | _, [] => pure []
  | k, a :: as => do
    let k1 ← addN k 1
    let r ← notWC k1 as
    pure (.not a :: r)

theorem notWC_val : ∀ (k : ℕ) (as : List ℕ), (notWC k as).val = notW k as
  | _, [] => rfl
  | k, a :: as => by simp only [notWC, val_bind, addN_val, val_pure, notWC_val (k + 1) as, notW]

/-- The subtractor. -/
def subGC (k : ℕ) (as bs : List ℕ) (z1 : ℕ) : Cnt (List Gt) := do
  let g1 ← notWC k bs
  let lb ← lenC bs
  let kb ← addN k lb
  let rs ← rangeC k lb
  let g2 ← addWC kb as rs z1
  pure (g1 ++ g2)

theorem subGC_val (k : ℕ) (as bs : List ℕ) (z1 : ℕ) : (subGC k as bs z1).val = subG k as bs z1 := by
  simp only [subGC, val_bind, notWC_val, lenC_val, addN_val, rangeC_val, addWC_val, val_pure, subG]

/-- The difference wires. -/
def subOutC (k : ℕ) (as bs : List ℕ) (z1 : ℕ) : Cnt (List ℕ) := do
  let lb ← lenC bs
  let kb ← addN k lb
  let rs ← rangeC k lb
  addSumC kb as rs z1

theorem subOutC_val (k : ℕ) (as bs : List ℕ) (z1 : ℕ) :
    (subOutC k as bs z1).val = subOut k as bs z1 := by
  simp only [subOutC, val_bind, lenC_val, addN_val, rangeC_val, addSumC_val, subOut]

/-- One row of the schoolbook product. -/
def mulStepC (W z0 : ℕ) (as : List ℕ) (k : ℕ) (acc : List ℕ) (j b : ℕ) :
    Cnt (List Gt × List ℕ) := do
  let wj ← subN W j
  let kw ← addN k wj
  let rs ← rangeC k wj
  let zs ← repC j z0
  let tk ← takeC wj as
  let g2 ← addWC kw acc (zs ++ rs) z0
  let s ← addSumC kw acc (zs ++ rs) z0
  pure (andG b tk ++ g2, s)

theorem mulStepC_val (W z0 : ℕ) (as : List ℕ) (k : ℕ) (acc : List ℕ) (j b : ℕ) :
    (mulStepC W z0 as k acc j b).val = mulStep W z0 as k acc j b := by
  simp only [mulStepC, val_bind, subN_val, addN_val, rangeC_val, repC_val, takeC_val, addWC_val,
    addSumC_val, val_pure, mulStep]

/-- The rows of the schoolbook product. -/
def mulAuxC (W z0 : ℕ) (as : List ℕ) : ℕ → List ℕ → ℕ → List ℕ → Cnt (List Gt × List ℕ)
  | _, acc, _, [] => pure ([], acc)
  | k, acc, j, b :: bs => do
    let st ← mulStepC W z0 as k acc j b
    let l ← lenC st.1
    let k' ← addN k l
    let j' ← addN j 1
    let r ← mulAuxC W z0 as k' st.2 j' bs
    pure (st.1 ++ r.1, r.2)

theorem mulAuxC_val (W z0 : ℕ) (as : List ℕ) : ∀ (k : ℕ) (acc : List ℕ) (j : ℕ) (bs : List ℕ),
    (mulAuxC W z0 as k acc j bs).val = mulAux W z0 as k acc j bs
  | _, acc, _, [] => rfl
  | k, acc, j, b :: bs => by
    simp only [mulAuxC, val_bind, mulStepC_val, lenC_val, addN_val, val_pure]
    rw [mulAuxC_val W z0 as _ _ (j + 1) bs]
    rfl

/-- The schoolbook multiplier. -/
def mulGC (W z0 k : ℕ) (as bs : List ℕ) : Cnt (List Gt × List ℕ) := do
  let acc ← repC W z0
  mulAuxC W z0 as k acc 0 bs

theorem mulGC_val (W z0 k : ℕ) (as bs : List ℕ) : (mulGC W z0 k as bs).val = mulG W z0 k as bs := by
  simp only [mulGC, val_bind, repC_val, mulAuxC_val, mulG]

/-- The gates of the low `W` bits of `m`: per bit a remainder, a quotient and the decrement of `W`. -/
def natGC : ℕ → ℕ → Cnt (List Gt)
  | 0, _ => pure []
  | W + 1, m => do
    let _ ← subN (W + 1) 1
    let b ← modN m 2
    let m' ← divN m 2
    let r ← natGC W m'
    pure (.const (b : ℕ) :: r)

theorem natGC_val : ∀ (W m : ℕ), (natGC W m).val = natG W m
  | 0, _ => rfl
  | W + 1, m => by
    simp only [natGC, val_bind, modN_val, divN_val, natGC_val W (m / 2), val_pure, natG]

/-- The top wire of a word. -/
def topWC (as : List ℕ) : Cnt ℕ := do
  let l ← lenC as
  let l1 ← subN l 1
  getDC as l1 0

theorem topWC_val (as : List ℕ) : (topWC as).val = topW as := by
  simp only [topWC, val_bind, lenC_val, subN_val, getDC_val, topW]

/-- `sarW` with the shift capped at the length of the word. -/
theorem sarW_eq (as : List ℕ) (c : ℕ) :
    sarW as c = as.drop (if c < as.length then c else as.length) ++
      List.replicate (if c < as.length then c else as.length) (topW as) := by
  unfold sarW
  split_ifs with h
  · rw [List.drop_append_of_le_length h.le]
  · push Not at h
    rw [List.drop_append, List.drop_eq_nil_of_le h, List.drop_replicate, List.drop_length,
      List.nil_append, List.nil_append]
    congr 1
    omega

/-- **The arithmetic shift**: the top wire, the length, one comparison with the shift, and
`min c |as|` steps of `drop` and `replicate`. -/
def sarWC (as : List ℕ) (c : ℕ) : Cnt (List ℕ) := do
  let t ← topWC as
  let l ← lenC as
  let b ← ltN c l
  let m := if b then c else l
  let d ← dropC m as
  let r ← repC m t
  pure (d ++ r)

theorem sarWC_val (as : List ℕ) (c : ℕ) : (sarWC as c).val = sarW as c := by
  simp only [sarWC, val_bind, topWC_val, lenC_val, ltN_val, dropC_val, repC_val, val_pure,
    decide_eq_true_eq]
  rw [sarW_eq]

/-! ### The counted gate compiler -/

/-- The gates of one instruction. The constant `2^W` is `pW`. -/
def compInsC (W z0 z1 pW k : ℕ) (R : ℕ → List ℕ) : WIns → Cnt (List Gt × List ℕ)
  | .cst c => do
    let m ← emodI c pW
    let g ← natGC W m.toNat
    let ws ← rangeC k W
    pure (g, ws)
  | .add i j => do
    let g ← addWC k (R i) (R j) z0
    let s ← addSumC k (R i) (R j) z0
    pure (g, s)
  | .sub i j => do
    let g ← subGC k (R i) (R j) z1
    let s ← subOutC k (R i) (R j) z1
    pure (g, s)
  | .mul i j => mulGC W z0 k (R i) (R j)
  | .sar i c => do
    let s ← sarWC (R i) c
    pure ([], s)

theorem compInsC_val (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (ins : WIns) :
    (compInsC W z0 z1 (2 ^ W) k R ins).val = compIns W z0 z1 k R ins := by
  cases ins with
  | cst c =>
    simp only [compInsC, val_bind, emodI_val, natGC_val, rangeC_val, val_pure, compIns]
    push_cast; rfl
  | add i j => simp only [compInsC, val_bind, addWC_val, addSumC_val, val_pure, compIns]
  | sub i j => simp only [compInsC, val_bind, subGC_val, subOutC_val, val_pure, compIns]
  | mul i j => simp only [compInsC, mulGC_val, compIns]
  | sar i c => simp only [compInsC, val_bind, sarWC_val, val_pure, compIns]

/-- **The counted compiler of a word program.** -/
def compWC (W z0 z1 pW : ℕ) : ℕ → (ℕ → List ℕ) → ℕ → List WIns → Cnt (List Gt × (ℕ → List ℕ))
  | _, R, _, [] => pure ([], R)
  | k, R, n, ins :: is => do
    let r ← compInsC W z0 z1 pW k R ins
    let l ← lenC r.1
    let k' ← addN k l
    let n' ← addN n 1
    let rest ← compWC W z0 z1 pW k' (Function.update R n r.2) n' is
    pure (r.1 ++ rest.1, rest.2)

theorem compWC_val (W z0 z1 : ℕ) : ∀ (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (prog : List WIns),
    (compWC W z0 z1 (2 ^ W) k R n prog).val = SLC.comp W z0 z1 k R n prog
  | _, R, _, [] => rfl
  | k, R, n, ins :: is => by
    simp only [compWC, val_bind, lenC_val, addN_val, val_pure, compInsC_val]
    rw [compWC_val W z0 z1 _ _ (n + 1) is]
    rfl

/-- The input words, computed once: register `i < nIn` on the wires `iW, …, iW + W - 1`. -/
def inTabC (W : ℕ) : ℕ → Cnt (List (List ℕ))
  | 0 => pure []
  | m + 1 => do
    let t ← inTabC W m
    let a ← mulN m W
    let ws ← rangeC a W
    pure (t ++ [ws])

theorem inTabC_val (W : ℕ) : ∀ m, (inTabC W m).val = (List.range m).map (inWords W)
  | 0 => rfl
  | m + 1 => by
    simp only [inTabC, val_bind, mulN_val, rangeC_val, val_pure, inTabC_val W m,
      List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rfl

/-- `2^W` by `W` doublings. -/
def pow2C : ℕ → Cnt ℕ
  | 0 => pure 1
  | W + 1 => do
    let p ← pow2C W
    mulN p 2

theorem pow2C_val : ∀ W, (pow2C W).val = 2 ^ W
  | 0 => rfl
  | W + 1 => by simp only [pow2C, val_bind, mulN_val, pow2C_val W, pow_succ]

/-- **The counted circuit of a word program**: `2^W`, the constant wires, the table of input words
and the compiled instructions. -/
def wcircC (W nIn : ℕ) (prog : List WIns) : Cnt (List Gt) := do
  let pW ← pow2C W
  let kIn ← mulN nIn W
  let z1 ← addN kIn 1
  let k0 ← addN kIn 2
  let tab ← inTabC W nIn
  let c ← compWC W kIn z1 pW k0 (fun i => tab.getD i (inWords W i)) nIn prog
  pure (Gt.const 0 :: Gt.const 1 :: c.1)

theorem inTab_get (W nIn : ℕ) :
    (fun i => ((List.range nIn).map (inWords W)).getD i (inWords W i)) = inWords W := by
  funext i
  by_cases hi : i < nIn
  · rw [List.getD_eq_getElem _ _ (by simpa using hi)]
    simp
  · rw [List.getD_eq_default _ _ (by simpa using hi)]

theorem wcircC_val (W nIn : ℕ) (prog : List WIns) : (wcircC W nIn prog).val = wcirc W nIn prog := by
  simp only [wcircC, val_bind, pow2C_val, mulN_val, addN_val, inTabC_val, val_pure]
  rw [inTab_get, compWC_val]
  rfl

/-! ### The counted expression compiler -/

/-- **Post-order emission**, counted: the instructions, the register of the result and the next
free register. -/
def compEC (env : ℕ → ℕ) : WExp → ℕ → Cnt (List WIns × ℕ × ℕ)
  | .var t, n => pure ([], env t, n)
  | .cst c, n => do
    let n1 ← addN n 1
    pure ([.cst c], n, n1)
  | .add a b, n => do
    let ra ← compEC env a n
    let rb ← compEC env b ra.2.2
    let n1 ← addN rb.2.2 1
    pure (ra.1 ++ rb.1 ++ [.add ra.2.1 rb.2.1], rb.2.2, n1)
  | .sub a b, n => do
    let ra ← compEC env a n
    let rb ← compEC env b ra.2.2
    let n1 ← addN rb.2.2 1
    pure (ra.1 ++ rb.1 ++ [.sub ra.2.1 rb.2.1], rb.2.2, n1)
  | .mul a b, n => do
    let ra ← compEC env a n
    let rb ← compEC env b ra.2.2
    let n1 ← addN rb.2.2 1
    pure (ra.1 ++ rb.1 ++ [.mul ra.2.1 rb.2.1], rb.2.2, n1)
  | .sar a c, n => do
    let ra ← compEC env a n
    let n1 ← addN ra.2.2 1
    pure (ra.1 ++ [.sar ra.2.1 c], ra.2.2, n1)

theorem compEC_val (env : ℕ → ℕ) : ∀ (e : WExp) (n : ℕ),
    (compEC env e n).val.1 = (e.comp env n).1 ∧ (compEC env e n).val.2.1 = (e.comp env n).2 ∧
      (compEC env e n).val.2.2 = n + (e.comp env n).1.length
  | .var t, n => ⟨rfl, rfl, by simp [compEC, WExp.comp]⟩
  | .cst c, n => ⟨rfl, rfl, by simp [compEC, WExp.comp]⟩
  | .add a b, n => by
    obtain ⟨a1, a2, a3⟩ := compEC_val env a n
    obtain ⟨b1, b2, b3⟩ := compEC_val env b (compEC env a n).val.2.2
    simp only [compEC, val_bind, addN_val, val_pure, WExp.comp]
    rw [a1, a2, b1, b2, b3, a3]
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega
  | .sub a b, n => by
    obtain ⟨a1, a2, a3⟩ := compEC_val env a n
    obtain ⟨b1, b2, b3⟩ := compEC_val env b (compEC env a n).val.2.2
    simp only [compEC, val_bind, addN_val, val_pure, WExp.comp]
    rw [a1, a2, b1, b2, b3, a3]
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega
  | .mul a b, n => by
    obtain ⟨a1, a2, a3⟩ := compEC_val env a n
    obtain ⟨b1, b2, b3⟩ := compEC_val env b (compEC env a n).val.2.2
    simp only [compEC, val_bind, addN_val, val_pure, WExp.comp]
    rw [a1, a2, b1, b2, b3, a3]
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega
  | .sar a c, n => by
    obtain ⟨a1, a2, a3⟩ := compEC_val env a n
    simp only [compEC, val_bind, addN_val, val_pure, WExp.comp]
    rw [a1, a2, a3]
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.length_append, List.length_singleton]
    omega

/-- **The counted compiler of a let-program**: the instructions, the register of every variable
and the next free register. -/
def letsCompC : List WExp → (ℕ → ℕ) → ℕ → ℕ → Cnt (List WIns × (ℕ → ℕ) × ℕ)
  | [], env, _, n => pure ([], env, n)
  | e :: es, env, t, n => do
    let r ← compEC env e n
    let t1 ← addN t 1
    let rest ← letsCompC es (Function.update env t r.2.1) t1 r.2.2
    pure (r.1 ++ rest.1, rest.2.1, rest.2.2)

theorem letsCompC_val : ∀ (es : List WExp) (env : ℕ → ℕ) (t n : ℕ),
    (letsCompC es env t n).val.1 = (letsComp es env t n).1 ∧
      (letsCompC es env t n).val.2.1 = (letsComp es env t n).2
  | [], env, t, n => ⟨rfl, rfl⟩
  | e :: es, env, t, n => by
    obtain ⟨c1, c2, c3⟩ := compEC_val env e n
    simp only [letsCompC, val_bind, addN_val, val_pure, letsComp]
    rw [c2, c3]
    obtain ⟨r1, r2⟩ := letsCompC_val es (Function.update env t (e.comp env n).2) (t + 1)
      (n + (e.comp env n).1.length)
    rw [r1, r2, c1]
    exact ⟨rfl, rfl⟩

/-- **The counted compiled program of a let-program.** -/
def letsProgC (nIn : ℕ) (es : List WExp) : Cnt (List WIns) := do
  let r ← letsCompC es id nIn nIn
  pure r.1

theorem letsProgC_val (nIn : ℕ) (es : List WExp) : (letsProgC nIn es).val = letsProg nIn es := by
  simp only [letsProgC, val_bind, val_pure]
  exact (letsCompC_val es id nIn nIn).1

end Gen

end LinearQuerySynthesis
