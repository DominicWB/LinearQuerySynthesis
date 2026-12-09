import LinearQuerySynthesis.RandomSubcubic.ProductSerial

/-! Streaming evaluation of the emitted binary format in the project's indexed
bit-cost model. The output memory has one preallocated cell per wire. A gate
takes at most two indexed reads and one indexed write. Parsing the identifiers
and incrementing the write cursor are charged too. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredEvaluation
open SLC Exec Gen ProductSerial
abbrev Mem := ℕ → ZMod 2
abbrev Cells := Array (ZMod 2)

def load (a : Cells) (k : ℕ) : ZMod 2 := a[k]?.getD 0

private theorem store_load (a : Cells) (k : ℕ) (b : ZMod 2) (hk : k<a.size) :
    load (a.setIfInBounds k b) = Function.update (load a) k b := by
  funext j
  by_cases h : j=k
  · subst j
    simp [load,Array.getElem?_setIfInBounds_self_of_lt hk]
  · simp [load,Array.getElem?_setIfInBounds_ne (Ne.symm h),Function.update_of_ne h]

def readC : ℕ → List Bool → Cnt (ℕ × List Bool)
  | 0,x => ⟨(0,x),1⟩
  | _+1,[] => ⟨(0,[]),1⟩
  | v+1,b::bs => do
    let t ← readC v bs
    let d ← addN t.1 t.1
    let e ← addN d (if b then 1 else 0)
    (⟨(e,t.2),2⟩ : Cnt _)

theorem read_value (v : ℕ) (x : List Bool) : (readC v x).val=readWord v x := by
  induction v generalizing x with
  | zero => rfl
  | succ v ih =>
    cases x with
    | nil => rfl
    | cons b bs => simp only [readC,val_bind,addN_val,ih,readWord]; congr 1; omega

theorem read_lt (v : ℕ) (x : List Bool) : (readWord v x).1<2^v := by
  induction v generalizing x with
  | zero => simp [readWord]
  | succ v ih =>
    cases x with
    | nil => simp [readWord]
    | cons b bs =>
      have h := ih bs
      cases b <;> simp [readWord,pow_succ] <;> omega

def readCharge (v Z : ℕ) := 1+v*(2+2*cB Z)
theorem read_cost {v Z : ℕ} (h : v≤Z) (hZ : 0<Z) (x : List Bool) :
    (readC v x).cost≤readCharge v Z := by
  induction v generalizing x with
  | zero => simp [readC,readCharge]
  | succ v ih =>
    cases x with
    | nil => simp [readC,readCharge]
    | cons b bs =>
      have a := read_lt v bs
      have top : 2^v*2 ≤ 2^Z := (pow_succ 2 v) ▸ Nat.pow_le_pow_right (by decide) h
      have m : (readC v bs).val.1<2^Z := by rw [read_value]; omega
      have m' : (readC v bs).val.1+(readC v bs).val.1<2^Z := by rw [read_value]; omega
      have small : (if b then 1 else 0)<2^Z := by
        have := Nat.one_lt_two_pow (by omega : Z≠0)
        split <;> omega
      have c := cN_le_cB m m
      have c' := cN_le_cB m' small
      have prev := ih (by omega) bs
      simp only [readC,cost_bind,addN_cost,addN_val]
      simp only [readCharge,Nat.succ_mul] at prev ⊢
      omega

def parseC (v : ℕ) (bs : List Bool) : Cnt (Gt × List Bool) := do
  let a ← readC 3 bs
  let b ← readC v a.2
  let c ← readC v b.2
  (⟨(make a.1 b.1 c.1,c.2),5⟩ : Cnt _)

theorem parse_value (v : ℕ) (bs : List Bool) : (parseC v bs).val=parseGate v bs := by
  simp only [parseC,parseGate,val_bind,read_value]

def perGate (v : ℕ) := readCharge 3 v + 2*readCharge v v + 5 + 6*cB v

/-- Four indexed operations suffice for Boolean evaluation plus the cursor.
The remaining two units allow the bounded-fan-in Boolean operation and loop. -/
def applyGate (v k : ℕ) (g : Gt) (a : Cells) : Cnt Cells :=
  ⟨a.setIfInBounds k (g.val (load a)),5*cB v⟩

def stream (v : ℕ) : ℕ → ℕ → List Bool → Cells → Cnt (Cells × List Bool)
  | 0,_,bs,a => pure (a,bs)
  | l+1,k,bs,a => do
    let p ← parseC v bs
    let a' ← applyGate v k p.1 a
    let t ← addN k 1
    stream v l t p.2 a'

private theorem stream_value (v l k : ℕ) (bs : List Bool) (a : Cells) (h : k+l≤a.size) :
    load (stream v l k bs a).val.1 = run (load a) k (parse v l bs).1 ∧
    (stream v l k bs a).val.2 = (parse v l bs).2 := by
  induction l generalizing k bs a with
  | zero => exact ⟨rfl,rfl⟩
  | succ l ih =>
    let p := parseGate v bs
    let a' := a.setIfInBounds k (p.1.val (load a))
    have sz : a'.size=a.size := Array.size_setIfInBounds
    have prev := ih (k+1) p.2 a' (by omega)
    have ld : load a'=Function.update (load a) k (p.1.val (load a)) :=
      store_load a _ _ (by omega)
    simp only [stream,val_bind,parse_value,applyGate,addN_val,parse,run_cons]
    change load (stream v l (k+1) p.2 a').val.1 = _ ∧ (stream v l (k+1) p.2 a').val.2=_
    exact ⟨prev.1.trans (by rw [ld]),prev.2⟩

theorem stream_cost {v l k : ℕ} (hv : 3≤v) (hk : k+l≤2^v) (bs : List Bool) (a : Cells) :
    (stream v l k bs a).cost≤l*perGate v := by
  induction l generalizing k bs a with
  | zero => simp [stream]
  | succ l ih =>
    have c := read_cost hv (by omega) bs
    have d := read_cost (le_refl v) (by omega) (readC 3 bs).val.2
    have e := read_cost (le_refl v) (by omega) (readC v (readC 3 bs).val.2).val.2
    have incr := cN_le_cB (by omega : k<2^v) (Nat.one_lt_two_pow (by omega : v≠0))
    have pc : (parseC v bs).cost ≤ readCharge 3 v+2*readCharge v v+5 := by
      simp only [parseC,cost_bind]; omega
    dsimp only [stream,cost_bind,addN_cost,addN_val,applyGate]
    have later := ih (k:=k+1) (by omega) (parseC v bs).val.2 (a.setIfInBounds k ((parseC v bs).val.1.val (load a)))
    simp only [Nat.succ_mul] at ⊢
    unfold perGate at later ⊢
    omega

/-- Even on a failing tape or address, evaluating the actual serialized bits
takes one bounded-cost step per physical gate. The base array contains the
input followed by arbitrary workspace cells; no zero-workspace premise. -/
theorem from_bits (v k : ℕ) (gs : List Gt) (a : Cells) (hv : 3≤v)
    (hw : WF k gs) (ha : k+gs.length≤a.size) (hfit : a.size≤2^v) :
    let code := (emit v gs).val
    let ans := stream v gs.length k code a
    load ans.val.1=run (load a) k gs ∧ ans.val.2=[] ∧ ans.cost≤gs.length*perGate v := by
  have good : ∀ g∈gs, g.Reads (2^v) := by
    intro g hg
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hg
    subst g
    have r := hw i hi
    have lt : k+i<2^v := by omega
    generalize gs[i]=g at r ⊢
    cases g with
    | const _ => trivial
    | not _ => exact r.trans lt
    | and _ _ | xor _ _ => exact ⟨r.1.trans lt,r.2.trans lt⟩
  have cap : 2<2^v := lt_of_lt_of_le (by decide : 2<2^3) (Nat.pow_le_pow_right (by decide) hv)
  have round := (serialises v gs cap good).1
  have step := stream_value v gs.length k (emit v gs).val a ha
  rw [round] at step
  exact ⟨step.1,step.2,stream_cost hv (ha.trans hfit) _ _⟩

end LinearQuerySynthesis.RandomSubcubic.WiredEvaluation
