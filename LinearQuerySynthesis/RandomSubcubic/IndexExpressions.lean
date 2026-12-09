import LinearQuerySynthesis.RandomSubcubic.IndexSweep
import LinearQuerySynthesis.RandomSubcubic.PhysicalEmission

/-! Emitting the input scalar-expression list for the Boolean product lowering.
Fixed arity traversals are unrolled for a fixed bilinear scheme; every field
access uses the counted index routine. Addresses are never looked up by
traversing the entire generated list. -/
namespace LinearQuerySynthesis.RandomSubcubic.IndexCost
open Bilinear BilinearEmit BooleanLower Exec Gen SLC

/-- An unrolled table on fixed Fin indices. Each computation is run once;
lookups in the resulting tuple are not recomputations of the fields. -/
def tabulate {α : Type} : (n : Nat) → (Fin n → Cnt α) → Cnt (Fin n → α)
  | 0, _ => pure Fin.elim0
  | n+1, f => do
    let a ← f 0
    let as ← tabulate n (fun i => f i.succ)
    pure (Fin.cases a as)

theorem tabulate_val {α : Type} (n : Nat) (f : Fin n → Cnt α) (i : Fin n) :
    (tabulate n f).val i = (f i).val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih _ i

theorem tabulate_cost {α : Type} (n : Nat) (f : Fin n → Cnt α) (B : Nat)
    (hf : ∀ i, (f i).cost ≤ B) : (tabulate n f).cost ≤ n*B := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih =>
    simp only [tabulate,cost_bind,cost_pure,Nat.add_zero,Nat.succ_mul]
    have h0 := hf 0
    have hs := ih (fun i => f i.succ) (fun i => hf i.succ)
    omega

def twoFields (f : Bool → Cnt Field) : Cnt (Bool → Field) := do
  let l ← f false
  let r ← f true
  pure (fun b => if b then r else l)

private theorem two_val (f : Bool → Cnt Field) (b : Bool) :
    (twoFields f).val b = (f b).val := by cases b <;> rfl

/-- Padding to at most 2 k²r queries (a constant for fixed slack) avoids any
data-dependent variation in the opcode-layout charge. -/
def opcodeC {k r : Nat} (hk : 0<k) (hr : 0<r)
    (get : Fin k → Fin k → Fin r → Bool → Cnt Field) : Cnt Op := do
  let tab ← tabulate k fun i => tabulate k fun j => tabulate r fun t => twoFields (get i j t)
  pure (recoverOp ⟨0,hk⟩ ⟨0,hr⟩ tab)

theorem opcodeC_val {k r : Nat} (hk : 0<k) (hr : 0<r)
    (get : Fin k → Fin k → Fin r → Bool → Cnt Field) :
    (opcodeC hk hr get).val =
      recoverOp (⟨0,hk⟩ : Fin k) (⟨0,hr⟩ : Fin r) (fun i j t b => (get i j t b).val) := by
  apply congrArg (recoverOp (⟨0,hk⟩ : Fin k) (⟨0,hr⟩ : Fin r))
  funext i j t b
  simp only [tabulate_val,two_val]

theorem opcodeC_cost {k r : Nat} (hk : 0<k) (hr : 0<r)
    (get : Fin k → Fin k → Fin r → Bool → Cnt Field) (F : Nat)
    (hf : ∀ i j t b, (get i j t b).cost ≤ F) :
    (opcodeC hk hr get).cost ≤ k*(k*(r*(F+F))) := by
  simp only [opcodeC,cost_bind,cost_pure,Nat.add_zero]
  apply tabulate_cost; intro i
  apply tabulate_cost; intro j
  apply tabulate_cost; intro t
  exact Nat.add_le_add (hf i j t false) (hf i j t true) |>.trans (by omega)

def prefixC {k r : Nat} (hk : 0<k) (hr : 0<r)
    (q : Coefs) (ls : List Stride) (offset originA originB len : Nat) : Cnt (List WExp) := do
  let xs ← rangeC 0 len
  collect (fun x => expr <$> opcodeC hk hr (fun i j t b =>
    (field k i j t b q ls ⟨offset,originA,originB,x⟩).out)) xs

abbrev rootPrefix {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r) (h : Nat) :=
  prefixC hk hr (asCoefs q) (table k r h) (2*cells k h) 0 (cells k h) (count k r h)

/-- Value identity with the complete input linear forms, all child products
and all output recombinations used by the physical Boolean circuit. -/
theorem rootPrefix_val {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r) (h : Nat) :
    (rootPrefix q hk hr h).val =
      expressions (generate q h (2*cells k h) (contiguous k h 0) (contiguous k h (cells k h))) := by
  simp only [rootPrefix,prefixC,val_bind,rangeC_val,collect_val,val_map,opcodeC_val,expressions]
  apply List.ext_getElem
  · simp [generate_length]
  · intro x hx hy
    have hv : x < count k r h := by simpa using hx
    simp only [List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
    exact congrArg expr (recover_generated q hk hr h ⟨2*cells k h,0,cells k h,x⟩ hv)

def fieldCharge (k r h : Nat) : Nat :=
  let W := 1+h*(strideRate k r).size
  16*h*cB (2*W+2+(h+1)*(12*(9*W+3*k.size+r.size+1)))

/-- A cost bound for computing the entire expression prefix, including every
operand and coefficient of every scalar gate. Expression-node constructors
and reads of the fixed, public tables follow the Gen cost model. -/
theorem rootPrefix_cost {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r) (h : Nat) :
    let F := fieldCharge k r h
    (rootPrefix q hk hr h).cost ≤ count k r h*(cB (count k r h).size + k*(k*(r*(F+F)))) := by
  let F := fieldCharge k r h
  let S := k*(k*(r*(F+F)))
  let proc (x : Nat) : Cnt WExp := expr <$> opcodeC hk hr (fun i j t b =>
    (field k i j t b (asCoefs q) (table k r h) ⟨2*cells k h,0,cells k h,x⟩).out)
  have hp (x : Nat) (hx : x ∈ List.range' 0 (count k r h)) : (proc x).cost ≤ S := by
    have hx' : x < count k r h := by simpa only [List.mem_range'_1,Nat.zero_le,true_and,Nat.zero_add] using hx
    simp only [proc,cost_map]
    apply opcodeC_cost; intro i j t b
    exact root_field_cost q hk hr h i j t b ⟨x,hx'⟩
  have hl := collect_cost proc (List.range' 0 (count k r h)) S hp
  rw [List.length_range'] at hl
  have hR := rangeC_cost_le (u:=0) (m:=count k r h) (Z:=(count k r h).size)
    (by simpa using Nat.lt_size_self (count k r h))
  simp only [rootPrefix,prefixC,cost_bind,rangeC_val]
  change _ ≤ count k r h * (cB (count k r h).size + S)
  rw [Nat.mul_add]
  exact Nat.add_le_add hR hl

end LinearQuerySynthesis.RandomSubcubic.IndexCost
