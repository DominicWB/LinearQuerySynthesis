import LinearQuerySynthesis.RandomSubcubic.IndexWidth
import LinearQuerySynthesis.RandomSubcubic.IndexCertified

/-! Sequential emission of one requested operand field for every instruction.
A fixed-rank scheme has only finitely many such sweeps. The public layout
and its two input-array bases are shared across the full sweep. -/
namespace LinearQuerySynthesis.RandomSubcubic.IndexCost
open Bilinear BilinearEmit Exec Gen
set_option maxHeartbeats 3000000

def collect {α β : Type} (f : α → Cnt β) : List α → Cnt (List β)
  | [] => pure []
  | a :: as => do
    let x ← f a
    let xs ← collect f as
    pure (x::xs)

theorem collect_val {α β : Type} (f : α → Cnt β) (xs : List α) :
    (collect f xs).val = xs.map (fun x => (f x).val) := by
  induction xs <;> simp [collect, *]

theorem collect_cost {α β : Type} (f : α → Cnt β) (xs : List α) (B : Nat)
    (hf : ∀ x ∈ xs, (f x).cost ≤ B) : (collect f xs).cost ≤ xs.length*B := by
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    simp only [collect,cost_bind,cost_pure,Nat.add_zero,List.length_cons,Nat.succ_mul]
    have H := hf x List.mem_cons_self
    have I := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    omega

/-- Generate the consecutive instruction numbers by explicitly charged
increments. The stride record, two bases, and finite coefficient record are
arguments computed once outside the loop. -/
def sweep (k i j t : Nat) (b : Bool) (q : Coefs) (ls : List Stride)
    (base left right len : Nat) : Cnt (List Field) := do
  let xs ← rangeC 0 len
  collect (fun x => (field k i j t b q ls ⟨base,left,right,x⟩).out) xs

theorem sweep_val (k i j t : Nat) (b : Bool) (q : Coefs) (ls : List Stride)
    (base left right len : Nat) :
    (sweep k i j t b q ls base left right len).val = (List.range' 0 len).map
      (fun x => (field k i j t b q ls ⟨base,left,right,x⟩).out.val) := by
  simp [sweep,collect_val,rangeC_val]

abbrev rootSweep {k r : Nat} (q : Scheme k r) (h : Nat)
    (i j : Fin k) (t : Fin r) (b : Bool) :=
  sweep k i.val j.val t.val b (asCoefs q) (table k r h)
    (2*cells k h) 0 (cells k h) (count k r h)

/-- Every emitted field belongs to the corresponding generated instruction. -/
theorem rootSweep_reads {k r : Nat} (q : Scheme k r) (hk : 0<k)
    (h : Nat) (i j : Fin k) (t : Fin r) (b : Bool) (x : Fin (count k r h)) :
    let z : Loc := ⟨2*cells k h,0,cells k h,x.val⟩
    let gs := generate q h z.base (contiguous k h z.left) (contiguous k h z.right)
    let out := (rootSweep q h i j t b).val
    reads i j t b (out[x.val]'(by
      change x.val < (rootSweep q h i j t b).val.length
      simpa only [rootSweep,sweep_val,List.length_map,List.length_range'] using x.isLt))
      ((gs[x.val]'(by rw [generate_length]; exact x.isLt)).op) := by
  dsimp only
  simp only [rootSweep,sweep_val,List.getElem_map,List.getElem_range',Nat.one_mul,Nat.zero_add]
  exact field_reads_generated q hk i j t b h _ x.isLt

/-- By summing charges of the actual traversal, one field in every instruction
costs at most the arithmetic instruction count times a polynomial in height.
Includes the loop increments and arithmetic; writing a binary representation
of an integer field is a separate downstream operation. -/
theorem rootSweep_cost {k r : Nat} (q : Scheme k r) (hk : 0<k) (hr : 0<r)
    (h : Nat) (i j : Fin k) (t : Fin r) (b : Bool) :
    let W := 1+h*(strideRate k r).size
    let M := 9*W+3*k.size+r.size
    let Z := 2*W+2+(h+1)*(12*(M+1))
    (rootSweep q h i j t b).cost ≤
      count k r h * (cB (count k r h).size +16*h*cB Z) := by
  dsimp only
  simp only [rootSweep,sweep,cost_bind,rangeC_val]
  have h1 := rangeC_cost_le (u:=0) (m:=count k r h) (Z:=(count k r h).size)
    (by simpa using Nat.lt_size_self (count k r h))
  let W := 1+h*(strideRate k r).size
  let Z := 2*W+2+(h+1)*(12*(9*W+3*k.size+r.size+1))
  let f (v : Nat) := (field k i.val j.val t.val b (asCoefs q) (table k r h)
      ⟨2*cells k h,0,cells k h,v⟩).out
  have he (v : Nat) (hv : v ∈ List.range' 0 (count k r h)) : (f v).cost ≤ 16*h*cB Z := by
    have hv' : v < count k r h := by simpa only [List.mem_range'_1,Nat.zero_le,true_and,Nat.zero_add] using hv
    exact root_field_cost q hk hr h i j t b ⟨v,hv'⟩
  have hc := collect_cost f (List.range' 0 (count k r h)) (16*h*cB Z) he
  rw [List.length_range'] at hc
  change _ ≤ count k r h * (cB (count k r h).size + 16*h*cB Z)
  rw [Nat.mul_add]
  exact Nat.add_le_add h1 hc

end LinearQuerySynthesis.RandomSubcubic.IndexCost
