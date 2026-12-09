import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.Gd
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadArg
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadBlk
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW11b.GadRun

/-!
# Block values used by the column blocks of `LevD`

* `ZMod 2` values as integers (`zval_mul`, `zval_one_add`, `zval_andNot`, `zval_mux`, `zval_mux2`) and
  `val_sum_map` (the value of a parity is the integer sum modulo `2`);
* argument lists (`getElem?_varsA_app`, `getElem?_varsA_pair`, `getElem?_varsA_len`, `argW_val_of`,
  `argW_lit0` … `argW_lit4`);
* the block values of the column: `bc1_eqConst_eq`, `bc1_xorL_varsA` (`geBD`), `bc1_selSum_varsA` (`prBD`, `rrBD`) and
  `bcE_incL_eq`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis
namespace Refined
namespace YC

open SLC

/-! ### `ZMod 2` values as integers -/

theorem zval_mul (x y : ZMod 2) : ((x * y).val : ℤ) = (x.val : ℤ) * (y.val : ℤ) := by
  revert x y; decide

theorem zval_one_add (x : ZMod 2) : ((1 + x).val : ℤ) = 1 - (x.val : ℤ) := by
  revert x; decide

theorem zval_andNot (a b : ZMod 2) : ((a * (1 + b)).val : ℤ) = (a.val : ℤ) * (1 - (b.val : ℤ)) := by
  revert a b; decide

theorem zval_mux (f a b : ZMod 2) :
    ((b + f * (a + b)).val : ℤ) = (f.val : ℤ) * a.val + (1 - (f.val : ℤ)) * b.val := by
  revert f a b; decide

theorem zval_mux2 (f g x y z : ZMod 2) :
    (((if f = 1 then (if g = 1 then x else y) else z : ZMod 2)).val : ℤ) =
      (f.val : ℤ) * ((g.val : ℤ) * x.val + (1 - (g.val : ℤ)) * y.val) + (1 - (f.val : ℤ)) * z.val := by
  revert f g x y z; decide

/-- **The value of a parity**: the integer sum of the bit values modulo `2`. -/
theorem val_sum_map {α : Type} (L : List α) (g : α → ZMod 2) :
    (((L.map g).sum).val : ℤ) = (L.map fun i => ((g i).val : ℤ)).sum % 2 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, ZMod.val_add, List.map_cons, List.sum_cons]
    push_cast
    rw [ih]
    omega

theorem lsum_range (f : ℕ → ℤ) (n : ℕ) : ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem mod2_of01 {s : ℤ} (h : s = 0 ∨ s = 1) : s % 2 = s := by
  rcases h with h | h <;> rw [h] <;> rfl

/-! ### Argument lists -/

theorem getElem?_varsA_app {k i : ℕ} {p : ℕ → ℕ} (R : List (ℕ × ℕ)) (hi : i < k) :
    (varsA k p ++ R)[i]? = some (p i, 0) := by
  rw [List.getElem?_append_left (by rw [varsA_length]; exact hi)]
  exact getElem?_varsA hi

theorem getElem?_varsA_app_right {k : ℕ} {p : ℕ → ℕ} (R : List (ℕ × ℕ)) (i : ℕ) :
    (varsA k p ++ R)[k + i]? = R[i]? := by
  rw [List.getElem?_append_right (by rw [varsA_length]; omega), varsA_length, Nat.add_sub_cancel_left]

theorem getElem?_varsA_pair {k i : ℕ} (p q : ℕ → ℕ) (hi : i < k) :
    (varsA k p ++ varsA k q)[k + i]? = some (q i, 0) := by
  rw [getElem?_varsA_app_right]; exact getElem?_varsA hi

theorem getElem?_varsA_len {k : ℕ} {p : ℕ → ℕ} (R : List (ℕ × ℕ)) : (varsA k p ++ R)[k]? = R[0]? := by
  simpa using getElem?_varsA_app_right (k := k) (p := p) R 0

/-- The argument wire of a `0/1` variable carries it. -/
theorem argW_val_of (v : ℕ → ℤ) {args : List (ℕ × ℕ)} {i a : ℕ} (h : args[i]? = some (a, 0))
    (hv : v a = 0 ∨ v a = 1) : ((argW v args i).val : ℤ) = v a := by
  rw [argW_of_getElem? v h]
  exact bitZ_val_of01 hv

theorem argW_lit0 (v : ℕ → ℤ) (a : ℕ) (R : List (ℕ × ℕ)) (hv : v a = 0 ∨ v a = 1) :
    ((argW v ((a, 0) :: R) 0).val : ℤ) = v a := argW_val_of v rfl hv

theorem argW_lit1 (v : ℕ → ℤ) (a b : ℕ) (R : List (ℕ × ℕ)) (hv : v b = 0 ∨ v b = 1) :
    ((argW v ((a, 0) :: (b, 0) :: R) 1).val : ℤ) = v b := argW_val_of v rfl hv

theorem argW_lit2 (v : ℕ → ℤ) (a b c : ℕ) (R : List (ℕ × ℕ)) (hv : v c = 0 ∨ v c = 1) :
    ((argW v ((a, 0) :: (b, 0) :: (c, 0) :: R) 2).val : ℤ) = v c := argW_val_of v rfl hv

theorem argW_lit3 (v : ℕ → ℤ) (a b c d : ℕ) (R : List (ℕ × ℕ)) (hv : v d = 0 ∨ v d = 1) :
    ((argW v ((a, 0) :: (b, 0) :: (c, 0) :: (d, 0) :: R) 3).val : ℤ) = v d := argW_val_of v rfl hv

theorem argW_lit4 (v : ℕ → ℤ) (a b c d e : ℕ) (R : List (ℕ × ℕ)) (hv : v e = 0 ∨ v e = 1) :
    ((argW v ((a, 0) :: (b, 0) :: (c, 0) :: (d, 0) :: (e, 0) :: R) 4).val : ℤ) = v e :=
  argW_val_of v rfl hv

/-! ### Blocks of the column -/

/-- **The block `[v x = c]`** (`isrBD`) on bits `0, …, B - 1` of `x`, for `0 ≤ v x < 2^B` and
`c < 2^B` (from `bc1_eqConstL_eval` in `CampW11b.Gad`, with the modulus dropped). -/
theorem bc1_eqConst_eq (v : ℕ → ℤ) (x B c : ℕ) (h0 : 0 ≤ v x) (hB : v x < 2 ^ B) (hc : c < 2 ^ B) :
    (bc1 (bitsA x B) (eqConstL (List.range B) c)).eval v = if v x = (c : ℤ) then 1 else 0 := by
  rw [bc1_eqConstL_eval, Int.emod_eq_of_lt h0 hB, Nat.mod_eq_of_lt hc]

/-- **The parity block** of bits `0` of `k` variables `p i ∈ {0, 1}`. -/
theorem bc1_xorL_varsA (v : ℕ → ℤ) (k : ℕ) (p : ℕ → ℕ) (hb : ∀ i < k, v (p i) = 0 ∨ v (p i) = 1) :
    (bc1 (varsA k p) (xorL (List.range k))).eval v = (∑ i ∈ Finset.range k, v (p i)) % 2 := by
  rw [Comp1.bc1_eval (comp1_xorL (List.range k)) (fun i hi => by
    rw [varsA_length]; exact List.mem_range.1 hi)]
  rw [val_sum_map, lsum_range]
  congr 1
  exact Finset.sum_congr rfl fun i hi =>
    argW_val_of v (getElem?_varsA (Finset.mem_range.1 hi)) (hb i (Finset.mem_range.1 hi))


/-- **The selection block** `⊕_i (p_i ∧ q_i)` of `0/1` variables. -/
theorem bc1_selSum_varsA (v : ℕ → ℤ) (k : ℕ) (p q : ℕ → ℕ) (hp : ∀ i < k, v (p i) = 0 ∨ v (p i) = 1)
    (hq : ∀ i < k, v (q i) = 0 ∨ v (q i) = 1) :
    (bc1 (varsA k p ++ varsA k q) (selSum (List.range k) (List.range' k k))).eval v =
      (∑ i ∈ Finset.range k, v (p i) * v (q i)) % 2 := by
  rw [Comp1.bc1_eval (comp1_selSum (List.range k) (List.range' k k)) (fun i hi => by
    simp only [List.length_append, varsA_length]
    simp only [List.mem_append, List.mem_range, List.mem_range'_1] at hi
    omega)]
  rw [val_sum_map, zip_range_range', List.map_map, lsum_range]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  simp only [Function.comp_apply]
  rw [zval_mul, argW_val_of v (getElem?_varsA_app _ hi') (hp i hi'),
    argW_val_of v (getElem?_varsA_pair p q hi') (hq i hi')]

/-- **The block `x + f`** (`pcED`) on bits `0, …, B - 1` of `x` and the bit `f`, when the sum is in
`[0, 2^B)` (from `bcE_incL_eval` in `CampW11b.Gad`, with the modulus dropped). -/
theorem bcE_incL_eq (v : ℕ → ℤ) (x B f : ℕ) (h0 : 0 ≤ v x) (hf : v f = 0 ∨ v f = 1)
    (hB : v x + v f < 2 ^ B) :
    (bcE (bitsA x B ++ [(f, 0)]) (incL (List.range B) B)).eval v = v x + v f := by
  rw [bcE_incL_eval, bitZ_val_of01 hf]
  exact Int.emod_eq_of_lt (by rcases hf with h | h <;> rw [h] <;> omega) hB

end YC
end Refined
end LinearQuerySynthesis
