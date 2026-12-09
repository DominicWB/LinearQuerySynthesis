import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsP

set_option autoImplicit false
set_option maxRecDepth 100000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsFin` (`flatMap_single'`, `numsO_eq`, `numsP_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP IBC.LP.TN TNC
open Elem Elem.GenQ

theorem flatMap_single' {α : Type} (l : List α) (f : α → ℤ) : l.flatMap (fun a => [f a]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem numsO_eq (n p : ℕ) : numsO n p =
    [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1,
      (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++
      encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn := by
  have e142 : gv n p 142 = wlN n p (Prm.J n) + kmN n p := by rw [gv_142, v137, f46]
  have k1 : (numsE n p).k1 = Prm.K₁ n p := rfl
  have eL : (numsE n p).eL = Prm.L n p := rfl
  have eE : (numsE n p).eE = estar (Prm.L n p) := rfl
  have nR : (numsE n p).nR = fieldDeg n := rfl
  have e151 : gv n p 151 = kmN n p + (awN n p + Prm.J n * gWN n p) := by rw [v151, Nat.add_assoc]
  rw [k1, eL, eE, nR, nums_sE, nums_width, nums_width3, nums_resp, nums_rq0, nums_data, nums_addrIn]
  simp only [numsO, v69, v144, v148, v143, f22, f11, f51, f48, v134, f0, e151, e142, v59, v149, f46,
    v141, v137, flatMap_single', encL, List.map_append, List.map_map, List.length_append, List.length_map,
    List.length_range, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc,
    Function.comp_def]

/-- **Parameter-tuple twin `numsP_twin`** for `numsE n p`. -/
theorem numsP_twin : ∃ (T : LProg) (C j : ℕ), ∀ (n p : ℕ),
    IsTwin T 2 (fun xs _ => xs = [(n : ℤ), (p : ℤ)])
      (fun _ _ => [((numsE n p).sE : ℤ), (numsE n p).width, (numsE n p).width3, (numsE n p).resp, (numsE n p).k1, (numsE n p).eL, (numsE n p).eE, (numsE n p).nR, (numsE n p).rq0, (numsE n p).data.length] ++ encL (numsE n p).data ++ [((numsE n p).addrIn.length : ℤ)] ++ encL (numsE n p).addrIn)
      (fun _ => C * (n + p + 1) ^ j) (fun _ => C * (n + p + 1)) := by
  refine ⟨prmP numsT, 2 ^ 22, 3, fun n p => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have ht := numsT_twin n p (2 ^ 22 * (n + p + 1)) (by omega)
  have hw : 2 ^ 16 * (n + p + 1) + numsW n p ≤ 2 ^ 22 * (n + p + 1) ^ 3 := by
    have b46 := gv_le n p 46
    have b141 := gv_le n p 141
    have b149 := gv_le n p 149
    rw [show b12.getD 46 (0, 0, 0) = (3247, 1, 0) by decide] at b46
    rw [show b12.getD 141 (0, 0, 0) = (1701, 1, 0) by decide] at b141
    rw [show b12.getD 149 (0, 0, 0) = (205200, 3, 0) by decide] at b149
    simp only [bev, pow_one, pow_zero, mul_one] at b46 b141 b149
    have h0 := f0 n p
    have hsq : n + p + 1 ≤ (n + p + 1) ^ 3 := by
      calc n + p + 1 = (n + p + 1) ^ 1 := (pow_one _).symm
        _ ≤ (n + p + 1) ^ 3 := Nat.pow_le_pow_right hs (by norm_num)
    unfold numsW
    omega
  have hp := prmP_twin n p ht (2 ^ 22 * (n + p + 1) ^ 3) (2 ^ 22 * (n + p + 1)) hw le_rfl (by omega)
  refine TW5.weaken hp (fun _ _ _ hq => hq) (fun _ _ _ _ => numsO_eq n p) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)

end GenA2

end RS

end Refined

end LinearQuerySynthesis

