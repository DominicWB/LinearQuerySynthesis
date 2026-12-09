import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.PowTab
import LinearQuerySynthesis.Gen.ParamSt

set_option autoImplicit false

/-!
* `pwLen0`, `pwLen1`: the lengths `bdR + 1` and `Ks q 1` reflected over the atoms `[n, p, J n]` (`ae_def`);
  static checks by `decide` (degree `1`, coefficients `49169`, `16`);
* **`tab_tz0`**: `TabW` of `envWRb`'s integer table `0` (`2^y` for `y ≤ bdR`, cut);
* **`tab_tz1`**: `TabW` of its integer table `1` (`powL (Ks q 1)` of the row-word block).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

ae_def pwLen0 (n p : ℕ) : ([n, p, Prm.J n]) ↦ (WRowT.bdR n p (RS.rCh n p) + 1)
ae_def pwLen1 (n p : ℕ) : ([n, p, Prm.J n]) ↦ (GtC.Ks (Prm.qQ n p) 1)

theorem pwLen0_wf : pwLen0.wf 1 ca0 = true := by decide
theorem pwLen0_mx : pwLen0.mx ca0 ≤ 49169 := by decide
theorem pwLen0_st : pwLen0.st ca0 = (689815, 1, 49169, 1) := by decide
theorem pwLen0_scr : W1ga.scr pwLen0 ≤ 4000 := by decide
theorem pwLen1_wf : pwLen1.wf 1 ca0 = true := by decide
theorem pwLen1_mx : pwLen1.mx ca0 ≤ 16 := by decide
theorem pwLen1_st : pwLen1.st ca0 = (223, 1, 16, 1) := by decide
theorem pwLen1_scr : W1ga.scr pwLen1 ≤ 4000 := by decide

/-- The static bound at the atoms `[n, p, J n]`: value width `2000 K (n + p + 1) + 2`. -/
theorem lt_of_static0 (e : AE) {K : ℕ} (hw : e.wf 1 ca0 = true) (hm : e.mx ca0 ≤ K) (n p : ℕ) :
    e.Lt [n, p, Prm.J n] (2000 * K * (n + p + 1) + 2) := by
  have h := lt_of_static (Prm.Tb_pos n p) (atoms0 n p) (D := 1) (K := K) (by decide) e hw hm
  have e1 : K * Prm.Tb n p ^ 1 + 2 = 2000 * K * (n + p + 1) + 2 := by unfold Prm.Tb; ring
  rw [e1] at h; exact h

/-- The polynomial bound of the value. -/
theorem le_of_static0 (e : AE) {c x y : ℕ} (hst : e.st ca0 = (c, 1, x, y)) (n p : ℕ) :
    e.eval [n, p, Prm.J n] ≤ 2000 * c * (n + p + 1) := by
  have h := (sound (Prm.Tb_pos n p) (atoms0 n p) e).1 (by rw [hst]; exact (by decide : (1 : ℕ) < dInf))
  rw [hst] at h
  have e1 : c * Prm.Tb n p ^ 1 = 2000 * c * (n + p + 1) := by unfold Prm.Tb; ring
  exact h.trans (le_of_eq e1)

theorem powL_getD' (m i : ℕ) : (AsmT.powL m).getD i 0 = if i < m then (2 : ℤ) ^ i else 0 := by
  split_ifs with h
  · exact AsmT.powL_get h
  · exact List.getD_eq_default _ _ (by simp [AsmT.powL]; omega)

/-- **`envWRb`'s integer table `0`.** -/
theorem tab_tz0 : TabW (fun n p i => (EWR n p).tz 0 i) := by
  have h := powTab pwLen0 (fun n p => WRowT.bdR n p (RS.rCh n p) + 1) (2000 * 49169) (2000 * 689815)
    (fun n p => pwLen0_val n p) (lt_of_static0 pwLen0 pwLen0_wf pwLen0_mx)
    (fun n p => by rw [← pwLen0_val n p]; exact le_of_static0 pwLen0 pwLen0_st n p) pwLen0_scr
  have e : (fun n p i => (EWR n p).tz 0 i) =
      (fun n p i => if i < WRowT.bdR n p (RS.rCh n p) + 1 then (2 : ℤ) ^ i else 0) := by
    funext n p i
    show WRowT.tzRb n p (RS.rCh n p) 0 i = _
    unfold WRowT.tzRb
    rw [ite_eq_left rfl]
    by_cases hi : i ≤ WRowT.bdR n p (RS.rCh n p)
    · rw [ite_eq_left hi, ite_eq_left (by omega)]
    · rw [ite_eq_right hi, ite_eq_right (by omega)]
  rw [e]; exact h

/-- **`envWRb`'s integer table `1`.** -/
theorem tab_tz1 : TabW (fun n p i => (EWR n p).tz 1 i) := by
  have h := powTab pwLen1 (fun n p => GtC.Ks (Prm.qQ n p) 1) (2000 * 16) (2000 * 223)
    (fun n p => pwLen1_val n p) (lt_of_static0 pwLen1 pwLen1_wf pwLen1_mx)
    (fun n p => by rw [← pwLen1_val n p]; exact le_of_static0 pwLen1 pwLen1_st n p) pwLen1_scr
  have e : (fun n p i => (EWR n p).tz 1 i) =
      (fun n p i => if i < GtC.Ks (Prm.qQ n p) 1 then (2 : ℤ) ^ i else 0) := by
    funext n p i
    show WRowT.tzRb n p (RS.rCh n p) 1 i = _
    rw [WRowT.tzRb_eq n p _ le_rfl (by norm_num)]
    show (AsmT.powL (GtC.Ks (Prm.qQ n p) 1)).getD i 0 = _
    exact powL_getD' _ i
  rw [e]; exact h

end W1gd

end IBC

end LinearQuerySynthesis

