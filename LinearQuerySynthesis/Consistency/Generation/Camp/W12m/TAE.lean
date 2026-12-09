import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.Sched2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvW
import LinearQuerySynthesis.Consistency.Generation.CampW9f.TermAX
import LinearQuerySynthesis.Refined.ChanW

set_option autoImplicit false

/-!
# The numbers of `envTA` as expressions

* `taE`, `txE`: the 70 numbers, and `[bdP + 1, 2^(bdP + 1)]`; `taE_val`, `txE_val` (by definition);
* **`taE_lt`**, **`txE_lt`**: `AE.Lt (asT n p) (ZT n p)`; **`ta_bound`**: `bdP + 1 < Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12m

open Exec Gen Refined

/-!  ### The atoms and the width (`WTbE.lean`) -/

/-- The value width of the stage. -/
def ZT (n p : ℕ) : ℕ := 1048576 * (n + p + 1) ^ 1 + 2

/-- The atoms of the terminal stage. -/
def asT (n p : ℕ) : List ℕ := [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1]

/-- The static bounds of the atoms. -/
def caT : List AE.SB := [(1, 1, 1, 1), (1, 1, 1, 1), (128, 1, 128, 1), (180, 1, 180, 1), (256, 0, 9, 0),
  (0, AE.dInf, 1, 1)]

/-- The atoms of the channel count. -/
def as2 (n p : ℕ) : List ℕ := [n, p]

def ca2 : List AE.SB := [(1, 1, 1, 1), (1, 1, 1, 1)]

/-! ### The expressions -/

/--  The 70 numbers of the terminal stage. -/
aeL_def taE (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1] ↦
  (WTA9.prmsT n p r ++ WTA9.prmsW n p r)

/-- The length of the power table and its power (for the bound `bdP + 1 < Z`). -/
aeL_def txE (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1] ↦
  [WTA9.bdP n p r + 1, 2 ^ (WTA9.bdP n p r + 1)]

/-- The channel count `r`. -/
ae_def rE (n p : ℕ) : [n, p] ↦ (RS.rCh n p)

theorem taE_length : taE.length = 70 := rfl
theorem txE_length : txE.length = 2 := rfl

/-! ### The static checks -/

set_option maxRecDepth 100000 in
theorem taE_wf : AE.wfL 1 caT taE = true := by decide
set_option maxRecDepth 100000 in
theorem taE_mx : AE.mxL caT taE ≤ 1048576 := by decide
set_option maxRecDepth 100000 in
theorem txE_wf : AE.wfL 1 caT txE = true := by decide
set_option maxRecDepth 100000 in
theorem txE_mx : AE.mxL caT txE ≤ 1048576 := by decide
theorem rE_wf : rE.wf 1 ca2 = true := by decide
theorem rE_mx : rE.mx ca2 ≤ 1048576 := by decide

/-!  ### The atoms meet their bounds -/


theorem rCh_le (n p : ℕ) : RS.rCh n p ≤ 128 * (n + p + 1) := by
  have h1 : Nat.clog 2 (16384 * (n + p + 1)) ≤ 14 + (n + p + 1) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul (by norm_num) (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ 128 * (n + p + 1)
  omega

theorem s1_le (n : ℕ) : Prm.s n 1 ≤ 2 ^ n := by
  show scheduleNext^[Prm.J n - 1] (2 ^ n) / 128 ≤ 2 ^ n
  exact (Nat.div_le_self _ _).trans (W1jB.itS_le n _)

theorem atomsOK_asT (n p : ℕ) : AE.AtomsOK ((n + p + 1)) (asT n p) caT := by
  have hT : 1 ≤ (n + p + 1) := by omega
  have hr := rCh_le n p
  have hJ := Prm.J_le n
  have hd : Prm.d₀ n ≤ 256 := (Prm.ok n 0).hd0'.le
  have hs := s1_le n
  intro i
  rcases i with _ | _ | _ | _ | _ | _ | i
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asT, caT, List.getD_cons_zero, pow_one]
    · omega
    · exact (show n ≤ (n + p + 1) by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' ((n + p + 1)))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asT, caT, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · omega
    · exact (show p ≤ (n + p + 1) by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' ((n + p + 1)))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asT, caT, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · exact hr
    · exact hr.trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asT, caT, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · omega
    · exact (show Prm.J n ≤ 180 * (n + p + 1) by omega).trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asT, caT, List.getD_cons_succ, List.getD_cons_zero, pow_zero]
    · omega
    · exact hd.trans (by norm_num)
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asT, caT, List.getD_cons_succ, List.getD_cons_zero, pow_one] at *
    · simp [AE.dInf] at h
    · exact hs.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [asT, caT, List.getD_cons_succ, List.getD_nil, AE.nb, AE.dInf] at h ⊢ <;> omega

theorem atomsOK_as2 (n p : ℕ) : AE.AtomsOK ((n + p + 1)) (as2 n p) ca2 := by
  intro i
  rcases i with _ | _ | i
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [as2, ca2, List.getD_cons_zero, pow_one]
    · omega
    · exact (show n ≤ (n + p + 1) by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' ((n + p + 1)))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [as2, ca2, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · omega
    · exact (show p ≤ (n + p + 1) by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' ((n + p + 1)))
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [as2, ca2, List.getD_cons_succ, List.getD_nil, AE.nb, AE.dInf] at h ⊢ <;> omega

/-! ### Every intermediate number below `2^Z` -/

theorem mx_le_mxL {ca : List AE.SB} : ∀ {es : List AE} {e : AE}, e ∈ es → e.mx ca ≤ AE.mxL ca es
  | [], _, h => absurd h (List.not_mem_nil)
  | e' :: es, e, h => by
    simp only [AE.mxL, List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (mx_le_mxL h).trans (le_max_right _ _)

theorem lt_of_staticL {T : ℕ} {as : List ℕ} {ca : List AE.SB} (hT : 1 ≤ T) (hA : AE.AtomsOK T as ca)
    {D K : ℕ} (hD : D < AE.dInf) {es : List AE} (hw : AE.wfL D ca es = true) (hm : AE.mxL ca es ≤ K) :
    ∀ e ∈ es, e.Lt as (K * T ^ D + 2) := fun e he =>
  AE.lt_of_static hT hA hD e (List.all_eq_true.1 hw e he) ((mx_le_mxL he).trans hm)

theorem taE_lt (n p : ℕ) : ∀ e ∈ taE, e.Lt (asT n p) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asT n p) (by decide) taE_wf taE_mx

theorem txE_lt (n p : ℕ) : ∀ e ∈ txE, e.Lt (asT n p) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asT n p) (by decide) txE_wf txE_mx

theorem rE_lt (n p : ℕ) : rE.Lt (as2 n p) (ZT n p) :=
  AE.lt_of_static (by omega) (atomsOK_as2 n p) (by decide) rE rE_wf rE_mx

theorem two_le_ZT (n p : ℕ) : 2 ≤ ZT n p := by unfold ZT; omega

/-! ### The values -/

theorem taE_eval (n p : ℕ) (j : ℕ) :
    (taE.map (AE.eval (asT n p))).getD j 0 =
      (WTA9.prmsT n p (RS.rCh n p) ++ WTA9.prmsW n p (RS.rCh n p)).getD j 0 := by
  rw [show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, taE_val]

theorem txE_eval (n p : ℕ) :
    txE.map (AE.eval (asT n p)) =
      [WTA9.bdP n p (RS.rCh n p) + 1, 2 ^ (WTA9.bdP n p (RS.rCh n p) + 1)] := by
  rw [show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, txE_val]

/-- The `j`-th auxiliary expression. -/
def tx (j : ℕ) : AE := txE.getD j (.lit 0)

theorem tx_mem {j : ℕ} (hj : j < 2) : tx j ∈ txE := by
  unfold tx; rw [List.getD_eq_getElem _ _ (by rw [txE_length]; exact hj)]; exact List.getElem_mem _

theorem tx_lt (n p : ℕ) {j : ℕ} (hj : j < 2) : (tx j).Lt (asT n p) (ZT n p) := txE_lt n p _ (tx_mem hj)

theorem tx_eval (n p : ℕ) {j : ℕ} (hj : j < 2) :
    (tx j).eval (asT n p) = (txE.map (AE.eval (asT n p))).getD j 0 := by
  unfold tx
  rw [List.getD_eq_getElem _ _ (by rw [txE_length]; exact hj),
    List.getD_eq_getElem _ _ (by rw [List.length_map, txE_length]; exact hj), List.getElem_map]

/-- The value of the table length. -/
theorem tx0 (n p : ℕ) : (tx 0).eval (asT n p) = WTA9.bdP n p (RS.rCh n p) + 1 := by
  rw [tx_eval n p (by norm_num), txE_eval]; rfl

/-- **The table length is below the value width**: `bdP + 1 < Z` (read off `2^(bdP + 1) < 2^Z`). -/
theorem ta_bound (n p : ℕ) : WTA9.bdP n p (RS.rCh n p) + 1 < ZT n p := by
  have hZ := two_le_ZT n p
  have h1 : (txE.map (AE.eval (asT n p))).getD 1 0 < 2 ^ ZT n p := by
    rw [← tx_eval n p (by norm_num : 1 < 2)]; exact AE.lt_of_Lt hZ _ (tx_lt n p (by norm_num))
  rw [txE_eval] at h1
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
  exact (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h1

end W12m

end IBC

end LinearQuerySynthesis

