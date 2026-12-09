import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Sched2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvW

set_option autoImplicit false

/-!
The 70 numbers of `WTermT.envWTb n p r` (`prmsT ++ prmsW`) and the lengths and precisions of its tables are
reflected (`aeL%`, `Gen/AERefl.lean`) into expressions `Gen.AE` over the six atoms
`asT n p = [n, p, r, J n, d₀ n, s n 1]` (`r = RS.rCh n p`); the static analysis of the package
(`AE.lt_of_static`, checks by `decide`) bounds every intermediate number by `2^Z`, `Z = 2^20 (n + p + 1) + 2`.

* `wtE`, `wxE`: the expressions; `wtE_val`, `wxE_val` (by definition);
* **`atomsOK_asT`**: the atoms meet the bounds `caT`; **`wtE_lt`**, **`wxE_lt`**: `AE.Lt (asT n p) (ZT n p)`;
* the bounds read off: `bP + bB + 2 < Z`, `prec + bB + 2 < Z`, `m₀ + 1 < Z`, `bdT + 2 < Z`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined

/-! ### The atoms and the width -/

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

/-- The 70 numbers of the stage. -/
aeL_def wtE (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1] ↦
  (WTermT.prmsT n p r ++ WTermT.prmsW n p r)

/-- The lengths, precisions and indices of the tables, and four bounds. -/
aeL_def wxE (n p r : ℕ) : [n, p, r, Prm.J n, Prm.d₀ n, Prm.s n 1] ↦
  [CfB.bP r (Prm.bB n p), Prm.bB n p, Prm.bB n p - 3, Prm.bB n p - 1,
    max (GtC.Ks (WireT.T n p r).qQ (WireT.T n p r).bF) (AngC.nS (WireT.T n p r).bB),
    (WireT.T n p r).prec, WTermT.bdT n p r + 1,
    2 ^ (CfB.bP r (Prm.bB n p) + Prm.bB n p + 1), 2 ^ ((WireT.T n p r).prec + (WireT.T n p r).bB + 1),
    2 ^ max (GtC.Ks (WireT.T n p r).qQ (WireT.T n p r).bF) (AngC.nS (WireT.T n p r).bB),
    2 ^ (WTermT.bdT n p r + 1)]

/-- The channel count `r`. -/
ae_def rE (n p : ℕ) : [n, p] ↦ (RS.rCh n p)

theorem wtE_length : wtE.length = 70 := rfl
theorem wxE_length : wxE.length = 11 := rfl

/-! ### The static checks -/

set_option maxRecDepth 100000 in
theorem wtE_wf : AE.wfL 1 caT wtE = true := by decide
set_option maxRecDepth 100000 in
theorem wtE_mx : AE.mxL caT wtE ≤ 1048576 := by decide
set_option maxRecDepth 100000 in
theorem wxE_wf : AE.wfL 1 caT wxE = true := by decide
set_option maxRecDepth 100000 in
theorem wxE_mx : AE.mxL caT wxE ≤ 1048576 := by decide
theorem rE_wf : rE.wf 1 ca2 = true := by decide
theorem rE_mx : rE.mx ca2 ≤ 1048576 := by decide

/-! ### The atoms meet their bounds -/




theorem atomsOK_asT (n p : ℕ) : AE.AtomsOK ((n + p + 1)) (asT n p) caT := by
  have hT : 1 ≤ (n + p + 1) := by omega
  have hr := _root_.LinearQuerySynthesis.IBC.W12m.rCh_le n p
  have hJ := Prm.J_le n
  have hd : Prm.d₀ n ≤ 256 := (Prm.ok n 0).hd0'.le
  have hs := _root_.LinearQuerySynthesis.IBC.W12m.s1_le n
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



theorem wtE_lt (n p : ℕ) : ∀ e ∈ wtE, e.Lt (asT n p) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asT n p) (by decide) wtE_wf wtE_mx

theorem wxE_lt (n p : ℕ) : ∀ e ∈ wxE, e.Lt (asT n p) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asT n p) (by decide) wxE_wf wxE_mx

theorem rE_lt (n p : ℕ) : rE.Lt (as2 n p) (ZT n p) :=
  AE.lt_of_static (by omega) (atomsOK_as2 n p) (by decide) rE rE_wf rE_mx

theorem two_le_ZT (n p : ℕ) : 2 ≤ ZT n p := by unfold ZT; omega

/-! ### The values -/

theorem wtE_eval (n p : ℕ) (j : ℕ) :
    (wtE.map (AE.eval (asT n p))).getD j 0 = (WTermT.prmsT n p (RS.rCh n p) ++ WTermT.prmsW n p (RS.rCh n p)).getD j 0 := by
  rw [show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, wtE_val]

theorem wxE_eval (n p : ℕ) :
    wxE.map (AE.eval (asT n p)) =
      [CfB.bP (RS.rCh n p) (Prm.bB n p), Prm.bB n p, Prm.bB n p - 3, Prm.bB n p - 1,
        max (GtC.Ks (WireT.T n p (RS.rCh n p)).qQ (WireT.T n p (RS.rCh n p)).bF)
          (AngC.nS (WireT.T n p (RS.rCh n p)).bB),
        (WireT.T n p (RS.rCh n p)).prec, WTermT.bdT n p (RS.rCh n p) + 1,
        2 ^ (CfB.bP (RS.rCh n p) (Prm.bB n p) + Prm.bB n p + 1),
        2 ^ ((WireT.T n p (RS.rCh n p)).prec + (WireT.T n p (RS.rCh n p)).bB + 1),
        2 ^ max (GtC.Ks (WireT.T n p (RS.rCh n p)).qQ (WireT.T n p (RS.rCh n p)).bF)
          (AngC.nS (WireT.T n p (RS.rCh n p)).bB),
        2 ^ (WTermT.bdT n p (RS.rCh n p) + 1)] := by
  rw [show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, wxE_val]

/-- The `j`-th auxiliary expression. -/
def wx (j : ℕ) : AE := wxE.getD j (.lit 0)

theorem wx_mem {j : ℕ} (hj : j < 11) : wx j ∈ wxE := by
  unfold wx; rw [List.getD_eq_getElem _ _ (by rw [wxE_length]; exact hj)]; exact List.getElem_mem _

theorem wx_lt (n p : ℕ) {j : ℕ} (hj : j < 11) : (wx j).Lt (asT n p) (ZT n p) := wxE_lt n p _ (wx_mem hj)

theorem wx_eval (n p : ℕ) {j : ℕ} (hj : j < 11) :
    (wx j).eval (asT n p) = (wxE.map (AE.eval (asT n p))).getD j 0 := by
  unfold wx
  rw [List.getD_eq_getElem _ _ (by rw [wxE_length]; exact hj),
    List.getD_eq_getElem _ _ (by rw [List.length_map, wxE_length]; exact hj), List.getElem_map]

/-- The bounds read off the four powers of the list. -/
theorem wt_bounds (n p : ℕ) :
    CfB.bP (RS.rCh n p) (Prm.bB n p) + Prm.bB n p + 1 < ZT n p ∧
      (WireT.T n p (RS.rCh n p)).prec + (WireT.T n p (RS.rCh n p)).bB + 1 < ZT n p ∧
      max (GtC.Ks (WireT.T n p (RS.rCh n p)).qQ (WireT.T n p (RS.rCh n p)).bF)
        (AngC.nS (WireT.T n p (RS.rCh n p)).bB) < ZT n p ∧
      WTermT.bdT n p (RS.rCh n p) + 1 < ZT n p := by
  have hZ := two_le_ZT n p
  have h : ∀ j, j < 11 → (wxE.map (AE.eval (asT n p))).getD j 0 < 2 ^ ZT n p := fun j hj => by
    rw [← wx_eval n p hj]; exact AE.lt_of_Lt hZ _ (wx_lt n p hj)
  have h7 := h 7 (by norm_num)
  have h8 := h 8 (by norm_num)
  have h9 := h 9 (by norm_num)
  have h10 := h 10 (by norm_num)
  rw [wxE_eval] at h7 h8 h9 h10
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h7 h8 h9 h10
  exact ⟨(pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h7, (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h8,
    (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h9, (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h10⟩

end W1gc

end IBC

end LinearQuerySynthesis

