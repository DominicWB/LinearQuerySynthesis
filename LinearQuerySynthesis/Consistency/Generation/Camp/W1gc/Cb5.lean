import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.RowBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb4

set_option autoImplicit false

/-!
From the global atoms (`asG n p = asT n p ++ [nC]`, copied to `B + 40 …`, width at `B + 47`), `cgP PR g B`
evaluates `cgE` (`evPL_spec`) into `B + 64 …`, writes `prmG` into array `g`, `powL BW` into `g + 2`,
`rreL prec bB`, `rimL prec bB` into `g + 6`, `g + 10` (`RootTabW`), and computes the four level-independent
integers of the level tables: `wim`, `wre - one` (entry `eK - 3` of the root tables at precision `bZ`) and
`wrR`, `wiR` (entry `bB - 3` at precision `bP`), through the zero natural tables `g + 3`, `g + 7`, cleared after.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

theorem eK_ge (n p : ℕ) : 3 ≤ AddrC.eK n p := by
  have h := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num) (x := 2 * Prm.L n p + 1) (y := 2)).2 (by
    have : 5 ≤ Prm.L n p := by unfold Prm.L; omega
    norm_num; omega)
  show 3 ≤ estar (Prm.L n p)
  unfold estar; omega

/-- The global numbers (`cgE`) at the global atoms. -/
theorem cgE_eval (n p : ℕ) :
    cgE.map (AE.eval (asG n p)) =
      WCT.prmG n p (RS.rCh n p) ++ [WCT.BW n p (RS.rCh n p), WireC.oc n p (RS.rCh n p) 0, Prm.prec n p, Prm.bB n p,
        Bin.PrmB.bZ n p, AddrC.eK n p, CfB.bP (RS.rCh n p) (Prm.bB n p), Prm.bB n p - 3, AddrC.eK n p - 3,
        Prm.bB n p - 1, AddrC.eK n p - 1, Prm.J n + 1, 2 ^ Bin.PrmB.bZ n p, 2 ^ WCT.BW n p (RS.rCh n p),
        2 ^ (Prm.bB n p + Prm.prec n p + 1), 2 ^ (AddrC.eK n p + Bin.PrmB.bZ n p + 1),
        2 ^ (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1)] := by
  rw [show asG n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1, WireC.iB n p (RS.rCh n p) (Prm.J n)] from rfl,
    cgE_val]

/-- The `j`-th global number. -/
abbrev gv (n p j : ℕ) : ℕ := (cgE.map (AE.eval (asG n p))).getD j 0

theorem gv_lt (n p j : ℕ) : gv n p j < 2 ^ ZT n p := by
  by_cases hj : j < cgE.length
  · rw [gv, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj), List.getElem_map]
    exact AE.lt_of_Lt (two_le_ZT n p) _ (cgE_lt n p _ (List.getElem_mem _))
  · rw [gv, List.getD_eq_default _ _ (by rw [List.length_map]; omega)]; exact Nat.two_pow_pos _

theorem prmG_length (n p r : ℕ) : (WCT.prmG n p r).length = 8 := rfl

theorem gv_prmG (n p j : ℕ) (hj : j < 8) : gv n p j = (WCT.prmG n p (RS.rCh n p)).getD j 0 := by
  rw [gv, cgE_eval, List.getD_append _ _ _ _ (by rw [prmG_length]; exact hj)]

theorem gv_tail (n p k : ℕ) : gv n p (8 + k) = ([WCT.BW n p (RS.rCh n p), WireC.oc n p (RS.rCh n p) 0, Prm.prec n p,
    Prm.bB n p, Bin.PrmB.bZ n p, AddrC.eK n p, CfB.bP (RS.rCh n p) (Prm.bB n p), Prm.bB n p - 3, AddrC.eK n p - 3,
    Prm.bB n p - 1, AddrC.eK n p - 1, Prm.J n + 1, 2 ^ Bin.PrmB.bZ n p, 2 ^ WCT.BW n p (RS.rCh n p),
    2 ^ (Prm.bB n p + Prm.prec n p + 1), 2 ^ (AddrC.eK n p + Bin.PrmB.bZ n p + 1),
    2 ^ (Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1)] : List ℕ).getD k 0 := by
  rw [gv, cgE_eval, List.getD_append_right _ _ _ _ (by rw [prmG_length]; omega), prmG_length]
  congr 1; omega

/-- The bounds read off the powers. -/
theorem cg_bounds (n p : ℕ) :
    WCT.BW n p (RS.rCh n p) < ZT n p ∧ Prm.bB n p + Prm.prec n p + 1 < ZT n p ∧
      AddrC.eK n p + Bin.PrmB.bZ n p + 1 < ZT n p ∧ Prm.bB n p + CfB.bP (RS.rCh n p) (Prm.bB n p) + 1 < ZT n p := by
  have h21 := gv_lt n p (8 + 13)
  have h22 := gv_lt n p (8 + 14)
  have h23 := gv_lt n p (8 + 15)
  have h24 := gv_lt n p (8 + 16)
  rw [gv_tail] at h21 h22 h23 h24
  simp only [List.getD_cons_succ, List.getD_cons_zero] at h21 h22 h23 h24
  exact ⟨(pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h21, (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h22,
    (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h23, (pow_lt_pow_iff_right₀ (by norm_num : 1 < 2)).1 h24⟩

/-- The level-independent integers. -/
theorem wre_eq (n p : ℕ) : (AsmT.rreL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD (AddrC.eK n p - 3) 0 =
    ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) := by
  have h3 := eK_ge n p
  rw [AsmT.rreL_get (by simp only [AngC.nS]; omega), show AddrC.eK n p - 3 + 3 = AddrC.eK n p by omega]; rfl

theorem wim_eq (n p : ℕ) : (AsmT.rimL (Bin.PrmB.bZ n p) (AddrC.eK n p)).getD (AddrC.eK n p - 3) 0 =
    ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0) := by
  have h3 := eK_ge n p
  rw [AsmT.rimL_get (by simp only [AngC.nS]; omega), show AddrC.eK n p - 3 + 3 = AddrC.eK n p by omega]; rfl

theorem wre_lt (n p : ℕ) :
    (ClC.CPar.wre (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0)).natAbs < 2 ^ (Bin.PrmB.bZ n p + 2) + 1 ∧
      (ClC.CPar.wim (WireC.cP n p (RS.rCh n p) (WireC.WW n p (RS.rCh n p)) 0)).natAbs < 2 ^ (Bin.PrmB.bZ n p + 2) + 1 := by
  have hb : 7 ≤ Bin.PrmB.bZ n p := by unfold Bin.PrmB.bZ; omega
  obtain ⟨h1, h2⟩ := _root_.LinearQuerySynthesis.Refined.WRowBT.floor_root_le (Bin.PrmB.bZ n p) (AddrC.eK n p) hb
  exact ⟨Nat.lt_succ_of_le h1, Nat.lt_succ_of_le h2⟩

end W1gc

end IBC

end LinearQuerySynthesis
