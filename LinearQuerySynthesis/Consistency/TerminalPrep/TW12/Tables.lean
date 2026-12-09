import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.LayT
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Chain
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! Supporting definitions and lemmas (`runsOf_eq`, `npTwin_of`, `ptOff_trm`, `ptTgL_trm`, `ptTgP_trm`, `ptSub_trm`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW12

open IBC IBC.LP IBC.LP.TW12K Elem Elem.GenQ NatW PrepGW PrepG TwinRC TwinLX LX CopyW TW11

theorem runsOf_eq (V : List ℕ) (ps : List (ℕ × ℕ)) :
    runsOf V ps = runsN (ps.map fun ij => (V.getD ij.1 0, V.getD ij.2 0)) := by
  induction ps with
  | nil => rfl
  | cons ij ps ih =>
    simp only [runsOf, List.flatMap_cons, List.map_cons] at ih ⊢
    rw [runsN_cons, ih]

theorem npTwin_of {v w : ℕ → ℕ → List ℤ} (h : ∀ n p, v n p = w n p) (hv : NPTwin v) : NPTwin w := by
  obtain ⟨T, C, j, hT⟩ := hv
  exact ⟨T, C, j, fun n p => by have := hT n p; rwa [h n p] at this⟩

/-- Close the comparison of two run lists: the values of `vT`, the cards, arithmetic. -/
macro "match_tac" : tactic => `(tactic| (
  simp only [List.map_cons, List.map_nil, vT_0, vT_2, vT_3, vT_5, vT_14, vT_16, vT_17, vT_18, vT_19,
    vT_20, vT_22, vT_23, vT_25, vT_26, vT_27, vT_28, vT_30, vT_33, vT_34, vT_36, vT_37, vT_38, vT_39,
    vT_40, vT_44, vT_45, vT_46, vT_50, vT_51, vT_52, vT_54, vT_55, vT_56, vT_58, vT_59, vT_60, vT_61,
    vT_62, vT_63, vT_64, vT_65, vT_73, vT_74, vT_75, vT_76, vT_77, List.cons.injEq, Prod.mk.injEq,
    and_true] <;>
  (try simp only [Enum.card_sum, Enum.card_prod, Enum.card_fin, Enum.card_unit]) <;>
  (try simp only [PrepGW.gPh, PrepGW.crWd, PrepGW.gCr, gNι, gNυ, LHh.lXG, sWd, sG, CoefW.KW, CoefW.KR,
    CoefR.KC, CoefR.KF, CoefR.SW, cOff, ppW, CoefG.nW]) <;>
  omega))

section T

variable (n p : ℕ)

theorem ptOff_trm : ptOff (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psOff) := by
  rw [ptOff_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsOff, psOff]
  match_tac

theorem ptTgL_trm : ptTgL (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psTgL) := by
  rw [ptTgL_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsTgL, psTgL]
  match_tac

theorem ptTgP_trm : ptTgP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psTgP) := by
  rw [ptTgP_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsTgP, psTgP]
  match_tac

theorem ptSub_trm : ptSub (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psSub) := by
  rw [ptSub_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsSub, psSub]
  match_tac

theorem ptXor_trm : ptXor (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psXor) := by
  rw [ptXor_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsXor, psXor]
  match_tac

theorem ptCrD_trm : ptCrD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psCrD) := by
  rw [ptCrD_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsCrD, psCrD]
  match_tac

theorem ptCrP_trm : ptCrP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psCrP) := by
  rw [ptCrP_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsCrP, psCrP]
  match_tac

theorem ptCrW_trm : ptCrW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psCrW) := by
  rw [ptCrW_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsCrW, psCrW]
  match_tac

theorem ptPo_trm : ptPo (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psPo) := by
  rw [ptPo_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsPo, psPo]
  match_tac

theorem ptPhD_trm : ptPhD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psPhD) := by
  rw [ptPhD_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsPhD, psPhD]
  match_tac

theorem ptPhP_trm : ptPhP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psPhP) := by
  rw [ptPhP_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsPhP, psPhP]
  match_tac

theorem ptPhW_trm : ptPhW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psPhW) := by
  rw [ptPhW_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsPhW, psPhW]
  match_tac

theorem ptRwC_trm : ptRwC (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psRwC) := by
  rw [ptRwC_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsRwC, psRwC]
  match_tac

theorem ptRwG_trm : ptRwG (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psRwG) := by
  rw [ptRwG_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsRwG, psRwG]
  match_tac

theorem ptNiD_trm : ptNiD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psNiD) := by
  rw [ptNiD_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsNiD, psNiD]
  match_tac

theorem ptNiP_trm : ptNiP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psNiP) := by
  rw [ptNiP_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsNiP, psNiP]
  match_tac

theorem ptNiW_trm : ptNiW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psNiW) := by
  rw [ptNiW_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsNiW, psNiW]
  match_tac

theorem ptRuD_trm : ptRuD (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psRuD) := by
  rw [ptRuD_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsRuD, psRuD]
  match_tac

theorem ptRuP_trm : ptRuP (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psRuP) := by
  rw [ptRuP_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsRuP, psRuP]
  match_tac

theorem ptRuW_trm : ptRuW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psRuW) := by
  rw [ptRuW_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsRuW, psRuW]
  match_tac

theorem ptScal_trm : ptScal (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
    (MixW (Prm.K₁ n p) 0) (νTP n p) = encL (runsOf (vT n p) psScal) := by
  rw [ptScal_lay (νTP_lay n p), runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [rsScal, psScal]
  match_tac

theorem mixT_trm :
    encL ((Enum.labels (TwinLX.LocW
      (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0)
      (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0) 1
      (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0
        (tLX (Prm.K₁ n p))))).map (νTM n p)) = encL (runsOf (vT n p) psMix) := by
  rw [mixT_runs, runsOf_eq]
  refine congrArg (fun l => encL (runsN l)) ?_
  simp only [psMix]
  have hm : Prm.K₁ n p - (Prm.K₁ n p - 8) = min 8 (Prm.K₁ n p) := by omega
  simp only [List.map_cons, List.map_nil, vT_0, vT_16, vT_59, vT_65, vT_73, List.cons.injEq, Prod.mk.injEq,
    and_true, true_and]
  simp only [Enum.card_sum, Enum.card_prod, Enum.card_fin]
  simp only [pMixN, LX.lpMixWd, LX.lpMixG, tLX, ppW]
  rw [hm]
  have e : (55 + 42 * min 8 (Prm.K₁ n p)) * (Prm.K₁ n p + 0 + Prm.K₁ n p + 4) =
      (42 * min 8 (Prm.K₁ n p) + 55) * (Prm.K₁ n p + Prm.K₁ n p + 4) := by ring
  rw [e]
  omega

end T

/-!  ### The interface statements -/

theorem ptOffT_twin : tabT ptOff :=
  npTwin_of (fun n p => (ptOff_trm n p).symm) (runs_npTwin psOff (by decide))

theorem ptTgLT_twin : tabT ptTgL :=
  npTwin_of (fun n p => (ptTgL_trm n p).symm) (runs_npTwin psTgL (by decide))

theorem ptTgPT_twin : tabT ptTgP :=
  npTwin_of (fun n p => (ptTgP_trm n p).symm) (runs_npTwin psTgP (by decide))

theorem ptSubT_twin : tabT ptSub :=
  npTwin_of (fun n p => (ptSub_trm n p).symm) (runs_npTwin psSub (by decide))

theorem ptXorT_twin : tabT ptXor :=
  npTwin_of (fun n p => (ptXor_trm n p).symm) (runs_npTwin psXor (by decide))

theorem ptCrDT_twin : tabT ptCrD :=
  npTwin_of (fun n p => (ptCrD_trm n p).symm) (runs_npTwin psCrD (by decide))

theorem ptCrPT_twin : tabT ptCrP :=
  npTwin_of (fun n p => (ptCrP_trm n p).symm) (runs_npTwin psCrP (by decide))

theorem ptCrWT_twin : tabT ptCrW :=
  npTwin_of (fun n p => (ptCrW_trm n p).symm) (runs_npTwin psCrW (by decide))

theorem ptPoT_twin : tabT ptPo :=
  npTwin_of (fun n p => (ptPo_trm n p).symm) (runs_npTwin psPo (by decide))

theorem ptPhDT_twin : tabT ptPhD :=
  npTwin_of (fun n p => (ptPhD_trm n p).symm) (runs_npTwin psPhD (by decide))

theorem ptPhPT_twin : tabT ptPhP :=
  npTwin_of (fun n p => (ptPhP_trm n p).symm) (runs_npTwin psPhP (by decide))

theorem ptPhWT_twin : tabT ptPhW :=
  npTwin_of (fun n p => (ptPhW_trm n p).symm) (runs_npTwin psPhW (by decide))

theorem ptRwCT_twin : tabT ptRwC :=
  npTwin_of (fun n p => (ptRwC_trm n p).symm) (runs_npTwin psRwC (by decide))

theorem ptRwGT_twin : tabT ptRwG :=
  npTwin_of (fun n p => (ptRwG_trm n p).symm) (runs_npTwin psRwG (by decide))

theorem ptNiDT_twin : tabT ptNiD :=
  npTwin_of (fun n p => (ptNiD_trm n p).symm) (runs_npTwin psNiD (by decide))

theorem ptNiPT_twin : tabT ptNiP :=
  npTwin_of (fun n p => (ptNiP_trm n p).symm) (runs_npTwin psNiP (by decide))

theorem ptNiWT_twin : tabT ptNiW :=
  npTwin_of (fun n p => (ptNiW_trm n p).symm) (runs_npTwin psNiW (by decide))

theorem ptRuDT_twin : tabT ptRuD :=
  npTwin_of (fun n p => (ptRuD_trm n p).symm) (runs_npTwin psRuD (by decide))

theorem ptRuPT_twin : tabT ptRuP :=
  npTwin_of (fun n p => (ptRuP_trm n p).symm) (runs_npTwin psRuP (by decide))

theorem ptRuWT_twin : tabT ptRuW :=
  npTwin_of (fun n p => (ptRuW_trm n p).symm) (runs_npTwin psRuW (by decide))

theorem ptScalT_twin : tabT ptScal :=
  npTwin_of (fun n p => (ptScal_trm n p).symm) (runs_npTwin psScal (by decide))

theorem mixT_twin : NPTwin fun n p =>
    encL ((Enum.labels (TwinLX.LocW
      (LX.lpMixWd (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0)
      (pMixN (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0) 1
      (LX.lpMixG (ppW (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) (Prm.K₁ n p) 0
        (tLX (Prm.K₁ n p))))).map (νTM n p)) :=
  npTwin_of (fun n p => (mixT_trm n p).symm) (runs_npTwin psMix (by decide))

theorem νTP_inj : type_of% @_root_.LinearQuerySynthesis.Refined.RS.GenA2.TW12.νTP_injective :=
  @_root_.LinearQuerySynthesis.Refined.RS.GenA2.TW12.νTP_injective


end TW12

end GenA2

end RS

end Refined

end LinearQuerySynthesis

