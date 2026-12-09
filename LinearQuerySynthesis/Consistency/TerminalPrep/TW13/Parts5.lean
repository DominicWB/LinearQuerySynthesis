import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts4
set_option autoImplicit false
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000

/-!
The coefficient rotation `crC0` and the phase gate `phC0` (Bennett circuit, round, Bennett circuit:
`cr_np`, `ph_np`) and the adjoint rotation (`crA_np`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW Refined.CoefG

noncomputable section

/-- A placed round, numbered. -/
theorem rnd_place_np (k : PK) :
    NPTwin fun n p => encC (ECirc.map (νTP n p ∘ NatW.gψF (gwT n p))
      (roundW (gcwA (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) k)) :=
  rnd_np (fun n p => rr n p) (fun n p => Elem.Comp (gwT n p))
    (fun n p => gcwA (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) k
    (fun n p => νTP n p ∘ NatW.gψF (gwT n p)) prmV prmV_r
    (fun n p => by have := prmV_length n p; omega) prmV_twin ptRwCT_twin ptRwGT_twin
    (fun n p => (νTP_inj n p).comp (gψF_inj _)) 127 fun n p => (scal_le n p).2.2.2.1

/-! ### The coefficient rotation -/

theorem crBen_np : NPTwin fun n p => encC (ECirc.map (νTP n p) (RCirc.lower (lwordBenRC
    (crWd (qq n p) (rr n p)) (2 * qq n p + 2 * rr n p + 5)
    (crIn1 (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (PAn n p))
    (poW (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) (padCr (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (workCr (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) dfltW (crProg (qq n p) (rr n p))
    (crO (rr n p))))) :=
  ben_np (fun n p => crWd (qq n p) (rr n p)) (fun n p => 2 * qq n p + 2 * rr n p + 5) (fun _ _ => 1)
    (fun n p => 2 * rr n p + 4) (fun n p => gCr (qq n p) (rr n p)) XWn
    (fun n p => crIn1 (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (PAn n p))
    (fun n p => poW (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (fun n p => padCr (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (fun n p => workCr (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) (fun _ _ => dfltW)
    (fun n p => crProg (qq n p) (rr n p)) (fun n p => crO (rr n p)) νTP
    (fun n p => ptScal (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (νTP n p)) 0
    (fun n p => by simp [ptScal]) (fun n p => by simp [ptScal]) (np_congr crPar_np fun n p => rfl)
    ptScalT_twin ptCrDT_twin ptCrPT_twin ptCrWT_twin ptPoT_twin crT_np crO_np
    (fun n p => ⟨crProg_ok _ _, by simp [crWd],
      fun j => by have := j.2; unfold crO; split_ifs <;> simp [crProg, crWd] <;> omega, νTP_inj n p⟩)
    (2 ^ 20) 1 fun n p => by
      obtain ⟨-, h2, -, h4, -, -⟩ := scal_lin n p; simp only [pow_one, crWd, gCr]; nlinarith

theorem cr_np : NPTwin fun n p => encC (ECirc.map (νTP n p)
    (CopyW.crC0 (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (gaT n p))) :=
  np_congr (npTwin_append crBen_np (npTwin_append (rnd_place_np PK.y) crBen_np)) fun n p => by
    simp only [CopyW.crC0, lwordActC, emap_append, encC_append, ecirc_map_map, NatW.roundW0_eq,
      List.append_assoc]

theorem crA_np : NPTwin fun n p => prtCrA (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  np_congr (adj_np (fun n p => ECirc.map (νTP n p)
      (CopyW.crC0 (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (gaT n p))) cr_np) fun n p => by
    rw [prtCrA, NatW.adj_map]

theorem crP_np : NPTwin fun n p => prtCr (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) := cr_np

/-! ### The phase gate -/

theorem phBen_np : NPTwin fun n p => encC (ECirc.map (νTP n p) (RCirc.lower (lwordBenRC
    (rr n p + 4) (rr n p + 2) (n := 2)
    (PrepGW.phIn (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (PAn n p))
    (poW (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) (padPh (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (workPh (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) dfltW (PrepGW.phProg (rr n p))
    (PrepGW.phO (rr n p))))) :=
  ben_np (fun n p => rr n p + 4) (fun n p => rr n p + 2) (fun _ _ => 2) (fun n p => 2 * rr n p + 4)
    (fun n p => gPh (rr n p)) XWn
    (fun n p => PrepGW.phIn (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (PAn n p))
    (fun n p => poW (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (fun n p => padPh (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p))
    (fun n p => workPh (K1 n p) (kh n p) (bb n p) (WTn n p) (gaT n p)) (fun _ _ => dfltW)
    (fun n p => PrepGW.phProg (rr n p)) (fun n p => PrepGW.phO (rr n p)) νTP
    (fun n p => ptScal (K1 n p) (qq n p) (kh n p) (rr n p) (bb n p) (WTn n p) (νTP n p)) 0
    (fun n p => by simp [ptScal]) (fun n p => by simp [ptScal]) (np_congr phPar_np fun n p => rfl)
    ptScalT_twin ptPhDT_twin ptPhPT_twin ptPhWT_twin ptPoT_twin phT_np phO_np
    (fun n p => ⟨PrepGW.phProg_ok _, by omega,
      fun j => by have := j.2; unfold PrepGW.phO; split_ifs <;> simp [PrepGW.phProg] <;> omega, νTP_inj n p⟩)
    (2 ^ 20) 1 fun n p => by
      obtain ⟨-, -, -, h4, -, -⟩ := scal_lin n p; simp only [pow_one, gPh]; nlinarith

theorem ph_np : NPTwin fun n p => prtPh (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) :=
  np_congr (npTwin_append phBen_np (npTwin_append (rnd_place_np PK.ph) phBen_np)) fun n p => by
    simp only [prtPh, CopyW.phC0, lwordActC, emap_append, encC_append, ecirc_map_map, NatW.roundW0_eq,
      List.append_assoc]

end

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
