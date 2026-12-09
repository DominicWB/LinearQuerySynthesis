import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IDefs
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.NumsFin
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.LvlT
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IfaceP

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.IfaceP` (`J_twin`, `L_twin`, `K₁_twin`, `D_twin`, `qQ_twin`, `Kh_twin`, ...). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW

/-! ### The proofs -/

open TN TNC


theorem J_twin : NPTwin fun n _ => [(Prm.J n : ℤ)] :=
  listT [6] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f6])

theorem L_twin : NPTwin fun n p => [(Prm.L n p : ℤ)] :=
  listT [11] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f11])

theorem K₁_twin : NPTwin fun n p => [(Prm.K₁ n p : ℤ)] :=
  listT [22] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f22])

theorem D_twin : NPTwin fun n p => [(Prm.D n p : ℤ)] :=
  listT [23] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f23])

theorem qQ_twin : NPTwin fun n p => [(Prm.qQ n p : ℤ)] :=
  listT [26] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f26])

theorem Kh_twin : NPTwin fun n p => [(Prm.Kh n p : ℤ)] :=
  listT [28] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f28])

theorem rCh_twin : NPTwin fun n p => [(rCh n p : ℤ)] :=
  listT [37] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f37])


theorem KE_twin : NPTwin fun n p => [(KE n p : ℤ)] :=
  listT [46] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, f46, KE_eq])

theorem d₀_twin : NPTwin fun n _ => [(Prm.d₀ n : ℤ)] :=
  listT [5] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, gv_5])


theorem cardEWX_twin : NPTwin fun n p => [(Enum.card (EWXE n p) : ℤ)] :=
  listT [69] (by decide) (by decide) _ (fun n p => by simp only [List.map_cons, List.map_nil, v69, card_EWXE])

theorem cardTPool_twin : NPTwin fun n p =>
    [(Enum.card (TPoolX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) : ℤ)] :=
  listT [109] (by decide) (by decide) _ (fun n p => by
    simp only [List.map_cons, List.map_nil, v109, card_TPoolX])

theorem stPoolParts_twin : NPTwin fun n p => encL (stPoolParts n p) :=
  listT [112, 85, 118, 95, 95, 123, 126] (by decide) (by decide) _ (fun n p => by
    simp only [List.map_cons, List.map_nil, v112, v85, v118, v95, v123, v126, stPoolParts_eq, stPartsN,
      stPartsF, encL])

theorem nOutIn_twin : NPTwin fun n p =>
    [(nOutX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) : ℤ),
      (nInX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.K₁ n p) : ℤ)] :=
  listT [120, 121] (by decide) (by decide) _ (fun n p => by
    simp only [List.map_cons, List.map_nil, v120, v121, card_nOut, card_nIn])



theorem frOutT_twin : NPTwin frOutT := TNC.frOutT_twinP

theorem frInT_twin : NPTwin frInT := TNC.frInT_twinP

theorem s_twin : NPITwin fun n _ i _ => [(Prm.s n i : ℤ)] := TNC.s_twinP

theorem dimR_twin : NPITwin fun n _ i _ => [(dimR (Prm.d₀ n) (Prm.s n) i : ℤ)] := TNC.dimR_twinP

theorem cardWRE_twin : NPITwin fun n p i _ => [(Enum.card (WRE n p i) : ℤ)] := TNC.cardWRE_twinP

theorem gOutT_twin : NPITwin fun n p i _ => gOutT n p i := TNC.gOutT_twinP

theorem gInT_twin : NPITwin fun n p i _ => gInT n p i := TNC.gInT_twinP

theorem gSwT_twin : NPITwin fun n p i hi => gSwT n p i hi := TNC.gSwT_twinP

end GenA2

end RS

end Refined

end LinearQuerySynthesis

