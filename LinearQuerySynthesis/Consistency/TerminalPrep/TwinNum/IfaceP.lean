import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IDefs
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.NumsP
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmVal
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinIfaceDefs
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.IfaceP` (`listT`, `KE_eq`, `stPoolParts_eq`, `eusL_sum`, `prmV_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open IBC IBC.LP Elem Elem.GenQ NatW PrepGW

/-! ### The proofs -/

open TN TNC

/-- **One program for any list of table entries**: `prmP` then the values at the levels `js`. -/
theorem listT (js : List ℕ) (hjs : ∀ j ∈ js, j < 152) (hlen : js.length ≤ 1000)
    (v : ℕ → ℕ → List ℤ) (hv : ∀ n p, js.map (fun j => ((gv n p j : ℕ) : ℤ)) = v n p) : NPTwin v := by
  refine ⟨prmP (outsP js .skip), 2 ^ 17, 1, fun n p => ?_⟩
  have hs : 1 ≤ n + p + 1 := by omega
  have hsk : IsTwin LProg.skip 152 (fun xs _ => xs = (W12 n p).map (fun x : ℕ => (x : ℤ)))
      (fun _ _ => []) (fun _ => 0) (fun _ => 2 ^ 17 * (n + p + 1)) :=
    TW5.weaken (TW5.skip _) (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ => Nat.zero_le _)
  have ho := outsP_twin ((W12 n p).map (fun x : ℕ => (x : ℤ))) js hjs _ hsk
  have hp := prmP_twin n p ho (2 ^ 17 * (n + p + 1) ^ 1) (2 ^ 17 * (n + p + 1)) (by rw [pow_one]; omega)
    le_rfl (by omega)
  refine TW5.weaken hp (fun _ _ _ hq => hq) (fun _ _ _ _ => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  rw [List.append_nil, ← hv n p]
  exact List.map_congr_left (fun j _ => getD_map_cast _ _)


theorem KE_eq (n p : ℕ) : KE n p = kmN n p := by
  show Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3) = _
  rw [card_KW]


theorem stPoolParts_eq (n p : ℕ) : stPoolParts n p = stPartsN n p := by
  simp only [stPoolParts, card_LDtA, card_PrepA, card_LPMixA, card_LPDecA, card_LBsA, card_LPtA, card_nOut,
    card_nIn, stPartsN, stPartsF]


theorem eusL_sum (L : ℕ) : (eusL L).sum = eSF L := by
  rw [eusL, TNA.list_sum_map_range]
  rfl

theorem prmV_twin : NPTwin prmV :=
  listT [6, 11, 22, 23, 26, 28, 37, 46, 5, 48, 51, 69, 71, 109, 132, 133, 77, 120, 121, 8, 53,
      112, 85, 118, 95, 95, 123, 126] (by decide) (by decide) _ (fun n p => by
    simp only [prmV, List.map_cons, List.map_nil, f6, f11, f22, f23, f26, f28, f37, f46, gv_5, f48, f51,
      v69, v71, v109, v132, v133, v77, v120, v121, f8, f53, v112, v85, v118, v95, v123, v126, KE_eq,
      card_EWXE, card_WRE, card_TPoolX, card_StPoolX, card_nOut, card_nIn, card_WPE, card_QA, eusL_sum,
      stPoolParts_eq, stPartsN, stPartsF, encL, List.cons_append, List.nil_append, Nat.zero_mul,
      Nat.zero_add])


end GenA2

end RS

end Refined

end LinearQuerySynthesis

