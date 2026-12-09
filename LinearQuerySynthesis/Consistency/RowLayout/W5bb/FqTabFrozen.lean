import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowSubJ
import LinearQuerySynthesis.Consistency.RowLayout.W5bb.FqTabTwin
set_option autoImplicit false

/-! Supporting definitions and lemmas (`fqTab_twin_W5bb`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

open IBC IBC.LP SLC TwinRC GateTwin OracleRecords RecordDispatchStage RecursiveSchedule BodyTwin
open IBC.LP.TC

attribute [-instance] Refined.instEnumPiFin

/-- **(1b)** The decoder's three tables `fqTab` (points `(a+1) mod P`, coordinates
`(a+1)^(l+1) mod P`, inverses `j⁻¹ mod P` for `j ≤ L`), concatenated, for a prime `P`. -/
theorem fqTab_twin_W5bb : ∃ (T : LProg) (c : ℕ), ∀ (s L P : ℕ), P.Prime →
    IsTwin T 3 (fun xs _ => xs = [(s : ℤ), (L : ℤ), (P : ℤ)])
      (fun _ _ => (fqTab ⟨0, s, L, P, 0, 0⟩).flatten)
      (fun _ => c * (s + 1) * (L + 1) * (P.size + 1))
      (fun _ => ((s + 1) * (L + 1)).size + c * (P.size + 1)) := by
  refine ⟨FqTabTw.fqTabP, 19, fun s L P hP => ?_⟩
  refine TW5.weaken (FqTabTw.fqTab_twin_strong s L P hP) (fun _ _ _ h => h) (fun _ _ _ _ => rfl) ?_ ?_
  · intro _ _ _ _
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · intro _ _ _ _
    omega

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis

