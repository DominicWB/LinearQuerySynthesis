import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.CompGuard

set_option autoImplicit false

/-!
`front_split`: `H.front` as the concatenation of the pieces the front twin writes, at the offsets it
computes from their lengths.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

noncomputable section

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

variable {C₀ n p i : ℕ}

/-- The address quotient's gates. -/
abbrev qG (H : ChildFrame C₀ n p i (final C₀ n p)) := H.Q.qG
/-- The grid word. -/
abbrev grid (H : ChildFrame C₀ n p i (final C₀ n p)) := H.Q.qr
/-- The first wire after the quotient. -/
abbrev after (H : ChildFrame C₀ n p i (final C₀ n p)) := H.base + (qG H).length
/-- The phase gates. -/
abbrev phG (H : ChildFrame C₀ n p i (final C₀ n p)) :=
  (WiredScreenNumber.Stage.phase H.F.layout (after H) (grid H)).gates
/-- The first wire after the phase. -/
abbrev nxt (H : ChildFrame C₀ n p i (final C₀ n p)) := WiredScreenNumber.Stage.next H.F.layout (after H) (grid H)
theorem nxt_eq (H : ChildFrame C₀ n p i (final C₀ n p)) : nxt H = after H + (phG H).length := rfl

/-- The Horner circuit. -/
abbrev circG (H : ChildFrame C₀ n p i (final C₀ n p)) :=
  (H.F.stage.hor (after H) (grid H)).circ (nxt H) H.ds
/-- The first wire after the Horner circuit. -/
abbrev top (H : ChildFrame C₀ n p i (final C₀ n p)) := WiredScreenStep.top H.F.stage (after H) (grid H) H.ds
/-- The child pins before the guard. -/
abbrev cpins (H : ChildFrame C₀ n p i (final C₀ n p)) :=
  (H.F.stage.hor (after H) (grid H)).afterPins (nxt H) H.ds H.V
/-- The guard. -/
abbrev finG (H : ChildFrame C₀ n p i (final C₀ n p)) :=
  WiredScreenStep.finish H.F.stage (after H) (grid H) H.ds H.V

theorem top_eq (H : ChildFrame C₀ n p i (final C₀ n p)) : top H = nxt H + (circG H).length := by
  show after H + ((phG H) ++ circG H).length = _
  rw [List.length_append, nxt_eq]; omega

theorem finG_eq (H : ChildFrame C₀ n p i (final C₀ n p)) :
    finG H = WiredScreenGuard.gs (top H) H.V (H.F.stage.lay (after H) (grid H) H.ds).b H.pass (cpins H) := rfl


theorem beginMux_eq (H : ChildFrame C₀ n p i (final C₀ n p)) : H.beginMux = nxt H := rfl

theorem co_eq (H : ChildFrame C₀ n p i (final C₀ n p)) :
    H.co = qG H ++ ((phG H ++ circG H) ++ finG H) := rfl

theorem front_split (H : ChildFrame C₀ n p i (final C₀ n p)) :
    H.front = qG H ++ ((phG H ++ circG H) ++ finG H) ++ H.tailG ++ (H.capG ++ [Gt.and H.capBit H.pass]) := by
  show (H.co ++ H.tailG) ++ _ = _
  rw [co_eq]

theorem M_eq (H : ChildFrame C₀ n p i (final C₀ n p)) :
    H.M = top H + (finG H).length := by
  show H.base + H.co.length = _
  rw [co_eq, top_eq, nxt_eq]; simp only [List.length_append]; ring

theorem M₂_eq (H : ChildFrame C₀ n p i (final C₀ n p)) : H.M₂ = H.M + H.tailG.length := by
  show H.base + (H.co ++ H.tailG).length = _
  rw [List.length_append]; unfold ChildFrame.M; omega

end

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
