import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3Iface
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Table
set_option autoImplicit false

/-! # Shared encodings and size measures of the sub-units -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP

/-- **The words `f 0, …, f (n - 1)`**, concatenated (matching `RowsTwin.encWords`). -/
def encWords (n : ℕ) (f : ℕ → List ℕ) : List ℤ := encL ((List.range n).flatMap f)

/-- **An array of pin words**, row-major in `(i, j)`, then `k = 0, 1` (matching `HornerTwin.encAP`). -/
def encAP {d : ℕ} (P : ComplexFeedbackInput.ArrayPins d) : List ℤ :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    (List.finRange 2).flatMap fun k => encL (P i j k)

/-- Size of the parameters of the terminal front (`RecordTerminalFront.Params`). -/
def frontSize (s : RecordTerminalFront.Params) : ℕ :=
  s.d + s.Q.size + s.E + s.M + s.prec + s.b + s.wf + 1

/-- Size of the parameters of the terminal connector (`RecordTerminalPort.connector`). -/
def connSize (d a Q B K₁ K₂ nT nN wF wA : ℕ) : ℕ :=
  d + a + Q.size + B.size + K₁ + K₂ + nT + nN + wF + wA + 1

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
