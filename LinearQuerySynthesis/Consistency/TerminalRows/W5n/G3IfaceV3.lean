import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3Iface
import LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhaseSite
set_option autoImplicit false

/-!
# Power-of-two precision identity `final_Q_pow` for the terminal-leaf twin

Proves `SubcubicFile.final_Q_pow`: `(final C₀ n p).Q = 2 ^ (final C₀ n p).prec` (from
`RecordPrecision.Values` via `ZPhase.final_values`), enabling polynomial-work computation of the
field-read exponents `FieldRead.bits` and `RecordTerminalLeaf.fexp` in `W5an/G3eFin.lean`
(`terminal_twin_v3_pf`, `terminalC_machine_v3_pf`, `termSize_poly_pf`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP WiredChain


end TermTwin

namespace SubcubicFile

open IBC IBC.LP WiredChain TermTwin RecursiveSchedule

/-- **The power-of-two precision invariant `C.Q = 2 ^ C.prec` holds at the scheduled configuration** (`RecordPrecision.Values`). -/
theorem final_Q_pow (C₀ n p : ℕ) : (final C₀ n p).Q = 2 ^ (final C₀ n p).prec := by
  have v := _root_.LinearQuerySynthesis.RandomSubcubic.ZPhase.final_values C₀ n p
  rw [v.q, v.prec]


end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis
