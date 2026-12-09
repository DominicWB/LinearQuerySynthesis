import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
set_option autoImplicit false

/-!
# Connector of the terminal stack

`RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ T N F A` is `natG W Q ++ c.code` with `c`
the published record reader `RecordTerminalRead.published` (`W = RecordTerminalPayload.width a`): the
index block (`RecordTerminalIndex.gates d a Q`, canonical circuit of a let-program on `d + 3` input
words, constants `Q`, `2d`), one enable gate, and the record writer `RecordTerminalWriter.circuit`
(`d + 1` payload jobs, `RecordTerminalPayload.code a Q B`, constants `2^a`, `B`, `Q`, `⌈2^(5a)/m⌉`; then
`RecordTerminalMux.write`: two selection trees `RecordTerminalTable.emit` and `SelectArray.select`).
It reads `F j` for `j ≤ d` and `A k` for `k < d` only.

In the terminal stack: `d = s.d`, `a = fexp C`, `B = 2^(s.b)`, `base = base₇ + (s.gates base₇ ps).length`,
`F = s.F base₇`, `A = s.A base₇` (widths `s.wf` and the phase width, (d1)), `T = tP`, `N = nP`
(field-read pins, (a)). Useful G0 twins: `wcircLets_twin`, `link_twin`, `table_twin`, `table_out`,
`select_twin`, `select_next_out`, `affine_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP TwinRC

/-- The parameters of the connector, in this order. -/
def connArgs (d a Q B K₁ K₂ base z o q₁ q₂ aT nT aN nN wF aF wA aA : ℕ) : List ℤ :=
  [(d : ℤ), (a : ℤ), (Q : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ),
    (q₂ : ℤ), (aT : ℤ), (nT : ℤ), (aN : ℤ), (nN : ℤ), (wF : ℤ), (aF : ℤ), (wA : ℤ), (aA : ℤ)]


end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
