import LinearQuerySynthesis.Consistency.SubcubicCounts.Terminal
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.TwinRC.Iface
set_option autoImplicit false

/-!
**The generation bound this serves** (Theorem J.1, `oracle_synthesis_10-12-26.tex:2735-2738`): "the
time to construct and write its gate list, its gate count, and the time to evaluate the explicit list
at one input are each at most `C_γ N^{9/4+γ}(1+n+p+r_δ)^{c_γ}`". By `termSize_poly_pf` (proved in
`TerminalRows/W5an/G3eFin.lean`), the terminal's
machine cost `c (termSize + 1)^j · Kc Z` at its own width `Z = c (termSize + 1)` is at most
`K' (1 + n + p)^{c'}`, inside that bound (and inside `tex:2934`: "Terminal dimension is bounded by an
absolute constant").

**Width.** The twin runs at its own width `Z ≥ c (termSize + 1)`, not at the identifier width of `tex:2940`: the circuit's public constants (`colD`,
`labD = Q 2^K₂ 2^K₁`, the division constants `⌈2^(5d)/m⌉` of the field reads, the angle constants
`rootQ prec K` of the phase blocks) are machine integers of the model, charged by their length, and
have `O(termSize)` bits. The configuration fields, the state exponent `es 0` and the word width
`AssembledBit.W C` are public sizes, read as parameters (as in `RecordDispatchProgram`); every other
number of the circuit is computed by the twin.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP WiredChain

/-- A straight-line circuit on the output: its gates (`TwinRC.encGtL`, three numbers each), then
its output pins. -/
def encCirc (c : Circuit) : List ℤ := TwinRC.encGtL c.code ++ encL c.out

/-- **The public numbers the terminal circuit reads**: configuration fields, the state exponent and
the word width. -/
def termArgs (C : OracleRecords.Config) (es : ℕ → ℕ) : List ℤ :=
  [(C.d₀ : ℤ), (C.L : ℤ), (C.Q : ℤ), (C.K₁ : ℤ), (C.K₂ : ℤ), (C.prec : ℤ), (C.Bbits : ℤ), (es 0 : ℤ),
    (AssembledBit.W C : ℤ)]

/-- **Size of the terminal's parameters**: the counts and widths, and the bit length of `Q`. -/
def termSize (C : OracleRecords.Config) (es : ℕ → ℕ) : ℕ :=
  C.d₀ + C.L + C.Q.size + C.K₁ + C.K₂ + C.prec + C.Bbits + es 0 + AssembledBit.W C


end TermTwin

namespace SubcubicFile

open IBC IBC.LP WiredChain TermTwin RecursiveSchedule

/-- **Machine-cost wrapper for the terminal circuit (`terminalC`)**: packages `terminal R` with cost
`c (termSize + 1)^j * Kc Z` at width `Z` (discharged downstream by `terminalC_machine_v3_pf` and
`termSize_poly_pf` in `TerminalRows/W5an/G3eFin.lean`). -/
noncomputable def terminalC {C₀ n p : ℕ} (R : RecordRoot.Recipe (final C₀ n p)) (c j Z : ℕ) : Exec.Cnt Circuit :=
  ⟨terminal R, c * (termSize (final C₀ n p) (RecordRoot.exponent C₀ n p) + 1) ^ j * Kc Z⟩


end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis
