import LinearQuerySynthesis.Refined.Compose
import LinearQuerySynthesis.RandomSubcubic.SelectArray
import LinearQuerySynthesis.RandomSubcubic.RecordTerminalTable
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinMat
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
set_option autoImplicit false

/-! Supporting definitions and lemmas (`relocT`, `srcTab`, `encCand`, `encRows`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-- **Renumbering by a table**: wire `t < |tab|` becomes `tab[t]`, wire `|tab| + j` becomes
`base + j` (the package's `relocS` with the table as source). -/
def relocT (tab : List ℕ) (base : ℕ) : ℕ → ℕ := relocS (fun t => tab.getD t 0) tab.length base

/-- **The source table of a compiled word program** with input words `R 0, …, R (n-1)` and constant
wires `z0`, `z1`: the wires `0, …, n W + 1` of the canonical circuit `wcirc W n` map to these. -/
def srcTab (n : ℕ) (R : ℕ → List ℕ) (z0 z1 : ℕ) : List ℕ := (List.range n).flatMap R ++ [z0, z1]

/-- A candidate of `SelectArray`: its flag, then its bits. -/
def encCand (c : SelectArray.Candidate) : List ℤ := (c.flag : ℤ) :: encL c.bits

/-- The `2^k` rows of a selection table, row `i` at offset `i w` (rows of width `w`). -/
def encRows (row : ℕ → List ℕ) (k : ℕ) : List ℤ := (List.range (2 ^ k)).flatMap fun i => encL (row i)

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
