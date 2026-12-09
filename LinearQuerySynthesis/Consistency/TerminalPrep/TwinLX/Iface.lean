import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.TwinRC.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.D
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.E8
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.NatLX
set_option autoImplicit false

/-!
Inputs and outputs are written in the encodings of unit TwinRC (`Iface`), so that the
outputs here feed its twins (`bennett_twin`, `perm_twin`, `phase_twin`) unchanged: straight-line
gates as `encGtL`, position maps as `tbl N pos`, pairs as `encPr`. New encodings, four numbers per
token or instruction:

* **let-programs** `encLEs xs`: each entry in postorder, an operand given by `opd` (a variable `t`
 as `t ≥ 0`, an instruction `d` places back as `-d`), every entry closed by an end token or written
 as one selection or shift token (`encWE`, `encLE`);
* **word programs** `encLIs prog` (`encWI`, `encLI`).

Every twin has a constant bit width `C`: the values it computes are read from the parameters or the
heap, or are at most its work bound. The `port0`/`swp0` twins need no injectivity of `ν`: the
circuit is lowered on the enumeration indices of its own wires and then relabelled through the table
`encL ((Enum.labels _).map ν)` (TwinNum's `gOutT`, `gInT`, `gSwT` are such tables).
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS.GenA2 Refined.RS.GenA2.NatW TwinRC

/-! ### Encodings -/


/-- **A circuit with every gate padded** by `z` zeros (`encC` at `z = 0`; the entries `nofCirc c` of
`encNL tg z`). -/
def encCz (z : ℕ) (c : ECirc ℕ) : List ℤ := c.flatMap fun e => IBC.LP.encG e ++ List.replicate z 0





end TwinLX

end LinearQuerySynthesis
