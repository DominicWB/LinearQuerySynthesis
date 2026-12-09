import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3f.NatLX
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface

set_option autoImplicit false

/-!
# TwinLX interface definitions and encodings

Encodings for twins (`IBC.LP.IsTwin`) of the word-program layer of `Refined/LinX.lean` and
`Refined/LinAct.lean` (the let-program compiler `lletsProg`, the circuit compiler `lwcirc` with its
instructions `natG`, `addW`, `subG`, `mulG`, `selG`, `shl`, `sarW`, the output wires `lprogOut`, the
wire map `lwordPos`), and of the canonical circuits `port0` and `swp0` (`NatLX`), numbered by any
`ν` and padded to any entry width.

Inputs and outputs use the encodings of `TwinRC.Iface`, so that outputs feed `bennett_twin`,
`perm_twin`, and `phase_twin` unchanged: straight-line gates as `encGtL`, position maps as
`tbl N pos`, pairs as `encPr`. New encodings use four numbers per token or instruction:

* **let-programs** `encLEs xs`: each entry in postorder, an operand given by `opd` (a variable `t`
  as `t ≥ 0`, an instruction `d` places back as `-d`), every entry closed by an end token or written
  as one selection or shift token (`encWE`, `encLE`);
* **word programs** `encLIs prog` (`encWI`, `encLI`).

Every twin has a constant bit width `C`: the values it computes are read from the parameters or the
heap, or are at most its work bound. The `port0`/`swp0` twins need no injectivity of `ν`: the
circuit is lowered on the enumeration indices of its own wires and then relabelled through the table
`encL ((Enum.labels _).map ν)` (`TwinNum`'s `gOutT`, `gInT`, `gSwT` are such tables).

This file contains the interface definitions and `lprogOut_eq_lpo` (proved by `rfl`); all twin
theorems are proved in the sibling `UniformQGen/TwinLX/` modules.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS.GenA2 Refined.RS.GenA2.NatW TwinRC

/-! ### Encodings -/









theorem lprogOut_eq_lpo (Wd n : ℕ) {ι : Type*} (xs : List LE) (o : ι → ℕ × ℕ) (q : ι) :
    lprogOut Wd n xs o q = lpo Wd n xs (o q) := rfl

/-- A flag as a number. -/
def bZ (b : Bool) : ℤ := if b then 1 else 0











end TwinLX

end LinearQuerySynthesis
