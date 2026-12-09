import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinDefs
import LinearQuerySynthesis.Refined.CoefGates
import LinearQuerySynthesis.Elem.Classical
import LinearQuerySynthesis.Elem.Perm
import LinearQuerySynthesis.Elem.Compile
import LinearQuerySynthesis.Elem.WireGates
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Defs
import LinearQuerySynthesis.Consistency.TerminalRows.TwinRC.Iface

set_option autoImplicit false

/-!
The interface's docstring follows.

* **(d)** at wire type `ℕ`: `RCirc.lower` of a circuit on the heap (`lower_twin`), of the forward
  pass `fwdRC` and its reverse (`fwd_twin`, `fwdRev_twin`), of `copyRC` and `swapsRC`
  (`copy_twin`, `swaps_twin`), of Bennett's construction (`bennett_twin`), of the permutation
  circuit `permRC` (`perm_twin`), and the phase oracle `phaseC` (`phase_twin`). The positions
  `pos: ℕ → ℕ` are a table on the heap (`tbl N pos`), the straight-line gates `gs` a list on the
  heap (`encGtL`), the copy pairs a list on the heap (`encPr`).
* **(e)** the zero test `ztG` (`ztG_twin`, the gate list itself), and the gadgets of
  `Refined.CoefG` on the wires `Wg X r = X ⊕ Fin (nW r)` of any wire type `X`, numbered by any
  `ρ: Wg X r → ℕ`, given as the two tables `tblC cw ρ` (the coefficient wires `inl (cw i)`) and
  `tblG ρ` (the workspace `inr j`): `hW`, `selW`, `flipC`, `vW`, `refl0W`, `refl1W`, `roundW`; and
  the one-qubit words `onWs` of a constant word on numbered wires.

Every twin has a constant bit width `C` (the values it computes are wire numbers read from the
heap, table addresses inside the heap, or below its work bound), except `ztG_twin`, whose wire
numbers grow with the offset `m`. The work bounds are linear in the sizes of the inputs (in `r`
for the gadgets of the round). The numbered gadgets with Toffoli or comparison gates need an
injective numbering (the lowering tests wires for equality).
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC Refined.CoefG

/-! ### Encodings -/




/-- **A reversible gate as four numbers**: `X i ↦ [0, i, 0, 0]`, `CNOT c t ↦ [1, c, t, 0]`,
`CCX a b t ↦ [2, a, b, t]`. -/
def encRG : RG ℕ → List ℤ
  | .X i => [0, (i : ℤ), 0, 0]
  | .CNOT c t => [1, (c : ℤ), (t : ℤ), 0]
  | .CCX a b t => [2, (a : ℤ), (b : ℤ), (t : ℤ)]

/-- **A reversible circuit**, four numbers per gate. -/
def encRC (c : RCirc ℕ) : List ℤ := c.flatMap encRG







end TwinRC

end LinearQuerySynthesis
