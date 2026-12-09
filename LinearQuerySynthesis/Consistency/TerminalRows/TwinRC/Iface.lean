import LinearQuerySynthesis.Refined.CoefGates
import LinearQuerySynthesis.Elem.Classical
import LinearQuerySynthesis.Elem.Perm
import LinearQuerySynthesis.Elem.Compile
import LinearQuerySynthesis.Elem.WireGates
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinDefs
set_option autoImplicit false

/-!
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

/-- **A straight-line gate as three numbers**: `const b ↦ [0, b, 0]`, `not i ↦ [1, i, 0]`,
`and i j ↦ [2, i, j]`, `xor i j ↦ [3, i, j]`. -/
def encGt : Gt → List ℤ
  | .const b => [0, (b.val : ℤ), 0]
  | .not i => [1, (i : ℤ), 0]
  | .and i j => [2, (i : ℤ), (j : ℤ)]
  | .xor i j => [3, (i : ℤ), (j : ℤ)]

/-- **A list of straight-line gates**, three numbers each. -/
def encGtL (gs : List Gt) : List ℤ := gs.flatMap encGt

/-- **A list of pairs** `[a₀, b₀, a₁, b₁, …]`. -/
def encPr (l : List (ℕ × ℕ)) : List ℤ := l.flatMap fun q => [(q.1 : ℤ), (q.2 : ℤ)]






end TwinRC

end LinearQuerySynthesis
