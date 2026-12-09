import LinearQuerySynthesis.Refined.CoefGates
import LinearQuerySynthesis.Elem.Classical
import LinearQuerySynthesis.Elem.Perm
import LinearQuerySynthesis.Elem.Compile
import LinearQuerySynthesis.Elem.WireGates
import LinearQuerySynthesis.Consistency.TerminalRows.TwinRC.Iface
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinDefs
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


/-- **The table of `f` below `N`**: `[f 0, …, f (N - 1)]`. -/
def tbl (N : ℕ) (f : ℕ → ℕ) : List ℤ := encL ((List.range N).map f)

/-- A one-qubit gate as a number: `H ↦ 0`, `T ↦ 1`, `T† ↦ 2`. -/
def encOG : OG → ℤ
  | .H => 0
  | .T => 1
  | .Tdg => 2

/-- **A one-qubit word**, one number per gate. -/
def encOGL (w : List OG) : List ℤ := w.map encOG

/-- The rotation kinds as numbers: `y ↦ 0`, `z ↦ 1`, `ph ↦ 2`. -/
def pkN : PK → ℕ
  | .y => 0
  | .z => 1
  | .ph => 2

/-- **The numbers of the coefficient wires** `inl (cw i)`, `i < 2 r + 5`. -/
def tblC {X : Type} {r : ℕ} (cw : Fin (2 * r + 5) ↪ X) (ρ : Wg X r → ℕ) : List ℤ :=
  encL (List.ofFn fun i : Fin (2 * r + 5) => ρ (.inl (cw i)))

/-- **The numbers of the workspace wires** `inr j`, `j < nW r`. -/
def tblG {X : Type} {r : ℕ} (ρ : Wg X r → ℕ) : List ℤ :=
  encL (List.ofFn fun j : Fin (nW r) => ρ (.inr j))

end TwinRC

end LinearQuerySynthesis
