import LinearQuerySynthesis.RandomSubcubic.WiredScreenChild
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Table
set_option autoImplicit false

/-!
# Counted twins of the Horner feedback and the child rounding

This file defines the shared port and array-pin encodings `encPort` and `encAP` for the Horner
feedback child circuit (`WiredScreenChild.Horner.circ`). The corresponding concrete twin theorems
are proved in `SubcubicWriter/W5m/RoutesPublic.lean` (`plan_split_concrete`, `powers_length_concrete`,
`gridRound_twin_concrete`, `aligned_twin_concrete`, `gather_twin_concrete`, `routeG_twin_concrete`,
`routeP_twin_concrete`), `SubcubicWriter/W5m/G1cOut.lean` (`outWord_twin_explicit`), and
`SubcubicWriter/W5m/ChildPublic.lean` (`childPins_twin_concrete`).

**Cost model.** A twin is a list program with `IBC.LP.IsTwin`, lowered to the machine by
`GateTwin.twin_machine` at cost `work · Kc Z`.

**Encodings.** A port `P: Port a b` read at widths `t < W` is `encPort W P` (row-major in `(i, j)`, then
`t`); an array of pin words `P: ArrayPins d` is `encAP P` (row-major in `(i, j)`, then `k = 0, 1`, each
word `encL`); the kernel's output wires are the table `kOut K` (a port over `Fin (K.k^K.h)`), public data
of the compiled kernel (emitted alongside `K.gs` by the kernel twin).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace HornerTwin

open IBC IBC.LP SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

/-! ## Definitions -/

/-- **A port read at widths `t < W`**: row-major in `(i, j)`, then `t`. -/
def encPort {a b : ℕ} (W : ℕ) (P : Port a b) : List ℤ :=
  encL ((List.finRange a).flatMap fun i => (List.finRange b).flatMap fun j => (List.range W).map (P i j))

/-- **An array of pin words**: row-major in `(i, j)`, then `k = 0, 1`. -/
def encAP {d : ℕ} (P : ArrayPins d) : List ℤ :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    (List.finRange 2).flatMap fun k => encL (P i j k)






end HornerTwin

end RandomSubcubic

end LinearQuerySynthesis
