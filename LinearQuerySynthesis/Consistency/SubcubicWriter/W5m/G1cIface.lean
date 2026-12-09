import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Iface
import LinearQuerySynthesis.RandomSubcubic.WiredScreenChild
import LinearQuerySynthesis.Consistency.Candidates.W5m.G1cIface

set_option autoImplicit false

/-!
# Counted twins of the Horner feedback and the child rounding

This file defines `kOut` and `PortsAt` (importing `encPort` and `encAP` from `Candidates/W5m/G1cIface.lean`).
The concrete Horner-feedback twin theorems are proved in `SubcubicWriter/W5m/RoutesPublic.lean`
(`plan_split_concrete`, `powers_length_concrete`, `gridRound_twin_concrete`, `aligned_twin_concrete`,
`gather_twin_concrete`, `routeG_twin_concrete`, `routeP_twin_concrete`), `SubcubicWriter/W5m/G1cOut.lean`
(`outWord_twin_explicit`), and `SubcubicWriter/W5m/ChildPublic.lean` (`childPins_twin_concrete`).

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



/-- **The output wires of the compiled kernel**, as a port (standalone numbering starts at input wire `0` with the first `K.gs` gate at local wire `K.p`, and `ComplexWireChain.lean:115-117` relocates outputs from `base`, where `WiredProduct.lean:87-88` places the first input-copy gate). -/
def kOut (K : Kernel) : Port (K.k ^ K.h) (K.k ^ K.h) :=
  fun I J t => (ComplexWire.output K.q K.C K.h K.w K.s I J).getD t 0




/-! ## Heap layout predicates (`PortsAt`) -/




/-- The heap layout of the five source ports of the routing. -/
def PortsAt {d s : ℕ} (m : Mem) (W : ℕ) (R : Ports d s) (aA aB aC aD aZ : ℕ) : Prop :=
  HeapAt m aA (encPort W R.A) ∧ HeapAt m aB (encPort W R.B) ∧ HeapAt m aC (encPort W R.C) ∧
    HeapAt m aD (encPort W R.D) ∧ HeapAt m aZ (encPort W R.Z)






end HornerTwin

end RandomSubcubic

end LinearQuerySynthesis
