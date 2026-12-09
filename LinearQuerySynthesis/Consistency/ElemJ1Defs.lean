import LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule
import LinearQuerySynthesis.RandomSubcubic.QuantumRegisterGrowth
import LinearQuerySynthesis.Elem.AmpEG
import LinearQuerySynthesis.GateRecord
import LinearQuerySynthesis.Consistency.AddressBuffer

/-!
# Theorem J.1 in elementary gates: shared interface definitions

Defines `bitQuery`, `fastBitE`, `DataPort`, and `usesE` for the elementary-gate Theorem J.1
endpoint (`ElemJ1.j1_elementary` in `Consistency/ElemJ1V7Main.lean`, via `ElemJ1.j1_elementary_of_top` in `Consistency/ElemJ1V7.lean`).
-/

/-! ## Elementary-gate query and data-port definitions -/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/-- A Boolean query of the function `f` at the address held on the wires `aW`. -/
def bitQuery {X : Type} {A : ℕ} (aW : Fin A ↪ X) (f : (Fin A → ZMod 2) → ZMod 2) :
    Unit → Elem.St X → Fin 1 → ZMod 2 :=
  fun _ x _ => f fun k => x (aW k)

/-- **The Boolean function queried by the elementary circuit**: `OracleRecords.fastBit` with every
record word completed by its gate fields (`gWord`: `Kh` flag bits and `bF` rotation bits computed
from the word itself), as in the deterministic elementary theorem (`Elem.LevelSpecEG`). It is a
function of the same tape, bank, and input array: `gWord` acts on the full ordinary record
`readWord` (not the single masked parity bit `fastBit`) and its extra bits are computed in time
polynomial in the public width parameters (`Kh`, `bF`, the ordinary record width, and the radix
widths `Nat.size Q + Nat.size B` with `B = 2^Bbits`, `GateCost.lean:393-395`; under the scheduled
record-capacity premise both radix widths are bounded by `K₂`). -/
def fastBitE {C : Config} [NeZero C.Q] {k r : ℕ} (S : Bilinear.Scheme k r) (hk : 1 < k)
    (b : Bank C) (X : ArrayAt C C.J) (Kh bF : ℕ) :
    (Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) → ZMod 2) →
      ZMod 2 :=
  oracleN (2*C.J+1) (C.K₁ + (C.K₂ + (Kh + bF))) (dim C C.J) (card C C.J) fun t v =>
    gWord C.K₁ C.K₂ C.Q (2^C.Bbits) Kh bF
      (readWord b (engine b (ExactQArr.fastKernel S hk)) C.J X t v)

/-- The clean data port on the wires `dW`: the binary digits of the basis label, zero elsewhere. -/
structure DataPort {X : Type} {d n : ℕ} (dW : Fin n ↪ X) (e : Fin d ↪ Elem.St X) : Prop where
  data : ∀ a k, e a (dW k) = natBits n (a : ℕ) k
  clean : ∀ a x, (∀ k, dW k ≠ x) → e a x = 0

/-- The three output tests of `JointOutputRoot.uses` for an elementary circuit `ops` (one traversal)
and `ops3` (three traversals) over `{H, T, T†, CNOT, Boolean query}`. -/
def usesE {X X3 : Type} [Fintype X] [DecidableEq X] [Fintype X3] [DecidableEq X3] {d A : ℕ}
    [NeZero d] (f : (Fin A → ZMod 2) → ZMod 2) (aW : Fin A ↪ X) (ι : X ↪ X3)
    (ops : List (Elem.EOp Unit 1 X)) (ops3 : List (Elem.EOp Unit 1 X3))
    (e : Fin d ↪ Elem.St X) (e3 : Fin d ↪ Elem.St X3)
    (U : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) : Prop :=
  let M := Elem.EOps.eval (bitQuery aW f) ops
  let M3 := Elem.EOps.eval (bitQuery (aW.trans ι) f) ops3
  HasDiscardedWorkspaceError (OutputReadout.read e 0 M) U ε ∧
    ‖M3 * basisEmb e3 - basisEmb e3 * U‖ ≤ ε / 2 ∧
    DiamondNormLE (conjMap (M3 * basisEmb e3) - conjMap (basisEmb e3 * U)) ε

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
