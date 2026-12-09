import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Iface
import LinearQuerySynthesis.RandomSubcubic.RecordRoot

set_option autoImplicit false

/-! Supporting definitions and lemmas (`encPin`, `encPins`, `rootIn`, `rootC`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RootTwin

open IBC IBC.LP

/-! ## Definitions -/

/-- A root pin as two numbers. -/
def encPin {W : ℕ} : RootPins.Pin W → List ℤ
  | .zero => [0, 0]
  | .one => [1, 0]
  | .tag i => [2, (i : ℤ)]
  | .reg i => [3, (i : ℤ)]

/-- A list of root pins, two numbers each. -/
def encPins {W : ℕ} (ps : List (RootPins.Pin W)) : List ℤ := ps.flatMap encPin

/-- **The input of the root reader**: the numerators at grid `e` of the root matrix, row by row, in
each entry the real numerator before the imaginary one (`coordQ _ 0`, `coordQ _ 1`). -/
def rootIn {d : ℕ} (e : ℕ) (X : Exec.QArr d d) : List ℤ :=
  (List.finRange d).flatMap fun i => (List.finRange d).flatMap fun j =>
    [DyadicM10b.word e (X.get i j).re, DyadicM10b.word e (X.get i j).im]

/-- **The counted root pins** at width `Z` with constant `c`: value `RecordRoot.rootPorts W e X`, cost
`c (cap d W e + 1) Kc Z` (justified by `rootC_machine`). -/
def rootC (c Z : ℕ) {d : ℕ} (W e : ℕ) (X : Exec.QArr d d) : Exec.Cnt (List (RootPins.Pin W)) :=
  ⟨RecordRoot.rootPorts W e X, c * (RecordRoot.cap d W e + 1) * Kc Z⟩

end RootTwin

end RandomSubcubic

end LinearQuerySynthesis
