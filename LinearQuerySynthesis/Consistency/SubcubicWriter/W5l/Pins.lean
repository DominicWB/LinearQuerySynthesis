import LinearQuerySynthesis.Consistency.SubcubicWriter.W5l.PortOf

set_option autoImplicit false

/-! # Input pins of a kernel product (supporting `pins_twin'`) -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ScreenTwin

open IBC IBC.LP SLC TwinRC Exec ComplexWireChain GateTwin HornerTwin

/-- Entry `n` of `ComplexWireChain.pins`. -/
def pinsF {a b c : ℕ} (W z d : ℕ) (A : Port a b) (B : Port b c) (n : ℕ) : ℕ :=
  if n / W < d * d then ppad A z (n / W / d) (n / W % d) (n % W)
  else ppad B z ((n / W - d * d) / d) ((n / W - d * d) % d) (n % W)

theorem pins_eq {a b c k h : ℕ} (W z : ℕ) (A : Port a b) (B : Port b c) :
    pins (k := k) (h := h) W z A B = (List.range (2 * (k ^ h * k ^ h) * W)).map (pinsF W z (k ^ h) A B) := by
  apply List.ext_getElem (by simp [pins, BilinearEmit.cells])
  intro n h1 h2
  simp only [pins, pinsF, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rfl

/-- Read entry `(i, j, t)` of a port table, stride `b`, at depth `d0` (`i, j, t, b, W, aA` at the given
levels); then write it. -/
def rdT (d0 vi vj vt vb vW vA : ℕ) : LProg :=
  .bind .mul (.var vi) (.var vb) (.bind .add (.var d0) (.var vj) (.bind .mul (.var (d0 + 1)) (.var vW)
    (.bind .add (.var (d0 + 2)) (.var vt) (.bind .add (.var vA) (.var (d0 + 3)) (.hget (.var (d0 + 4))
      (.out (.var (d0 + 5))))))))

/-- Leaf at depth 12 (`W z d a b c aA aB L 2L N n`). -/
def pinsLeaf : LProg :=
  .bind .div (.var 11) (.var 0) (.bind .mod (.var 11) (.var 0) (.bind .lt (.var 12) (.var 8)
    (.ite (.var 14)
      (.bind .div (.var 12) (.var 2) (.bind .mod (.var 12) (.var 2) (.bind .lt (.var 15) (.var 3)
        (.bind .lt (.var 16) (.var 4) (.bind .mul (.var 17) (.var 18)
          (.ite (.var 19) (rdT 20 15 16 13 4 0 6) (.out (.var 1))))))))
      (.bind .sub (.var 12) (.var 8) (.bind .div (.var 15) (.var 2) (.bind .mod (.var 15) (.var 2)
        (.bind .lt (.var 16) (.var 4) (.bind .lt (.var 17) (.var 5) (.bind .mul (.var 18) (.var 19)
          (.ite (.var 20) (rdT 21 16 17 13 5 0 7) (.out (.var 1))))))))))))

def pinsP : LProg :=
  .bind .mul (.var 2) (.var 2) (.bind .add (.var 8) (.var 8) (.bind .mul (.var 9) (.var 0)
    (.loop (.var 10) pinsLeaf)))

end ScreenTwin

end RandomSubcubic

end LinearQuerySynthesis
