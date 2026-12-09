import LinearQuerySynthesis.Consistency.HouseQRCostMain

/-! # Proposition G.1, classical cost: `qrStepC_cost_le_strong` without `1 <= N` -/

/-! ## Section definitions (`qrStepC_cost_le_strong`, `qrStepC_cost_le_of_strong`) -/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

section StepCost

variable {t N : ℕ}

/-- `qrStepC_cost_le` without `hN : 1 ≤ N`, which the pivot `j : Fin N` implies. -/
theorem qrStepC_cost_le_strong {st : QRState N}
    {j : Fin N}
    (hM : ∀ i b, Bd (2 ^ t) 6 (st.M i b))
    (hv : ∀ i, Bd (2 ^ t) 4 (stepV t st j i))
    (hs : Bd (2 ^ t) 2 (stepS0 t st j))
    (hvv1 : 1 / 16 ≤ stepVV t st j)
    (hvv2 : stepVV t st j ≤ 16) : (qrStepC t st j).cost ≤ stepB t N := by
  have hN : 1 ≤ N := j.pos
  exact qrStepC_cost_le hN hM hv hs hvv1 hvv2

theorem qrStepC_cost_le_of_strong (_hN : 1 ≤ N)
    {st : QRState N}
    {j : Fin N}
    (hM : ∀ i b, Bd (2 ^ t) 6 (st.M i b))
    (hv : ∀ i, Bd (2 ^ t) 4 (stepV t st j i))
    (hs : Bd (2 ^ t) 2 (stepS0 t st j))
    (hvv1 : 1 / 16 ≤ stepVV t st j)
    (hvv2 : stepVV t st j ≤ 16) : (qrStepC t st j).cost ≤ stepB t N :=
  qrStepC_cost_le_strong hM hv hs hvv1 hvv2

example : @qrStepC_cost_le_of_strong = @qrStepC_cost_le := rfl

end StepCost

end Householder

end LinearQuerySynthesis
