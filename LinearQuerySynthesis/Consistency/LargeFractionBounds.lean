/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.LargeFractionBounds` (`LFBounds`). -/
import LinearQuerySynthesis.Consistency.LargeFractionDefs

/-! ## Appendix H.2: the structure `LFBounds` -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

/-- The bounds the range unit needs: input numerators, `15 R` numerators, `G` numerators, and the
denominators `D ≥ 2^{b+2c}`. -/
structure LFBounds {ρ : Type*} (m s c b : ℕ) (X : Matrix ρ (Fin s) QC) (rows : List ρ)
    (x : ℕ → ℤ) : Prop where
  hY : ∀ u < m, ∀ j < s, |YrT s x u j| ≤ 2 ^ c ∧ |YiT m s x u j| ≤ 2 ^ c
  hR : ∀ u ≤ m, ∀ a j, a < s → j < s →
    |RrT s b X rows u a j| ≤ Rb s b ∧ |RiT s b X rows u a j| ≤ Rb s b
  hG : ∀ u ≤ m, ∀ a j, a < s → j < s →
    |GrT s c b X rows u a j| ≤ 2 ^ (2 * c) ∧ |GiT s c b X rows u a j| ≤ 2 ^ (2 * c)
  hD : ∀ u < m, 2 ^ (b + 2 * c) ≤ dU m s c b X rows x u

end LFC

end Refined

end LinearQuerySynthesis
