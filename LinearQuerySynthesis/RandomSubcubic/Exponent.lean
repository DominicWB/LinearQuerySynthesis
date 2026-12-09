import LinearQuerySynthesis.RandomSubcubic.Rational
import LinearQuerySynthesis.RandomSubcubic.BilinearEmit
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A precise external-input interface for the rational matrix-multiplication
exponent. The result below counts the *generated* scalar program and pairs it
with its execution theorem, not with a recurrence for a different algorithm.
The dependency is a proposition argument; this module declares no axiom. -/
namespace LinearQuerySynthesis.RandomSubcubic.Exponent
open Bilinear BilinearEmit

structure Fixed (x : ℝ) where
  k : Nat
  r : Nat
  side : 2 ≤ k
  dense : k*k ≤ r
  rank : (r : ℝ) ≤ (k:ℝ)^x
  formula : Rational.Formula k r
  coeffs : Rational.TensorIdentity formula

/-- Standard finite-formula formulation over ℚ, with arbitrary positive
constant slack. A formula may be padded with zero products to rank k². Derived from
[amanovMatrixPolynomials, Theorem 1.1] with the infimum definition of `ω_ℚ` (Sec. 2.2) in
`Cited.rationalNineQuarters_of_published`. -/
def RationalNineQuarters : Prop :=
  ∀ γ : ℝ, 0 < γ → Nonempty (Fixed (9/4 + γ))

theorem rank_power {x : ℝ} (h : Nat) {k r : Nat} (hr : (r:ℝ) ≤ (k:ℝ)^x) :
    (r:ℝ)^h ≤ ((k:ℝ)^h)^x := by
  calc
    _ ≤ ((k:ℝ)^x)^h := pow_le_pow_left₀ (by positivity) hr _
    _ = _ := by
      rw [← Real.rpow_natCast ((k:ℝ)^x), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (k:ℝ) h, ← Real.rpow_mul (by positivity), mul_comm x]

/-- For every gamma, the *same* fixed formula, independent of the input,
bounds the actual emitted arithmetic instruction count and computes AB
after exact root division. The bound holds also on nonradix input sides
under the ordinary minimal-padding inequality k^h ≤ d*k. -/
theorem emitted_at_nine_quarters (externalRank : RationalNineQuarters)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ f : Fixed (9/4+γ), ∀ (d h base : Nat) (a b : Refs f.k h),
      f.k^h ≤ d*f.k →
      let q := Rational.clear f.formula
      ((generate q h base a b).length : ℝ) ≤
        (1+(2*(f.r:ℝ)+1)*h) * ((f.k:ℝ)^(9/4+γ)) * ((d:ℝ)^(9/4+γ)) ∧
      (Smaller a base → Smaller b base → ∀ v : Nat → Int, ∀ i j : Digits f.k h,
        execute (generate q h base a b) v (outWire f.k f.r h base i j) / q.factor^h =
          mul f.k h (fun u z => v (a u z)) (fun u z => v (b u z)) i j) := by
  obtain ⟨f⟩ := externalRank γ hγ
  use f
  intro d h base a b hpad
  dsimp only
  constructor
  · have hl := generate_slots (Rational.clear f.formula) h base a b (by have := f.side; omega) f.dense
    have hp : ((f.k:ℝ)^h) ≤ (d:ℝ)*f.k := by exact_mod_cast hpad
    calc
      _ ≤ (1+(2*(f.r:ℝ)+1)*h)*(f.r:ℝ)^h := by exact_mod_cast hl
      _ ≤ (1+(2*(f.r:ℝ)+1)*h)*(((f.k:ℝ)^h)^(9/4+γ)) :=
        mul_le_mul_of_nonneg_left (rank_power h f.rank) (by positivity)
      _ ≤ (1+(2*(f.r:ℝ)+1)*h)*(((d:ℝ)*f.k)^(9/4+γ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hp (by positivity)) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ac_rfl
  · intro ha hb v i j
    exact execute_unscale _ (Rational.certificate_clear f.formula f.coeffs) h base a b ha hb v i j

end LinearQuerySynthesis.RandomSubcubic.Exponent
