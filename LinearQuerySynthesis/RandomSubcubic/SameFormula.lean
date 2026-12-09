import LinearQuerySynthesis.RandomSubcubic.DenseInputGuarantee
import LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent
/-! Choose the rational formula once, for each exponent slack. Its
arithmetic kernel and the Boolean function in the probability claim
use the very same formula, not independent existential choices. -/
namespace LinearQuerySynthesis.RandomSubcubic.SameFormula
noncomputable section
open ComplexStageSchedule ComplexStageKernel ComplexWireChain Bilinear BilinearEmit IndexCost Exponent
open ComplexStageExponent JointOutputSchedule OracleRecords RecursiveSchedule RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1400000
def Works {x : ℝ} (f : Fixed x) := ∀ (C₀ n p r : ℕ), ScheduledBank.Mixing C₀ →
    ∀ (U : Target C₀ n p), U ∈ Matrix.unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ (ε δ : ℝ), (1/2:ℝ)^p≤ε → (1/2:ℝ)^r≤δ →
      (badCount C₀ n p r (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε):ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ

theorem works {x : ℝ} (f : Fixed x) : Works f := by
  intro C₀ n p r mix U hU y near ε δ hp hr
  have br := JointOutputSchedule.supplied (Rational.clear f.formula)
    (Bilinear.base_of_certificate _ (Rational.certificate_clear _ f.coeffs)) f.side C₀ n p r mix
    (DenseInputGuarantee.data y) U hU (DenseInputGuarantee.root_error C₀ n p U y near) hp
  refine le_trans ?_ hr
  rw [one_div,inv_pow,←one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul,mul_comm]
  exact_mod_cast br

theorem quantum_and_product (extRank : RationalNineQuarters) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C S : ℕ) (B : ℝ),
      Works f ∧ 0<B ∧ ∀ (C₀ n p i : ℕ), i<PublicDepth.levels n →
      let A := shape C₀ n p i
      let q := Rational.clear f.formula
      let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
        (Nat.one_lt_pow (by decide : (2:ℕ)≠0) f.side) (by simpa [pow_two] using f.dense))) C S
      Certified K ∧ (K.cost : ℝ) ≤
        2*(f.k*(xsize n):ℕ)^2*(coeff q C S*(ysize C₀ n p):ℕ)+1+
        B*((xsize n:ℕ):ℝ)^(9/4+γ)*((ysize C₀ n p:ℕ):ℝ)^3 := by
  obtain ⟨f,C,S,B,bnd⟩ := ComplexStageExponent.linked extRank γ hg
  exact ⟨f,C,S,B,works f,bnd⟩
end
end LinearQuerySynthesis.RandomSubcubic.SameFormula
