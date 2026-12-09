import LinearQuerySynthesis.Consistency.CitedU7
import LinearQuerySynthesis.Consistency.EmissionBound
import LinearQuerySynthesis.Consistency.ClosedMixing

/-! # Theorem J.1: the randomised compiler's nine-quarters theorems from the published one -/


set_option autoImplicit false

namespace LinearQuerySynthesis.RandomSubcubic.Exponent
open Bilinear BilinearEmit

/-- **`emitted_at_nine_quarters` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem emitted_at_nine_quarters_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ f : Fixed (9/4+γ), ∀ (d h base : Nat) (a b : Refs f.k h),
      f.k^h ≤ d*f.k →
      let q := Rational.clear f.formula
      ((generate q h base a b).length : ℝ) ≤
        (1+(2*(f.r:ℝ)+1)*h) * ((f.k:ℝ)^(9/4+γ)) * ((d:ℝ)^(9/4+γ)) ∧
      (Smaller a base → Smaller b base → ∀ v : Nat → Int, ∀ i j : Digits f.k h,
        execute (generate q h base a b) v (outWire f.k f.r h base i j) / q.factor^h =
          mul f.k h (fun u z => v (a u z)) (fun u z => v (b u z)) i j) :=
  emitted_at_nine_quarters
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hγ

end LinearQuerySynthesis.RandomSubcubic.Exponent

namespace LinearQuerySynthesis.RandomSubcubic.GateExponent
open Bilinear BilinearEmit BooleanLower Exponent SLC

/-- **`boolean_at_nine_quarters` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem boolean_at_nine_quarters_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d h base w : ℕ) (a b : Refs f.k h), 1 ≤ d → f.k^h ≤ d*f.k →
        let q := Rational.clear f.formula
        let W := bitWidth f.k f.r C w s h
        let ls := generate q h base a b
        ((gates W base ls).length : ℝ) ≤ K * (d:ℝ)^(9/4+γ) * ((w:ℝ)+h+1)^3 :=
  boolean_at_nine_quarters
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hγ

end LinearQuerySynthesis.RandomSubcubic.GateExponent

namespace LinearQuerySynthesis.RandomSubcubic.GateExponent
open Bilinear BilinearEmit BooleanLower Exponent SLC

/-- **`batch_at_nine_quarters` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem batch_at_nine_quarters_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d P e J aux : ℕ) (h w base : Fin J → ℕ)
        (a b : (i : Fin J) → Refs f.k (h i)),
        1 ≤ d → 1 ≤ P → J ≤ P^e → aux ≤ d^2*P^e →
        (∀ i, f.k^(h i) ≤ d*f.k) → (∀ i, w i+h i+1 ≤ P) →
        (∑ i : Fin J, ((gates (bitWidth f.k f.r C (w i) s (h i)) (base i)
          (generate (Rational.clear f.formula) (h i) (base i) (a i) (b i))).length : ℝ))
            + (aux:ℝ) ≤ K*(d:ℝ)^(9/4+γ)*(P:ℝ)^(e+3) :=
  batch_at_nine_quarters
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hγ

end LinearQuerySynthesis.RandomSubcubic.GateExponent

namespace LinearQuerySynthesis.RandomSubcubic.GateExponent
open Bilinear BilinearEmit BooleanLower Exponent SLC

/-- **`exact_at_nine_quarters` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem exact_at_nine_quarters_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d h base w : ℕ) (a b : Refs f.k h), 1 ≤ d → f.k^h ≤ d*f.k → Smaller a base → Smaller b base →
        let q := Rational.clear f.formula
        ((exactList q h base w C s a b).length : ℝ) ≤ K * (d:ℝ)^(9/4+γ) * ((w:ℝ)+h+1)^3 ∧
        ExactSem q h base w C s a b :=
  exact_at_nine_quarters
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hγ

end LinearQuerySynthesis.RandomSubcubic.GateExponent

namespace LinearQuerySynthesis.RandomSubcubic.GateExponent
open Bilinear BilinearEmit BooleanLower Exponent SLC

/-- **`exact_batch` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem exact_batch_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ)
    (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d P e J aux : ℕ) (h w base : Fin J → ℕ)
        (a b : (i : Fin J) → Refs f.k (h i)),
        1 ≤ d → 1 ≤ P → J ≤ P^e → aux ≤ d^2*P^e →
        (∀ i, f.k^(h i) ≤ d*f.k) → (∀ i, w i+h i+1 ≤ P) →
        (∀ i, Smaller (a i) (base i)) → (∀ i, Smaller (b i) (base i)) →
        (∑ i : Fin J, ((exactList (Rational.clear f.formula) (h i) (base i) (w i) C s (a i) (b i)).length : ℝ))
            + (aux:ℝ) ≤ K*(d:ℝ)^(9/4+γ)*(P:ℝ)^(e+3) :=
  exact_batch
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hγ

end LinearQuerySynthesis.RandomSubcubic.GateExponent

namespace LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent
open ComplexStageSchedule ComplexStageKernel ComplexWireChain Bilinear BilinearEmit IndexCost Exponent

/-- **`linked` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem linked_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C S : ℕ) (B : ℝ),
      0<B ∧ ∀ (C₀ n p i : ℕ), i<PublicDepth.levels n →
      let A := shape C₀ n p i
      let q := Rational.clear f.formula
      let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
        (Nat.one_lt_pow (by decide : (2:ℕ)≠0) f.side) (by simpa [pow_two] using f.dense))) C S
      Certified K ∧ (K.cost : ℝ) ≤
        2*(f.k*(xsize n):ℕ)^2*(coeff q C S*(ysize C₀ n p):ℕ)+1+
        B*((xsize n:ℕ):ℝ)^(9/4+γ)*((ysize C₀ n p:ℕ):ℝ)^3 :=
  linked
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hg

end LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent

namespace LinearQuerySynthesis.RandomSubcubic.SameFormula
open ComplexStageSchedule ComplexStageKernel ComplexWireChain Bilinear BilinearEmit IndexCost Exponent
open ComplexStageExponent JointOutputSchedule OracleRecords RecursiveSchedule RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator

/-- **`quantum_and_product` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem quantum_and_product_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1)
    (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C S : ℕ) (B : ℝ),
      Works f ∧ 0<B ∧ ∀ (C₀ n p i : ℕ), i<PublicDepth.levels n →
      let A := shape C₀ n p i
      let q := Rational.clear f.formula
      let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
        (Nat.one_lt_pow (by decide : (2:ℕ)≠0) f.side) (by simpa [pow_two] using f.dense))) C S
      Certified K ∧ (K.cost : ℝ) ≤
        2*(f.k*(xsize n):ℕ)^2*(coeff q C S*(ysize C₀ n p):ℕ)+1+
        B*((xsize n:ℕ):ℝ)^(9/4+γ)*((ysize C₀ n p:ℕ):ℝ)^3 :=
  quantum_and_product
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hg

end LinearQuerySynthesis.RandomSubcubic.SameFormula

namespace LinearQuerySynthesis.RandomSubcubic.StageBatch
open StageArithmetic Bilinear BilinearEmit Exponent Exec

/-- **`product_lengths` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem product_lengths_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ)
    (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ {W : Type} {k b : ℕ} (fallback : Candidate W k b) (as : List (Candidate W k b))
        (Z : QArr b b) (u depth bits P d : ℕ),
        let J := 4*(stage (ExactQArr.fastKernel (Rational.clear f.formula) f.side) fallback as Z u depth bits).2
        ∀ (h w base : Fin J → ℕ) (a z : (i : Fin J) → Refs f.k (h i)),
          1 ≤ d → as.length ≤ P → u ≤ P → depth ≤ P →
          (∀ i, f.k^(h i) ≤ d*f.k) → (∀ i, w i+h i+1 ≤ P+4) →
          (∀ i, Smaller (a i) (base i)) → (∀ i, Smaller (z i) (base i)) →
          (∑ i : Fin J, ((GateExponent.exactList (Rational.clear f.formula) (h i)
            (base i) (w i) C s (a i) (z i)).length : ℝ))
            ≤ K*(d:ℝ)^(9/4+γ)*((P+4:ℕ):ℝ)^(6:ℕ) :=
  product_lengths
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hγ

end LinearQuerySynthesis.RandomSubcubic.StageBatch

namespace LinearQuerySynthesis.RandomSubcubic.WiredExponent
open Exponent Bilinear BilinearEmit GateExponent ComplexWireChain

/-- **`kernel` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem kernel_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ) (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C s : ℕ) (B : ℝ), 0<B ∧
      ∀ (d h w : ℕ), 1≤d → f.k^h≤d*f.k →
        let k := impl (9/4+γ) f C s h w
        Certified k ∧ (k.cost:ℝ)≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 :=
  kernel
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hg

end LinearQuerySynthesis.RandomSubcubic.WiredExponent

namespace LinearQuerySynthesis.RandomSubcubic.WiredExponent
open Exponent Bilinear BilinearEmit GateExponent ComplexWireChain

/-- **`kernel_emitted` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem kernel_emitted_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ)
    (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C s e : ℕ) (B : ℝ), 0<B ∧
      ∀ (d h w : ℕ), 1≤d → f.k^h≤d*f.k →
        let k := impl (9/4+γ) f C s h w
        Certified k ∧ (k.cost:ℝ)≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 ∧
        ((ProductSetup.compiler k.q k.hk k.hr C h w s).cost : ℝ) ≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^e ∧
        (ProductSetup.compiler k.q k.hk k.hr C h w s).val = k.gs :=
  kernel_emitted
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hg

end LinearQuerySynthesis.RandomSubcubic.WiredExponent

namespace LinearQuerySynthesis.RandomSubcubic.WiredExponent
open Exponent Bilinear BilinearEmit GateExponent ComplexWireChain

/-- **`kernel_of_emitted` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem kernel_of_emitted_of_published (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ)
    (hg : 0<γ) :
    ∃ (f : Fixed (9/4+γ)) (C s : ℕ) (B : ℝ), 0<B ∧
      ∀ (d h w : ℕ), 1≤d → f.k^h≤d*f.k →
        let k := impl (9/4+γ) f C s h w
        Certified k ∧ (k.cost:ℝ)≤ B*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 :=
  kernel_of_emitted
    (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hg

end LinearQuerySynthesis.RandomSubcubic.WiredExponent

namespace LinearQuerySynthesis.RandomSubcubic.ClosedMixing
open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit JointOutputSchedule
open scoped Matrix Matrix.Norms.L2Operator

/-- **`quantum_and_product` from the published statement**
([amanovMatrixPolynomials, Theorem 1.1], `Cited.AVZ_Theorem_1_1`): its statement with
`RationalNineQuarters` replaced, through `Cited.rationalNineQuarters_of_published`. -/
theorem quantum_and_product_of_published (h : MixingHolds)
    (hAVZ : LinearQuerySynthesis.Cited.AVZ_Theorem_1_1) (γ : ℝ) (hg : 0<γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9/4+γ)), ∀ (n p r : ℕ) (U : Target C₀ n p),
      U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ (ε δ : ℝ), (1/2:ℝ)^p≤ε → (1/2:ℝ)^r≤δ →
      (badCount C₀ n p r (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε):ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  quantum_and_product
    h (LinearQuerySynthesis.Cited.rationalNineQuarters_of_published hAVZ) γ hg

end LinearQuerySynthesis.RandomSubcubic.ClosedMixing
