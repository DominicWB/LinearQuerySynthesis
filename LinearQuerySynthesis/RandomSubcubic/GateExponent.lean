import LinearQuerySynthesis.RandomSubcubic.Exponent
import LinearQuerySynthesis.RandomSubcubic.ExactProduct

/-! # The rational exponent for an actual bounded-fan-in Boolean product kernel

The first pair of theorems charges the denominator-scaled product kernel.
The final pair charges a single physical gate list producing the unscaled
ordinary matrix product, including division on every output entry. These
are gate counts; indexed printing time is a separate resource. -/
namespace LinearQuerySynthesis.RandomSubcubic.GateExponent
open Bilinear BilinearEmit BooleanLower Exponent SLC

private def widthCoeff (k r C s : ℕ) := 6+6*s+guard k r C

private theorem width_linear (k r C w s h : ℕ) :
    bitWidth k r C w s h ≤ widthCoeff k r C s * (w+h+1) := by
  dsimp [bitWidth,widthCoeff]
  ring_nf
  omega

/-- One fixed rational formula and one constant work at all positive sides
and input precisions, for the concrete generated Boolean gate list. The
cubic logarithmic/precision factor absorbs the scalar recursion's one
factor of h and schoolbook arithmetic's two factors of word width. -/
theorem boolean_at_nine_quarters (externalRank : RationalNineQuarters)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d h base w : ℕ) (a b : Refs f.k h), 1 ≤ d → f.k^h ≤ d*f.k →
        let q := Rational.clear f.formula
        let W := bitWidth f.k f.r C w s h
        let ls := generate q h base a b
        ((gates W base ls).length : ℝ) ≤ K * (d:ℝ)^(9/4+γ) * ((w:ℝ)+h+1)^3 := by
  obtain ⟨f,hf⟩ := emitted_at_nine_quarters externalRank γ hγ
  let q := Rational.clear f.formula
  obtain ⟨C,m,s,hc,hm,hs⟩ := exists_coeff_bound q
  let A : ℝ := widthCoeff f.k f.r C s
  let R := 2*(f.r:ℝ)+2
  let κ := (f.k:ℝ)^(9/4+γ)
  let S : ℝ := schemeWeight f.k f.r
  let K := 2+6*A^2*(R*κ)*S
  have hκ : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨f,C,m,s,K,hc,hm,hs,by dsimp [K]; positivity,?_⟩
  intro d h base w a b hd hp
  dsimp only
  let D := (d:ℝ)^(9/4+γ)
  let Y := (w:ℝ)+h+1
  let W := bitWidth f.k f.r C w s h
  let ls := generate q h base a b
  have hD : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast hd) (by positivity)
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [show (0:ℝ) ≤ w by positivity,show (0:ℝ) ≤ h by positivity]
  have hY₃ : 1 ≤ Y^3 := one_le_pow₀ hY
  have hraw : ((gates W base ls).length : ℝ) ≤ 2+6*(W:ℝ)^2*((ls.length:ℝ)*S) := by
    have z := generated_gate_count q hc W h base a b
    rw [← generate_length q h base a b] at z
    dsimp only [S,ls]
    exact_mod_cast z
  have hW : (W:ℝ) ≤ A*Y := by
    dsimp [W,A,Y]
    exact_mod_cast width_linear f.k f.r C w s h
  have hlin : (1+(2*(f.r:ℝ)+1)*h) ≤ R*Y := by
    dsimp [R,Y]
    nlinarith [mul_nonneg (show 0 ≤ (f.r:ℝ) by positivity) (show 0 ≤ (w:ℝ) by positivity),
      (show 0 ≤ (h:ℝ) by positivity), (show 0 ≤ (w:ℝ) by positivity), (show 0 ≤ (f.r:ℝ) by positivity)]
  have hl : (ls.length:ℝ) ≤ R*Y*κ*D :=
    (hf d h base a b hp).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlin hκ) (by positivity))
  have hA : (W:ℝ)^2 ≤ (A*Y)^2 := pow_le_pow_left₀ (by positivity) hW _
  calc
    _ ≤ 2+6*(W:ℝ)^2*((ls.length:ℝ)*S) := hraw
    _ ≤ 2*(D*Y^3)+6*(A*Y)^2*((R*Y*κ*D)*S) := by
      apply add_le_add
      · exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hD hY₃)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
          (mul_le_mul_of_nonneg_right hl hS) (by positivity) (by positivity)
    _ = K*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 := by dsimp only [K,D,Y]; ring

/-- Sum the actual gate lengths for polynomially many independent kernel
calls with possibly different heights, base registers, precisions and input
references; add a separately bounded quadratic cost. Does not postulate a
total count or identify a particular history evaluator with this batch. -/
theorem batch_at_nine_quarters (externalRank : RationalNineQuarters)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d P e J aux : ℕ) (h w base : Fin J → ℕ)
        (a b : (i : Fin J) → Refs f.k (h i)),
        1 ≤ d → 1 ≤ P → J ≤ P^e → aux ≤ d^2*P^e →
        (∀ i, f.k^(h i) ≤ d*f.k) → (∀ i, w i+h i+1 ≤ P) →
        (∑ i : Fin J, ((gates (bitWidth f.k f.r C (w i) s (h i)) (base i)
          (generate (Rational.clear f.formula) (h i) (base i) (a i) (b i))).length : ℝ))
            + (aux:ℝ) ≤ K*(d:ℝ)^(9/4+γ)*(P:ℝ)^(e+3) := by
  obtain ⟨f,C,m,s,K,hc,hm,hs,hK,hbound⟩ := boolean_at_nine_quarters externalRank γ hγ
  refine ⟨f,C,m,s,K+1,hc,hm,hs,by positivity,?_⟩
  intro d P e J aux h w base a b hd hP hJ haux hpad hword
  let D := (d:ℝ)^(9/4+γ)
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hPR : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hd₂ : (d:ℝ)^2 ≤ D := by
    rw [← Real.rpow_natCast (d:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hdR (by norm_num; linarith)
  have hsum :
      (∑ i : Fin J, ((gates (bitWidth f.k f.r C (w i) s (h i)) (base i)
          (generate (Rational.clear f.formula) (h i) (base i) (a i) (b i))).length : ℝ))
        ≤ (J:ℝ)*(K*D*(P:ℝ)^3) := by
    calc
      _ ≤ ∑ _i : Fin J, (K*D*(P:ℝ)^3) := by
        apply Finset.sum_le_sum
        intro i _
        apply (hbound d (h i) (base i) (w i) (a i) (b i) hd (hpad i)).trans
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK.le hD)
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast hword i
      _ = _ := by simp
  have hjr : (J:ℝ) ≤ (P:ℝ)^e := by exact_mod_cast hJ
  have hauxR : (aux:ℝ) ≤ (d:ℝ)^2*(P:ℝ)^e := by exact_mod_cast haux
  have hmon : (P:ℝ)^e ≤ (P:ℝ)^(e+3) := pow_le_pow_right₀ hPR (by omega)
  calc
    _ ≤ (P:ℝ)^e * (K*D*(P:ℝ)^3) + D*(P:ℝ)^(e+3) := add_le_add
      (hsum.trans (mul_le_mul_of_nonneg_right hjr (by positivity)))
      (hauxR.trans (mul_le_mul hd₂ hmon (by positivity) hD))
    _ = _ := by dsimp only [D]; rw [pow_add]; ring


/-- The concrete list producing unscaled integer matrix entries. -/
def exactList {k r : ℕ} (q : Scheme k r) (h base w C s : ℕ) (a b : Refs k h) :=
  wcirc (SignedDivision.width (ExactProduct.divideBits q C w s h)) base
    (letsProg base (ExactProduct.program q h base w C s a b))

/-- Correct execution of this same Boolean list on every admissible input. -/
def ExactSem {k r : ℕ} (q : Scheme k r) (h base w C s : ℕ) (a b : Refs k h) : Prop :=
  let es := ExactProduct.program q h base w C s a b
  let W := SignedDivision.width (ExactProduct.divideBits q C w s h)
  let p := letsProg base es
  let G := exactList q h base w C s a b
  WF (base*W) G ∧ ∀ (v : ℕ → ℤ), (∀ u < base, (v u).natAbs ≤ 2^w) →
    ∀ i j : Digits k h, Holds (run (inBits W base v) (base*W) G)
      (wout W base p (letsReg base es (base+count k r h+xy k h i j))) W
      (mul k h (fun u z => v (a u z)) (fun u z => v (b u z)) i j)

private def exactWidthCoeff {k r : ℕ} (q : Scheme k r) (C s : ℕ) :=
  11*(widthCoeff k r C s+3*q.den+1)+1

private theorem exact_width_linear {k r : ℕ} (q : Scheme k r) (C w s h : ℕ) :
    SignedDivision.width (ExactProduct.divideBits q C w s h) ≤ exactWidthCoeff q C s * (w+h+1) := by
  dsimp [SignedDivision.width, ExactProduct.divideBits, exactWidthCoeff, bitWidth,widthCoeff]
  ring_nf
  omega

private theorem cells_le_count (k r h : ℕ) : cells k h ≤ count k r h := by
  cases h with
  | zero => simp [count,cells]
  | succ h => dsimp [count]; omega

/-- One fixed rational formula and one constant work at all positive sides
and input precisions, for the Boolean list that de-scales every entry. The same theorem
returns its exact execution semantics. The
cubic logarithmic/precision factor absorbs the scalar recursion's one
factor of h and schoolbook arithmetic's two factors of word width. -/
theorem exact_at_nine_quarters (externalRank : RationalNineQuarters)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d h base w : ℕ) (a b : Refs f.k h), 1 ≤ d → f.k^h ≤ d*f.k → Smaller a base → Smaller b base →
        let q := Rational.clear f.formula
        ((exactList q h base w C s a b).length : ℝ) ≤ K * (d:ℝ)^(9/4+γ) * ((w:ℝ)+h+1)^3 ∧
        ExactSem q h base w C s a b := by
  obtain ⟨f,hf⟩ := emitted_at_nine_quarters externalRank γ hγ
  let q := Rational.clear f.formula
  obtain ⟨C,m,s,hc,hm,hs⟩ := exists_coeff_bound q
  let A : ℝ := exactWidthCoeff q C s
  let R := 2*(f.r:ℝ)+2
  let κ := (f.k:ℝ)^(9/4+γ)
  let S : ℝ := (schemeWeight f.k f.r+7 : ℕ)
  let K := 2+6*A^2*(R*κ)*S
  have hκ : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  refine ⟨f,C,m,s,K,hc,hm,hs,by dsimp [K]; positivity,?_⟩
  intro d h base w a b hd hp ha hb
  dsimp only
  let D := (d:ℝ)^(9/4+γ)
  let Y := (w:ℝ)+h+1
  let W := SignedDivision.width (ExactProduct.divideBits q C w s h)
  let ls := generate q h base a b
  have hD : 1 ≤ D := Real.one_le_rpow (by exact_mod_cast hd) (by positivity)
  have hY : 1 ≤ Y := by dsimp [Y]; linarith [show (0:ℝ) ≤ w by positivity,show (0:ℝ) ≤ h by positivity]
  have hY₃ : 1 ≤ Y^3 := one_le_pow₀ hY
  have hz := ExactProduct.circuit q (Rational.certificate_clear f.formula f.coeffs)
    h base w C m s hc hm hs a b ha hb (fun _ => 0) (by simp)
  have hsem : ExactSem q h base w C s a b := ⟨hz.1, fun v hin =>
    (ExactProduct.circuit q (Rational.certificate_clear f.formula f.coeffs)
      h base w C m s hc hm hs a b ha hb v hin).2.2⟩
  refine ⟨?_,hsem⟩
  have hraw : ((exactList q h base w C s a b).length : ℝ) ≤
      2+6*(W:ℝ)^2*((ls.length:ℝ)*S) := by
    have hcount : count f.k f.r h * schemeWeight f.k f.r + cells f.k h*7 ≤
        count f.k f.r h * (schemeWeight f.k f.r + 7) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (cells_le_count _ _ _)) _
    have hnat : (exactList q h base w C s a b).length ≤
        2+6*W^2*(count f.k f.r h * (schemeWeight f.k f.r+7)) :=
      hz.2.1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hcount) _)
    dsimp only [S,ls]; rw [generate_length]
    exact_mod_cast hnat
  have hW : (W:ℝ) ≤ A*Y := by
    dsimp [W,A,Y]
    exact_mod_cast exact_width_linear q C w s h
  have hlin : (1+(2*(f.r:ℝ)+1)*h) ≤ R*Y := by
    dsimp [R,Y]
    nlinarith [mul_nonneg (show 0 ≤ (f.r:ℝ) by positivity) (show 0 ≤ (w:ℝ) by positivity),
      (show 0 ≤ (h:ℝ) by positivity), (show 0 ≤ (w:ℝ) by positivity), (show 0 ≤ (f.r:ℝ) by positivity)]
  have hl : (ls.length:ℝ) ≤ R*Y*κ*D :=
    (hf d h base a b hp).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlin hκ) (by positivity))
  have hA : (W:ℝ)^2 ≤ (A*Y)^2 := pow_le_pow_left₀ (by positivity) hW _
  calc
    _ ≤ 2+6*(W:ℝ)^2*((ls.length:ℝ)*S) := hraw
    _ ≤ 2*(D*Y^3)+6*(A*Y)^2*((R*Y*κ*D)*S) := by
      apply add_le_add
      · exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hD hY₃)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hA (by norm_num))
          (mul_le_mul_of_nonneg_right hl hS) (by positivity) (by positivity)
    _ = K*(d:ℝ)^(9/4+γ)*((w:ℝ)+h+1)^3 := by dsimp only [K,D,Y]; ring

/-- Sum the actual gate lengths for polynomially many independent kernel
calls with possibly different heights, base registers, precisions and input
references; add a separately bounded quadratic cost. Does not postulate a
total count or identify a particular history evaluator with this batch. -/
theorem exact_batch (externalRank : RationalNineQuarters)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9/4+γ)) (C m s : ℕ) (K : ℝ),
      CoeffBound (Rational.clear f.formula) C m ∧ 1 ≤ m ∧ m ≤ 2^s ∧ 0 < K ∧
      ∀ (d P e J aux : ℕ) (h w base : Fin J → ℕ)
        (a b : (i : Fin J) → Refs f.k (h i)),
        1 ≤ d → 1 ≤ P → J ≤ P^e → aux ≤ d^2*P^e →
        (∀ i, f.k^(h i) ≤ d*f.k) → (∀ i, w i+h i+1 ≤ P) →
        (∀ i, Smaller (a i) (base i)) → (∀ i, Smaller (b i) (base i)) →
        (∑ i : Fin J, ((exactList (Rational.clear f.formula) (h i) (base i) (w i) C s (a i) (b i)).length : ℝ))
            + (aux:ℝ) ≤ K*(d:ℝ)^(9/4+γ)*(P:ℝ)^(e+3) := by
  obtain ⟨f,C,m,s,K,hc,hm,hs,hK,hbound⟩ := exact_at_nine_quarters externalRank γ hγ
  refine ⟨f,C,m,s,K+1,hc,hm,hs,by positivity,?_⟩
  intro d P e J aux h w base a b hd hP hJ haux hpad hword ha hb
  let D := (d:ℝ)^(9/4+γ)
  have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hPR : 1 ≤ (P:ℝ) := by exact_mod_cast hP
  have hd₂ : (d:ℝ)^2 ≤ D := by
    rw [← Real.rpow_natCast (d:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hdR (by norm_num; linarith)
  have hsum :
      (∑ i : Fin J, ((exactList (Rational.clear f.formula) (h i) (base i) (w i) C s (a i) (b i)).length : ℝ))
        ≤ (J:ℝ)*(K*D*(P:ℝ)^3) := by
    calc
      _ ≤ ∑ _i : Fin J, (K*D*(P:ℝ)^3) := by
        apply Finset.sum_le_sum
        intro i _
        apply (hbound d (h i) (base i) (w i) (a i) (b i) hd (hpad i) (ha i) (hb i)).1.trans
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK.le hD)
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast hword i
      _ = _ := by simp
  have hjr : (J:ℝ) ≤ (P:ℝ)^e := by exact_mod_cast hJ
  have hauxR : (aux:ℝ) ≤ (d:ℝ)^2*(P:ℝ)^e := by exact_mod_cast haux
  have hmon : (P:ℝ)^e ≤ (P:ℝ)^(e+3) := pow_le_pow_right₀ hPR (by omega)
  calc
    _ ≤ (P:ℝ)^e * (K*D*(P:ℝ)^3) + D*(P:ℝ)^(e+3) := add_le_add
      (hsum.trans (mul_le_mul_of_nonneg_right hjr (by positivity)))
      (hauxR.trans (mul_le_mul hd₂ hmon (by positivity) hD))
    _ = _ := by dsimp only [D]; rw [pow_add]; ring

end LinearQuerySynthesis.RandomSubcubic.GateExponent
