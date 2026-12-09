import LinearQuerySynthesis.PaperRoute.S5.Probability
import LinearQuerySynthesis.PaperRoute.S5.JLTransfer
import LinearQuerySynthesis.Elem.Rot
import LinearQuerySynthesis.ScalarReduction
import LinearQuerySynthesis.Exec.QC
import LinearQuerySynthesis.RandomSubcubic.Exponent

/-! # Theorem F.1: published statements and the package forms derived (standalone checks) -/

/-!
Main results proved here:

* **`Cited.Achlioptas_Lemma_5_1`** ([jl], Lemma 5.1, as published) and
  **`Cited.rademacherJLWith_twelve_of_published`**: `Sec6.RademacherJLWith (1/12)`, i.e. the
  manuscript's explicit tail `2 exp(-ζ²t/12)` (`oracle_synthesis_10-12-26.tex:2146-2149`), derived
  from the published lemma; `Sec6.RademacherJL` follows (`rademacherJL_of_published`). The constant `1/12` is recovered directly, not only some `c_J > 0`.
* **`Cited.su2_sign`**: the crux of the manuscript's step from projective density of `H, T` to an
  instruction set in `SU(2)` (item 3, exponent): two elements of `SU(2)` within `δ ≤ 1/4` up to a
  phase are within `3δ` up to a sign.
* **`Cited.ratSum_eq_sum`**, **`Cited.formula_pad`**: the private list sum of
  `Rational.TensorIdentity` is the `Finset` sum, and a rank-`r` rational formula pads to every
  rank `r' ≥ r` (the technical steps of `rationalNineQuarters_of_published`, item 4).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

/-- **`RademacherJL` with its constant named** (the manuscript's tail
`Pr{|‖Gx‖²/t - 1| > ζ} ≤ 2 e^{-c_J ζ² t}`, `oracle_synthesis_10-12-26.tex:2146-2149`, where it is
printed with `c_J = 1/12`). `RademacherJL ↔ ∃ c_J > 0, RademacherJLWith c_J` by definition. -/
def RademacherJLWith (cJ : ℝ) : Prop :=
  ∀ (n t : ℕ) (x : Fin n → ℝ), ∑ i, x i ^ 2 = 1 → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
    unifProb (Fin t → Fin n → Bool)
        (fun G => ζ < |(t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * x i) ^ 2 - 1|) ≤
      2 * Real.exp (-(cJ * ζ ^ 2 * t))

theorem rademacherJL_iff : RademacherJL ↔ ∃ cJ : ℝ, 0 < cJ ∧ RademacherJLWith cJ := Iff.rfl

end Sec6

namespace Cited

open Matrix Sec6

/-! ## [jl] Lemma 5.1 and the manuscript's tail with `c_J = 1/12` -/

/-- **[jl] (Achlioptas), Lemma 5.1** (author-preprint numbering): for independent uniform signs
`r_ij ∈ {±1}`, any `ε > 0`, and any unit vector `α ∈ ℝ^d` (`‖α‖ = 1`), the squared projection
`S(α) = Σ_{j=1}^k (α · c_j)²` (where `c_j` is the `j`-th column of `R(i,j) = r_ij / √d`)
satisfies both tail bounds `Pr[S(α) > (1+ε)k/d] < exp(-(k/2)(ε²/2 - ε³/3))` and
`Pr[S(α) < (1-ε)k/d] < exp(-(k/2)(ε²/2 - ε³/3))`. Stated for the first distribution of
Theorem 1.1 (independent uniform signs, `true` = `-1`); the second distribution is not used. -/
def Achlioptas_Lemma_5_1 : Prop :=
  ∀ (d k : ℕ) (α : Fin d → ℝ), ∑ i, α i ^ 2 = 1 → ∀ ε : ℝ, 0 < ε →
    unifProb (Fin d → Fin k → Bool) (fun r =>
        (1 + ε) * k / d <
          ∑ j, (∑ i, α i * ((if r i j then (-1 : ℝ) else 1) / Real.sqrt d)) ^ 2) <
      Real.exp (-((k : ℝ) / 2 * (ε ^ 2 / 2 - ε ^ 3 / 3))) ∧
    unifProb (Fin d → Fin k → Bool) (fun r =>
        ∑ j, (∑ i, α i * ((if r i j then (-1 : ℝ) else 1) / Real.sqrt d)) ^ 2 <
          (1 - ε) * k / d) <
      Real.exp (-((k : ℝ) / 2 * (ε ^ 2 / 2 - ε ^ 3 / 3)))

/-- **The manuscript's tail from the published lemma** (`oracle_synthesis_10-12-26.tex:2146`, "it
implies that `Pr{|‖Gx‖²/t - 1| > ζ} ≤ 2e^{-ζ²t/12}`", "with `0 < ζ ≤ 1`"): the sign matrix `G` is
`√d Rᵀ`, the transpose of the lemma's matrix of signs `r_ij` (`k = t`, `d = n`), `‖Gx‖²/t = (d/k) S(x)`, the two-sided event
is the union of the two one-sided events at `ε = ζ`, and `ζ²/2 - ζ³/3 ≥ ζ²/6` for `ζ ≤ 1`; at
`t = 0` the bound is `2 ≥ 1`. -/
theorem rademacherJLWith_twelve_of_published (h : Achlioptas_Lemma_5_1) :
    RademacherJLWith (1 / 12) := by
  intro n t x hx ζ hζ hζ1
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine (unifProb_le_one _).trans ?_
    norm_num
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx
  have hd : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨hup, hlo⟩ := h n t x hx ζ hζ
  set S : (Fin n → Fin t → Bool) → ℝ := fun r =>
    ∑ j, (∑ i, x i * ((if r i j then (-1 : ℝ) else 1) / Real.sqrt n)) ^ 2 with hS
  set e : (Fin t → Fin n → Bool) ≃ (Fin n → Fin t → Bool) :=
    Equiv.piComm (fun (_ : Fin t) (_ : Fin n) => Bool) with he
  have key : ∀ G : Fin t → Fin n → Bool,
      (t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * x i) ^ 2 = n / t * S (e G) := by
    intro G
    simp only [hS, he, Equiv.piComm_apply, Function.swap]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∑ i, x i * ((if G j i then (-1 : ℝ) else 1) / Real.sqrt n) =
        (∑ i, (if G j i then (-1 : ℝ) else 1) * x i) / Real.sqrt n := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, div_pow, Real.sq_sqrt hd.le]
    field_simp
  have hincl : ∀ G : Fin t → Fin n → Bool,
      ζ < |(t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * x i) ^ 2 - 1| →
        (1 + ζ) * t / n < S (e G) ∨ S (e G) < (1 - ζ) * t / n := by
    intro G hG
    rw [key G] at hG
    rcases lt_abs.1 hG with h1 | h1
    · left
      rw [div_lt_iff₀ hd]
      have h2 : 1 + ζ < n / t * S (e G) := by linarith
      rw [div_mul_eq_mul_div, lt_div_iff₀ hk] at h2
      linarith
    · right
      rw [lt_div_iff₀ hd]
      have h2 : n / t * S (e G) < 1 - ζ := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hk] at h2
      linarith
  have hexp : Real.exp (-((t : ℝ) / 2 * (ζ ^ 2 / 2 - ζ ^ 3 / 3))) ≤
      Real.exp (-(1 / 12 * ζ ^ 2 * t)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ ζ ^ 2 * (1 - ζ) * t := by
      have := sq_nonneg ζ
      have h1 : 0 ≤ 1 - ζ := by linarith
      positivity
    nlinarith
  calc unifProb (Fin t → Fin n → Bool)
        (fun G => ζ < |(t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * x i) ^ 2 - 1|)
      ≤ unifProb (Fin t → Fin n → Bool)
          (fun G => (1 + ζ) * t / n < S (e G) ∨ S (e G) < (1 - ζ) * t / n) :=
        Prob.unifProb_mono hincl
    _ ≤ unifProb (Fin t → Fin n → Bool) (fun G => (1 + ζ) * t / n < S (e G)) +
          unifProb (Fin t → Fin n → Bool) (fun G => S (e G) < (1 - ζ) * t / n) :=
        Prob.unifProb_or_le _ _
    _ = unifProb (Fin n → Fin t → Bool) (fun r => (1 + ζ) * t / n < S r) +
          unifProb (Fin n → Fin t → Bool) (fun r => S r < (1 - ζ) * t / n) := by
        rw [JLTransfer.unifProb_congr_equiv e (fun r => (1 + ζ) * t / n < S r),
          JLTransfer.unifProb_congr_equiv e (fun r => S r < (1 - ζ) * t / n)]
    _ ≤ 2 * Real.exp (-(1 / 12 * ζ ^ 2 * t)) := by
        have h1 := hup.le
        have h2 := hlo.le
        linarith

/-- **`Sec6.RademacherJL` from the published lemma**, with `c_J = 1/12`. -/
theorem rademacherJL_of_published (h : Achlioptas_Lemma_5_1) : RademacherJL :=
  ⟨1 / 12, by norm_num, rademacherJLWith_twelve_of_published h⟩

/-! ## The crux of the step from projective density to an `SU(2)` instruction set -/

theorem sum_zmod_two' (f : ZMod 2 → ℂ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f

/-- **The entries of an element of `SU(2)`**: `M = [[a, b], [-b̄, ā]]` with `|a|² + |b|² = 1`. -/
theorem su2_entries {M : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hM : M ∈ specialUnitaryGroup (ZMod 2) ℂ) :
    M 1 1 = star (M 0 0) ∧ M 1 0 = -star (M 0 1) ∧
      star (M 0 0) * M 0 0 + star (M 0 1) * M 0 1 = 1 := by
  rw [mem_specialUnitaryGroup_iff] at hM
  obtain ⟨hU, hdet⟩ := hM
  have h1 : star M * M = 1 := Unitary.star_mul_self_of_mem hU
  have h2 : M * star M = 1 := Unitary.mul_star_self_of_mem hU
  have hdet' : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    rw [← hdet]; exact (Matrix.det_fin_two M).symm
  have a00 := congrFun (congrFun h1 0) 0
  have a01 := congrFun (congrFun h1 0) 1
  have b00 := congrFun (congrFun h2 0) 0
  simp only [Matrix.mul_apply, Matrix.star_apply, sum_zmod_two', Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (0 : ZMod 2) ≠ 1 by decide)] at a00 a01 b00
  -- a00 : star (M 0 0) * M 0 0 + star (M 1 0) * M 1 0 = 1
  -- a01 : star (M 0 0) * M 0 1 + star (M 1 0) * M 1 1 = 0
  -- b00 : M 0 0 * star (M 0 0) + M 0 1 * star (M 0 1) = 1
  have hd : M 1 1 = star (M 0 0) := by
    linear_combination (star (M 0 0)) * hdet' + (M 1 0) * a01 - (M 1 1) * a00
  have hc : M 1 0 = -star (M 0 1) := by
    have a01' := congrArg star a01
    simp only [star_add, star_mul, star_star, star_zero] at a01'
    rw [hd, star_star] at a01'
    rw [hd] at hdet'
    linear_combination (star (M 0 0)) * a01' + (star (M 0 1)) * (b00 - hdet') -
      (M 1 0 + star (M 0 1)) * b00
  refine ⟨hd, hc, ?_⟩
  linear_combination b00

/-- **Two elements of `SU(2)` close up to a phase are close up to a sign**: if
`‖U - e^{iφ} W‖ ≤ δ ≤ 1/4` then `‖U - s W‖ ≤ 3δ` for `s = 1` or `s = -1`. The crux of deriving
the hypothesis of [sk, Definition 1] (density in `SU(2)` without phase) for the instruction set
`{iH, -iH, e^{-iπ/8}T, e^{iπ/8}T†}` from [boykin] (density of `H, T` up to phase). -/
theorem su2_sign {U W : Matrix (ZMod 2) (ZMod 2) ℂ} (hU : U ∈ specialUnitaryGroup (ZMod 2) ℂ)
    (hW : W ∈ specialUnitaryGroup (ZMod 2) ℂ) {φ δ : ℝ}
    (h : ‖U - Complex.exp ((φ : ℂ) * Complex.I) • W‖ ≤ δ) (hδ : δ ≤ 1 / 4) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ ‖U - s • W‖ ≤ 3 * δ := by
  set lam : ℂ := Complex.exp ((φ : ℂ) * Complex.I) with hlam
  have hWu : W ∈ unitaryGroup (ZMod 2) ℂ := (mem_specialUnitaryGroup_iff.1 hW).1
  have hWsu : star W ∈ unitaryGroup (ZMod 2) ℂ := Unitary.star_mem hWu
  set M : Matrix (ZMod 2) (ZMod 2) ℂ := star W * U with hMdef
  have hM : M ∈ specialUnitaryGroup (ZMod 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨Submonoid.mul_mem _ hWsu (mem_specialUnitaryGroup_iff.1 hU).1, ?_⟩
    rw [hMdef, Matrix.det_mul, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose,
      (mem_specialUnitaryGroup_iff.1 hW).2, (mem_specialUnitaryGroup_iff.1 hU).2]
    simp
  have hWW : star W * W = 1 := Unitary.star_mul_self_of_mem hWu
  -- `‖M - c•1‖ = ‖U - c•W‖`
  have hconj : ∀ c : ℂ, ‖U - c • W‖ = ‖M - c • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)‖ := by
    intro c
    have e : M - c • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) = star W * (U - c • W) := by
      rw [hMdef, Matrix.mul_sub, Matrix.mul_smul, hWW]
    rw [e, norm_unitary_mul hWsu]
  have hMl : ‖M - lam • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)‖ ≤ δ := by rw [← hconj]; exact h
  obtain ⟨hd, hc, hn⟩ := su2_entries hM
  set a := M 0 0 with ha
  set b := M 0 1 with hb
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hMl
  have e00 : ‖a - lam‖ ≤ δ := by
    have := (norm_apply_le_norm (M - lam • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) 0 0).trans hMl
    simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq] using this
  have e11 : ‖star a - lam‖ ≤ δ := by
    have := (norm_apply_le_norm (M - lam • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) 1 1).trans hMl
    simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, hd] using this
  have e01 : ‖b‖ ≤ δ := by
    have := (norm_apply_le_norm (M - lam • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) 0 1).trans hMl
    simpa [Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_ne (show (0 : ZMod 2) ≠ 1 by decide)] using this
  -- `|Im a| ≤ δ` and `|a|² = 1 - |b|²`
  have him : |a.im| ≤ δ := by
    have h2 : ‖a - star a‖ ≤ 2 * δ := by
      calc ‖a - star a‖ = ‖(a - lam) - (star a - lam)‖ := by ring_nf
        _ ≤ ‖a - lam‖ + ‖star a - lam‖ := norm_sub_le _ _
        _ ≤ 2 * δ := by linarith
    have e : a - star a = ((2 * a.im : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [Complex.conj_re]
      · simp [Complex.conj_im]; ring
    rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_two] at h2
    linarith
  have hnorm : a.re ^ 2 + a.im ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h1 : star a * a = ((a.re ^ 2 + a.im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_apply]; push_cast; ring
    have h2 : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, ← Complex.ofReal_add] at hn
    exact_mod_cast hn
  have hb2 : ‖b‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e01 2
  have hi2 : a.im ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hre2 : 1 - 2 * δ ^ 2 ≤ a.re ^ 2 := by linarith
  have hre1 : a.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg a.im, sq_nonneg ‖b‖]
  -- the sign of `Re a`
  obtain ⟨s, hs, hsre⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |a.re - s| ≤ 2 * δ ^ 2 := by
    have habs : |a.re| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one] ; exact hre1
    have hk : 1 - |a.re| ≤ 2 * δ ^ 2 := by
      have : 1 - |a.re| ≤ 1 - a.re ^ 2 := by
        rw [← sq_abs a.re]; nlinarith [abs_nonneg a.re]
      linarith
    rcases le_total 0 a.re with h0 | h0
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg h0] at habs hk
      rw [abs_le]; constructor <;> linarith
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [abs_of_nonpos h0] at habs hk
      rw [abs_le]; constructor <;> linarith
  have has : ‖a - (s : ℂ)‖ ≤ 3 / 2 * δ := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith
  have hsa : ‖star a - (s : ℂ)‖ ≤ 3 / 2 * δ := by
    have : star a - (s : ℂ) = star (a - (s : ℂ)) := by
      rw [star_sub, Complex.star_def, Complex.conj_ofReal]
    rw [this, norm_star]; exact has
  have hentry : ∀ i j, ‖(M - (s : ℂ) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) i j‖ ≤ 3 / 2 * δ := by
    intro i j
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    rcases (show i = 0 ∨ i = 1 by revert i; decide) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by revert j; decide) with rfl | rfl
    · simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq] using has
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h01, smul_zero,
        sub_zero]
      linarith
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h01.symm, smul_zero,
        sub_zero, hc, norm_neg, norm_star]
      linarith
    · simpa [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, hd] using hsa
  refine ⟨(s : ℂ), by rcases hs with rfl | rfl <;> simp, ?_⟩
  rw [hconj]
  refine (Exec.frobenius_entry_bound (by positivity) hentry).trans ?_
  simp only [ZMod.card]
  norm_num
  linarith

/-! ## The list sum of `Rational.TensorIdentity` -/

/-- **The sum of `Rational.TensorIdentity` is the `Finset` sum** (its list sum is private; the
recursion unfolds definitionally). -/
theorem ratSum_eq_sum : ∀ (r : ℕ) (f : Fin r → ℚ),
    RandomSubcubic.Rational.ratSum r f = ∑ t, f t := by
  intro r f
  unfold RandomSubcubic.Rational.ratSum
  rw [Fin.sum_univ_def]
  generalize List.finRange r = l
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a + ·) ih

open RandomSubcubic.Rational in
/-- **Padding a rational formula with zero products** ("A formula may be padded with zero
products to rank `k²`", `RandomSubcubic/Exponent.lean`): a rank-`r` decomposition of `⟨k,k,k⟩`
gives one of every rank `r' ≥ r`. -/
theorem formula_pad {k r r' : ℕ} (hr : r ≤ r') (f : Formula k r) (hf : TensorIdentity f) :
    ∃ f' : Formula k r', TensorIdentity f' := by
  refine ⟨⟨fun t => if h : (t : ℕ) < r then f.left ⟨t, h⟩ else fun _ _ => 0,
    fun t => if h : (t : ℕ) < r then f.right ⟨t, h⟩ else fun _ _ => 0,
    fun i j t => if h : (t : ℕ) < r then f.out i j ⟨t, h⟩ else 0⟩, ?_⟩
  intro i j x y z w
  have hfi := hf i j x y z w
  rw [ratSum_eq_sum] at hfi ⊢
  rw [← hfi]
  set G : ℕ → ℚ := fun t => if h : t < r then
    f.out i j ⟨t, h⟩ * f.left ⟨t, h⟩ x y * f.right ⟨t, h⟩ z w else 0 with hG
  have e1 : ∀ t : Fin r', ((if h : (t : ℕ) < r then f.out i j ⟨t, h⟩ else 0) *
      (if h : (t : ℕ) < r then f.left ⟨t, h⟩ else fun _ _ => 0) x y) *
      (if h : (t : ℕ) < r then f.right ⟨t, h⟩ else fun _ _ => 0) z w = G t := by
    intro t
    simp only [hG]
    split_ifs <;> simp
  have e2 : ∀ t : Fin r, f.out i j t * f.left t x y * f.right t z w = G t := by
    intro t
    simp only [hG, dite_eq_left t.isLt]
  simp only [e1, e2]
  rw [Fin.sum_univ_eq_sum_range G r', Fin.sum_univ_eq_sum_range G r]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hr) fun t _ ht => ?_).symm
  simp only [Finset.mem_range, not_lt] at ht
  simp only [hG, dite_eq_right (not_lt.2 ht)]

end Cited

end LinearQuerySynthesis
