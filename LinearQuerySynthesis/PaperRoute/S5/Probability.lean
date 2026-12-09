/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.Section6
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Sign tails and the choice of the spreading threshold

Uses a real sign-sum bound on the real and imaginary parts of the transformed entries, followed by a union bound over the finite labels.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

open LinearQuerySynthesis.Gates

namespace Prob

open Matrix Finset

/-! ### The uniform probability `unifProb` -/

section Unif

variable {Ω : Type*} [Fintype Ω]

/-- `unifProb` with any decidability instance: the proportion of sample points in the event. -/
theorem unifProb_eq_card (E : Ω → Prop) [DecidablePred E] :
    unifProb Ω E = ((univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold unifProb
  convert rfl

/-- Monotonicity: a smaller event has smaller probability. -/
theorem unifProb_mono {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) : unifProb Ω E ≤ unifProb Ω F := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun ω hω => by
    simp only [mem_filter, mem_univ, true_and] at hω ⊢
    exact h ω hω

/-- **Complement.** On a nonempty sample space, `Pr{¬E} = 1 - Pr{E}`. -/
theorem unifProb_compl [Nonempty Ω] (E : Ω → Prop) :
    unifProb Ω (fun ω => ¬ E ω) = 1 - unifProb Ω E := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card]
  have hc : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h := card_filter_add_card_filter_not (s := (univ : Finset Ω)) E
  rw [card_univ] at h
  have h' : ((univ.filter fun ω => ¬ E ω).card : ℝ) =
      Fintype.card Ω - (univ.filter E).card := by
    rw [← h]; push_cast; ring
  rw [h', sub_div, div_self hc.ne']

/-- **Union bound** for two events. -/
theorem unifProb_or_le (E F : Ω → Prop) :
    unifProb Ω (fun ω => E ω ∨ F ω) ≤ unifProb Ω E + unifProb Ω F := by
  classical
  rw [unifProb_eq_card, unifProb_eq_card, unifProb_eq_card, ← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [filter_or]
  exact_mod_cast card_union_le _ _

/-- **Union bound** over a finite index set. -/
theorem unifProb_exists_le {ι : Type*} (s : Finset ι) (E : ι → Ω → Prop) :
    unifProb Ω (fun ω => ∃ i ∈ s, E i ω) ≤ ∑ i ∈ s, unifProb Ω (E i) := by
  classical
  rw [unifProb_eq_card]
  simp_rw [unifProb_eq_card]
  rw [← sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc ((univ.filter fun ω => ∃ i ∈ s, E i ω).card : ℝ)
      ≤ ((s.biUnion fun i => univ.filter (E i)).card : ℝ) := by
        exact_mod_cast card_le_card fun ω hω => by
          simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hω ⊢
          exact hω
    _ ≤ ∑ i ∈ s, ((univ.filter (E i)).card : ℝ) := by exact_mod_cast card_biUnion_le

/-- **Union bound** over a finite index type. -/
theorem unifProb_exists_le_sum {ι : Type*} [Fintype ι] (E : ι → Ω → Prop) :
    unifProb Ω (fun ω => ∃ i, E i ω) ≤ ∑ i, unifProb Ω (E i) := by
  simpa using unifProb_exists_le univ E

/-- **Simultaneous success** (complement plus union bound): if every failure event is small, all
the good events hold together with probability at least `1 - ∑ Pr{failure}`. -/
theorem one_sub_le_unifProb_forall [Nonempty Ω] {ι : Type*} [Fintype ι] (E : ι → Ω → Prop) :
    1 - ∑ i, unifProb Ω (fun ω => ¬ E i ω) ≤ unifProb Ω (fun ω => ∀ i, E i ω) := by
  have h1 := unifProb_exists_le_sum (Ω := Ω) fun i ω => ¬ E i ω
  have h2 := unifProb_compl (Ω := Ω) fun ω => ∃ i, ¬ E i ω
  simp only [not_exists_not] at h2
  rw [h2]
  linarith

/-- **Exponential Markov inequality** for the counting measure: if `g ≥ 0` and `g ≥ 1` on the
event, the probability is at most the mean of `g`. -/
theorem unifProb_le_mean {E : Ω → Prop} (g : Ω → ℝ) (hg0 : ∀ ω, 0 ≤ g ω)
    (hg : ∀ ω, E ω → 1 ≤ g ω) : unifProb Ω E ≤ (∑ ω, g ω) / Fintype.card Ω := by
  classical
  rw [unifProb_eq_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [natCast_card_filter]
  refine sum_le_sum fun ω _ => ?_
  split_ifs with h
  · exact hg ω h
  · exact hg0 ω

end Unif

/-! ### Real sign sums: the `cosh` moment bound and the Chernoff step -/

section RealSign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Moment generating function of a uniform sign sum**: summing
`exp(θ ∑ᵢ εᵢ uᵢ)` over all sign vectors `ε ∈ {±1}^ι` gives `∏ᵢ 2 cosh(θ uᵢ)`. The sign of `true`
is `-1`, as in `walshSigned` and `RademacherJL`. -/
theorem sum_exp_signSum (u : ι → ℝ) (θ : ℝ) :
    ∑ σ : ι → Bool, Real.exp (θ * ∑ i, (if σ i then (-1 : ℝ) else 1) * u i) =
      ∏ i, 2 * Real.cosh (θ * u i) := by
  classical
  have h : ∀ σ : ι → Bool, Real.exp (θ * ∑ i, (if σ i then (-1 : ℝ) else 1) * u i) =
      ∏ i, Real.exp (θ * ((if σ i then (-1 : ℝ) else 1) * u i)) := fun σ => by
    rw [mul_sum, Real.exp_sum]
  simp_rw [h]
  rw [← Fintype.prod_sum fun i (b : Bool) => Real.exp (θ * ((if b then (-1 : ℝ) else 1) * u i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Real.cosh_eq]
  simp only [ite_true, ite_false, Bool.false_eq_true]
  ring_nf

/-- The `cosh` bound on the moment generating function: for `∑ uᵢ² ≤ 1`,
`2^{-|ι|} ∑_ε exp(θ ∑ εᵢuᵢ) ≤ exp(θ²/2)` ("follows directly from
`cosh u ≤ e^{u²/2}`"). -/
theorem sum_exp_signSum_le (u : ι → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1) (θ : ℝ) :
    ∑ σ : ι → Bool, Real.exp (θ * ∑ i, (if σ i then (-1 : ℝ) else 1) * u i) ≤
      2 ^ Fintype.card ι * Real.exp (θ ^ 2 / 2) := by
  rw [sum_exp_signSum, prod_mul_distrib, prod_const, card_univ]
  gcongr
  calc ∏ i, Real.cosh (θ * u i) ≤ ∏ i, Real.exp ((θ * u i) ^ 2 / 2) :=
        prod_le_prod₀ (fun i _ => (Real.cosh_pos _).le) fun i _ => Real.cosh_le_exp_half_sq _
    _ = Real.exp (θ ^ 2 / 2 * ∑ i, u i ^ 2) := by
        rw [← Real.exp_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        ring
    _ ≤ Real.exp (θ ^ 2 / 2) := by
        rw [Real.exp_le_exp]
        have : 0 ≤ θ ^ 2 / 2 := by positivity
        nlinarith

/-- **One-sided real sign tail** (Chernoff at `θ = t`): for `∑ uᵢ² ≤ 1` and `t ≥ 0`,
`Pr{∑ εᵢ uᵢ > t} ≤ e^{-t²/2}`. -/
theorem realSign_upper_tail (u : ι → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    unifProb (ι → Bool) (fun σ => t < ∑ i, (if σ i then (-1 : ℝ) else 1) * u i) ≤
      Real.exp (-t ^ 2 / 2) := by
  set S : (ι → Bool) → ℝ := fun σ => ∑ i, (if σ i then (-1 : ℝ) else 1) * u i with hS
  refine (unifProb_le_mean (fun σ => Real.exp (t * S σ) * Real.exp (-t ^ 2))
    (fun σ => by positivity) fun σ hσ => ?_).trans ?_
  · rw [← Real.exp_add]
    apply Real.one_le_exp
    have : t * t ≤ t * S σ := mul_le_mul_of_nonneg_left hσ.le ht
    nlinarith
  · rw [← sum_mul, Fintype.card_fun, Fintype.card_bool]
    have h2 : (0 : ℝ) < ((2 ^ Fintype.card ι : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2]
    calc (∑ σ, Real.exp (t * S σ)) * Real.exp (-t ^ 2)
        ≤ 2 ^ Fintype.card ι * Real.exp (t ^ 2 / 2) * Real.exp (-t ^ 2) := by
          gcongr
          exact sum_exp_signSum_le u hu t
      _ = Real.exp (-t ^ 2 / 2) * ((2 ^ Fintype.card ι : ℕ) : ℝ) := by
          rw [mul_assoc, ← Real.exp_add]
          push_cast
          ring_nf

/-- **Two-sided real sign tail**: for `∑ uᵢ² ≤ 1` and `t ≥ 0`,
`Pr{|∑ εᵢ uᵢ| > t} ≤ 2e^{-t²/2}` ("the exponential bound for a real sign sum"). -/
theorem realSign_tail (u : ι → ℝ) (hu : ∑ i, u i ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    unifProb (ι → Bool) (fun σ => t < |∑ i, (if σ i then (-1 : ℝ) else 1) * u i|) ≤
      2 * Real.exp (-t ^ 2 / 2) := by
  have hneg : ∀ σ : ι → Bool, -∑ i, (if σ i then (-1 : ℝ) else 1) * u i =
      ∑ i, (if σ i then (-1 : ℝ) else 1) * (-u i) := fun σ => by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hu' : ∑ i, (-u i) ^ 2 ≤ 1 := by simpa only [neg_sq] using hu
  calc unifProb (ι → Bool) (fun σ => t < |∑ i, (if σ i then (-1 : ℝ) else 1) * u i|)
      ≤ unifProb (ι → Bool) (fun σ => t < ∑ i, (if σ i then (-1 : ℝ) else 1) * u i ∨
          t < ∑ i, (if σ i then (-1 : ℝ) else 1) * (-u i)) :=
        unifProb_mono fun σ h => by
          rw [← hneg]
          exact lt_abs.mp h
    _ ≤ _ := unifProb_or_le _ _
    _ ≤ Real.exp (-t ^ 2 / 2) + Real.exp (-t ^ 2 / 2) :=
        add_le_add (realSign_upper_tail u hu ht) (realSign_upper_tail _ hu' ht)
    _ = 2 * Real.exp (-t ^ 2 / 2) := by ring

end RealSign

/-! ### Complex sign sums: real and imaginary parts -/

section ComplexSign

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex sign is the cast of the real sign. -/
private theorem csign_eq (b : Bool) :
    (if b then (-1 : ℂ) else 1) = ((if b then (-1 : ℝ) else 1 : ℝ) : ℂ) := by
  split_ifs <;> simp

omit [DecidableEq ι] in
/-- The real part of a complex sign sum is the sign sum of the real parts. -/
private theorem re_signSum (σ : ι → Bool) (x : ι → ℂ) :
    (∑ i, (if σ i then (-1 : ℂ) else 1) * x i).re =
      ∑ i, (if σ i then (-1 : ℝ) else 1) * (x i).re := by
  rw [Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [csign_eq, Complex.re_ofReal_mul]

omit [DecidableEq ι] in
/-- The imaginary part of a complex sign sum is the sign sum of the imaginary parts. -/
private theorem im_signSum (σ : ι → Bool) (x : ι → ℂ) :
    (∑ i, (if σ i then (-1 : ℂ) else 1) * x i).im =
      ∑ i, (if σ i then (-1 : ℝ) else 1) * (x i).im := by
  rw [Complex.im_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [csign_eq, Complex.im_ofReal_mul]

/-- If `‖z‖ > t ≥ 0`, the real or the imaginary part exceeds `t/√2` in modulus. -/
theorem re_or_im_of_lt_norm {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (h : t < ‖z‖) :
    t / Real.sqrt 2 < |z.re| ∨ t / Real.sqrt 2 < |z.im| := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hs : 0 ≤ t / Real.sqrt 2 := by positivity
  have hs2 : (t / Real.sqrt 2) ^ 2 = t ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hr : z.re ^ 2 ≤ (t / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hi : z.im ^ 2 ≤ (t / Real.sqrt 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hlt : t ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ h ht (by norm_num)
  linarith

/-- **Complex sign tail** ("a sum of signed complex numbers whose squared magnitudes sum
to one … applied to real and imaginary parts"): for `∑ ‖xᵢ‖² ≤ 1` and `t ≥ 0`,
`Pr{|∑ εᵢ xᵢ| > t} ≤ 4e^{-t²/4}`. -/
theorem complexSign_tail (x : ι → ℂ) (hx : ∑ i, ‖x i‖ ^ 2 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    unifProb (ι → Bool) (fun σ => t < ‖∑ i, (if σ i then (-1 : ℂ) else 1) * x i‖) ≤
      4 * Real.exp (-t ^ 2 / 4) := by
  have hre : ∑ i, (x i).re ^ 2 ≤ 1 := le_trans (sum_le_sum fun i _ => by
    rw [← sq_abs, ← sq_abs (‖x i‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (le_abs_self _)) 2) hx
  have him : ∑ i, (x i).im ^ 2 ≤ 1 := le_trans (sum_le_sum fun i _ => by
    rw [← sq_abs, ← sq_abs (‖x i‖)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans (le_abs_self _)) 2) hx
  have hs : 0 ≤ t / Real.sqrt 2 := by positivity
  have hexp : Real.exp (-(t / Real.sqrt 2) ^ 2 / 2) = Real.exp (-t ^ 2 / 4) := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    ring_nf
  calc unifProb (ι → Bool) (fun σ => t < ‖∑ i, (if σ i then (-1 : ℂ) else 1) * x i‖)
      ≤ unifProb (ι → Bool) (fun σ =>
          t / Real.sqrt 2 < |∑ i, (if σ i then (-1 : ℝ) else 1) * (x i).re| ∨
          t / Real.sqrt 2 < |∑ i, (if σ i then (-1 : ℝ) else 1) * (x i).im|) :=
        unifProb_mono fun σ h => by
          rw [← re_signSum, ← im_signSum]
          exact re_or_im_of_lt_norm ht h
    _ ≤ _ := unifProb_or_le _ _
    _ ≤ 2 * Real.exp (-(t / Real.sqrt 2) ^ 2 / 2) + 2 * Real.exp (-(t / Real.sqrt 2) ^ 2 / 2) :=
        add_le_add (realSign_tail _ hre hs) (realSign_tail _ him hs)
    _ = 4 * Real.exp (-t ^ 2 / 4) := by rw [hexp]; ring

end ComplexSign

/-! ### The signed Walsh transform: (F.6) and the union bound -/

section Walsh

variable {m : ℕ}

/-- `√k' (W M)_{aj}` is a sign sum: with `k' = 2^m`,
`√k' (W M)_{aj} = ∑_c σ_c ((-1)^{a·c} M_{cj})`. -/
theorem sqrt_mul_walshSigned_mul_apply {ι : Type*} (σ : (Fin m → Bool) → Bool)
    (M : Matrix (Fin m → Bool) ι ℂ) (a : Fin m → Bool) (j : ι) :
    ((Real.sqrt (2 ^ m) : ℝ) : ℂ) * (walshSigned σ * M) a j =
      ∑ c, (if σ c then (-1 : ℂ) else 1) *
        ((-1) ^ (univ.filter fun i => a i && c i).card * M c j) := by
  have hne : ((Real.sqrt (2 ^ m) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have h : ((Real.sqrt (2 ^ m) : ℝ) : ℂ) * ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ hne
  rw [mul_apply, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  simp only [walshSigned, of_apply]
  linear_combination
    ((-1) ^ (univ.filter fun i => a i && c i).card * (if σ c then (-1 : ℂ) else 1) * M c j) * h

/-- **(F.6)**: for one column `M_{:,j}` of norm at most one (`x`, padded)
and any row `a`, over uniform signs `σ`, `Pr{√k' |(W M)_{aj}| > t} ≤ 4e^{-t²/4}`, `W` the signed
Walsh matrix `walshSigned σ` on `k' = 2^m` labels. (The bound needs `t ≥ 0`.) -/
theorem walsh_spread_tail {ι : Type*} (M : Matrix (Fin m → Bool) ι ℂ) (j : ι)
    (hM : ∑ c, ‖M c j‖ ^ 2 ≤ 1) (a : Fin m → Bool) {t : ℝ} (ht : 0 ≤ t) :
    unifProb ((Fin m → Bool) → Bool)
        (fun σ => t < Real.sqrt (2 ^ m) * ‖(walshSigned σ * M) a j‖) ≤
      4 * Real.exp (-t ^ 2 / 4) := by
  have hrw : ∀ σ : (Fin m → Bool) → Bool, Real.sqrt (2 ^ m) * ‖(walshSigned σ * M) a j‖ =
      ‖∑ c, (if σ c then (-1 : ℂ) else 1) *
        ((-1) ^ (univ.filter fun i => a i && c i).card * M c j)‖ := fun σ => by
    rw [← sqrt_mul_walshSigned_mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [hrw]
  refine complexSign_tail _ ?_ ht
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hM

/-- **Union bound over `(λ, j, a)`** ("There are at most `2^{b_λ} k k'` choices of
`(λ, j, a)`. A union bound shows …"): for a family `F` of `k' × k` matrices, indexed by labels
`L`, whose columns have norm at most one, and every `t ≥ 0`, all transformed entries obey
`√k' |(W F_λ)_{aj}| ≤ t` simultaneously with probability at least
`1 - |L| · k · k' · 4e^{-t²/4}`. The family is fixed before the signs are drawn ("The
independence of the target family from the chosen signs is essential for this union bound"). -/
theorem walsh_spread_family {L : Type*} [Fintype L] {k : ℕ}
    (F : L → Matrix (Fin m → Bool) (Fin k) ℂ) (hF : ∀ l j, ∑ c, ‖F l c j‖ ^ 2 ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    1 - Fintype.card L * k * 2 ^ m * (4 * Real.exp (-t ^ 2 / 4)) ≤
      unifProb ((Fin m → Bool) → Bool)
        (fun σ => ∀ l j a, Real.sqrt (2 ^ m) * ‖(walshSigned σ * F l) a j‖ ≤ t) := by
  have h := one_sub_le_unifProb_forall (Ω := (Fin m → Bool) → Bool)
    fun (p : L × Fin k × (Fin m → Bool)) σ =>
      Real.sqrt (2 ^ m) * ‖(walshSigned σ * F p.1) p.2.2 p.2.1‖ ≤ t
  have hsum : ∑ p : L × Fin k × (Fin m → Bool), unifProb ((Fin m → Bool) → Bool)
      (fun σ => ¬ Real.sqrt (2 ^ m) * ‖(walshSigned σ * F p.1) p.2.2 p.2.1‖ ≤ t) ≤
      Fintype.card L * k * 2 ^ m * (4 * Real.exp (-t ^ 2 / 4)) := by
    calc _ ≤ ∑ _p : L × Fin k × (Fin m → Bool), 4 * Real.exp (-t ^ 2 / 4) := by
          refine sum_le_sum fun p _ => ?_
          simp only [not_le]
          exact walsh_spread_tail _ _ (hF p.1 p.2.1) _ ht
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_prod,
            Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
          push_cast
          ring
  refine le_trans (by linarith) (h.trans (unifProb_mono fun σ hσ l j a => hσ (l, j, a)))

end Walsh

/-! ### The counting and the choice `M₀ = 4√B_λ` -/

/-- `k' = 2^{⌈log₂ k⌉} ≤ 2k` for `k ≥ 1` ("`O(k)` random signs"; padding). -/
theorem two_pow_clog_le {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k ≤ 2 * k := by
  rcases Nat.lt_or_ge 1 k with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    rw [Nat.pred_eq_sub_one] at h1
    have h2 : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) h
    have h3 : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  · have : k = 1 := by omega
    subst this
    simp

/-- `B_λ ≥ 3` for `k ≥ 1` and `δ ≤ 1/2`. -/
theorem three_le_Blam {b k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    3 ≤ Blam b k δ := by
  have hk2 : (2 : ℝ) ≤ k + 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hδ2 : (2 : ℝ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ0]; linarith
  have h1 : 1 ≤ Real.logb 2 (k + 1) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hk2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have h2 : 1 ≤ Real.logb 2 (1 / δ) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hδ2
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  unfold Blam
  linarith

/-- `M₀ = 4√B_λ ≥ 1` (needed to choose `q` with `sin(π/(4q+2)) ≤ 1/(2M₀)`). -/
theorem one_le_M0 {b k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    1 ≤ 4 * Real.sqrt (Blam b k δ) := by
  have h3 := three_le_Blam (b := b) hk hδ0 hδ1
  have : 1 ≤ Real.sqrt (Blam b k δ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  linarith

/-- `exp (log₂ y) ≥ y` for `y ≥ 1` (since `log 2 ≤ 1`). -/
private theorem le_exp_logb {y : ℝ} (hy : 1 ≤ y) : y ≤ Real.exp (Real.logb 2 y) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
    linarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy
  have : Real.log y ≤ Real.logb 2 y := by
    rw [Real.logb, le_div_iff₀ hl2]
    nlinarith
  calc y = Real.exp (Real.log y) := (Real.exp_log (by linarith)).symm
    _ ≤ _ := Real.exp_le_exp.mpr this

/-- **The choice of `M₀`** ("for a known `M₀ = O(√B_λ)` chosen sufficiently large"):
with `M₀ = 4√B_λ`, the union bound of `walsh_spread_family` over the `2^{b_λ} k k'` triples
(`k' ≤ 2k`) has total failure probability at most `δ`. -/
theorem union_count_le {b k m : ℕ} (hk : 1 ≤ k) (hm : 2 ^ m ≤ 2 * k) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) :
    (2 : ℝ) ^ b * k * 2 ^ m * (4 * Real.exp (-(4 * Real.sqrt (Blam b k δ)) ^ 2 / 4)) ≤ δ := by
  set B := Blam b k δ with hB
  have hB0 : 0 ≤ B := le_trans (by norm_num) (three_le_Blam hk hδ0 hδ1.le)
  have hsq : (4 * Real.sqrt B) ^ 2 / 4 = 4 * B := by
    rw [mul_pow, Real.sq_sqrt hB0]; ring
  rw [neg_div, hsq]
  set x := Real.exp B with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : 1 ≤ x := Real.one_le_exp hB0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2b : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  -- `δ e^{B} ≥ 2 · 2^b (k+1)`
  have hQ : 2 * 2 ^ b * ((k : ℝ) + 1) ≤ δ * x := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have heb : (2 : ℝ) ^ b ≤ Real.exp b := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (by norm_num) he1 b
    have hek : (k : ℝ) + 1 ≤ Real.exp (Real.logb 2 (k + 1)) := le_exp_logb (by linarith)
    have hed : 1 / δ ≤ Real.exp (Real.logb 2 (1 / δ)) :=
      le_exp_logb (by rw [le_div_iff₀ hδ0]; linarith)
    have hxe : x = Real.exp 1 * Real.exp b * Real.exp (Real.logb 2 (k + 1)) *
        Real.exp (Real.logb 2 (1 / δ)) := by
      rw [hx, hB, Blam, Real.exp_add, Real.exp_add, Real.exp_add]
    have hprod : 2 * 2 ^ b * ((k : ℝ) + 1) * (1 / δ) ≤ x := by
      rw [hxe]
      gcongr
    calc 2 * 2 ^ b * ((k : ℝ) + 1) = δ * (2 * 2 ^ b * ((k : ℝ) + 1) * (1 / δ)) := by
          field_simp
      _ ≤ δ * x := by gcongr
  have hx4 : Real.exp (4 * B) = x ^ 4 := by
    rw [hx, ← Real.exp_nat_mul]; norm_num
  rw [Real.exp_neg, hx4]
  have hm' : ((2 ^ m : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast hm
  push_cast at hm'
  rw [show (2 : ℝ) ^ b * k * 2 ^ m * (4 * (x ^ 4)⁻¹) = 2 ^ b * k * 2 ^ m * 4 / x ^ 4 by
    field_simp, div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ b * k * 2 ^ m * 4 ≤ 2 ^ b * k * (2 * k) * 4 := by gcongr
    _ = 8 * 2 ^ b * (k : ℝ) ^ 2 := by ring
    _ ≤ 8 * (2 ^ b * 2 ^ b) * ((k : ℝ) + 1) ^ 2 := by
        gcongr
        · exact le_mul_of_one_le_left (by positivity) h2b
        · linarith
    _ = 2 * (2 * 2 ^ b * ((k : ℝ) + 1)) ^ 2 := by ring
    _ ≤ 2 * (δ * x) ^ 2 := by gcongr
    _ = (2 * δ) * (δ * x ^ 2) := by ring
    _ ≤ 1 * (δ * x ^ 2) := by gcongr; linarith
    _ ≤ δ * x ^ 4 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) hδ0.le

/-- **The success event of the change of basis**, for a family `F` of padded
`k' × k` matrices with columns of norm at most one: with probability at least `1 - δ` over the
signs, every transformed entry obeys `√k' |(W F_λ)_{aj}| ≤ M₀ = 4√B_λ`, simultaneously for all
`(λ, j, a)`. Here `k ≥ 1`, `0 < δ < 1/2` and `k' = 2^m ≤ 2k` (`two_pow_clog_le` gives this for
`m = ⌈log₂ k⌉`). -/
theorem walsh_spread_M0 {b k m : ℕ} (hk : 1 ≤ k) (hm : 2 ^ m ≤ 2 * k) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 2) (F : (Fin b → Bool) → Matrix (Fin m → Bool) (Fin k) ℂ)
    (hF : ∀ l j, ∑ c, ‖F l c j‖ ^ 2 ≤ 1) :
    1 - δ ≤ unifProb ((Fin m → Bool) → Bool) (fun σ =>
      ∀ l j a, Real.sqrt (2 ^ m) * ‖(walshSigned σ * F l) a j‖ ≤ 4 * Real.sqrt (Blam b k δ)) := by
  have h := walsh_spread_family F hF (t := 4 * Real.sqrt (Blam b k δ)) (by positivity)
  have hc := union_count_le (b := b) hk hm hδ0 hδ1
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h
  push_cast at h
  linarith

/-! ### Padded unitary columns -/

/-- The squared norm of a column is the diagonal entry of `NᴴN`. -/
theorem colNormSq_eq {α β : Type*} [Fintype α] (N : Matrix α β ℂ) (j : β) :
    (((∑ c, ‖N c j‖ ^ 2 : ℝ)) : ℂ) = (Nᴴ * N) j j := by
  rw [mul_apply]
  push_cast
  refine sum_congr rfl fun c _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul']

/-- The padded columns of a unitary have norm one (`F(Z_λ)` is unitary, `feedback_mem_unitaryGroup`;
"`W` and `F(Z_λ)` preserve norm"). -/
theorem colNormSq_padRows_mul {m k : ℕ} (hk : k ≤ 2 ^ m) {U : Matrix (Fin k) (Fin k) ℂ}
    (hU : U ∈ unitaryGroup (Fin k) ℂ) (j : Fin k) :
    ∑ c, ‖(padRows m k * U) c j‖ ^ 2 = 1 := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  have h := colNormSq_eq (padRows m k * U) j
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRows m k)ᴴ,
    padRows_isometry hk, Matrix.one_mul, hUU, one_apply_eq] at h
  exact_mod_cast h

/-- **The success event in the form of `labelled_columns`**: for a family of
unitaries `U λ` (in the root, `U λ = feedback V (diagonal (z λ))`), `k ≥ 1`, `0 < δ < 1/2` and
`k' = 2^{⌈log₂ k⌉}`, with probability at least `1 - δ` over the signs `σ`,
`√k' |(W · pad · U_λ)_{aj}| ≤ M₀ = 4√B_λ` for all `(λ, j, a)`. -/
theorem walsh_spread_unitary_M0 {b k : ℕ} (hk : 1 ≤ k) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (U : (Fin b → Bool) → Matrix (Fin k) (Fin k) ℂ) (hU : ∀ l, U l ∈ unitaryGroup (Fin k) ℂ) :
    1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) (fun σ =>
      ∀ l j a, Real.sqrt (2 ^ Nat.clog 2 k) *
          ‖(walshSigned σ * padRows (Nat.clog 2 k) k * U l) a j‖ ≤
        4 * Real.sqrt (Blam b k δ)) := by
  have h := walsh_spread_M0 (b := b) hk (two_pow_clog_le hk) hδ0 hδ1
    (fun l => padRows (Nat.clog 2 k) k * U l)
    (fun l j => (colNormSq_padRows_mul (Nat.le_pow_clog (by norm_num) k) (hU l) j).le)
  simpa only [Matrix.mul_assoc] using h

end Prob

end Sec6

end LinearQuerySynthesis
