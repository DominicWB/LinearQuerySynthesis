import LinearQuerySynthesis.Consistency.MixingPublished

/-! # Theorem J.1: standalone check of "a longer sequence is no worse" -/

/-!
`oracle_synthesis_10-12-26.tex:2891`: "A longer sequence is no worse: every further step composes the
channel difference with a mixture of unitary conjugations, which fixes the Haar twirl and cannot increase
the diamond norm."

`walkTwirl_mul`, `diamond_walkTwirl_one` and `Published.longer_step` are that sentence for the Lean
objects `TwirlChannel.walkTwirl` and `Channels.DiamondNormLE`: this is extra fact 5 of the five that
`ScheduledBank.Mixing` bundles (monotonicity in the walk length).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
open Matrix Channels TwirlChannel TwirlTrace

variable {τ ι κ : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]

omit [DecidableEq τ] in
theorem conjMap_mul (A B : Matrix τ τ ℂ) : conjMap (A * B) = conjMap A ∘ₗ conjMap B := by
  apply LinearMap.ext
  intro X
  change A * B * X * (A * B)ᴴ = A * (B * X * Bᴴ) * Aᴴ
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

omit [DecidableEq τ] in
/-- The twirl of the products is the composition of the twirls: the step `V` acts first. -/
theorem walkTwirl_mul (W : ι → Matrix τ τ ℂ) (V : κ → Matrix τ τ ℂ) (t : ℕ) :
    walkTwirl (fun p : ι × κ => W p.1 * V p.2) t = walkTwirl W t ∘ₗ walkTwirl V t := by
  apply LinearMap.ext
  intro X
  simp only [walkTwirl, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
    map_sum, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, tensor_mul,
    conjMap_mul, smul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]

/-- A uniform mixture of unitary conjugations has diamond norm at most one. -/
theorem diamond_walkTwirl_one [Nonempty κ] (V : κ → Matrix τ τ ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup τ ℂ) (t : ℕ) : DiamondNormLE (walkTwirl V t) 1 := by
  have hc : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set r : ℝ := Real.sqrt (Fintype.card κ) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hc
  have hrr : r * r = Fintype.card κ := Real.mul_self_sqrt hc.le
  have hK : walkTwirl V t = krausMap fun k => ((r⁻¹ : ℝ) : ℂ) • tensor (V k) t := by
    unfold walkTwirl krausMap
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    apply LinearMap.ext
    intro X
    change (Fintype.card κ : ℂ)⁻¹ • (tensor (V k) t * X * (tensor (V k) t)ᴴ) =
      (((r⁻¹ : ℝ) : ℂ) • tensor (V k) t) * X * (((r⁻¹ : ℝ) : ℂ) • tensor (V k) t)ᴴ
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, hrr]
    push_cast
    ring
  have hsum : (∑ k, (((r⁻¹ : ℝ) : ℂ) • tensor (V k) t)ᴴ * (((r⁻¹ : ℝ) : ℂ) • tensor (V k) t)) =
      (1 : Matrix (Slots τ t) (Slots τ t) ℂ) := by
    have h1 (k : κ) : (((r⁻¹ : ℝ) : ℂ) • tensor (V k) t)ᴴ * (((r⁻¹ : ℝ) : ℂ) • tensor (V k) t) =
        ((Fintype.card κ : ℂ)⁻¹) • (1 : Matrix (Slots τ t) (Slots τ t) ℂ) := by
      have hu : (V k)ᴴ * V k = 1 := by
        simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp (hV k))
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← tensor_star,
        ← tensor_mul, hu, tensor_one]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, hrr]
      push_cast
      ring
    simp only [h1]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hc.ne'), one_smul]
  have h := diamondNormLE_krausMap (fun k => ((r⁻¹ : ℝ) : ℂ) • tensor (V k) t)
  rw [hsum, toOp_one] at h
  rw [hK]
  exact h.mono ContinuousLinearMap.norm_id_le

/-- **A longer walk is no worse**, one step: if the `t`-copy twirl of the family `W` is within `c` of
a map `L` that absorbs conjugation by each `V k` (as the Haar twirl does, by right invariance), then
so is the twirl of the family of all products `W i * V k` (the step `V` applied first). -/
theorem longer_step [Nonempty κ] (W : ι → Matrix τ τ ℂ) (V : κ → Matrix τ τ ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup τ ℂ) (t : ℕ) (L : Space τ t →ₗ[ℂ] Space τ t)
    (hL : ∀ k, L ∘ₗ conjMap (tensor (V k) t) = L) {c : ℝ} (hc : 0 ≤ c)
    (h : DiamondNormLE (walkTwirl W t - L) c) :
    DiamondNormLE (walkTwirl (fun p : ι × κ => W p.1 * V p.2) t - L) c := by
  have hLV : L ∘ₗ walkTwirl V t = L := by
    apply LinearMap.ext
    intro X
    have hX (k : κ) : L (conjMap (tensor (V k) t) X) = L X := LinearMap.congr_fun (hL k) X
    simp only [walkTwirl, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      map_smul, map_sum, hX]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := κ)).ne'), one_smul]
  have he : walkTwirl (fun p : ι × κ => W p.1 * V p.2) t - L = (walkTwirl W t - L) ∘ₗ walkTwirl V t := by
    rw [LinearMap.sub_comp, hLV, walkTwirl_mul]
  rw [he]
  simpa using h.comp hc (diamond_walkTwirl_one V hV t)

end LinearQuerySynthesis.RandomSubcubic.Published
