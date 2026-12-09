import LinearQuerySynthesis.Consistency.MixingU7

/-! # Theorem J.1, mixing chain: stronger forms without unneeded hypotheses (`_strong`) -/

/-!
* `published_length_le_strong`: no `0 < C` (for `C ≤ 0` the published length is `≤ 0`, so its ceiling is `0`)
  and no `0 < s` (at `s = 0` the order is `0`, and the published length has the factor `0 ^ 5`).
* `walk_bound_strong`, `mixing_of_designBound_strong`: no `0 < C` and no `G11 i ∈ SU(4)`, which is the proved
  `g11_special`.
* `longer_step_strong`, `longer_walk_of_unitary_strong`, `longer_walk_strong`: no `0 ≤ c`. For `c < 0` the
  hypothesis `DiamondNormLE (_ - _) c` forces every trace norm on the input space to vanish, so the bound at `0`
  (the case `c = 0` of the original) is the bound at `c` (`diamondNormLE_of_neg`).
* `published_size_strong`: no `1 ≤ t` (at `t = 0` the left side is `⌈2.5 · log₂ 0⌉ = 0`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix MeasureTheory Channels TwirlChannel TwirlTrace

local instance (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-- A diamond bound with a negative constant makes every trace norm on the input space zero. -/
theorem traceNorm_eq_zero_of_diamondNormLE_neg {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} {c : ℝ} (h : DiamondNormLE Φ c) (hc : c < 0)
    (R : Type) [Fintype R] [DecidableEq R] (M : Matrix (X × R) (X × R) ℂ) : traceNorm M = 0 := by
  have h1 := h R M
  have h2 := traceNorm_nonneg (ampliation Φ R M)
  have h3 := traceNorm_nonneg M
  nlinarith

/-- For `c < 0`, a map whose diamond bound at `0` follows from that of `Φ` has the bound `c` whenever `Φ` has
it (both sides of the inequality vanish). -/
theorem diamondNormLE_of_neg {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X]
    [DecidableEq Y] [DecidableEq Z] {Φ : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ}
    {Ψ : Matrix X X ℂ →ₗ[ℂ] Matrix Z Z ℂ} {c : ℝ} (hc : c < 0) (h : DiamondNormLE Φ c)
    (H : DiamondNormLE Φ 0 → DiamondNormLE Ψ 0) : DiamondNormLE Ψ c := by
  have h0 : DiamondNormLE Φ 0 := by
    intro R _ _ M
    have := h R M
    rw [traceNorm_eq_zero_of_diamondNormLE_neg h hc R M] at this ⊢
    simpa using this
  intro R _ _ M
  have := H h0 R M
  rw [traceNorm_eq_zero_of_diamondNormLE_neg h hc R M] at this ⊢
  simpa using this

section Step
variable {τ ι κ : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]

/-- **A longer walk is no worse, one step, for every constant** (`longer_step` without `0 ≤ c`). -/
theorem longer_step_strong [Nonempty κ] (W : ι → Matrix τ τ ℂ) (V : κ → Matrix τ τ ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup τ ℂ) (t : ℕ) (L : Space τ t →ₗ[ℂ] Space τ t)
    (hL : ∀ k, L ∘ₗ conjMap (tensor (V k) t) = L) {c : ℝ}
    (h : DiamondNormLE (walkTwirl W t - L) c) :
    DiamondNormLE (walkTwirl (fun p : ι × κ => W p.1 * V p.2) t - L) c := by
  rcases le_or_gt 0 c with hc | hc
  · exact longer_step W V hV t L hL hc h
  · exact diamondNormLE_of_neg hc h (fun h0 => longer_step W V hV t L hL le_rfl h0)

end Step

/-- **A longer walk is no worse, for every constant** (`longer_walk_of_unitary` without `0 ≤ c`). -/
theorem longer_walk_of_unitary_strong {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ)
    (hU : ∀ i, G i ∈ unitaryGroup Two ℂ) {a : ℕ} (ha : 2 ≤ a) (t g g' : ℕ)
    (hg : g ≤ g') (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {c : ℝ}
    (h : DiamondNormLE (walkTwirl (walk G a g) t - haarTwirl (2 ^ a) t μ) c) :
    DiamondNormLE (walkTwirl (walk G a g') t - haarTwirl (2 ^ a) t μ) c := by
  rcases le_or_gt 0 c with hc | hc
  · exact longer_walk_of_unitary G hU ha t g g' hg μ hc h
  · exact diamondNormLE_of_neg hc h (fun h0 => longer_walk_of_unitary G hU ha t g g' hg μ le_rfl h0)

/-- **A longer walk is no worse, for every constant** (`longer_walk` without `0 ≤ c`). -/
theorem longer_walk_strong {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ)
    (hG : ∀ i, G i ∈ Matrix.specialUnitaryGroup Two ℂ) {a : ℕ} (ha : 2 ≤ a) (t g g' : ℕ)
    (hg : g ≤ g') (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {c : ℝ}
    (h : DiamondNormLE (walkTwirl (walk G a g) t - haarTwirl (2 ^ a) t μ) c) :
    DiamondNormLE (walkTwirl (walk G a g') t - haarTwirl (2 ^ a) t μ) c :=
  longer_walk_of_unitary_strong G (fun i => (hG i).1) ha t g g' hg μ h

/-- **The published length sits under the package's walk length, for every real `C` and every `s`**
(`published_length_le` without `0 < C` and without `0 < s`; at `s = 0` the order is `0` and the published
length has the factor `0 ^ 5`). -/
theorem published_length_le_strong (C : ℝ) (C₀ a s : ℕ) (hC₀ : C ≤ C₀)
    (hsa : s ≤ 2 ^ a) :
    ⌈publishedLength C a (HaarCutoff.order s)
        (HaarCutoff.twirlTolerance s (HaarCutoff.order s) / 4)⌉₊ ≤
      WalkParams.steps C₀ a (HaarCutoff.order s) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have h0 : HaarCutoff.order 0 = 0 := by simp [HaarCutoff.order]
    rw [h0]
    simp [publishedLength]
  rcases lt_or_ge 0 C with hC | hC
  · exact published_length_le C hC C₀ a s hC₀ hs hsa
  · generalize HaarCutoff.order s = t
    obtain ⟨hB0, -⟩ := log_factor_le hs hsa t
    have hX : 0 ≤ (a : ℝ) * ((Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 *
        (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2)) *
        ((a : ℝ) * t * Real.log 2 + Real.log (1 / (HaarCutoff.twirlTolerance s t / 4))) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _))) hB0
    have hshape : publishedLength C a t (HaarCutoff.twirlTolerance s t / 4) =
        C * ((a : ℝ) * ((Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 *
          (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2)) *
          ((a : ℝ) * t * Real.log 2 + Real.log (1 / (HaarCutoff.twirlTolerance s t / 4)))) := by
      unfold publishedLength
      ring
    have hP : publishedLength C a t (HaarCutoff.twirlTolerance s t / 4) ≤ 0 := by
      rw [hshape]
      exact mul_nonpos_of_nonpos_of_nonneg hC hX
    rw [Nat.ceil_eq_zero.mpr hP]
    exact Nat.zero_le _

/-- **The size condition for every `t`** (`published_size` without `1 ≤ t`). -/
theorem published_size_strong (a t : ℕ) (h : 3 * Nat.clog 2 (4 * t) ≤ a) :
    ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ a := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  · exact published_size a t ht h

theorem published_size_of_strong (a t : ℕ) (_ht : 1 ≤ t) (h : 3 * Nat.clog 2 (4 * t) ≤ a) :
    ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ a :=
  published_size_strong a t h

example : @published_size_of_strong = @published_size := rfl

/-- **One admissible size, with no `0 < C` and no determinant hypothesis** (`walk_bound` without
`hG : ∀ i, G11 i ∈ SU(4)`, which is `g11_special`, and without `hC : 0 < C`). Proof of `walk_bound`
with `g11_special` and `published_length_le_strong`. -/
theorem walk_bound_strong {C : ℝ}
    (hD : DesignBound C) (hL : Lemma3) (a s : ℕ) (ha : 30 ≤ a) (hs : 0 < s)
    (hsa : 32768 * s ≤ 2 ^ a) (hsize : 3 * Nat.clog 2 (4 * HaarCutoff.order s) ≤ a)
    (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    DiamondNormLE (walkTwirl (walk G11 a (WalkParams.steps ⌈C⌉₊ a (HaarCutoff.order s)))
        (HaarCutoff.order s) - haarTwirl (2 ^ a) (HaarCutoff.order s) μ)
      (HaarCutoff.twirlTolerance s (HaarCutoff.order s)) := by
  have ha2 : 2 ≤ a := by omega
  have hsq : s ≤ 2 ^ a := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) hsa
  have ht : 1 ≤ HaarCutoff.order s := by
    have hk : 0 < Nat.clog 2 (s + 1) := Nat.clog_pos (by decide) (by omega)
    unfold HaarCutoff.order
    omega
  have hτ0 : 0 < HaarCutoff.twirlTolerance s (HaarCutoff.order s) := by
    unfold HaarCutoff.twirlTolerance
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hτ1 : HaarCutoff.twirlTolerance s (HaarCutoff.order s) ≤ 1 := by
    unfold HaarCutoff.twirlTolerance
    have h64 : (1 : ℝ) ≤ 64 * s := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ h64
  set t := HaarCutoff.order s with ht_def
  set τ := HaarCutoff.twirlTolerance s t with hτ_def
  set ε : ℝ := τ / 4 with hε_def
  have hε0 : 0 < ε := by rw [hε_def]; linarith
  have hε1 : ε ≤ 1 := by rw [hε_def]; linarith
  set L := ⌈publishedLength C a t ε⌉₊ with hL_def
  have hdes : IsApproxDesign (haarTwirl (2 ^ a) t μ) (walkTwirl (walk G11 a L) t) ε :=
    hD a t ε ha2 ht hε0 hε1 (published_size a t ht hsize) μ
  have : Nonempty (Fin (words 11 a L).length) := ⟨⟨0, words_length_pos ha2 L⟩⟩
  have h2 : DiamondNormLE (haarTwirl (2 ^ a) t μ - walkTwirl (walk G11 a L) t) (2 * ε) :=
    hL (2 ^ a) t (Fin (words 11 a L).length) (walk G11 a L) (walk_g11_mem_unitaryGroup a L) ε
      hε0.le μ hdes
  have hgL : L ≤ WalkParams.steps ⌈C⌉₊ a t :=
    published_length_le_strong C ⌈C⌉₊ a s (Nat.le_ceil C) hsq
  have h4 := longer_walk_strong G11 g11_special ha2 t L (WalkParams.steps ⌈C⌉₊ a t) hgL μ
    (diamondNormLE_sub_comm h2)
  exact h4.mono (by linarith)

/-- **Mixing closure from the design bound and Lemma 3 alone** (`mixing_of_designBound` without
`hG`, which is `g11_special`, and without `0 < C`). -/
theorem mixing_of_designBound_strong {C : ℝ} (hD : DesignBound C) (hL : Lemma3) :
    ClosedMixing.MixingHolds := by
  have h : ∀ (a s : ℕ), 30 ≤ a → 0 < s → 32768 * s ≤ 2 ^ a →
      3 * Nat.clog 2 (4 * HaarCutoff.order s) ≤ a →
      Nonempty (PhysicalDesign.WalkInput a s (WalkParams.steps ⌈C⌉₊ a (HaarCutoff.order s))) := by
    intro a s ha hs hsa hsize
    obtain ⟨μ, hprob, hinv⟩ := haar_exists (2 ^ a)
    have hb := walk_bound_strong hD hL a s ha hs hsa hsize μ
    rw [walkTwirl_walk_g11] at hb
    exact ⟨BHHLift.walkInput a s _ (by omega) μ hb⟩
  exact ⟨⌈C⌉₊, ⟨fun a s ha hs hsa hsize => Classical.choice (h a s ha hs hsa hsize)⟩⟩

/-! ### The integrated statements as corollaries -/

theorem published_length_le_of_strong (C : ℝ) (_hC : 0 < C) (C₀ a s : ℕ) (hC₀ : C ≤ C₀) (_hs : 0 < s)
    (hsa : s ≤ 2 ^ a) :
    ⌈publishedLength C a (HaarCutoff.order s)
        (HaarCutoff.twirlTolerance s (HaarCutoff.order s) / 4)⌉₊ ≤
      WalkParams.steps C₀ a (HaarCutoff.order s) :=
  published_length_le_strong C C₀ a s hC₀ hsa

theorem walk_bound_of_strong (_hG : ∀ i, G11 i ∈ Matrix.specialUnitaryGroup Two ℂ) {C : ℝ} (_hC : 0 < C)
    (hD : DesignBound C) (hL : Lemma3) (a s : ℕ) (ha : 30 ≤ a) (hs : 0 < s)
    (hsa : 32768 * s ≤ 2 ^ a) (hsize : 3 * Nat.clog 2 (4 * HaarCutoff.order s) ≤ a)
    (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    DiamondNormLE (walkTwirl (walk G11 a (WalkParams.steps ⌈C⌉₊ a (HaarCutoff.order s)))
        (HaarCutoff.order s) - haarTwirl (2 ^ a) (HaarCutoff.order s) μ)
      (HaarCutoff.twirlTolerance s (HaarCutoff.order s)) :=
  walk_bound_strong hD hL a s ha hs hsa hsize μ

theorem mixing_of_designBound_of_strong (_hG : ∀ i, G11 i ∈ Matrix.specialUnitaryGroup Two ℂ) {C : ℝ}
    (_hC : 0 < C) (hD : DesignBound C) (hL : Lemma3) : ClosedMixing.MixingHolds :=
  mixing_of_designBound_strong hD hL

theorem longer_walk_of_unitary_of_strong {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ)
    (hU : ∀ i, G i ∈ unitaryGroup Two ℂ) {a : ℕ} (ha : 2 ≤ a) (t g g' : ℕ)
    (hg : g ≤ g') (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {c : ℝ} (_hc : 0 ≤ c)
    (h : DiamondNormLE (walkTwirl (walk G a g) t - haarTwirl (2 ^ a) t μ) c) :
    DiamondNormLE (walkTwirl (walk G a g') t - haarTwirl (2 ^ a) t μ) c :=
  longer_walk_of_unitary_strong G hU ha t g g' hg μ h

theorem longer_walk_of_strong {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ)
    (hG : ∀ i, G i ∈ Matrix.specialUnitaryGroup Two ℂ) {a : ℕ} (ha : 2 ≤ a) (t g g' : ℕ)
    (hg : g ≤ g') (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {c : ℝ} (_hc : 0 ≤ c)
    (h : DiamondNormLE (walkTwirl (walk G a g) t - haarTwirl (2 ^ a) t μ) c) :
    DiamondNormLE (walkTwirl (walk G a g') t - haarTwirl (2 ^ a) t μ) c :=
  longer_walk_strong G hG ha t g g' hg μ h

section Step2
variable {τ ι κ : Type} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]

theorem longer_step_of_strong [Nonempty κ] (W : ι → Matrix τ τ ℂ) (V : κ → Matrix τ τ ℂ)
    (hV : ∀ k, V k ∈ unitaryGroup τ ℂ) (t : ℕ) (L : Space τ t →ₗ[ℂ] Space τ t)
    (hL : ∀ k, L ∘ₗ conjMap (tensor (V k) t) = L) {c : ℝ} (_hc : 0 ≤ c)
    (h : DiamondNormLE (walkTwirl W t - L) c) :
    DiamondNormLE (walkTwirl (fun p : ι × κ => W p.1 * V p.2) t - L) c :=
  longer_step_strong W V hV t L hL h

end Step2

/-! The corollaries state exactly the integrated theorems (checked by elaboration). -/

example : @published_length_le_of_strong = @published_length_le := rfl
example : @walk_bound_of_strong = @walk_bound := rfl
example : @mixing_of_designBound_of_strong = @mixing_of_designBound := rfl
example : @longer_walk_of_unitary_of_strong = @longer_walk_of_unitary := rfl
example : @longer_walk_of_strong = @longer_walk := rfl
example : @longer_step_of_strong = @longer_step := rfl

end
end LinearQuerySynthesis.RandomSubcubic.Published
