import LinearQuerySynthesis.Consistency.HouseQRRunGen

/-! # Proposition G.1: the fixed-point QR induction without `0 <= K` -/

/-! ## Section definitions (`stepBound_nonneg`, `runK_inv_strong`, `qrRun_spec_of_step_strong`, `qrRun_entry_bounds_of_step_strong`, `runK_inv_of_strong`, ...) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

variable {N : ℕ}

section Induction

/-- A single-step bound on a nonempty pivot range has a nonnegative constant. -/
theorem stepBound_nonneg {t : ℕ} {K : ℝ} (hN : 0 < N) (h : StepBound N t K) : 0 ≤ K := by
  by_contra hK0
  have hK : K < 0 := lt_of_not_ge hK0
  have hW : (1 : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ := one_mem _
  have h1 := (h ⟨1, 0⟩ ⟨0, hN⟩ 1 hW (by rw [cm_one, sub_self, norm_zero]; norm_num)
    (fun _ k hk _ => absurd (Fin.lt_def.mp hk) (Nat.not_lt_zero _))).2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hu : (0 : ℝ) < (1 / 2 : ℝ) ^ t := by positivity
  have hneg : K * N * (1 / 2 : ℝ) ^ t < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hK hN') hu
  linarith [norm_nonneg (cm (qrStep t (⟨1, 0⟩ : QRState N) ⟨0, hN⟩).M -
    refl (fun i => QC.toC ((qrStep t (⟨1, 0⟩ : QRState N) ⟨0, hN⟩).V i ⟨0, hN⟩)) * cm (1 : Matrix (Fin N) (Fin N) QC))]

/-- **The induction leading to Eq. (G.17) for every single-step constant** (`runK_inv` without `0 ≤ K`). -/
theorem runK_inv_strong {t : ℕ} {K : ℝ} (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) (k : ℕ) (hk : k ≤ N) :
    (∀ i c : Fin N, (c : ℕ) < k → c < i → (runK t M k).M i c = 0) ∧
      (∀ i c : Fin N, k ≤ (c : ℕ) → (runK t M k).V i c = 0) ∧
      (∀ c : Fin N, (c : ℕ) < k → 1 / 16 ≤ ∑ i, ‖QC.toC ((runK t M k).V i c)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((runK t M k).V i c)‖ ^ 2 ≤ 16) ∧
      ‖prodK (runK t M k).V k * cm (runK t M k).M - cm M‖ ≤
        k * (K * N * (1 / 2 : ℝ) ^ t) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    obtain ⟨a, b, c, d⟩ := runK_inv (K := 0) le_rfl (fun _ j => j.elim0) M hU hδ hδ4 (by simp) k hk
    refine ⟨a, b, c, ?_⟩
    simpa using d
  · exact runK_inv (stepBound_nonneg hN hstep) hstep M hU hδ hδ4 hK k hk

theorem qrRun_spec_of_step_strong {t : ℕ} {K : ℝ}  (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) :
    (cm (qrRun t M).M).BlockTriangular id ∧
      (∀ j : Fin N, 1 / 16 ≤ ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ≤ 16) ∧
      ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖ ≤ δ + K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t := by
  obtain ⟨h1, -, h3, h4⟩ := runK_inv_strong hstep M hU hδ hδ4 hK N le_rfl
  rw [runK_N] at h1 h3 h4
  rw [prodK_N] at h4
  refine ⟨fun i c hci => ?_, fun c => h3 c c.2, ?_⟩
  · simp [h1 i c c.2 hci, QC.toC_zero]
  · calc ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖
        ≤ ‖qH (qrRun t M).V * cm (qrRun t M).M - cm M‖ + ‖cm M - U‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ N * (K * N * (1 / 2 : ℝ) ^ t) + δ := add_le_add h4 hδ
      _ = δ + K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t := by ring

theorem qrRun_entry_bounds_of_step_strong {t : ℕ} {K : ℝ}  (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) (i j : Fin N) :
    ‖QC.toC ((qrRun t M).V i j)‖ ≤ 4 ∧ ‖QC.toC ((qrRun t M).M i j)‖ ≤ 2 := by
  obtain ⟨-, hv, herr⟩ := qrRun_spec_of_step_strong hstep M hU hδ hδ4 hK
  constructor
  · have hle : ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ≤ 16 :=
      (Finset.single_le_sum (f := fun i => ‖QC.toC ((qrRun t M).V i j)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans (hv j).2
    nlinarith [norm_nonneg (QC.toC ((qrRun t M).V i j))]
  · have hQ : qH (qrRun t M).V ∈ unitaryGroup (Fin N) ℂ := by
      rw [← prodK_N]; exact prodK_mem _ _
    have hR : ‖cm (qrRun t M).M‖ ≤ 3 / 2 := by
      rw [← norm_unitary_mul hQ]
      calc ‖qH (qrRun t M).V * cm (qrRun t M).M‖
          ≤ ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖ + ‖U‖ := by
            have := norm_sub_norm_le (qH (qrRun t M).V * cm (qrRun t M).M) U
            linarith
        _ ≤ (δ + K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t) + 1 :=
          add_le_add herr (norm_le_one_of_mem_unitaryGroup hU)
        _ ≤ 3 / 2 := by linarith
    have := norm_apply_le_norm (cm (qrRun t M).M) i j
    rw [cm_apply] at this
    linarith

theorem runK_inv_of_strong {t : ℕ} {K : ℝ} (_hK0 : 0 ≤ K) (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) (k : ℕ) (hk : k ≤ N) :
    (∀ i c : Fin N, (c : ℕ) < k → c < i → (runK t M k).M i c = 0) ∧
      (∀ i c : Fin N, k ≤ (c : ℕ) → (runK t M k).V i c = 0) ∧
      (∀ c : Fin N, (c : ℕ) < k → 1 / 16 ≤ ∑ i, ‖QC.toC ((runK t M k).V i c)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((runK t M k).V i c)‖ ^ 2 ≤ 16) ∧
      ‖prodK (runK t M k).V k * cm (runK t M k).M - cm M‖ ≤
        k * (K * N * (1 / 2 : ℝ) ^ t) :=
  runK_inv_strong hstep M hU hδ hδ4 hK k hk

theorem qrRun_spec_of_step_of_strong {t : ℕ} {K : ℝ} (_hK0 : 0 ≤ K) (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) :
    (cm (qrRun t M).M).BlockTriangular id ∧
      (∀ j : Fin N, 1 / 16 ≤ ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ≤ 16) ∧
      ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖ ≤ δ + K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t :=
  qrRun_spec_of_step_strong hstep M hU hδ hδ4 hK

theorem qrRun_entry_bounds_of_step_of_strong {t : ℕ} {K : ℝ} (_hK0 : 0 ≤ K) (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) (i j : Fin N) :
    ‖QC.toC ((qrRun t M).V i j)‖ ≤ 4 ∧ ‖QC.toC ((qrRun t M).M i j)‖ ≤ 2 :=
  qrRun_entry_bounds_of_step_strong hstep M hU hδ hδ4 hK i j

example : @runK_inv_of_strong = @runK_inv := rfl
example : @qrRun_spec_of_step_of_strong = @qrRun_spec_of_step := rfl
example : @qrRun_entry_bounds_of_step_of_strong = @qrRun_entry_bounds_of_step := rfl

end Induction

end Householder

end LinearQuerySynthesis
