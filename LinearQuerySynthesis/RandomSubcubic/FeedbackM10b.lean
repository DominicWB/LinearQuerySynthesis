import LinearQuerySynthesis.RandomSubcubic.Feedback
import LinearQuerySynthesis.Exec.FeedbackStep
import LinearQuerySynthesis.Columns

/-!
# Connecting the counted feedback kernel to the deterministic low-energy permutation selector

The deterministic low-energy permutation selector chooses a low-energy permutation. The randomised
screen instead selects a transformed working matrix. The feedback estimate
below uses the screen's *actual* rounded block, with no assumption that the
exact history or the deterministic selector would choose the same word.

The cost theorem counts matrix products, not gates for a particular
matrix multiplier. A fast implementation may be substituted with
`Feedback.run_sim`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace LinearQuerySynthesis.RandomSubcubic.FeedbackM10b

open Matrix Exec

/-- In the appendix Horner multiplies and adds exactly; only the stage output
is rounded. QC is the existing Gaussian-rational reference semantics. -/
def qExact : Feedback.Kernel QArr where
  zero := QArr.ofMat 0
  addRound := fun A B => QArr.ofMat (A.get + B.get)
  mul := fun A B => QArr.ofMat (A.get * B.get)

theorem horner_value {s k : ℕ} (C : QArr s k) (X : QArr s s) (n : ℕ) :
    cm (Feedback.horner qExact C X n).1.get = neumannIterate (cm X.get) (cm C.get) n := by
  induction n with
  | zero => simpa only [Feedback.horner, qExact, QArr.get_ofMat, neumannIterate] using
      (cm_zero : cm (0 : Matrix (Fin s) (Fin k) QC) = 0)
  | succ n ih =>
    simp only [Feedback.horner, Feedback.prod, qExact, QArr.get_ofMat, cm_add, cm_mul,
      neumannIterate] at ih ⊢
    rw [ih]

variable {s k L : ℕ}

def raw (n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) : QArr k k × ℕ :=
  Feedback.run qExact (QArr.ofMat W.toBlocks₁₁) (QArr.ofMat W.toBlocks₁₂)
    (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat W.toBlocks₂₂) Zt n

def eval (b n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) : QArr k k × ℕ :=
  let a := raw n W Zt
  (QArr.ofMat (rndM b a.1.get), a.2)

theorem raw_value (n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) :
    cm (raw n W Zt).1.get = blkA (cm W) + blkB (cm W) * cm Zt.get *
      neumannIterate (blkD (cm W) * cm Zt.get) (blkC (cm W)) n := by
  simp only [raw, Feedback.run, Feedback.prod, qExact, QArr.get_ofMat, cm_add, cm_mul]
  change cm W.toBlocks₁₁ + cm W.toBlocks₁₂ * cm Zt.get *
    cm (Feedback.horner qExact (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat (W.toBlocks₂₂ * Zt.get)) n).1.get = _
  rw [horner_value]
  simp only [QArr.get_ofMat, cm_mul]
  rfl

theorem eval_calls (b n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) : (eval b n W Zt).2 = n + 3 :=
  Feedback.run_calls qExact (QArr.ofMat W.toBlocks₁₁) (QArr.ofMat W.toBlocks₁₂)
    (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat W.toBlocks₂₂) Zt n

private theorem triangle {ι : Type*} [Fintype ι] [DecidableEq ι] (A B C : Matrix ι ι ℂ) :
    ‖A - C‖ ≤ ‖A - B‖ + ‖B - C‖ := by
  have hh := norm_add_le (A-B) (B-C)
  rwa [sub_add_sub_cancel] at hh

/-- The literal Horner polynomial, compared to the exact resolvent over its
stored phase, including the one final storage-grid rounding. -/
theorem exact_tail (b n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) (hx : ‖blkD (cm W) * cm Zt.get‖ ≤ 5 / 8) :
    ‖cm (eval b n W Zt).1.get - feedback (cm W) (cm Zt.get)‖ ≤
      (k + k) * (1 / 2 : ℝ)^b +
      ‖blkB (cm W) * cm Zt.get‖ *
        ((5/8 : ℝ)^n * ‖blkC (cm W)‖ / (1-5/8)) := by
  let X := blkD (cm W) * cm Zt.get
  let C := blkC (cm W)
  let BZ := blkB (cm W) * cm Zt.get
  have hr : ‖cm (eval b n W Zt).1.get - cm (raw n W Zt).1.get‖ ≤
      (k+k) * (1/2 : ℝ)^b := by
    simpa only [eval, QArr.get_ofMat, Fintype.card_fin] using rndM_err b (raw n W Zt).1.get
  have hh := neumann_iterate_error hx (by norm_num : (5/8 : ℝ) < 1) C n
  have htr : ‖cm (raw n W Zt).1.get - feedback (cm W) (cm Zt.get)‖ ≤
      ‖BZ‖ * ((5/8 : ℝ)^n * ‖C‖ / (1-5/8)) := by
    rw [raw_value, feedback, Matrix.mul_assoc (blkB (cm W) * cm Zt.get)]
    change ‖(blkA (cm W) + BZ * neumannIterate X C n) -
        (blkA (cm W) + BZ * ((1-X)⁻¹ * C))‖ ≤ _
    rw [add_sub_add_left_eq_sub, ← Matrix.mul_sub]
    exact (norm_mul_le' _ _).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  exact (triangle _ _ _).trans (add_le_add hr htr)

/-- The exact reference is transformed by the *same* unitary R selected on
the finite-precision history. R need not be independent of the history. -/
theorem transform_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R V' V : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ)
    {e : ℝ} (he : ‖V' - V‖ ≤ e) : ‖R * V' - R * V‖ ≤ e := by
  rw [← Matrix.mul_sub]
  exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup hR) he

/-- Pass/fail is determined by a separate coarse test copy, not by the
full-precision numerical block subsequently used for feedback. -/
theorem coarse_pass {ι : Type*} [Fintype ι] [DecidableEq ι]
    {coarse trueBlock : Matrix ι ι ℂ} (hpass : ‖coarse‖ ≤ 3/8)
    (hclose : ‖coarse - trueBlock‖ ≤ 1/64) : ‖trueBlock‖ ≤ 1/2 := by
  have hh := norm_sub_norm_le trueBlock coarse
  rw [norm_sub_rev] at hh
  linarith

theorem accepted_step
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e : ℝ}
    (he : ‖cm W - V‖ ≤ e) (he1 : e ≤ 1 / 16)
    (hD : ‖blkD V‖ ≤ 1 / 2)
    (K P t : ℕ) (z : Grid (2 ^ K) L) :
    ‖cm (eval (stepBits k s t) (stepIters t) W
            (phaseQ (phaseBits s K t) K P z)).1.get -
        feedback V (gridPhase P z)‖ ≤ 16 * e + (1 / 2) ^ t := by
  let Zt := phaseQ (s := s) (phaseBits s K t) K P z
  let Z := gridPhase (s := s) P z
  let R := cm (eval (stepBits k s t) (stepIters t) W Zt).1.get
  have hdiff : ‖blkD (cm W) - blkD V‖ ≤ e := by
    have hh : blkD (cm W) - blkD V = (cm W - V).toBlocks₂₂ := by ext i j; rfl
    rw [hh]
    exact (norm_toBlocks₂₂_le _).trans he
  have hDn : ‖blkD (cm W)‖ ≤ 9/16 := by
    have hh := norm_sub_norm_le (blkD (cm W)) (blkD V)
    linarith
  have hWn : ‖cm W‖ ≤ 17 / 16 := by
    have hh := norm_sub_norm_le (cm W) V
    have hu := norm_le_one_of_mem_unitaryGroup hV
    linarith
  have hB : ‖blkB (cm W)‖ ≤ 17 / 16 := (norm_toBlocks₁₂_le _).trans hWn
  have hC : ‖blkC (cm W)‖ ≤ 17 / 16 := (norm_toBlocks₂₁_le _).trans hWn
  have hZ : Z ∈ unitaryGroup (Fin s) ℂ := gridPhase_mem_unitaryGroup P z
  have hZ1 := norm_le_one_of_mem_unitaryGroup hZ
  obtain ⟨hpb, hph, htot, hph16⟩ := step_params k s K t
  have hz := phaseQ_err (s := s) hpb hph P z
  have hnear : ‖cm Zt.get - Z‖ ≤ 1 / 16 := hz.trans hph16
  have hZn : ‖cm Zt.get‖ ≤ 17 / 16 := by
    have hh := norm_sub_norm_le (cm Zt.get) Z
    linarith
  have hx : ‖blkD (cm W) * cm Zt.get‖ ≤ 5/8 := by
    refine (norm_mul_le' _ _).trans ?_
    calc
      ‖blkD (cm W)‖ * ‖cm Zt.get‖ ≤ (9/16 : ℝ) * (17/16) :=
        mul_le_mul hDn hZn (norm_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have hBZ : ‖blkB (cm W) * cm Zt.get‖ ≤ (17/16 : ℝ)^2 := by
    rw [pow_two]
    exact (norm_mul_le' _ _).trans (mul_le_mul hB hZn (norm_nonneg _) (by norm_num))
  have heval := exact_tail (stepBits k s t) (stepIters t) W Zt hx
  have htail : ‖R - feedback (cm W) (cm Zt.get)‖ ≤
      (k+k)*(1/2 : ℝ)^stepBits k s t + (17/16 : ℝ)^2 * ((5/8 : ℝ)^stepIters t * 3) := by
    refine heval.trans (add_le_add (le_refl _) ?_)
    refine mul_le_mul hBZ ?_ (by positivity) (by positivity)
    have ha : ‖blkC (cm W)‖ / (1-5/8) ≤ 3 := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    calc
      _ = (5/8 : ℝ)^stepIters t * (‖blkC (cm W)‖ / (1-5/8)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
  have hp : ‖feedback (cm W) (cm Zt.get) - feedback (cm W) Z‖ ≤ 20 * ‖cm Zt.get - Z‖ := by
    simp only [feedback, add_sub_add_left_eq_sub]
    exact phase_rounding_bound hZ1 hB hC hDn hnear
  have hpert := feedback_perturbation hV hD hZ he he1
  have hacc := triangle R (feedback (cm W) (cm Zt.get)) (feedback (cm W) Z)
  have hlast := triangle R (feedback (cm W) Z) (feedback V Z)
  have hpz : 20 * ‖cm Zt.get - Z‖ ≤
      20 * (s * ((4:ℝ)^K * (30 * (1/2)^phaseBits s K t))) :=
    mul_le_mul_of_nonneg_left hz (by norm_num)
  have hω : 0 ≤ (17/16 : ℝ)^2 * (8/3 * ((s+k) * (1/2 : ℝ)^stepBits k s t)) := by positivity
  change ‖R - feedback V Z‖ ≤ _
  linarith

/-- Spend half the per-step tolerance on applying and rounding the selected
basis word. It is enough that this introduces operator error at most τ/32:
the factor 16 in feedback turns it into τ/2. Here τ=2⁻ᵗ. This explicitly
allows the ideal product R V′ not to be dyadic. -/
theorem rounded_basis_step
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    {R V V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hR : R ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e δ : ℝ}
    (hin : ‖V' - V‖ ≤ e) (hword : ‖cm W - R * V'‖ ≤ δ)
    (hsafe : e + δ ≤ 1 / 16) (coarse : Matrix (Fin s) (Fin s) ℂ)
    (hscreen : ‖coarse‖ ≤ 3 / 8) (hcopy : ‖coarse - blkD (R * V)‖ ≤ 1/64)
    (K P t : ℕ) (z : Grid (2 ^ K) L) (hδ : δ ≤ (1 / 2 : ℝ)^t / 32) :
    ‖blkD (R * V)‖ ≤ 1 / 2 ∧
    ‖cm (eval (stepBits k s (t+1)) (stepIters (t+1)) W
            (phaseQ (phaseBits s K (t+1)) K P z)).1.get -
        feedback (R * V) (gridPhase P z)‖ ≤ 16 * e + (1 / 2) ^ t := by
  have href : R * V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ := Submonoid.mul_mem _ hR hV
  have htrans := transform_error hR hin
  have hdiff : ‖cm W - R * V‖ ≤ e + δ := by
    have ht := norm_add_le (cm W - R * V') (R * V' - R * V)
    rw [sub_add_sub_cancel] at ht
    linarith
  have hd := coarse_pass hscreen hcopy
  have he := accepted_step W href hdiff hsafe hd K P (t+1) z
  refine ⟨hd, ?_⟩
  rw [pow_succ] at he
  linarith

/-- A non-circular bootstrap: only histories still inside the numerical
validity window need to obey the one-step inequality. If τ·16^(J+1) ≤ cap,
the error stays inside that window for the full J steps. -/
theorem accepted_path {J : ℕ} {τ cap : ℝ} (hτ : 0 ≤ τ)
    (hreserve : τ * 16 ^ (J+1) ≤ cap) (e : ℕ → ℝ) (h0 : e 0 ≤ τ)
    (hstep : ∀ j, j < J → e j ≤ cap → e (j+1) ≤ 16 * e j + τ) :
    ∀ j, j ≤ J → e j ≤ cap := by
  have hbound (j : ℕ) (hj : j ≤ J) : 2 * τ * 16 ^ j - τ ≤ cap := by
    have hp : (16 : ℝ)^j ≤ 16^J := pow_le_pow_right₀ (by norm_num) hj
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * τ)
    rw [pow_succ] at hreserve
    have hz : 0 ≤ τ * 16 ^ J := by positivity
    nlinarith
  have haux : ∀ j, j ≤ J → e j ≤ 2 * τ * 16 ^ j - τ := by
    intro j hj
    induction j with
    | zero => simp only [pow_zero, mul_one]; linarith
    | succ j ih =>
      have hj' : j < J := by omega
      have hh := ih hj'.le
      have hs := hstep j hj' (hh.trans (hbound j hj'.le))
      rw [pow_succ]
      linarith
  exact fun j hj => (haux j hj).trans (hbound j hj)

end LinearQuerySynthesis.RandomSubcubic.FeedbackM10b
