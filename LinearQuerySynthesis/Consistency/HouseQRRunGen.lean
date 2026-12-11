/-
* `refl_mul_self`, `refl_conjTranspose`, `refl_mem`: the exact reflection `refl w` is a Hermitian
  involution, hence unitary, for every `w` (also `w = 0`, where it is the identity).
* `runK`, `prodK`: the state after the first `k` steps and the product `H_0 ⋯ H_{k-1}` of the
  exact reflections about the stored vectors.
* `StepBound N t K`: single-step Householder elimination bound hypothesis with constant `K` (proved as `qrStep_bound48` / `qrStep_bound` in `HouseHH2e.lean`).
* `runK_inv`: the induction leading to Eq. (G.17) ("telescoping the first `k` step residuals costs at most
  `c_QR k N u`... each successive `M_QR` stays within `1/2` of a unitary").
* `qrRun_spec_of_step`, `qrRun_entry_bounds_of_step`, `qrRun_grid`: the conclusions of
  `qrRun_spec` / `qrRun_words` from `StepBound` with `c_QR = K`.
-/
import LinearQuerySynthesis.Consistency.HouseQRDefs

/-! # Proposition G.1: the induction over the pivots of the fixed-point QR, for any single-step constant -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

variable {N : ℕ}

/-! ### The exact reflection -/

section Refl

/-- The Gram matrix `w w†`. -/
theorem refl_gram_conjTranspose (w : Fin N → ℂ) :
    (Matrix.of fun i j => w i * star (w j))ᴴ = Matrix.of fun i j => w i * star (w j) := by
  ext i j
  simp [conjTranspose_apply, mul_comm]

theorem refl_gram_sq (w : Fin N → ℂ) :
    (Matrix.of fun i j => w i * star (w j)) * (Matrix.of fun i j => w i * star (w j)) =
      (((∑ i, ‖w i‖ ^ 2 : ℝ)) : ℂ) • Matrix.of fun i j => w i * star (w j) := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : star (w j) * w j = ((‖w j‖ : ℂ)) ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul']
  calc w i * star (w j) * (w j * star (w k)) = (star (w j) * w j) * (w i * star (w k)) := by ring
    _ = _ := by rw [h]

/-- `refl w` is Hermitian. -/
theorem refl_conjTranspose (w : Fin N → ℂ) : (refl w)ᴴ = refl w := by
  unfold refl
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, refl_gram_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]

/-- `refl w` is an involution (also for `w = 0`, where `2 / 0 = 0`). -/
theorem refl_mul_self (w : Fin N → ℂ) : refl w * refl w = 1 := by
  unfold refl
  set G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => w i * star (w j) with hG
  set s : ℝ := ∑ i, ‖w i‖ ^ 2 with hs
  have hGG : G * G = (s : ℂ) • G := refl_gram_sq w
  have key : ((1 : Matrix (Fin N) (Fin N) ℂ) - (((2 / s : ℝ)) : ℂ) • G) *
      (1 - (((2 / s : ℝ)) : ℂ) • G) =
      1 + ((((2 / s : ℝ)) : ℂ) * (((2 / s : ℝ)) : ℂ) * (s : ℂ) - 2 * (((2 / s : ℝ)) : ℂ)) • G := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, hGG, smul_smul, smul_smul]
    module
  rw [key]
  have hz : (((2 / s : ℝ)) : ℂ) * (((2 / s : ℝ)) : ℂ) * (s : ℂ) - 2 * (((2 / s : ℝ)) : ℂ) = 0 := by
    have : (2 / s) * (2 / s) * s - 2 * (2 / s) = (0 : ℝ) := by
      by_cases h0 : s = 0
      · simp [h0]
      · field_simp; ring
    exact_mod_cast this
  rw [hz, zero_smul, add_zero]

/-- `refl w` is unitary. -/
theorem refl_mem (w : Fin N → ℂ) : refl w ∈ unitaryGroup (Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, refl_conjTranspose, refl_mul_self]

end Refl

/-! ### The first `k` steps -/

section Run

theorem take_finRange_succ {k : ℕ} (hk : k < N) :
    (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [⟨k, hk⟩] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
  simp

theorem lt_of_mem_take_finRange {k : ℕ} {j : Fin N} (h : j ∈ (List.finRange N).take k) :
    (j : ℕ) < k := by
  rw [List.mem_take_iff_getElem] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp
  omega

/-- The state after the steps at the pivots `0, …, k-1`. -/
def runK (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) (k : ℕ) : QRState N :=
  ((List.finRange N).take k).foldl (qrStep t) ⟨M, 0⟩

/-- `H_0 ⋯ H_{k-1}`: the exact reflections about the first `k` stored vectors. -/
noncomputable def prodK (V : Matrix (Fin N) (Fin N) QC) (k : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  (((List.finRange N).take k).map fun j => refl fun i => QC.toC (V i j)).prod

theorem runK_zero (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : runK t M 0 = ⟨M, 0⟩ := by
  simp [runK]

theorem runK_succ (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) {k : ℕ} (hk : k < N) :
    runK t M (k + 1) = qrStep t (runK t M k) ⟨k, hk⟩ := by
  rw [runK, take_finRange_succ hk, List.foldl_append]
  rfl

theorem take_finRange_self : (List.finRange N).take N = List.finRange N := by
  simp

theorem runK_N (t : ℕ) (M : Matrix (Fin N) (Fin N) QC) : runK t M N = qrRun t M := by
  rw [runK, take_finRange_self]
  rfl

theorem prodK_zero (V : Matrix (Fin N) (Fin N) QC) : prodK V 0 = 1 := by
  simp [prodK]

theorem prodK_succ (V : Matrix (Fin N) (Fin N) QC) {k : ℕ} (hk : k < N) :
    prodK V (k + 1) = prodK V k * refl fun i => QC.toC (V i ⟨k, hk⟩) := by
  rw [prodK, take_finRange_succ hk, List.map_append, List.prod_append]
  simp [prodK]

theorem prodK_N (V : Matrix (Fin N) (Fin N) QC) : prodK V N = qH V := by
  rw [prodK, take_finRange_self]
  rfl

theorem prodK_congr {V V' : Matrix (Fin N) (Fin N) QC} {k : ℕ}
    (h : ∀ (i c : Fin N), (c : ℕ) < k → V i c = V' i c) : prodK V k = prodK V' k := by
  unfold prodK
  congr 1
  refine List.map_congr_left fun j hj => ?_
  have hjk := lt_of_mem_take_finRange hj
  congr 1
  funext i
  rw [h i j hjk]

theorem prodK_mem (V : Matrix (Fin N) (Fin N) QC) (k : ℕ) :
    prodK V k ∈ unitaryGroup (Fin N) ℂ := by
  unfold prodK
  refine Submonoid.list_prod_mem _ fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  exact refl_mem _

end Run

/-! ### Structural facts about one step -/

section Struct

variable (t : ℕ) (st : QRState N) (j : Fin N)

theorem qrStep_V_ne (i b : Fin N) (hb : b ≠ j) : (qrStep t st j).V i b = st.V i b := by
  unfold qrStep
  dsimp only
  split_ifs <;> simp [hb]

theorem qrStep_M_lt (i b : Fin N) (hb : b < j) : (qrStep t st j).M i b = st.M i b := by
  unfold qrStep
  dsimp only
  split_ifs <;> simp [hb]

/-- Either the step is the identity (a zero stored vector), or it clears the pivot column below the
pivot. -/
theorem qrStep_cases : qrStep t st j = st ∨ ∀ i : Fin N, j < i → (qrStep t st j).M i j = 0 := by
  unfold qrStep
  dsimp only
  split_ifs with h
  · exact Or.inl rfl
  · refine Or.inr fun i hi => ?_
    simp [hi, (ne_of_lt hi).symm]

end Struct

/-! ### The dyadic grid -/

section Grid

/-- A Gaussian rational on the grid of spacing `2^{-t}`. -/
def OnGrid (t : ℕ) (q : QC) : Prop := ∃ a b : ℤ, q.re = a / 2 ^ t ∧ q.im = b / 2 ^ t

theorem onGrid_zero (t : ℕ) : OnGrid t 0 := ⟨0, 0, by simp, by simp⟩

theorem OnGrid.add {t : ℕ} {p q : QC} (hp : OnGrid t p) (hq : OnGrid t q) : OnGrid t (p + q) := by
  obtain ⟨a, b, ha, hb⟩ := hp
  obtain ⟨c, d, hc, hd⟩ := hq
  refine ⟨a + c, b + d, ?_, ?_⟩
  · simp only [QC.add_re, ha, hc]; push_cast; ring
  · simp only [QC.add_im, hb, hd]; push_cast; ring

theorem OnGrid.neg {t : ℕ} {p : QC} (hp : OnGrid t p) : OnGrid t (-p) := by
  obtain ⟨a, b, ha, hb⟩ := hp
  refine ⟨-a, -b, ?_, ?_⟩
  · simp only [QC.neg_re, ha]; push_cast; ring
  · simp only [QC.neg_im, hb]; push_cast; ring

theorem OnGrid.sub {t : ℕ} {p q : QC} (hp : OnGrid t p) (hq : OnGrid t q) : OnGrid t (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem onGrid_rndC (t : ℕ) (q : QC) : OnGrid t (rndC t q) :=
  ⟨⌊q.re * 2 ^ t⌋, ⌊q.im * 2 ^ t⌋, rfl, rfl⟩

theorem onGrid_ite {t : ℕ} {c : Prop} [Decidable c] {p q : QC} (hp : OnGrid t p)
    (hq : OnGrid t q) : OnGrid t (if c then p else q) := by
  split_ifs
  · exact hp
  · exact hq

/-- Every entry of the matrix and of the stored vectors is on the grid. -/
def StGrid (t : ℕ) (st : QRState N) : Prop :=
  (∀ i b, OnGrid t (st.M i b)) ∧ ∀ i b, OnGrid t (st.V i b)

theorem stGrid_qrStep {t : ℕ} {st : QRState N} (h : StGrid t st) (j : Fin N) :
    StGrid t (qrStep t st j) := by
  obtain ⟨hM, hV⟩ := h
  unfold qrStep
  dsimp only
  split_ifs
  · exact ⟨hM, hV⟩
  · refine ⟨fun i b => ?_, fun i b => ?_⟩
    · dsimp only
      exact onGrid_ite (hM i b) (onGrid_ite (onGrid_ite (onGrid_rndC _ _).neg
        (onGrid_ite (onGrid_zero t) (hM i b))) ((hM i b).sub (onGrid_rndC _ _)))
    · dsimp only
      exact onGrid_ite (onGrid_ite ((onGrid_ite (hM i j) (onGrid_zero t)).add (onGrid_rndC _ _))
        (onGrid_ite (hM i j) (onGrid_zero t))) (hV i b)

theorem stGrid_foldl {t : ℕ} (l : List (Fin N)) {st : QRState N} (h : StGrid t st) :
    StGrid t (l.foldl (qrStep t) st) := by
  induction l generalizing st with
  | nil => exact h
  | cons a l ih => exact ih (stGrid_qrStep h a)

/-- **The grid clause of `qrRun_words`** (no accuracy hypothesis needed). -/
theorem qrRun_grid {t : ℕ} (M : Matrix (Fin N) (Fin N) QC)
    (hgrid : ∀ i j, ∃ a b : ℤ, (M i j).re = a / 2 ^ t ∧ (M i j).im = b / 2 ^ t) (i j : Fin N) :
    (∃ a b : ℤ, ((qrRun t M).V i j).re = a / 2 ^ t ∧ ((qrRun t M).V i j).im = b / 2 ^ t) ∧
      ∃ a b : ℤ, ((qrRun t M).M i j).re = a / 2 ^ t ∧ ((qrRun t M).M i j).im = b / 2 ^ t := by
  have h := stGrid_foldl (t := t) (List.finRange N) (st := ⟨M, 0⟩)
    ⟨hgrid, fun _ _ => onGrid_zero t⟩
  exact ⟨h.2 i j, h.1 i j⟩

end Grid

/-! ### The induction over the pivots -/

section Induction

/-- **Single-step elimination bound with constant `K`** (`StepBound`): one elimination step at pivot `j`
applied to a matrix within `1/2` of a unitary whose columns before `j` are already reduced stores a
vector with `1/16 ≤ ‖v_*‖² ≤ 16`, and its result is within `K N u` of the exact reflection about
the stored vector applied to the matrix (Appendix G.1, preceding Eq. (G.16), "the operator error of a whole elimination
step [is] `O(N u)`"). -/
def StepBound (N t : ℕ) (K : ℝ) : Prop :=
  ∀ (st : QRState N) (j : Fin N) (W : Matrix (Fin N) (Fin N) ℂ), W ∈ unitaryGroup (Fin N) ℂ →
    ‖cm st.M - W‖ ≤ 1 / 2 → (∀ i k : Fin N, k < j → k < i → st.M i k = 0) →
    (1 / 16 ≤ ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrStep t st j).V i j)‖ ^ 2 ≤ 16) ∧
      ‖cm (qrStep t st j).M - refl (fun i => QC.toC ((qrStep t st j).V i j)) * cm st.M‖ ≤
        K * N * (1 / 2 : ℝ) ^ t

/-- Monotonicity of `StepBound` in the constant `K` (bridging `48` from `qrStep_bound48` to `2^10`). -/
theorem StepBound.mono {t : ℕ} {K K' : ℝ} (h : StepBound N t K) (hKK : K ≤ K') :
    StepBound N t K' := fun st j W hW hM htri => by
  obtain ⟨hv, hE⟩ := h st j W hW hM htri
  refine ⟨hv, hE.trans ?_⟩
  gcongr

/-- **The induction leading to Eq. (G.17)**: after `k ≤ N` steps the first `k` columns are reduced, the
stored vectors obey `1/16 ≤ ‖v_*‖² ≤ 16`, the later stored columns are still zero, and
`‖H_0 ⋯ H_{k-1} M_k - M_0‖ ≤ k K N u` (so every intermediate matrix stays within `1/2` of a
unitary). -/
theorem runK_inv {t : ℕ} {K : ℝ} (hK0 : 0 ≤ K) (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) (k : ℕ) (hk : k ≤ N) :
    (∀ i c : Fin N, (c : ℕ) < k → c < i → (runK t M k).M i c = 0) ∧
      (∀ i c : Fin N, k ≤ (c : ℕ) → (runK t M k).V i c = 0) ∧
      (∀ c : Fin N, (c : ℕ) < k → 1 / 16 ≤ ∑ i, ‖QC.toC ((runK t M k).V i c)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((runK t M k).V i c)‖ ^ 2 ≤ 16) ∧
      ‖prodK (runK t M k).V k * cm (runK t M k).M - cm M‖ ≤
        k * (K * N * (1 / 2 : ℝ) ^ t) := by
  have hu : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ t := by positivity
  have hKNu : 0 ≤ K * N * (1 / 2 : ℝ) ^ t := by positivity
  induction k with
  | zero =>
    refine ⟨fun i c hc => absurd hc (Nat.not_lt_zero _), fun i c _ => ?_,
      fun c hc => absurd hc (Nat.not_lt_zero _), ?_⟩
    · simp [runK_zero]
    · simp [runK_zero, prodK_zero]
  | succ k ih =>
    have hkN : k < N := hk
    obtain ⟨h1, h2, h3, h4⟩ := ih hkN.le
    rw [runK_succ t M hkN]
    -- abbreviations
    obtain ⟨st, hst⟩ : ∃ st, st = runK t M k := ⟨_, rfl⟩
    rw [← hst] at h1 h2 h3 h4 ⊢
    obtain ⟨j, hj⟩ : ∃ j : Fin N, j = ⟨k, hkN⟩ := ⟨_, rfl⟩
    rw [← hj]
    have hjk : (j : ℕ) = k := by rw [hj]
    have hP := prodK_mem st.V k
    set P := prodK st.V k with hPdef
    have hPPh : P * Pᴴ = 1 := by simpa [star_eq_conjTranspose] using hP.2
    have hPhP : Pᴴ * P = 1 := by simpa [star_eq_conjTranspose] using hP.1
    have hUUh : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using hU.2
    have hW : Pᴴ * U ∈ unitaryGroup (Fin N) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U, hUUh,
        Matrix.one_mul, hPhP]
    -- the current matrix is within `1/2` of the unitary `P† U`
    have hkK : (k : ℝ) * (K * N * (1 / 2 : ℝ) ^ t) ≤ 1 / 4 := by
      have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN.le
      calc (k : ℝ) * (K * N * (1 / 2 : ℝ) ^ t) ≤ N * (K * N * (1 / 2 : ℝ) ^ t) :=
            mul_le_mul_of_nonneg_right hkN' hKNu
        _ = K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t := by ring
        _ ≤ 1 / 4 := hK
    have hdist : ‖cm st.M - Pᴴ * U‖ ≤ 1 / 2 := by
      have e : P * (cm st.M - Pᴴ * U) = P * cm st.M - U := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc, hPPh, Matrix.one_mul]
      rw [← norm_unitary_mul hP, e]
      calc ‖P * cm st.M - U‖ ≤ ‖P * cm st.M - cm M‖ + ‖cm M - U‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ k * (K * N * (1 / 2 : ℝ) ^ t) + δ := add_le_add h4 hδ
        _ ≤ 1 / 2 := by linarith
    have htri : ∀ i c : Fin N, c < j → c < i → st.M i c = 0 := fun i c hc hci =>
      h1 i c (by rw [← hjk]; exact hc) hci
    obtain ⟨hv, hE⟩ := hstep st j _ hW hdist htri
    -- the step took the update branch, so the pivot column is cleared below the pivot
    have hcol : ∀ i : Fin N, j < i → (qrStep t st j).M i j = 0 := by
      rcases qrStep_cases t st j with h | h
      · exfalso
        rw [h] at hv
        have hVj : ∀ i, st.V i j = 0 := fun i => h2 i j hjk.ge
        have h0 : ∑ i, ‖QC.toC (st.V i j)‖ ^ 2 = 0 := by
          simp [hVj, QC.toC_zero]
        linarith [hv.1]
      · exact h
    refine ⟨fun i c hc hci => ?_, fun i c hc => ?_, fun c hc => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
      · rw [qrStep_M_lt t st j i c (by rw [Fin.lt_def, hjk]; exact hc')]
        exact h1 i c hc' hci
      · have hcj : c = j := Fin.ext (by rw [hc', hjk])
        subst hcj
        exact hcol i hci
    · rw [qrStep_V_ne t st j i c (fun h => by rw [h, hjk] at hc; omega)]
      exact h2 i c (by omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc' | hc'
      · have hcj : c ≠ j := fun h => by rw [h, hjk] at hc'; omega
        simp only [qrStep_V_ne t st j _ c hcj]
        exact h3 c hc'
      · have hcj : c = j := Fin.ext (by rw [hc', hjk])
        subst hcj
        exact hv
    · have hpk : prodK (qrStep t st j).V k = P :=
        prodK_congr fun i c hc => qrStep_V_ne t st j i c (fun h => by rw [h, hjk] at hc; omega)
      have hjj : (⟨k, hkN⟩ : Fin N) = j := hj.symm
      rw [prodK_succ _ hkN, hpk, hjj]
      set H := refl fun i => QC.toC ((qrStep t st j).V i j) with hH
      have hHH : H * H = 1 := refl_mul_self _
      have hPH : P * H ∈ unitaryGroup (Fin N) ℂ := Submonoid.mul_mem _ hP (refl_mem _)
      have e : P * H * cm (qrStep t st j).M - cm M =
          (P * cm st.M - cm M) + P * H * (cm (qrStep t st j).M - H * cm st.M) := by
        rw [Matrix.mul_sub, ← Matrix.mul_assoc (P * H) H, Matrix.mul_assoc P H H, hHH,
          Matrix.mul_one]
        abel
      rw [e]
      calc ‖(P * cm st.M - cm M) + P * H * (cm (qrStep t st j).M - H * cm st.M)‖
          ≤ ‖P * cm st.M - cm M‖ + ‖P * H * (cm (qrStep t st j).M - H * cm st.M)‖ :=
            norm_add_le _ _
        _ = ‖P * cm st.M - cm M‖ + ‖cm (qrStep t st j).M - H * cm st.M‖ := by
            rw [norm_unitary_mul hPH]
        _ ≤ k * (K * N * (1 / 2 : ℝ) ^ t) + K * N * (1 / 2 : ℝ) ^ t := add_le_add h4 hE
        _ = ((k + 1 : ℕ) : ℝ) * (K * N * (1 / 2 : ℝ) ^ t) := by push_cast; ring

/-- **`qrRun_spec` from the single-step bound** (Eq. (G.17) `eq:houseQRerror`), with
`c_QR = K`: the stored `R` is upper triangular, every stored vector obeys `1/16 ≤ ‖v_*‖² ≤ 16`, and
`‖Q_H R - U‖ ≤ δ + K N² u`. -/
theorem qrRun_spec_of_step {t : ℕ} {K : ℝ} (hK0 : 0 ≤ K) (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) :
    (cm (qrRun t M).M).BlockTriangular id ∧
      (∀ j : Fin N, 1 / 16 ≤ ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ∧
        ∑ i, ‖QC.toC ((qrRun t M).V i j)‖ ^ 2 ≤ 16) ∧
      ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖ ≤ δ + K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t := by
  obtain ⟨h1, -, h3, h4⟩ := runK_inv hK0 hstep M hU hδ hδ4 hK N le_rfl
  rw [runK_N] at h1 h3 h4
  rw [prodK_N] at h4
  refine ⟨fun i c hci => ?_, fun c => h3 c c.2, ?_⟩
  · simp [h1 i c c.2 hci, QC.toC_zero]
  · calc ‖qH (qrRun t M).V * cm (qrRun t M).M - U‖
        ≤ ‖qH (qrRun t M).V * cm (qrRun t M).M - cm M‖ + ‖cm M - U‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ N * (K * N * (1 / 2 : ℝ) ^ t) + δ := add_le_add h4 hδ
      _ = δ + K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t := by ring

/-- **The bound clauses of `qrRun_words` from the single-step bound**: stored vector entries at most
`4` and entries of the stored `R` at most `2` (indeed `3/2`). -/
theorem qrRun_entry_bounds_of_step {t : ℕ} {K : ℝ} (hK0 : 0 ≤ K) (hstep : StepBound N t K)
    (M : Matrix (Fin N) (Fin N) QC) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖cm M - U‖ ≤ δ) (hδ4 : δ ≤ 1 / 4)
    (hK : K * (N : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4) (i j : Fin N) :
    ‖QC.toC ((qrRun t M).V i j)‖ ≤ 4 ∧ ‖QC.toC ((qrRun t M).M i j)‖ ≤ 2 := by
  obtain ⟨-, hv, herr⟩ := qrRun_spec_of_step hK0 hstep M hU hδ hδ4 hK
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

end Induction

end Householder

end LinearQuerySynthesis
