/-
Defines the larger-fraction row selection `lfRows` and proves `lfRows_spec` following
`Exec.onePassRows_spec` with the constants of H.2 (selection copy `(255/256) round(V'_{:,S})` with
`⌈log₂ d⌉ + 11` fractional bits, scan of the first `16 s` rows, Gram bound `497/2048`, input error
`1/1024`).
-/
import LinearQuerySynthesis.Consistency.LargeFractionScan

/-! # Appendix H.2: the row choice of the larger-fraction scan and the stage dimensions -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open LargeFraction OnePass

section Selector

/-! ### The row choice of a supplied matrix (Appendix H.2, in particular Eq. (H.19) and the discussion that follows) -/

variable {k s : ℕ}

/-- Fractional bits of the coarse selection copy, `⌈log₂ d⌉ + 11` (Appendix H.2, before Eq. (H.12)). -/
def lfSelBits (d : ℕ) : ℕ := Nat.clog 2 d + 11

/-- The coarse selection copy `(255/256) round(V'_{:,S})` (Appendix H.2, before Eq. (H.12)). -/
def lfCopy (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) : Matrix (Fin k ⊕ Fin s) (Fin s) QC :=
  QC.ofQ (255 / 256) • rndM (lfSelBits (k + s)) (V'.submatrix id Sum.inr)

/-- **The larger-fraction row choice**: the first `s` rows accepted by the scan of the first
`m₀ = 16s` rows of the selection copy ("It suffices to inspect the first `m₀ = 16s ≤ d` rows"),
at the unchanged mesh `2^{-⌈log₂(2^14 d s)⌉}`. -/
def lfRows (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) : List (Fin k ⊕ Fin s) :=
  (lfScan (onePassMeshBits (k + s) s) (lfCopy V') ((allRows k s).take (16 * s))).acc.take s

/-- The row permutation: the chosen rows go to the last `s` indices. -/
def lfPerm (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) : Equiv.Perm (Fin k ⊕ Fin s) :=
  permOfList (lfRows V')

/-- `x ≤ 0.4931` when `x² ≤ 497/2048`. -/
theorem lf_sqrt_bound {x : ℝ} (hx : x ^ 2 ≤ 497 / 2048) : x < 4931 / 10000 := by
  by_contra h
  have h' := not_lt.1 h
  nlinarith

/-- **Appendix H.2, executable form, under the manuscript's column hypothesis** (through Eq. (H.19):
"we can eliminate `s = ⌊d/16⌋` coordinates while retaining the same contraction criterion … In this
variant require `‖Y' - Y‖ ≤ 1/1024` … `‖Y_𝓘‖ ≤ (256/255)√(31/128 + 1/2048) + 1/512 < 0.497`"). For
`d = k + s`, `1 ≤ s`, `16 s ≤ d`, columns `Y` (`d × s`) with `‖Y‖ ≤ 1` and a supplied `V'` whose last
`s` columns `Y' = V'_{:,S}` satisfy `‖Y' - Y‖ ≤ e ≤ 1/1024`, the choice is a duplicate-free list of `s`
rows on which `Y` has norm below `0.497`. Only the selected columns are assumed close, as in the opening assumptions of Appendix H.2:
the scan reads only the selection copy `(255/256) round(V'_{:,S})`. `lfRows_spec` (whole-matrix closeness) is the case `Y = U_{:,S}`. -/
theorem lfRows_spec_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {e : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    (lfRows V').Nodup ∧ (lfRows V').length = s ∧
      ‖restrictRows Y (lfRows V').toFinset‖ < 497 / 1000 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have hsd : (s : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast (show s ≤ k + s by omega)
  -- the supplied columns
  set Y' := (cm V').submatrix id Sum.inr with hY'def
  -- the rounded copy, `‖Y₀ - Y'‖ ≤ 1/1024`
  set Y0 := cm (rndM (lfSelBits (k + s)) (V'.submatrix id Sum.inr)) with hY0def
  have hY0 : ‖Y0 - Y'‖ ≤ 1 / 1024 := by
    have h1 := rndM_err (lfSelBits (k + s)) (V'.submatrix id Sum.inr)
    rw [cm_submatrix] at h1
    have hcard : (Fintype.card (Fin k ⊕ Fin s) : ℝ) + Fintype.card (Fin s) =
        ((k + s : ℕ) : ℝ) + s := by simp
    rw [hcard] at h1
    refine h1.trans ?_
    have hpow : ((k + s : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (k + s) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two (k + s)
    have hh : (1 / 2 : ℝ) ^ Nat.clog 2 (k + s) ≤ 1 / ((k + s : ℕ) : ℝ) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le hd0 hpow
    have hh0 : (0 : ℝ) ≤ (1 / 2) ^ Nat.clog 2 (k + s) := by positivity
    have h2 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s) ≤
        (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) :=
      mul_le_mul (by linarith) hh hh0 (by positivity)
    have h3 : (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) = 2 := by
      field_simp
    have e1 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ lfSelBits (k + s) =
        ((((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s)) * (1 / 2048) := by
      rw [lfSelBits, pow_add]; ring
    rw [e1]
    linarith
  -- the selection copy is a contraction: `(255/256)(1 + 1/1024 + 1/1024) < 1`
  have hXc : cm (lfCopy V') = ((255 / 256 : ℚ) : ℂ) • Y0 := by
    rw [lfCopy, cm_smul_QC, QC.toC_ofQ]
  have hY0n : ‖Y0‖ ≤ 1 + 1 / 1024 + 1 / 1024 := by
    have e : Y0 = Y + (Y' - Y) + (Y0 - Y') := by abel
    rw [e]
    calc ‖Y + (Y' - Y) + (Y0 - Y')‖ ≤ ‖Y‖ + ‖Y' - Y‖ + ‖Y0 - Y'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + 1 / 1024 + 1 / 1024 := by linarith
  have hX : ‖cm (lfCopy V')‖ ≤ 1 := by
    rw [hXc, norm_smul, norm_ratC]
    have : |((255 / 256 : ℚ) : ℝ)| = 255 / 256 := by norm_num
    rw [this]
    nlinarith [norm_nonneg Y0]
  -- the scanned rows and the mesh
  set b := onePassMeshBits (k + s) s with hbdef
  set rows := (allRows k s).take (16 * s) with hrowsdef
  have hrlen : rows.length = 16 * s := by
    rw [hrowsdef, List.length_take]
    have : (allRows k s).length = k + s := by simp [allRows]
    rw [this]; omega
  have hrnd : rows.Nodup := nodup_allRows.sublist (List.take_sublist _ _)
  have hmesh : 8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048 := by
    have h16' : 16 * (s : ℝ) ≤ ((k + s : ℕ) : ℝ) := by exact_mod_cast h16
    have hpowb : ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) ≤ 2 ^ b := by
      exact_mod_cast Nat.le_pow_clog one_lt_two _
    have hpos : (0 : ℝ) < ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < 2 ^ 14 * (k + s) * s by positivity)
    have hhb : (1 / 2 : ℝ) ^ b ≤ 1 / ((2 ^ 14 * (k + s) * s : ℕ) : ℝ) := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le hpos hpowb
    have hb0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
    have hc : (0 : ℝ) ≤ 8 * ((k + s : ℕ) : ℝ) * s := by positivity
    calc 8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ b ≤
          8 * ((k + s : ℕ) : ℝ) * s * (1 / 2 : ℝ) ^ b := by
          have : 8 * (16 * (s : ℝ)) * s ≤ 8 * ((k + s : ℕ) : ℝ) * s := by nlinarith
          exact mul_le_mul_of_nonneg_right this hb0
      _ ≤ 8 * ((k + s : ℕ) : ℝ) * s * (1 / ((2 ^ 14 * (k + s) * s : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hhb hc
      _ = 1 / 2048 := by
          have hne : ((k + s : ℕ) : ℝ) ≠ 0 := hd0.ne'
          have hsne : (s : ℝ) ≠ 0 := hs0.ne'
          push_cast at hne ⊢
          field_simp
          ring
  obtain ⟨hsub, hcount, hgram⟩ := lfScan_spec hX hrnd hrlen hmesh
  set acc := (lfScan b (lfCopy V') rows).acc with haccdef
  have hrows : lfRows V' = acc.take s := rfl
  have hacc : s ≤ acc.length := by
    have : (s : ℝ) ≤ acc.length := by nlinarith
    exact_mod_cast this
  have hInd : (acc.take s).Nodup := (hrnd.sublist hsub).sublist (List.take_sublist s acc)
  have hIlen : (acc.take s).length = s := by rw [List.length_take]; omega
  have hIsub : (acc.take s).toFinset ⊆ acc.toFinset := fun x hx =>
    List.mem_toFinset.2 ((List.take_sublist s acc).subset (List.mem_toFinset.1 hx))
  rw [hrows]
  refine ⟨hInd, hIlen, ?_⟩
  set I := (acc.take s).toFinset with hIdef
  -- the chosen rows of the selection copy
  have hGI := (rowGram_mono (cm (lfCopy V')) hIsub).trans hgram
  have hXI : ‖restrictRows (cm (lfCopy V')) I‖ ^ 2 ≤ 497 / 2048 := by
    rw [← norm_conjTranspose_mul_self', restrictRows_gram]
    exact norm_le_of_nonneg_of_le (rowGram_nonneg _ _) (by norm_num) hGI
  have hxb := lf_sqrt_bound hXI
  -- transfer to the exact columns
  have hsplit : restrictRows Y I =
      restrictRows (Y - Y0) I + ((256 / 255 : ℚ) : ℂ) • restrictRows (cm (lfCopy V')) I := by
    rw [hXc]
    ext a c
    simp only [restrictRows, Matrix.submatrix_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, id]
    push_cast; ring
  have hR1 : ‖restrictRows (Y - Y0) I‖ ≤ e + 1 / 1024 := by
    refine (norm_submatrix_le _ Subtype.val_injective Function.injective_id).trans ?_
    have e1 : Y - Y0 = -(Y' - Y) - (Y0 - Y') := by abel
    rw [e1]
    calc ‖-(Y' - Y) - (Y0 - Y')‖ ≤ ‖-(Y' - Y)‖ + ‖Y0 - Y'‖ := norm_sub_le _ _
      _ = ‖Y' - Y‖ + ‖Y0 - Y'‖ := by rw [norm_neg]
      _ ≤ e + 1 / 1024 := add_le_add hYe hY0
  rw [hsplit]
  calc ‖restrictRows (Y - Y0) I + ((256 / 255 : ℚ) : ℂ) • restrictRows (cm (lfCopy V')) I‖
      ≤ ‖restrictRows (Y - Y0) I‖ +
          ‖((256 / 255 : ℚ) : ℂ) • restrictRows (cm (lfCopy V')) I‖ :=
        norm_add_le _ _
    _ = ‖restrictRows (Y - Y0) I‖ + 256 / 255 * ‖restrictRows (cm (lfCopy V')) I‖ := by
        rw [norm_smul, norm_ratC]; norm_num
    _ < 497 / 1000 := by linarith

/-- **Appendix H.2, column hypothesis, for every `s`** (`lfRows_spec_cols` without `1 ≤ s`: at
`s = 0` the choice is the empty list and the restriction has no columns). -/
theorem lfRows_spec_cols_strong (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (h16 : 16 * s ≤ k + s) {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {e : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    (lfRows V').Nodup ∧ (lfRows V').length = s ∧
      ‖restrictRows Y (lfRows V').toFinset‖ < 497 / 1000 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · have hnil : lfRows V' = [] := by simp [lfRows]
    have h0 : restrictRows Y (lfRows V').toFinset = 0 := Matrix.ext fun _ j => j.elim0
    refine ⟨by simp [hnil], by simp [hnil], ?_⟩
    rw [h0, norm_zero]
    norm_num
  · exact lfRows_spec_cols V' hs h16 hY hYe he1

/-- **Appendix H.2, executable form** (through Eq. (H.19): "we can eliminate `s = ⌊d/16⌋` coordinates
while retaining the same contraction criterion … In this variant require `‖Y' - Y‖ ≤ 1/1024` …
`‖Y_𝓘‖ ≤ (256/255)√(31/128 + 1/2048) + 1/512 < 0.497`").  For `d = k + s`, `1 ≤ s`, `16 s ≤ d`,
a contraction `U` and a supplied `V'` with `‖V' - U‖ ≤ e ≤ 1/1024`, the choice is a duplicate-free
list of `s` rows on which the exact columns `U_{:,S}` have norm below `0.497`.

Hypotheses: those of `onePassRows_spec` with `64 s ≤ d` replaced by the manuscript's `16 s ≤ d`
and `1/16` by the manuscript's `1/1024`. Derived from `lfRows_spec_cols` (the manuscript's column
hypothesis), which whole-matrix closeness implies. -/
theorem lfRows_spec (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    (lfRows V').Nodup ∧ (lfRows V').length = s ∧
      ‖restrictRows (U.submatrix id Sum.inr) (lfRows V').toFinset‖ < 497 / 1000 := by
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
        (cm V' - U).submatrix id Sum.inr := by ext a c; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  exact lfRows_spec_cols V' hs1 h16 hY hYe he1

/-- **The larger-fraction permutation** with `s = ⌊d/16⌋` (`d ≥ 256`, the terminal cutoff):
`‖D(P_π⁻¹ U)‖ < 0.497 < 1/2` for `π = lfPerm V'`. -/
theorem lfPerm_spec (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 16) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 := by
  obtain ⟨hnd, hlen, hnorm⟩ := lfRows_spec V' (by omega) (by omega) hU hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

/-- Appendix H.2, final paragraph: "keeping `s = ⌊d/128⌋` with this second test requires inspecting only the first
`16s` rows". -/
theorem lfPerm_spec_128 (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 := by
  obtain ⟨hnd, hlen, hnorm⟩ := lfRows_spec V' (by omega) (by omega) hU hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

/-- **The larger-fraction permutation under the manuscript's column hypothesis** (Appendix H.2, before Eq. (H.12)): `lfPerm_spec` with `‖V' - U‖ ≤ e` weakened to closeness of the last
`s` columns, `‖V'_{:,S} - U_{:,S}‖ ≤ e`, and without `256 ≤ k + s` (used there only for `1 ≤ s`). -/
theorem lfPerm_spec_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hs : s = (k + s) / 16) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e)
    (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 := by
  obtain ⟨hnd, hlen, hnorm⟩ := lfRows_spec_cols_strong V' (by omega)
    ((norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

/-- The final paragraph of Appendix H.2 under the column hypothesis: `lfPerm_spec_128` with closeness of the last `s` columns
only, and without `256 ≤ k + s`. -/
theorem lfPerm_spec_128_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e)
    (he1 : e ≤ 1 / 1024) :
    ‖blkD (permMat (lfPerm V')⁻¹ * U)‖ < 497 / 1000 := by
  obtain ⟨hnd, hlen, hnorm⟩ := lfRows_spec_cols_strong V' (by omega)
    ((norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) hUe he1
  exact (blkD_permOfList_le U hnd hlen).trans_lt hnorm

end Selector

section Stages

/-- The dimension after `j` stages that each eliminate `⌊d/c⌋` coordinates. -/
def stageDim (c N : ℕ) : ℕ → ℕ
  | 0 => N
  | j + 1 => stageDim c N j - stageDim c N j / c

/-- One stage: `(1 - 1/c) D ≤ D - ⌊D/c⌋ ≤ (1 - 1/c) D + 1`. -/
theorem stage_step (c D : ℕ) (hc : 1 ≤ c) :
    (1 - 1 / (c : ℝ)) * D ≤ ((D - D / c : ℕ) : ℝ) ∧
      ((D - D / c : ℕ) : ℝ) ≤ (1 - 1 / (c : ℝ)) * D + 1 := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Nat.cast_sub (Nat.div_le_self D c)]
  have hdm : (D : ℝ) = c * ((D / c : ℕ) : ℝ) + ((D % c : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod D c).symm
  have hmod : ((D % c : ℕ) : ℝ) < c := by exact_mod_cast Nat.mod_lt D (by omega)
  have hmod0 : (0 : ℝ) ≤ ((D % c : ℕ) : ℝ) := Nat.cast_nonneg _
  have hq : (1 - 1 / (c : ℝ)) * D = D - ((D / c : ℕ) : ℝ) - ((D % c : ℕ) : ℝ) / c := by
    rw [hdm]; field_simp; ring
  have hr : ((D % c : ℕ) : ℝ) / c ≤ 1 := by rw [div_le_one hc0]; exact hmod.le
  have hr0 : 0 ≤ ((D % c : ℕ) : ℝ) / c := by positivity
  constructor <;> linarith

/-- **Appendix H.2, final paragraph: "the depth-`j` dimension with denominator `k` lies between `(1 - 1/k)^j N` and
`(1 - 1/k)^j N + k`"**, which gives the leading stage count `ln N / ln(16/15)` for `k = 16`
against `ln N / ln(128/127)` for `k = 128`, up to a bounded additive term. -/
theorem stageDim_bounds (c N j : ℕ) (hc : 1 ≤ c) :
    (1 - 1 / (c : ℝ)) ^ j * N ≤ stageDim c N j ∧
      (stageDim c N j : ℝ) ≤ (1 - 1 / (c : ℝ)) ^ j * N + c := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hq0 : 0 ≤ 1 - 1 / (c : ℝ) := by
    rw [sub_nonneg, div_le_one hc0]; exact_mod_cast hc
  induction j with
  | zero => simp only [stageDim, pow_zero, one_mul]; exact ⟨le_rfl, by linarith⟩
  | succ j ih =>
    obtain ⟨ihl, ihu⟩ := ih
    obtain ⟨sl, su⟩ := stage_step c (stageDim c N j) hc
    simp only [stageDim]
    constructor
    · calc (1 - 1 / (c : ℝ)) ^ (j + 1) * N = (1 - 1 / (c : ℝ)) * ((1 - 1 / (c : ℝ)) ^ j * N) := by
            ring
        _ ≤ (1 - 1 / (c : ℝ)) * stageDim c N j := mul_le_mul_of_nonneg_left ihl hq0
        _ ≤ _ := sl
    · calc _ ≤ (1 - 1 / (c : ℝ)) * stageDim c N j + 1 := su
        _ ≤ (1 - 1 / (c : ℝ)) * ((1 - 1 / (c : ℝ)) ^ j * N + c) + 1 := by gcongr
        _ = (1 - 1 / (c : ℝ)) ^ (j + 1) * N + c := by
          have hcc : (1 - 1 / (c : ℝ)) * c = c - 1 := by
            rw [sub_mul, one_div, inv_mul_cancel₀ hc0.ne', one_mul]
          rw [pow_succ]; linear_combination hcc

end Stages

end Exec

end LinearQuerySynthesis
