/-
Route. No P1 statement is used.
* The numerators `RrT`, `RiT` of `15 R` are exact at every prefix (`rnum_stAt`): every stored
  entry lies on the grid `2^{-b} ℤ[i]` after a step (Hermitian rounding and the shift), and
  `15 R₀ = 128 I`.
* With `R ≻ 0` (`lfScan_potential`) the numerator matrix of `15 R` is positive definite, so
  `l̃ = r̃ (15·2^b R) r̃† ≥ 0` for every integer row `r̃` (`lN_nonneg_of_pd`). Hence
  `D = 120·2^{b+2c} + σ̂ l̃ ≥ 2^{b+2c}`: on rejection `σ̂ = 1` and `l̃ ≥ 0`; on acceptance
  `σ̂ = -7` and `x₁ ≥ 0` gives `8 l̃ < 135·2^{b+2c}`.
* `|15·2^b R_{aj}| ≤ 15·2^b Tr R ≤ 15·2^{b+14} s` (`lfScan_rtr_le`, `c Tr R ≤ m₀`, after Eq. (H.18)),
  `0 ⪯ G ⪯ I` (`lfScan_G`, before Eq. (H.13)), and the copy has norm at most `1` (the steps of
  `Exec.lfRows_spec`, Appendix H.2, before Eq. (H.12)).
* `lfSel_eq`: the accepted rows of the scan, as indices, are the rows with acceptance bit `1`
  (`lf_acc_map`), and the first `s` of them are those with `C_u < s` (`SelC.take_filter`).
-/
import LinearQuerySynthesis.Consistency.LargeFractionDefs
import LinearQuerySynthesis.Consistency.LargeFractionBounds

/-!
# Appendix H.2: the semantic bounds of the scan and the selection bits

Uses `LFBounds` imported from `Consistency/LargeFractionBounds.lean`.
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

/-! ### Helpers: floors, grids, entries -/

section Aux

variable {ρ : Type*} {s : ℕ}

/-- `|⌊y⌋| ≤ N` for `|y| ≤ N`, `N` an integer. -/
theorem floor_abs_le_of_abs_le {y : ℚ} {N : ℤ} (h : |y| ≤ N) : |⌊y⌋| ≤ N := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  refine abs_le.2 ⟨Int.le_floor.2 (by push_cast; linarith), ?_⟩
  have : (⌊y⌋ : ℚ) ≤ N := (Int.floor_le y).trans h2
  exact_mod_cast this

/-- A numerator of a rational of absolute value at most `1` at scale `2^n`. -/
theorem numQ_abs_le_pow {q : ℚ} {n : ℕ} (h : |q| ≤ 1) : |numQ n q| ≤ 2 ^ n := by
  unfold numQ
  apply floor_abs_le_of_abs_le
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ n)]
  push_cast
  exact mul_le_of_le_one_left (by positivity) h

/-- A numerator of `15 q` at scale `2^b` for `|q| ≤ 2^{14} s`. -/
theorem numQ15_le {q : ℚ} {b : ℕ} (h : |q| ≤ 16384 * s) : |numQ b (15 * q)| ≤ Rb s b := by
  unfold Rb numQ
  have hb : (0 : ℚ) < 2 ^ b := by positivity
  refine (floor_abs_le_of_abs_le (N := 245760 * s * 2 ^ b) ?_).trans ?_
  · rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos (by norm_num : (0 : ℚ) < 15)]
    push_cast
    nlinarith [abs_nonneg q]
  · have : (0 : ℤ) ≤ (s : ℤ) * 2 ^ b := by positivity
    rw [pow_add]
    nlinarith

/-- The entries of a matrix of norm at most `B`. -/
theorem entry_abs_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {M : Matrix m n QC} {B : ℚ} (hM : ‖cm M‖ ≤ (B : ℝ)) (a : m) (c : n) :
    |(M a c).re| ≤ B ∧ |(M a c).im| ≤ B := by
  have hent : ‖QC.toC (M a c)‖ ≤ (B : ℝ) := (norm_apply_le_norm (cm M) a c).trans hM
  have h1 := (Complex.abs_re_le_norm (QC.toC (M a c))).trans hent
  have h2 := (Complex.abs_im_le_norm (QC.toC (M a c))).trans hent
  rw [QC.toC_re] at h1
  rw [QC.toC_im] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- After the Hermitian rounding and the shift every entry is on the grid `2^{-b} ℤ[i]`
(the argument of `Exec.OnePass.opStep_onGrid`). -/
theorem shift_onGrid (b : ℕ) (M : Matrix (Fin s) (Fin s) QC) (a c : Fin s) :
    OnGrid b ((hround b M - QC.ofQ (opShift s b) • (1 : Matrix (Fin s) (Fin s) QC)) a c) := by
  obtain ⟨m, n, hm, hn⟩ := onGrid_hround b M a c
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases h : a = c
  · subst h
    refine ⟨m - 2 * s, n, ?_, ?_⟩
    · simp only [QC.sub_re, QC.mul_re, Matrix.one_apply_eq, hm, opShift, QC.ofQ, QC.one_re,
        QC.one_im]
      rw [div_pow, one_pow]
      push_cast
      field_simp
      ring
    · simp only [QC.sub_im, QC.mul_im, Matrix.one_apply_eq, hn, QC.ofQ, QC.one_re, QC.one_im]
      ring
  · refine ⟨m, n, ?_, ?_⟩
    · simp only [QC.sub_re, QC.mul_re, Matrix.one_apply_ne h, hm, QC.zero_re, QC.zero_im]; ring
    · simp only [QC.sub_im, QC.mul_im, Matrix.one_apply_ne h, hn, QC.zero_re, QC.zero_im]; ring

/-- Every entry of the stored inverse after a step of the H.2 scan is on the grid. -/
theorem lfStep_onGrid (b : ℕ) (X : Matrix ρ (Fin s) QC) (st : LFState ρ s) (i : ρ)
    (a c : Fin s) : OnGrid b ((lfStep b X st i).R a c) := by
  simp only [lfStep, QArr.get_ofMat]
  exact shift_onGrid b _ a c

theorem onGrid_ofQ15 {b : ℕ} {z : QC} (h : OnGrid b z) : OnGrid b (QC.ofQ 15 * z) := by
  obtain ⟨m, n, hm, hn⟩ := h
  refine ⟨15 * m, 15 * n, ?_, ?_⟩
  · rw [QC.ofQ_mul]; simp only [hm]; push_cast; ring
  · rw [QC.ofQ_mul]; simp only [hn]; push_cast; ring

/-- **`15 R` is on the grid `2^{-b} ℤ[i]` at every prefix** (`15 R₀ = 128 I`). -/
theorem lfScan_grid15 (b : ℕ) (X : Matrix ρ (Fin s) QC) (L : List ρ) (a c : Fin s) :
    OnGrid b (QC.ofQ 15 * (lfScan b X L).R a c) := by
  rcases List.eq_nil_or_concat L with h | ⟨L', i, h⟩
  · subst h
    simp only [lfScan, List.foldl_nil, lfInit, Matrix.smul_apply, smul_eq_mul]
    by_cases hac : a = c
    · subst hac
      refine ⟨128 * 2 ^ b, 0, ?_, ?_⟩
      · simp only [QC.ofQ_mul, Matrix.one_apply_eq, QC.one_re, QC.one_im]
        push_cast
        field_simp
      · simp [QC.ofQ, Matrix.one_apply_eq]
    · refine ⟨0, 0, ?_, ?_⟩
      · simp [Matrix.one_apply_ne hac]
      · simp [Matrix.one_apply_ne hac]
  · subst h
    rw [List.concat_eq_append, lfScan_append]
    exact onGrid_ofQ15 (lfStep_onGrid b X _ i a c)

/-- **The numerators `RrT`, `RiT` of `15 R` are exact** at every prefix. -/
theorem rnum_stAt (b : ℕ) (X : Matrix ρ (Fin s) QC) (rows : List ρ) (u : ℕ) :
    SelC.RNum s b (QC.ofQ 15 • (stAt s b X rows u).R) (RrT s b X rows u) (RiT s b X rows u) := by
  intro a j
  obtain ⟨m, n, hm, hn⟩ := lfScan_grid15 b X (rows.take u) a j
  have hre : 15 * ((stAt s b X rows u).R a j).re = (m : ℚ) / 2 ^ b := by
    rw [← hm, QC.ofQ_mul]; rfl
  have him : 15 * ((stAt s b X rows u).R a j).im = (n : ℚ) / 2 ^ b := by
    rw [← hn, QC.ofQ_mul]; rfl
  have h2 : (2 : ℚ) ^ b ≠ 0 := by positivity
  have er : RrT s b X rows u a j = m := by
    unfold RrT
    rw [dite_eq_left ⟨a.2, j.2⟩]
    simp only [Fin.eta]
    rw [numQ, hre, div_mul_cancel₀ _ h2, Int.floor_intCast]
  have ei : RiT s b X rows u a j = n := by
    unfold RiT
    rw [dite_eq_left ⟨a.2, j.2⟩]
    simp only [Fin.eta]
    rw [numQ, him, div_mul_cancel₀ _ h2, Int.floor_intCast]
  rw [Matrix.smul_apply, smul_eq_mul, er, ei]
  exact QC.ext hm hn

/-- **`l̃ ≥ 0`**: if `15 R ≻ 0` has the numerators `Rr`, `Ri`, the numerator `lN` of `r R̃ r†` is
nonnegative for every integer row (`Yr`, `Yi`). -/
theorem lN_nonneg_of_pd {b : ℕ} {R : Matrix (Fin s) (Fin s) QC} (hpd : (cm R).PosDef)
    {Rr Ri : ℕ → ℕ → ℤ} (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (Yr Yi : ℕ → ℤ) :
    0 ≤ SelC.lN s Rr Ri Yr Yi := by
  set r' : Matrix Unit (Fin s) QC := Matrix.of fun _ j => ⟨(Yr j : ℚ), (Yi j : ℚ)⟩ with hr'
  have hY : SelC.YNum s 0 r' Yr Yi := by
    intro j
    simp [hr']
  have hL := SelC.opL_eq hR hY
  have hpd' : (cm (QC.ofQ 15 • R)).PosDef := by
    rw [cm_ofQ_smul]; exact hpd.smul (by norm_num)
  have h0 : (0 : ℝ) ≤ ((opL (QC.ofQ 15 • R) r' : ℚ) : ℝ) := by
    rw [cm_opL]; exact quadL_nonneg hpd' _
  rw [hL] at h0
  have h1 : (0 : ℚ) ≤ (SelC.lN s Rr Ri Yr Yi : ℚ) / 2 ^ (b + 2 * 0) := by exact_mod_cast h0
  rw [le_div_iff₀ (by positivity), zero_mul] at h1
  exact_mod_cast h1

/-- **The scan state at every prefix**: `R ≻ 0`, `‖R‖ ≤ Tr R ≤ 2^{14} s`, `‖G‖ ≤ 1`. -/
theorem lf_state_bounds [Fintype ρ] [DecidableEq ρ] {b : ℕ} {X : Matrix ρ (Fin s) QC}
    (hX : ‖cm X‖ ≤ 1) {rows : List ρ} (hnd : rows.Nodup) (hlen : rows.length ≤ 16 * s)
    (hmesh : 8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ b ≤ 1 / 2048) (u : ℕ) :
    (cm (stAt s b X rows u).R).PosDef ∧
      ‖cm (stAt s b X rows u).R‖ ≤ ((16384 * s : ℚ) : ℝ) ∧
      ‖cm (stAt s b X rows u).G‖ ≤ ((1 : ℚ) : ℝ) := by
  have hnd' : (rows.take u).Nodup := hnd.sublist (List.take_sublist _ _)
  have hlen' : (rows.take u).length ≤ 16 * s := by rw [List.length_take]; omega
  have hpd := (lfScan_potential hX hnd' hlen' hmesh).1
  have hR0 : 0 ≤ cm (lfScan b X (rows.take u)).R :=
    (Matrix.nonneg_iff_posSemidef).2 hpd.posSemidef
  have htr := lfScan_rtr_le hX hnd' hlen' hmesh
  have hG := lfScan_G b X (rows.take u) hnd'
  have hG0 : 0 ≤ cm (lfScan b X (rows.take u)).G := by
    rw [hG]; exact sub_nonneg.2 (rowGram_le_one hX _)
  have hG1 : cm (lfScan b X (rows.take u)).G ≤ (1 : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [← sub_nonneg, hG, one_smul, sub_sub_cancel]
    exact rowGram_nonneg _ _
  refine ⟨hpd, ?_, ?_⟩
  · refine (norm_le_rtr_of_nonneg hR0).trans (htr.trans (le_of_eq ?_))
    push_cast; ring
  · rw [Rat.cast_one]; exact norm_le_of_nonneg_of_le hG0 zero_le_one hG1

end Aux

/-! ### The copy and the mesh of the H.2 instance (the steps of `Exec.lfRows_spec`) -/

section Copy

variable {k s : ℕ}

/-- The selection copy `(255/256) rnd(V'_{:,S})` is a contraction (`Exec.lfRows_spec`,
Appendix H.2, before Eq. (H.12): `(255/256)(1 + 1/1024 + 1/1024) < 1`). -/
theorem lfCopy_norm_le (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 1024) : ‖cm (lfCopy V')‖ ≤ 1 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  set Y := U.submatrix id Sum.inr with hYdef
  set Y' := (cm V').submatrix id Sum.inr with hY'def
  have hY : ‖Y‖ ≤ 1 := (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖Y' - Y‖ ≤ e := by
    have : Y' - Y = (cm V' - U).submatrix id Sum.inr := by ext a c; simp [hYdef, hY'def]
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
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
      mul_le_mul (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hh hh0
        (by positivity)
    have h3 : (2 * ((k + s : ℕ) : ℝ)) * (1 / ((k + s : ℕ) : ℝ)) = 2 := by
      field_simp
    have e1 : (((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ lfSelBits (k + s) =
        ((((k + s : ℕ) : ℝ) + s) * (1 / 2) ^ Nat.clog 2 (k + s)) * (1 / 2048) := by
      rw [lfSelBits, pow_add]; ring
    rw [e1]
    linarith
  have hXc : cm (lfCopy V') = ((255 / 256 : ℚ) : ℂ) • Y0 := by
    rw [lfCopy, cm_smul_QC, QC.toC_ofQ]
  have hY0n : ‖Y0‖ ≤ 1 + 1 / 1024 + 1 / 1024 := by
    have e : Y0 = Y + (Y' - Y) + (Y0 - Y') := by abel
    rw [e]
    calc ‖Y + (Y' - Y) + (Y0 - Y')‖ ≤ ‖Y‖ + ‖Y' - Y‖ + ‖Y0 - Y'‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 1 + 1 / 1024 + 1 / 1024 := by linarith
  rw [hXc, norm_smul, norm_ratC]
  have : |((255 / 256 : ℚ) : ℝ)| = 255 / 256 := by norm_num
  rw [this]
  nlinarith [norm_nonneg Y0]

/-- The mesh of the H.2 instance: `8 (16 s) s 2^{-b} ≤ 1/2048` (`Exec.lfRows_spec`). -/
theorem lf_mesh (hs1 : 1 ≤ s) (h16 : 16 * s ≤ k + s) :
    8 * (16 * (s : ℝ)) * s * (1 / 2 : ℝ) ^ onePassMeshBits (k + s) s ≤ 1 / 2048 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  set b := onePassMeshBits (k + s) s with hbdef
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

/-- The input words are numerators of entries of the copy (or `0`). -/
theorem lfIn_abs_le (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hX : ‖cm (lfCopy V')‖ ≤ 1) (v : ℕ) : |lfIn V' v| ≤ 2 ^ lfC (k + s) := by
  have hX' : ‖cm (lfCopy V')‖ ≤ ((1 : ℚ) : ℝ) := by rw [Rat.cast_one]; exact hX
  have hre : ∀ (a : Fin k ⊕ Fin s) (j : Fin s),
      |numQ (lfC (k + s)) (lfCopy V' a j).re| ≤ 2 ^ lfC (k + s) :=
    fun a j => numQ_abs_le_pow (entry_abs_le hX' a j).1
  have him : ∀ (a : Fin k ⊕ Fin s) (j : Fin s),
      |numQ (lfC (k + s)) (lfCopy V' a j).im| ≤ 2 ^ lfC (k + s) :=
    fun a j => numQ_abs_le_pow (entry_abs_le hX' a j).2
  have h0 : |(0 : ℤ)| ≤ 2 ^ lfC (k + s) := by rw [abs_zero]; positivity
  unfold lfIn
  dsimp only
  split_ifs
  · exact hre _ _
  · exact h0
  · exact him _ _
  · exact h0

end Copy

/-! ### The accepted rows of the scan as indices -/

section Acc

variable {ρ : Type*} {m s c b : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

theorem accT_01 (u : ℕ) : accT m s c b X rows x u = 0 ∨ accT m s c b X rows x u = 1 := by
  unfold accT; split_ifs <;> simp

theorem CT_len (u : ℕ) : CT m s c b X rows x u =
    (((List.range u).filter (fun v => decide (accT m s c b X rows x v = 1))).length : ℤ) := by
  induction u with
  | zero => simp [CT]
  | succ u ih =>
    rw [CT, Finset.sum_range_succ, ← CT, ih, List.range_succ, List.filter_append,
      List.length_append, List.filter_singleton]
    rcases accT_01 (m := m) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
      with h | h
    · rw [h]; simp
    · rw [h]; simp

theorem stAt_succ {u : ℕ} (hu : u < rows.length) :
    stAt s b X rows (u + 1) = lfStep b X (stAt s b X rows u) (rows.get ⟨u, hu⟩) := by
  unfold stAt
  rw [List.take_add_one, List.getElem?_eq_getElem hu, Option.toList_some, lfScan_append]
  rfl

/-- **The accepted rows of the scan**, mapped by an index function `f` with `f (rows u) = u`,
are the rows with acceptance bit `1`, given that the acceptance bits are the scan's tests. -/
theorem lf_acc_map (f : ρ → ℕ) (hf : ∀ (v : ℕ) (hv : v < rows.length), f (rows.get ⟨v, hv⟩) = v)
    (hacc : ∀ (u : ℕ) (hu : u < rows.length),
      accT m s c b X rows x u = if lfAccept (stAt s b X rows u).R (stAt s b X rows (u + 1)).G
          (qrow X (rows.get ⟨u, hu⟩)) then 1 else 0)
    {u : ℕ} (hu : u ≤ rows.length) :
    (stAt s b X rows u).acc.map f =
      (List.range u).filter (fun v => decide (accT m s c b X rows x v = 1)) := by
  induction u with
  | zero => simp [stAt, lfScan, lfInit]
  | succ u ih =>
    have hu' : u < rows.length := by omega
    have hG : (stAt s b X rows (u + 1)).G = (stAt s b X rows u).G -
        (qrow X (rows.get ⟨u, hu'⟩))ᴴ * qrow X (rows.get ⟨u, hu'⟩) := by
      rw [stAt_succ hu', lfStep_G]
    have ha := hacc u hu'
    rw [hG] at ha
    rw [stAt_succ hu', lfStep_acc, List.range_succ, List.filter_append, ← ih (by omega),
      List.filter_singleton]
    by_cases hw : lfAccept (stAt s b X rows u).R ((stAt s b X rows u).G -
        (qrow X (rows.get ⟨u, hu'⟩))ᴴ * qrow X (rows.get ⟨u, hu'⟩))
        (qrow X (rows.get ⟨u, hu'⟩)) = true
    · have h1 : accT m s c b X rows x u = 1 := by rw [ha, ite_eq_left hw]
      have hf' : f rows[u] = u := hf u hu'
      rw [ite_eq_left hw, List.map_append, h1]
      simp [hf']
    · have h1 : accT m s c b X rows x u ≠ 1 := by rw [ha, ite_eq_right hw]; norm_num
      rw [ite_eq_right hw]
      simp [h1]

end Acc

section RowsIx

variable {k s : ℕ}

theorem rows_map_ix (h16 : 16 * s ≤ k + s) :
    ((allRows k s).take (16 * s)).map ChildC.ix = List.range (16 * s) := by
  rw [List.map_take, SelC.allRows_map, List.take_range, min_eq_left h16]

theorem ix_rows_get (h16 : 16 * s ≤ k + s) (v : ℕ)
    (hv : v < ((allRows k s).take (16 * s)).length) :
    ChildC.ix (((allRows k s).take (16 * s)).get ⟨v, hv⟩) = v := by
  have hv' : v < (((allRows k s).take (16 * s)).map ChildC.ix).length := by
    rw [List.length_map]; exact hv
  have h := List.getElem_map (f := ChildC.ix) (l := (allRows k s).take (16 * s)) (h := hv')
  have h2 : (((allRows k s).take (16 * s)).map ChildC.ix)[v]'hv' = v := by
    simp only [rows_map_ix h16, List.getElem_range]
  rw [h2] at h
  rw [List.get_eq_getElem]
  exact h.symm

end RowsIx

/-! ## Section definitions (`lfBounds_copy`, `lfSel_eq`) -/

section P3

variable {k s : ℕ}

/--
 **The bounds hold for the H.2 scan** of the first `16 s` rows of the copy (from
`lfScan_potential` (`R` positive definite), `lfScan_rtr_le` (`c Tr R ≤ m₀`, after Eq. (H.18)),
`lfScan_G` (`G = I - Σ x x†`, before Eq. (H.13)), the copy's `‖·‖ ≤ 1`, `lfTruth`, `lfAcc_truth`). The
hypotheses are those of `Exec.lfRows_spec` (Appendix H.2, hypotheses before and after Eq. (H.12): `‖Y' - Y‖ ≤ 1/1024`, `m₀ = 16 s ≤ d`),
and the input words hold the copy's numerators.
-/
theorem lfBounds_copy (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he : ε ≤ 1 / 1024) {x : ℕ → ℤ}
    (hx : ∀ u < nIn (16 * s) s, x u = lfIn V' u) :
    LFBounds (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s) (lfCopy V')
      ((allRows k s).take (16 * s)) x := by
  have hX := lfCopy_norm_le V' hs1 hU hUe he
  have hmesh := lf_mesh hs1 h16
  have hrnd : ((allRows k s).take (16 * s)).Nodup := nodup_allRows.sublist (List.take_sublist _ _)
  have hrlen : ((allRows k s).take (16 * s)).length ≤ 16 * s := by
    rw [List.length_take]; omega
  have hst := lf_state_bounds hX hrnd hrlen hmesh
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the input words
    intro u hu j hj
    have hus : u * s + s ≤ 16 * s * s := by
      have := Nat.mul_le_mul_right s (show u + 1 ≤ 16 * s by omega)
      rwa [add_mul, one_mul] at this
    have h1 : yrI s u j < nIn (16 * s) s := by unfold yrI nIn; omega
    have h2 : yiI (16 * s) s u j < nIn (16 * s) s := by unfold yiI nIn; omega
    exact ⟨by rw [YrT, hx _ h1]; exact lfIn_abs_le V' hX _,
      by rw [YiT, hx _ h2]; exact lfIn_abs_le V' hX _⟩
  · -- the numerators of `15 R`
    intro u _ a j ha hj
    obtain ⟨-, hRn, -⟩ := hst u
    obtain ⟨h1, h2⟩ := entry_abs_le hRn ⟨a, ha⟩ ⟨j, hj⟩
    unfold RrT RiT
    rw [dite_eq_left ⟨ha, hj⟩, dite_eq_left ⟨ha, hj⟩]
    exact ⟨numQ15_le h1, numQ15_le h2⟩
  · -- the numerators of `G`
    intro u _ a j ha hj
    obtain ⟨-, -, hGn⟩ := hst u
    obtain ⟨h1, h2⟩ := entry_abs_le hGn ⟨a, ha⟩ ⟨j, hj⟩
    unfold GrT GiT
    rw [dite_eq_left ⟨ha, hj⟩, dite_eq_left ⟨ha, hj⟩]
    exact ⟨numQ_abs_le_pow h1, numQ_abs_le_pow h2⟩
  · -- the denominators
    intro u _
    obtain ⟨hpd, -, -⟩ := hst u
    have hl : 0 ≤ lU (16 * s) s (onePassMeshBits (k + s) s) (lfCopy V')
        ((allRows k s).take (16 * s)) x u :=
      lN_nonneg_of_pd hpd (rnum_stAt _ _ _ u) _ _
    have hK : (0 : ℤ) ≤ 2 ^ (onePassMeshBits (k + s) s + 2 * lfC (k + s)) := by positivity
    unfold dU sgU accT
    split_ifs with h
    · obtain ⟨h1, -⟩ := h
      unfold x1U at h1
      linarith
    · linarith

/-- **The selection bit of row `u` is membership in `lfRows`** ("the first `s` acceptances"),
given that the acceptance bits are the scan's tests (`lfAcc_truth`). -/
theorem lfSel_eq (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (h16 : 16 * s ≤ k + s)
    {x : ℕ → ℤ}
    (hacc : ∀ (u : ℕ) (hu : u < ((allRows k s).take (16 * s)).length),
      accT (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s) (lfCopy V')
          ((allRows k s).take (16 * s)) x u =
        if lfAccept (stAt s (onePassMeshBits (k + s) s) (lfCopy V') ((allRows k s).take (16 * s)) u).R
            (stAt s (onePassMeshBits (k + s) s) (lfCopy V') ((allRows k s).take (16 * s)) (u + 1)).G
            (qrow (lfCopy V') (((allRows k s).take (16 * s)).get ⟨u, hu⟩)) then 1 else 0)
    (u : ℕ) (hu : u < 16 * s) :
    selT (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s) (lfCopy V')
        ((allRows k s).take (16 * s)) x u =
      if ChildC.toIx u (by omega) ∈ lfRows V' then 1 else 0 := by
  set b := onePassMeshBits (k + s) s with hb
  set c := lfC (k + s) with hc
  set X := lfCopy V' with hX
  set rows := (allRows k s).take (16 * s) with hrows
  have hlen : rows.length = 16 * s := by
    rw [hrows, List.length_take]
    have : (allRows k s).length = k + s := by simp [allRows]
    rw [this]; omega
  have hmap := lf_acc_map (m := 16 * s) (c := c) (x := x) ChildC.ix (ix_rows_get h16) hacc
    (u := 16 * s) hlen.ge
  have hst : stAt s b X rows (16 * s) = lfScan b X rows := by
    unfold stAt; rw [hrows, List.take_take, min_self]
  have hL : (lfRows V').map ChildC.ix = (List.range (16 * s)).filter (fun v =>
      decide (accT (16 * s) s c b X rows x v = 1) &&
        decide (((List.range v).filter
          (fun w => decide (accT (16 * s) s c b X rows x w = 1))).length < s)) := by
    rw [← SelC.take_filter, ← hmap, hst, ← List.map_take]
    rfl
  have hmem : ChildC.toIx u (by omega) ∈ lfRows V' ↔
      (accT (16 * s) s c b X rows x u = 1 ∧ ((List.range u).filter
          (fun w => decide (accT (16 * s) s c b X rows x w = 1))).length < s) := by
    have e : ChildC.toIx u (by omega) ∈ lfRows V' ↔ u ∈ (lfRows V').map ChildC.ix := by
      constructor
      · intro h; exact List.mem_map.2 ⟨_, h, ChildC.ix_toIx u _⟩
      · intro h
        obtain ⟨y, hy, he⟩ := List.mem_map.1 h
        rw [← ChildC.ix_toIx u (show u < k + s by omega)] at he
        rwa [SelC.ix_injective he] at hy
    rw [e, hL, List.mem_filter, List.mem_range]
    simp [hu]
  unfold selT ltT
  rw [CT_len u]
  rcases accT_01 (m := 16 * s) (s := s) (c := c) (b := b) (X := X) (rows := rows) (x := x) u
    with h | h
  · rw [h, zero_mul, ite_eq_right (fun hm => by have := (hmem.1 hm).1; omega)]
  · by_cases hcnt : ((List.range u).filter
        (fun w => decide (accT (16 * s) s c b X rows x w = 1))).length < s
    · rw [h, ite_eq_left (by exact_mod_cast hcnt), ite_eq_left (hmem.2 ⟨h, hcnt⟩)]
      norm_num
    · rw [h, ite_eq_right (fun h' => hcnt (by exact_mod_cast h')),
        ite_eq_right (fun hm => hcnt (hmem.1 hm).2)]
      norm_num

end P3

end LFC

end Refined

end LinearQuerySynthesis
