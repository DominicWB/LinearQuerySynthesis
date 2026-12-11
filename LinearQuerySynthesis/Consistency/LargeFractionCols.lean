import LinearQuerySynthesis.Consistency.LargeFractionP5

/-! # Appendix H.2 under the manuscript's column hypothesis: the copy, the state bounds and the gate count -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

section Cols

variable {k s : ℕ}

/-- Under the column hypothesis of Appendix H.2, the selection copy `(255/256) rnd(V'_{:,S})` is a contraction (`Exec.lfRows_spec`,
Appendix H.2, before Eq. (H.12): `(255/256)(1 + 1/1024 + 1/1024) < 1`). -/
theorem lfCopy_norm_le_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {e : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ e) (he1 : e ≤ 1 / 1024) : ‖cm (lfCopy V')‖ ≤ 1 := by
  have hd0 : (0 : ℝ) < ((k + s : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + s by omega)
  set Y' := (cm V').submatrix id Sum.inr with hY'def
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

/--
 (column hypothesis, Appendix H.2, before Eq. (H.12): only `‖V'_{:,S} - Y‖ ≤ 1/1024` is assumed) **The bounds hold for the H.2 scan** of the first `16 s` rows of the copy (from
`lfScan_potential` (`R` positive definite), `lfScan_rtr_le` (`c Tr R ≤ m₀`, after Eq. (H.18)),
`lfScan_G` (`G = I - Σ x x†`, before Eq. (H.13)), the copy's `‖·‖ ≤ 1`, `lfTruth`, `lfAcc_truth`). The
hypotheses are those of `Exec.lfRows_spec` (Appendix H.2, hypotheses before and after Eq. (H.12): `‖Y' - Y‖ ≤ 1/1024`, `m₀ = 16 s ≤ d`),
and the input words hold the copy's numerators.
-/
theorem lfBounds_copy_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hY : ‖Y‖ ≤ 1)
    {ε : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ ε) (he : ε ≤ 1 / 1024) {x : ℕ → ℤ}
    (hx : ∀ u < nIn (16 * s) s, x u = lfIn V' u) :
    LFBounds (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s) (lfCopy V')
      ((allRows k s).take (16 * s)) x := by
  have hX := lfCopy_norm_le_cols V' hs1 hY hYe he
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

/-- **The gate count of the larger-fraction scan under the manuscript's column hypothesis** (Appendix H.2, before Eq. (H.12): `‖Y' - Y‖ ≤ 1/1024` for the selected columns only). `lf_scan_gates` is the case `Y = U_{:,S}`. The final paragraph of Appendix H.2 (`subsec:fraction`) gives the cost:
"The second matrix--vector product and the update of `G_j` change only the constant in the bit cost
`O(d s² (1 + log d)²)`." The Boolean circuit `lfScanCirc k s` (words of `lfW d = 40⌈log₂ d⌉ + 480`
bits) has at most `2^32 d s² (1 + ⌈log₂ d⌉)²` gates, is well formed, and on the numerators of the
selection copy (`lfIn V'`) its output word of row `u < 16 s` is `1` iff the row is among the rows
`lfRows V'` chosen by the scan `lfScan` (`Exec.lfRows_spec` gives `‖Y_I‖ < 0.497`).
Hypotheses: those of `Exec.lfRows_spec_cols` (Appendix H.2, hypotheses before and after Eq. (H.12): `‖Y' - Y‖ ≤ 1/1024`, `m₀ = 16 s ≤ d`);
no dyadic hypothesis on `V'` is needed (the input is the copy, which is dyadic by construction). -/
theorem lf_scan_gates_cols (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (hs1 : 1 ≤ s)
    (h16 : 16 * s ≤ k + s) {Y : Matrix (Fin k ⊕ Fin s) (Fin s) ℂ} (hYc : ‖Y‖ ≤ 1)
    {ε : ℝ} (hYe : ‖(cm V').submatrix id Sum.inr - Y‖ ≤ ε) (he : ε ≤ 1 / 1024) :
    WF (nIn (16 * s) s * lfW (k + s)) (lfScanCirc k s) ∧
      (lfScanCirc k s).length ≤ 2 ^ 32 * (k + s) * s ^ 2 * (1 + Nat.clog 2 (k + s)) ^ 2 ∧
      ∀ (u : ℕ) (hu : u < 16 * s),
        Holds (run (inBits (lfW (k + s)) (nIn (16 * s) s) (lfIn V')) (nIn (16 * s) s * lfW (k + s))
            (lfScanCirc k s))
          (lfScanOut k s (selI (16 * s) s u)) (lfW (k + s))
          (if ChildC.toIx u (by omega) ∈ lfRows V' then 1 else 0) := by
  have hlen := lfRows_take_len (k := k) h16
  have hY : ∀ (u : ℕ) (hu : u < ((allRows k s).take (16 * s)).length), u < 16 * s →
      SelC.YNum s (lfC (k + s)) (qrow (lfCopy V') (((allRows k s).take (16 * s)).get ⟨u, hu⟩))
        (YrT s (lfIn V') u) (YiT (16 * s) s (lfIn V') u) :=
    fun u hu hum => lfIn_ynum V' h16 u hu hum
  have H := lfBounds_copy_cols V' hs1 h16 hYc hYe he (x := lfIn V') (fun _ _ => rfl)
  obtain ⟨c1, c2, c3⟩ := lf_circuit (W := lfW (k + s)) (B := offB k s) (by rw [hlen]) le_rfl hY H
    (offB_ok hs1 h16) (lfW_ok hs1 h16) lfW_count
  have hD : ∀ u < 16 * s, 0 < dU (16 * s) s (lfC (k + s)) (onePassMeshBits (k + s) s)
      (lfCopy V') ((allRows k s).take (16 * s)) (lfIn V') u := fun u hu =>
    lt_of_lt_of_le (by positivity) (H.hD u hu)
  refine ⟨c1, lf_gate_arith hs1 (by omega) c2 (lfScanProg_size hs1 h16 _ _ _ _), fun u hu => ?_⟩
  have h := c3 u hu
  rw [lfSel_eq V' h16 (fun v hv => lfAcc_all hY hD v hv (by omega)) u hu] at h
  exact h

/-- Closeness of the whole matrices gives closeness of their last `s` columns: the old (whole-matrix)
statements are the case `Y = U_{:,S}` of the `_cols` forms. -/
theorem cols_close (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) :
    ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
  have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr = (cm V' - U).submatrix id Sum.inr := by
    ext a c; simp
  rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe

end Cols

end LFC

end Refined

end LinearQuerySynthesis

open LinearQuerySynthesis.Refined.LFC in
example : type_of% @LinearQuerySynthesis.Refined.LFC.lfCopy_norm_le := by
  intro k s V' hs1 U hU e hUe he1
  exact lfCopy_norm_le_cols V' hs1
    ((LinearQuerySynthesis.norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) (cols_close V' hUe) he1

open LinearQuerySynthesis.Refined.LFC in
example : type_of% @LinearQuerySynthesis.Refined.LFC.lfBounds_copy := by
  intro k s V' hs1 h16 U hU e hUe he1 x hx
  exact lfBounds_copy_cols V' hs1 h16
    ((LinearQuerySynthesis.norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) (cols_close V' hUe) he1 hx

open LinearQuerySynthesis.Refined.LFC in
example : type_of% @LinearQuerySynthesis.Refined.LFC.lf_scan_gates := by
  intro k s V' hs1 h16 U hU e hUe he1
  exact lf_scan_gates_cols V' hs1 h16
    ((LinearQuerySynthesis.norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU) (cols_close V' hUe) he1
