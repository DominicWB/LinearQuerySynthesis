/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Neumann

/-!
# The executable robust row choice

The evaluator selects `s` rows of the rational frame `X = (16/17) V'_{:,S}` greedily: at each step
it computes approximate barrier scores from rounded Neumann inverses and takes the **first**
unused row (in a fixed scan order) whose approximate score is below `3/4`.

* `exScore Y I i`: the exact score `g_i = v_i†R v_i + v_i†R² v_i / b` of the moving-barrier lemma.
* `barrierInv_insert`: an unused row with exact score below one keeps the barrier invariant.
* `exists_exScore_le`: some unused row has exact score at most `(d/2)/(d - |𝓘|)`.
* `scoreData`, `apxScore`, `selStep`, `selRows`: the executable scores and the greedy scan, in
  Gaussian rational arithmetic (no `Classical.choose`, nothing noncomputable).
* `apxScore_err`: under the barrier invariant every approximate score is within `1/16` of the
  exact score.
* `selRows_spec`: the scan always succeeds and the selected rows keep the exact barrier invariant;
  after `s` steps `‖X_𝓘‖² < 8s/d`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

section Exact

variable {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]

/-- The barrier level `u = (4s + 4|𝓘|)/d`. -/
noncomputable def exU (I : Finset ρ) : ℝ :=
  (4 * Fintype.card σ + 4 * I.card) / Fintype.card ρ

/-- The barrier matrix `uI - T`. -/
noncomputable def exA (Y : Matrix ρ σ ℂ) (I : Finset ρ) : Matrix σ σ ℂ :=
  (exU (σ := σ) I) • (1 : Matrix σ σ ℂ) - rowGram Y I

/-- `R = ((u + Δ) I - T)⁻¹`. -/
noncomputable def exR (Y : Matrix ρ σ ℂ) (I : Finset ρ) : Matrix σ σ ℂ :=
  (exA Y I + (4 / Fintype.card ρ : ℝ) • (1 : Matrix σ σ ℂ))⁻¹

/-- The barrier drop `b = Φ_u(T) - Tr R`. -/
noncomputable def exB (Y : Matrix ρ σ ℂ) (I : Finset ρ) : ℝ := rtr (exA Y I)⁻¹ - rtr (exR Y I)

/-- The quadratic form `v_i† M v_i` of a row. -/
noncomputable def rowQuad (Y : Matrix ρ σ ℂ) (i : ρ) (M : Matrix σ σ ℂ) : ℝ :=
  (trace (rowVec Y i * M * (rowVec Y i)ᴴ)).re

/-- **The exact score** `g_i = v_i†R v_i + v_i†R² v_i / b` (the moving-barrier lemma `lemma_2_1`). -/
noncomputable def exScore (Y : Matrix ρ σ ℂ) (I : Finset ρ) (i : ρ) : ℝ :=
  rowQuad Y i (exR Y I) + rowQuad Y i (exR Y I * exR Y I) / exB Y I

theorem barrierInv_iff (Y : Matrix ρ σ ℂ) (I : Finset ρ) :
    BarrierInv Y I ↔ (exA Y I).PosDef ∧ rtr (exA Y I)⁻¹ ≤ Fintype.card ρ / 4 := Iff.rfl

/-- The barrier drop is positive: `b ≥ Δ Tr R² > 0`. -/
theorem exB_ge [Nonempty σ] {Y : Matrix ρ σ ℂ} {I : Finset ρ} (hI : BarrierInv Y I)
    (hd : 0 < Fintype.card ρ) :
    (4 / Fintype.card ρ : ℝ) * rtr (exR Y I * exR Y I) ≤ exB Y I ∧ 0 < exB Y I := by
  have hΔ0 : (0 : ℝ) < 4 / Fintype.card ρ := by positivity
  have hA := hI.1
  have hb := potential_drop hA hΔ0
  have hA' := posDef_of_posDef_add hA hΔ0
  have hRR : (exR Y I * exR Y I).PosDef := posDef_mul_self hA'.inv
  have htr : 0 < rtr (exR Y I * exR Y I) := rtr_pos hRR
  exact ⟨hb, lt_of_lt_of_le (mul_pos hΔ0 htr) hb⟩

/-- **An unused row with exact score below one keeps the invariant** (proof of the moving-barrier lemma). -/
theorem barrierInv_insert [Nonempty σ] {Y : Matrix ρ σ ℂ} {I : Finset ρ} (hI : BarrierInv Y I)
    (hd : 0 < Fintype.card ρ) {i : ρ} (hiI : i ∉ I) (hg : exScore Y I i < 1) :
    BarrierInv Y (insert i I) := by
  set d : ℕ := Fintype.card ρ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set Δ : ℝ := 4 / d with hΔ
  have hΔ0 : 0 < Δ := by positivity
  set A := exA Y I
  have hA : A.PosDef := hI.1
  set A' := A + Δ • (1 : Matrix σ σ ℂ)
  have hA' : A'.PosDef := posDef_of_posDef_add hA hΔ0
  set R := A'⁻¹
  have hR : R.PosDef := hA'.inv
  have hR0 : 0 ≤ R := (Matrix.nonneg_iff_posSemidef).2 hR.posSemidef
  have hRR0 : 0 ≤ R * R := (Matrix.nonneg_iff_posSemidef).2 (posDef_mul_self hR).posSemidef
  obtain ⟨-, hb0⟩ := exB_ge hI hd
  have hq₁0 : 0 ≤ rowQuad Y i R := rowQuad_nonneg Y i hR0
  have hq₂0 : 0 ≤ rowQuad Y i (R * R) := rowQuad_nonneg Y i hRR0
  have hgi : rowQuad Y i R + rowQuad Y i (R * R) / exB Y I < 1 := hg
  have hq₁i : rowQuad Y i R < 1 := by
    have : 0 ≤ rowQuad Y i (R * R) / exB Y I := div_nonneg hq₂0 hb0.le
    linarith
  have hq₂i : rowQuad Y i (R * R) / (1 - rowQuad Y i R) < exB Y I := by
    have h1 : 0 < 1 - rowQuad Y i R := by linarith
    rw [div_lt_iff₀ h1]
    have : rowQuad Y i (R * R) / exB Y I < 1 - rowQuad Y i R := by linarith
    rwa [div_lt_iff₀ hb0, mul_comm] at this
  obtain ⟨hpd, htr⟩ := rankOne_update hA' (rowVec Y i) hq₁i
  have hu' : ((4 * Fintype.card σ + 4 * (insert i I).card) / d : ℝ) = exU (σ := σ) I + Δ := by
    rw [Finset.card_insert_of_notMem hiI, exU, hΔ]; push_cast; ring
  have hM : ((4 * Fintype.card σ + 4 * (insert i I).card) / d : ℝ) • (1 : Matrix σ σ ℂ) -
      rowGram Y (insert i I) = A' - (rowVec Y i)ᴴ * rowVec Y i := by
    rw [hu', rowGram_insert Y hiI, smul_one_sub_add]
    simp only [A', A, exA]; abel
  show (_ : Matrix σ σ ℂ).PosDef ∧ _
  rw [hM]
  refine ⟨hpd, ?_⟩
  rw [htr]
  have e : (trace (rowVec Y i * A'⁻¹ * A'⁻¹ * (rowVec Y i)ᴴ)).re = rowQuad Y i (R * R) := by
    simp only [rowQuad, R, Matrix.mul_assoc]
  have e2 : (trace (rowVec Y i * A'⁻¹ * (rowVec Y i)ᴴ)).re = rowQuad Y i R := rfl
  rw [e, e2]
  have hΦ : rtr A⁻¹ ≤ d / 4 := hI.2
  have hb : exB Y I = rtr A⁻¹ - rtr R := rfl
  have : rtr A'⁻¹ + rowQuad Y i (R * R) / (1 - rowQuad Y i R) < rtr A⁻¹ := by
    have := hq₂i; rw [hb] at this; simp only [R] at this ⊢; linarith
  linarith

/-- The scores sum to at most `d/2` (proof of the moving-barrier lemma). -/
theorem sum_exScore_le [Nonempty σ] {Y : Matrix ρ σ ℂ} (hY : Yᴴ * Y ≤ 1) {I : Finset ρ}
    (hI : BarrierInv Y I) (hd : 0 < Fintype.card ρ) :
    (∀ i, 0 ≤ exScore Y I i) ∧ ∑ i, exScore Y I i ≤ Fintype.card ρ / 2 := by
  set d : ℕ := Fintype.card ρ
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set Δ : ℝ := 4 / d with hΔ
  have hΔ0 : 0 < Δ := by positivity
  set A := exA Y I
  have hA : A.PosDef := hI.1
  set A' := A + Δ • (1 : Matrix σ σ ℂ)
  have hA' : A'.PosDef := posDef_of_posDef_add hA hΔ0
  set R := A'⁻¹
  have hR : R.PosDef := hA'.inv
  have hR0 : 0 ≤ R := (Matrix.nonneg_iff_posSemidef).2 hR.posSemidef
  have hRR : (R * R).PosDef := posDef_mul_self hR
  have hRR0 : 0 ≤ R * R := (Matrix.nonneg_iff_posSemidef).2 hRR.posSemidef
  obtain ⟨hb, hb0⟩ := exB_ge hI hd
  have hsum₁ : ∑ i, rowQuad Y i R ≤ rtr R := by
    simp only [rowQuad]
    rw [sum_rows_quadratic]
    have := rtr_mul_nonneg hR0 (sub_nonneg.2 hY)
    rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub] at this; linarith
  have hsum₂ : ∑ i, rowQuad Y i (R * R) ≤ rtr (R * R) := by
    simp only [rowQuad]
    rw [sum_rows_quadratic]
    have := rtr_mul_nonneg hRR0 (sub_nonneg.2 hY)
    rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub] at this; linarith
  have hg0 : ∀ i, 0 ≤ exScore Y I i := fun i =>
    add_nonneg (rowQuad_nonneg Y i hR0) (div_nonneg (rowQuad_nonneg Y i hRR0) hb0.le)
  refine ⟨hg0, ?_⟩
  have h1 : ∑ i, exScore Y I i = ∑ i, rowQuad Y i R + (∑ i, rowQuad Y i (R * R)) / exB Y I := by
    simp only [exScore, Finset.sum_add_distrib, Finset.sum_div]; rfl
  rw [h1]
  have h2 : (∑ i, rowQuad Y i (R * R)) / exB Y I ≤ 1 / Δ := by
    rw [div_le_div_iff₀ hb0 hΔ0]
    have : Δ * rtr (R * R) ≤ exB Y I := hb
    nlinarith
  have hΦ : rtr A⁻¹ ≤ d / 4 := hI.2
  have h3 : rtr R ≤ d / 4 := by
    have hpos : 0 < exB Y I := hb0
    have : exB Y I = rtr A⁻¹ - rtr R := rfl
    linarith
  have h4 : 1 / Δ = d / 4 := by rw [hΔ]; field_simp
  linarith

/-- **Some unused row has a small exact score**: at most `(d/2)/(d - |𝓘|)`. -/
theorem exists_exScore_le [Nonempty σ] {Y : Matrix ρ σ ℂ} (hY : Yᴴ * Y ≤ 1) {I : Finset ρ}
    (hI : BarrierInv Y I) (hlt : I.card < Fintype.card ρ) :
    ∃ i ∉ I, exScore Y I i * (Fintype.card ρ - I.card) ≤ Fintype.card ρ / 2 := by
  have hd : 0 < Fintype.card ρ := by omega
  obtain ⟨hg0, hsum⟩ := sum_exScore_le hY hI hd
  set U := Finset.univ \ I with hU
  have hUc : U.card = Fintype.card ρ - I.card := by
    rw [hU, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
  have hUne : U.Nonempty := by
    rw [← Finset.card_pos, hUc]; omega
  obtain ⟨i, hiU, hmin⟩ := U.exists_min_image (exScore Y I) hUne
  refine ⟨i, by simpa [hU] using hiU, ?_⟩
  have hcast : ((Fintype.card ρ - I.card : ℕ) : ℝ) = Fintype.card ρ - I.card := by
    rw [Nat.cast_sub hlt.le]
  calc exScore Y I i * (Fintype.card ρ - I.card) = ∑ _j ∈ U, exScore Y I i := by
        rw [Finset.sum_const, hUc, nsmul_eq_mul, hcast, mul_comm]
    _ ≤ ∑ j ∈ U, exScore Y I j := Finset.sum_le_sum fun j hj => hmin j hj
    _ ≤ ∑ j, exScore Y I j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun j _ _ => hg0 j
    _ ≤ Fintype.card ρ / 2 := hsum

end Exact

section Executable

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

/-- The Gram matrix `∑_{i ∈ 𝓘} v_i v_i†` of the selected rows, exactly. -/
def gramQ (X : Matrix ρ (Fin s) QC) (I : List ρ) : QArr s s :=
  QArr.ofMat fun a c => (I.map fun i => star (X i a) * X i c).sum

/-- The scalar matrix `q I`. -/
def scalarQ (q : ℚ) : Matrix (Fin s) (Fin s) QC := diagonal fun _ => QC.ofQ q

/-- The real part of the trace. -/
def trQ (M : Matrix (Fin s) (Fin s) QC) : ℚ := (∑ a, M a a).re

/-- The real part of `v M v†`. -/
def quadQ (v : Fin s → QC) (M : Matrix (Fin s) (Fin s) QC) : ℚ :=
  (∑ a, ∑ c, v a * M a c * star (v c)).re

/-- The data shared by all scores of one step: the approximate inverses, `R̃²` and `b̃`. -/
structure ScoreData (s : ℕ) where
  At : QArr s s
  Rt : QArr s s
  R2 : QArr s s
  bt : ℚ

/-- The approximate inverses at the selected list `𝓘` (`j = |𝓘|`, `u = (4s + 4j)/d`, `Δ = 4/d`). -/
def scoreData (X : Matrix ρ (Fin s) QC) (d bits dbl : ℕ) (I : List ρ) : ScoreData s :=
  let u : ℚ := (4 * s + 4 * I.length) / d
  let T := (gramQ X I).get
  let At := neuInv bits dbl (scalarQ u - T)
  let Rt := neuInv bits dbl (scalarQ (u + 4 / d) - T)
  ⟨At, Rt, QArr.ofMat (Rt.get * Rt.get), trQ At.get - trQ Rt.get⟩

/-- The approximate score of a row with entries `v`. -/
def apxScore (D : ScoreData s) (v : Fin s → QC) : ℚ := quadQ v D.Rt.get + quadQ v D.R2.get / D.bt

/-- The precision parameters for dimension `d`: `k = ⌈log₂(d(2⌈log₂ d⌉ + 1))⌉` doublings and
`b = 3k + 6⌈log₂ d⌉ + 6` fractional bits. -/
def selDbl (d : ℕ) : ℕ := Nat.clog 2 (d * (2 * Nat.clog 2 d + 1))

def selBits (d : ℕ) : ℕ := 3 * selDbl d + 6 * Nat.clog 2 d + 6

/-- **One greedy step**: the first unused row in the scan order `rows` whose approximate score is
below `3/4` (with a fixed default if there is none). -/
def selStep (X : Matrix ρ (Fin s) QC) (rows : List ρ) (dflt : ρ) (d : ℕ) (I : List ρ) : ρ :=
  let D := scoreData X d (selBits d) (selDbl d) I
  match rows.find? (fun i => !(I.contains i) && decide (apxScore D (X i) < 3 / 4)) with
  | some i => i
  | none => dflt

/-- **The greedy row choice**: `j` steps. -/
def selRows (X : Matrix ρ (Fin s) QC) (rows : List ρ) (dflt : ρ) (d : ℕ) : ℕ → List ρ
  | 0 => []
  | j + 1 =>
    let I := selRows X rows dflt d j
    I ++ [selStep X rows dflt d I]

end Executable

section Bridge

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

theorem cm_gramQ (X : Matrix ρ (Fin s) QC) {I : List ρ} (hI : I.Nodup) :
    cm (gramQ X I).get = rowGram (cm X) I.toFinset := by
  have hmat : (gramQ X I).get = Matrix.of fun a c => (I.map fun i => star (X i a) * X i c).sum :=
    QArr.get_ofMat _
  rw [hmat]
  ext a c
  simp only [cm_apply, Matrix.of_apply, rowGram, Matrix.sum_apply, Matrix.mul_apply, rowVec,
    conjTranspose_apply, Matrix.of_apply, Fintype.univ_punit, Finset.sum_singleton]
  rw [List.sum_toFinset _ hI]
  have := map_list_sum QC.toCHom (I.map fun i => star (X i a) * X i c)
  simp only [QC.toCHom_apply, List.map_map] at this
  rw [this]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [QC.toC_mul, QC.toC_star]

theorem cm_scalarQ (q : ℚ) :
    cm (scalarQ q : Matrix (Fin s) (Fin s) QC) = ((q : ℝ)) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
  ext a c
  by_cases h : a = c
  · subst h
    simp [scalarQ, QC.toC_ofQ, Matrix.smul_apply]
  · simp [scalarQ, diagonal_apply_ne _ h, Matrix.one_apply_ne h, QC.toC_zero, Matrix.smul_apply]

theorem trQ_cast (M : Matrix (Fin s) (Fin s) QC) : ((trQ M : ℚ) : ℝ) = rtr (cm M) := by
  simp only [trQ, rtr, Matrix.trace, Matrix.diag, cm_apply]
  rw [← QC.toC_sum]
  rfl

theorem quadQ_cast (X : Matrix ρ (Fin s) QC) (i : ρ) (M : Matrix (Fin s) (Fin s) QC) :
    ((quadQ (X i) M : ℚ) : ℝ) = rowQuad (cm X) i (cm M) := by
  have e : trace (rowVec (cm X) i * cm M * (rowVec (cm X) i)ᴴ) =
      QC.toC (∑ a, ∑ c, X i a * M a c * star (X i c)) := by
    rw [QC.toC_sum]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, rowVec, conjTranspose_apply,
      Matrix.of_apply, cm_apply, Fintype.univ_punit, Finset.sum_singleton, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [QC.toC_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [QC.toC_mul, QC.toC_mul, QC.toC_star]
  rw [rowQuad, e]
  rfl

end Bridge

section Approx

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem rowQuad_sub {ρ' : Type*} [Fintype ρ'] [DecidableEq ρ'] (Y : Matrix ρ' σ ℂ) (i : ρ') (M M' : Matrix σ σ ℂ) :
    rowQuad Y i M - rowQuad Y i M' = rowQuad Y i (M - M') := by
  simp only [rowQuad, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem abs_rowQuad_le {ρ' : Type*} [Fintype ρ'] [DecidableEq ρ'] {Y : Matrix ρ' σ ℂ} (hY : ‖Y‖ ≤ 1) (i : ρ')
    (M : Matrix σ σ ℂ) : |rowQuad Y i M| ≤ ‖M‖ := by
  have hv : ‖rowVec Y i‖ ≤ 1 := by
    have : rowVec Y i = Y.submatrix (fun _ : Unit => i) id := rfl
    rw [this]
    exact (norm_submatrix_le Y (fun _ _ _ => rfl) Function.injective_id).trans hY
  have htr : trace (rowVec Y i * M * (rowVec Y i)ᴴ) = (rowVec Y i * M * (rowVec Y i)ᴴ) () () := by
    simp [Matrix.trace]
  calc |rowQuad Y i M| ≤ ‖trace (rowVec Y i * M * (rowVec Y i)ᴴ)‖ := Complex.abs_re_le_norm _
    _ = ‖(rowVec Y i * M * (rowVec Y i)ᴴ) () ()‖ := by rw [htr]
    _ ≤ ‖rowVec Y i * M * (rowVec Y i)ᴴ‖ := norm_entry_unit_le _
    _ ≤ ‖rowVec Y i‖ * ‖M‖ * ‖(rowVec Y i)ᴴ‖ := by
        refine (norm_mul_le' _ _).trans ?_
        gcongr
        exact norm_mul_le' _ _
    _ ≤ 1 * ‖M‖ * 1 := by
        gcongr
        rw [norm_conjTranspose']; exact hv
    _ = ‖M‖ := by ring

theorem abs_rtr_le (M : Matrix σ σ ℂ) : |rtr M| ≤ Fintype.card σ * ‖M‖ := by
  calc |rtr M| ≤ ‖trace M‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a, ‖M a a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : σ, ‖M‖ := Finset.sum_le_sum fun a _ => norm_apply_le_norm M a a
    _ = Fintype.card σ * ‖M‖ := by simp [Finset.card_univ]

theorem norm_mul_self_sub_le {R R' : Matrix σ σ ℂ} {ε c : ℝ} (hR : ‖R‖ ≤ c) (h : ‖R' - R‖ ≤ ε) :
    ‖R' * R' - R * R‖ ≤ ε * (2 * c + ε) := by
  have hR' : ‖R'‖ ≤ c + ε := by have := norm_sub_norm_le R' R; linarith
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  have hc : 0 ≤ c := (norm_nonneg _).trans hR
  have e : R' * R' - R * R = R' * (R' - R) + (R' - R) * R := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [e]
  calc ‖R' * (R' - R) + (R' - R) * R‖ ≤ ‖R'‖ * ‖R' - R‖ + ‖R' - R‖ * ‖R‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))
    _ ≤ (c + ε) * ε + ε * c := by gcongr
    _ = ε * (2 * c + ε) := by ring

/-- The real arithmetic of the score comparison. -/
theorem score_err_real {q₁ q₂ b q₁' q₂' b' ε D s : ℝ} (hD : 4 ≤ D) (hs : 0 ≤ s) (hsD : s ≤ D)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (16 * D ^ 5)) (h₁ : |q₁' - q₁| ≤ ε)
    (h₂ : |q₂' - q₂| ≤ ε * (D / 2 + 1)) (hb : |b' - b| ≤ 2 * s * ε) (hq₂0 : 0 ≤ q₂)
    (hq₂ : q₂ ≤ D ^ 2 / 16) (hb4 : 4 / D ≤ b) :
    |(q₁' + q₂' / b') - (q₁ + q₂ / b)| ≤ 1 / 16 := by
  have hD0 : 0 < D := by linarith
  have hD5 : (4 : ℝ) ^ 5 ≤ D ^ 5 := pow_le_pow_left₀ (by norm_num) hD 5
  have hD5' : 0 < D ^ 5 := by positivity
  have hεD : ε * D ^ 5 ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * D ^ 5)] at hε
    nlinarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb4
  -- `b' ≥ 2/D`
  have h2s : 2 * s * ε ≤ 2 / D := by
    have h1 : 2 * s * ε ≤ 2 * D * ε := by nlinarith
    have h2 : 2 * D * ε ≤ 2 / D := by
      rw [le_div_iff₀ hD0]
      have : D ^ 2 ≤ D ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    linarith
  have hb'2 : 2 / D ≤ b' := by
    have := abs_le.1 hb
    have h4 : 4 / D - 2 / D = 2 / D := by ring
    linarith
  have hb'0 : 0 < b' := lt_of_lt_of_le (by positivity) hb'2
  -- the quotient
  have hq : |q₂' / b' - q₂ / b| ≤ |q₂' - q₂| / b' + q₂ * |b' - b| / (b * b') := by
    have e : q₂' / b' - q₂ / b = (q₂' - q₂) / b' + q₂ * (b - b') / (b * b') := by
      field_simp; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hb'0, abs_div, abs_of_pos (mul_pos hb0 hb'0), abs_mul,
      abs_of_nonneg hq₂0, abs_sub_comm b b']
  have hinv1 : 1 / b' ≤ D / 2 := by
    rw [div_le_div_iff₀ hb'0 (by norm_num)]
    have := (div_le_iff₀ hD0).1 hb'2
    linarith
  have hinv2 : 1 / (b * b') ≤ D ^ 2 / 8 := by
    rw [div_le_div_iff₀ (mul_pos hb0 hb'0) (by norm_num)]
    have h1 := (div_le_iff₀ hD0).1 hb4
    have h2 := (div_le_iff₀ hD0).1 hb'2
    have : 4 * 2 ≤ b * D * (b' * D) := by nlinarith
    nlinarith
  have hA : |q₂' - q₂| / b' ≤ ε * (D / 2 + 1) * (D / 2) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul h₂ hinv1 (by positivity) (by positivity)
  have hB : q₂ * |b' - b| / (b * b') ≤ D ^ 2 / 16 * (2 * s * ε) * (D ^ 2 / 8) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul hq₂ hb (abs_nonneg _) (by positivity)) hinv2 (by positivity)
      (by positivity)
  have htot : |(q₁' + q₂' / b') - (q₁ + q₂ / b)| ≤
      ε + ε * (D / 2 + 1) * (D / 2) + D ^ 2 / 16 * (2 * s * ε) * (D ^ 2 / 8) := by
    have e : (q₁' + q₂' / b') - (q₁ + q₂ / b) = (q₁' - q₁) + (q₂' / b' - q₂ / b) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  refine htot.trans ?_
  -- everything is at most `ε D⁵`
  have hDs : D ^ 2 / 16 * (2 * s * ε) * (D ^ 2 / 8) ≤ ε * D ^ 5 / 64 := by
    have : D ^ 2 / 16 * (2 * s * ε) * (D ^ 2 / 8) = s * ε * D ^ 4 / 64 := by ring
    rw [this]
    have : s * ε * D ^ 4 ≤ D * ε * D ^ 4 := by
      have : 0 ≤ ε * D ^ 4 := by positivity
      nlinarith
    have e5 : D * ε * D ^ 4 = ε * D ^ 5 := by ring
    linarith
  have hD2 : ε * (D / 2 + 1) * (D / 2) ≤ ε * D ^ 5 / 64 := by
    have h1 : (D / 2 + 1) * (D / 2) ≤ D ^ 2 := by nlinarith
    have h2 : D ^ 2 * 64 ≤ D ^ 5 := by
      have : (64 : ℝ) ≤ D ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) hD 3]
      nlinarith
    have : ε * ((D / 2 + 1) * (D / 2)) ≤ ε * (D ^ 5 / 64) := by
      apply mul_le_mul_of_nonneg_left _ hε0; linarith
    linarith
  have hD1 : ε ≤ ε * D ^ 5 / 64 := by
    have : (64 : ℝ) ≤ D ^ 5 := by nlinarith
    have := mul_le_mul_of_nonneg_left this hε0
    linarith
  nlinarith

end Approx

section Params

/-- The precision of the greedy scan suffices: `3^k ρ ≤ 1` and
`6^k ρ + (d/4) exp(-4·2^k/d) ≤ 1/(16 d⁵)` for `k = selDbl d`, `ρ = 2s·2^{-selBits d}`. -/
theorem sel_params {d s : ℕ} (hd : 4 ≤ d) (hsd : s ≤ d) :
    (3 : ℝ) ^ selDbl d * ((s + s) * (1 / 2) ^ selBits d) ≤ 1 ∧
      (6 : ℝ) ^ selDbl d * ((s + s) * (1 / 2) ^ selBits d) +
          d / 4 * Real.exp (-4 * (2 ^ selDbl d : ℕ) / d) ≤ 1 / (16 * (d : ℝ) ^ 5) := by
  set c := Nat.clog 2 d with hc
  set k := selDbl d with hk
  have hdc : d ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) d
  have hdk : d * (2 * c + 1) ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) _
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdcR : (d : ℝ) ≤ 2 ^ c := by exact_mod_cast hdc
  have hbits : selBits d = 3 * k + 6 * c + 6 := rfl
  -- the rounding term
  have h6 : (6 : ℝ) ^ k ≤ 2 ^ (3 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  have hsR : (s + s : ℝ) ≤ 2 * 2 ^ c := by
    have : (s : ℝ) ≤ d := by exact_mod_cast hsd
    linarith
  have hround : (6 : ℝ) ^ k * ((s + s) * (1 / 2) ^ selBits d) ≤ 1 / (32 * (d : ℝ) ^ 5) := by
    rw [hbits]
    have e : (2 : ℝ) ^ (3 * k) * (2 * 2 ^ c * (1 / 2) ^ (3 * k + 6 * c + 6)) =
        1 / (32 * (2 ^ c) ^ 5) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow]
      field_simp
      ring
    have h5 : (d : ℝ) ^ 5 ≤ (2 ^ c) ^ 5 := pow_le_pow_left₀ hd0.le hdcR 5
    calc (6 : ℝ) ^ k * ((s + s) * (1 / 2) ^ (3 * k + 6 * c + 6))
        ≤ 2 ^ (3 * k) * (2 * 2 ^ c * (1 / 2) ^ (3 * k + 6 * c + 6)) := by gcongr
      _ = 1 / (32 * (2 ^ c) ^ 5) := e
      _ ≤ 1 / (32 * (d : ℝ) ^ 5) := by gcongr
  -- the truncation term
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  have hkR : (d : ℝ) * (2 * c + 1) ≤ 2 ^ k := by exact_mod_cast hdk
  have htail : (d : ℝ) / 4 * Real.exp (-4 * (2 ^ k : ℕ) / d) ≤ 1 / (32 * (d : ℝ) ^ 5) := by
    have h1 : Real.exp (-4 * (2 ^ k : ℕ) / d) ≤ Real.exp (-1) ^ (4 * (2 * c + 1)) := by
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.2
      have : (4 * (2 * c + 1) : ℝ) ≤ 4 * (2 ^ k : ℕ) / d := by
        rw [le_div_iff₀ hd0]; push_cast; nlinarith
      have e : -4 * ((2 ^ k : ℕ) : ℝ) / d = -(4 * (2 ^ k : ℕ) / d) := by ring
      rw [e]
      push_cast at this ⊢
      linarith
    have h2 : Real.exp (-1) ^ (4 * (2 * c + 1)) ≤ (1 / 2 : ℝ) ^ (4 * (2 * c + 1)) :=
      pow_le_pow_left₀ (Real.exp_pos _).le hexp1 _
    have h3 : (d : ℝ) / 4 * (1 / 2) ^ (4 * (2 * c + 1)) ≤ 1 / (32 * (d : ℝ) ^ 5) := by
      have hX : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
      have hp : (1 / 2 : ℝ) ^ (4 * (2 * c + 1)) = 1 / (16 * ((2 : ℝ) ^ c) ^ 8) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, one_div]
        congr 1
        ring
      rw [hp, div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (d : ℝ) ^ 6 ≤ (2 ^ c) ^ 6 := pow_le_pow_left₀ hd0.le hdcR 6
      have h68 : ((2 : ℝ) ^ c) ^ 6 ≤ (2 ^ c) ^ 8 := pow_le_pow_right₀ hX (by norm_num)
      have e : (d : ℝ) * (32 * d ^ 5) = 32 * d ^ 6 := by ring
      rw [e]
      have h8 : (0 : ℝ) ≤ ((2 : ℝ) ^ c) ^ 8 := by positivity
      linarith
    calc (d : ℝ) / 4 * Real.exp (-4 * (2 ^ k : ℕ) / d)
        ≤ (d : ℝ) / 4 * (1 / 2) ^ (4 * (2 * c + 1)) := by
          apply mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ ≤ _ := h3
  refine ⟨?_, ?_⟩
  · have h3 : (3 : ℝ) ^ k ≤ 6 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have hρ0 : (0 : ℝ) ≤ (s + s) * (1 / 2) ^ selBits d := by positivity
    have : (1 : ℝ) / (32 * (d : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      linarith
    nlinarith
  · have e : (1 : ℝ) / (32 * (d : ℝ) ^ 5) + 1 / (32 * (d : ℝ) ^ 5) = 1 / (16 * (d : ℝ) ^ 5) := by
      field_simp; ring
    linarith

end Params

section Main

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

/-- **The approximate scores are within `1/16` of the exact scores**, under the
exact barrier invariant at a step `|𝓘| < s` with `8s ≤ d`. -/
theorem apxScore_err {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h8 : 8 * s ≤ Fintype.card ρ) {I : List ρ} (hI : I.Nodup) (hlen : I.length < s)
    (hinv : BarrierInv (cm X) I.toFinset) (i : ρ) :
    |((apxScore (scoreData X (Fintype.card ρ) (selBits (Fintype.card ρ))
        (selDbl (Fintype.card ρ)) I) (X i) : ℚ) : ℝ) - exScore (cm X) I.toFinset i| ≤ 1 / 16 := by
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  set d := Fintype.card ρ with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (by omega : 4 ≤ d)
  set Y := cm X with hY
  set J := I.toFinset with hJdef
  have hJ : J.card = I.length := List.toFinset_card_of_nodup hI
  have hu' : exU (σ := Fin s) J = (4 * s + 4 * I.length) / d := by
    simp only [exU, hJ, Fintype.card_fin]
    rfl
  set Δ : ℝ := 4 / d with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have huΔ : exU (σ := Fin s) J + Δ ≤ 1 := by
    rw [hu', hΔ, ← add_div, div_le_one hd0]
    have h1 : (I.length : ℝ) + 1 ≤ s := by exact_mod_cast hlen
    have h2 : (8 * s : ℝ) ≤ d := by exact_mod_cast h8
    linarith
  -- the computed barrier matrices
  have huQR : (((4 * s + 4 * I.length) / d : ℚ) : ℝ) = exU (σ := Fin s) J := by
    rw [hu']; push_cast; ring
  have hT : cm (gramQ X I).get = rowGram Y J := cm_gramQ X hI
  have hA : cm (scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get) = exA Y J := by
    rw [cm_sub, cm_scalarQ, hT, huQR]; rfl
  have hR : cm (scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get) =
      exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [cm_sub, cm_scalarQ, hT]
    have : ((((4 * s + 4 * I.length) / d + 4 / d : ℚ)) : ℝ) = exU (σ := Fin s) J + Δ := by
      rw [hΔ]; push_cast; rw [← huQR]; push_cast; ring
    rw [this, add_smul]
    simp only [exA]; abel
  -- spectral bounds
  have hT0 : 0 ≤ rowGram Y J := rowGram_nonneg Y J
  obtain ⟨⟨hloA, hupA⟩, ⟨hloR, hupR⟩, hnA, hnR, hR1⟩ :=
    barrier_bounds hT0 hd0 hΔ0 huΔ hinv.1 hinv.2
  have eR : (exU (σ := Fin s) J + Δ) • (1 : Matrix (Fin s) (Fin s) ℂ) - rowGram Y J =
      exA Y J + Δ • 1 := by
    rw [add_smul]; simp only [exA]; abel
  rw [eR] at hloR hupR hnR hR1
  change (4 / d : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ exA Y J at hloA
  change exA Y J ≤ 1 at hupA
  change ‖(exA Y J)⁻¹‖ ≤ d / 4 at hnA
  -- the approximate inverses
  obtain ⟨hρ1, hε⟩ := sel_params (d := d) (s := s) (by omega) (by omega)
  have hAt := neuInv_err (Q := scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get) hd4
    (by rw [hA]; exact hloA) (by rw [hA]; exact hupA) (selBits d) (selDbl d) hρ1
  have hRt := neuInv_err (Q := scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get) hd4
    (by rw [hR]; exact hloR) (by rw [hR]; exact hupR) (selBits d) (selDbl d) hρ1
  rw [hA] at hAt
  rw [hR] at hRt
  set ε := (6 : ℝ) ^ selDbl d * ((s + s) * (1 / 2) ^ selBits d) +
    d / 4 * Real.exp (-4 * (2 ^ selDbl d : ℕ) / d) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    refine hε.trans ?_
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  set At := (neuInv (selBits d) (selDbl d) (scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get)).get
  set Rt := (neuInv (selBits d) (selDbl d)
    (scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get)).get
  set R := exR Y J with hRdef
  have hRe : R = (exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ))⁻¹ := rfl
  rw [← hRe] at hRt hnR hR1
  -- the computed score in complex terms
  have hscore : ((apxScore (scoreData X d (selBits d) (selDbl d) I) (X i) : ℚ) : ℝ) =
      rowQuad Y i (cm Rt) + rowQuad Y i (cm Rt * cm Rt) / (rtr (cm At) - rtr (cm Rt)) := by
    simp only [apxScore, scoreData, QArr.get_ofMat]
    push_cast
    rw [quadQ_cast, quadQ_cast, trQ_cast, trQ_cast, cm_mul]
  have hexs : exScore Y J i =
      rowQuad Y i R + rowQuad Y i (R * R) / (rtr (exA Y J)⁻¹ - rtr R) := rfl
  rw [hscore, hexs]
  -- the four comparisons
  have hR0 : 0 ≤ R := by
    have hpd : (exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ)).PosDef :=
      posDef_of_smul_one_le (by positivity) hloR
    exact (Matrix.nonneg_iff_posSemidef).2 hpd.inv.posSemidef
  have hRH : Rᴴ = R := by
    have := (Matrix.nonneg_iff_posSemidef).1 hR0
    exact this.1
  have hRR : ‖R * R‖ = ‖R‖ ^ 2 := by
    have := norm_conjTranspose_mul_self' R
    rwa [hRH] at this
  have hRR0 : 0 ≤ R * R := by
    have := conjTranspose_mul_self_nonneg R
    rwa [hRH] at this
  have h₁ : |rowQuad Y i (cm Rt) - rowQuad Y i R| ≤ ε := by
    rw [rowQuad_sub]; exact (abs_rowQuad_le hX i _).trans hRt
  have h₂ : |rowQuad Y i (cm Rt * cm Rt) - rowQuad Y i (R * R)| ≤ ε * (d / 2 + 1) := by
    rw [rowQuad_sub]
    refine (abs_rowQuad_le hX i _).trans ?_
    refine (norm_mul_self_sub_le hnR hRt).trans ?_
    have : 2 * (d / 4 : ℝ) + ε ≤ d / 2 + 1 := by linarith
    exact mul_le_mul_of_nonneg_left this hε0
  have hb : |(rtr (cm At) - rtr (cm Rt)) - (rtr (exA Y J)⁻¹ - rtr R)| ≤ 2 * s * ε := by
    have e : (rtr (cm At) - rtr (cm Rt)) - (rtr (exA Y J)⁻¹ - rtr R) =
        rtr (cm At - (exA Y J)⁻¹) - rtr (cm Rt - R) := by rw [rtr_sub, rtr_sub]; ring
    rw [e]
    have h1 := (abs_rtr_le (cm At - (exA Y J)⁻¹)).trans
      (mul_le_mul_of_nonneg_left hAt (Nat.cast_nonneg _))
    have h2 := (abs_rtr_le (cm Rt - R)).trans (mul_le_mul_of_nonneg_left hRt (Nat.cast_nonneg _))
    rw [Fintype.card_fin] at h1 h2
    calc |rtr (cm At - (exA Y J)⁻¹) - rtr (cm Rt - R)|
        ≤ |rtr (cm At - (exA Y J)⁻¹)| + |rtr (cm Rt - R)| := abs_sub _ _
      _ ≤ s * ε + s * ε := add_le_add h1 h2
      _ = 2 * s * ε := by ring
  have hq₂0 : 0 ≤ rowQuad Y i (R * R) := rowQuad_nonneg Y i hRR0
  have hq₂ : rowQuad Y i (R * R) ≤ (d : ℝ) ^ 2 / 16 := by
    have h1 := (le_abs_self _).trans (abs_rowQuad_le hX i (R * R))
    rw [hRR] at h1
    have h2 : ‖R‖ ^ 2 ≤ (d / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnR 2
    nlinarith
  have hb4 : 4 / (d : ℝ) ≤ rtr (exA Y J)⁻¹ - rtr R := by
    obtain ⟨hb', -⟩ := exB_ge hinv (by omega)
    have htr : 1 ≤ rtr (R * R) := by
      have := norm_le_rtr_of_nonneg hRR0
      rw [hRR] at this
      nlinarith
    have : (4 / d : ℝ) * 1 ≤ (4 / d) * rtr (R * R) :=
      mul_le_mul_of_nonneg_left htr (by positivity)
    have hb'' : (4 / d : ℝ) * rtr (R * R) ≤ rtr (exA Y J)⁻¹ - rtr R := hb'
    linarith
  exact score_err_real hd4 (Nat.cast_nonneg _) (by exact_mod_cast (by omega : s ≤ d)) hε0 hε h₁
    h₂ hb hq₂0 hq₂ hb4

/-- **The greedy scan keeps the exact barrier invariant**: for a frame with
`‖X‖ ≤ 1`, `1 ≤ s` and `128 s ≤ d`, after `j ≤ s` steps the selected rows are distinct, there are
`j` of them, and they satisfy the exact barrier invariant of the moving-barrier lemma. -/
theorem selRows_spec {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {rows : List ρ} (hrows : ∀ i, i ∈ rows) (dflt : ρ) :
    ∀ j ≤ s, (selRows X rows dflt (Fintype.card ρ) j).Nodup ∧
      (selRows X rows dflt (Fintype.card ρ) j).length = j ∧
      BarrierInv (cm X) (selRows X rows dflt (Fintype.card ρ) j).toFinset := by
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  set d := Fintype.card ρ with hd
  have hdpos : 0 < d := by omega
  have hYY : (cm X)ᴴ * cm X ≤ 1 := by
    have := (norm_le_iff_conjTranspose_mul_self_le (cm X) zero_le_one).1 hX
    simpa using this
  intro j
  induction j with
  | zero =>
    intro _
    have e : selRows X rows dflt d 0 = [] := rfl
    rw [e, List.toFinset_nil]
    exact ⟨List.nodup_nil, rfl, barrierInv_empty (cm X) hdpos⟩
  | succ j ih =>
    intro hj
    obtain ⟨hnd, hlen, hinv⟩ := ih (by omega)
    set I := selRows X rows dflt d j with hIdef
    have hstep : selRows X rows dflt d (j + 1) = I ++ [selStep X rows dflt d I] := rfl
    rw [hstep]
    set D := scoreData X d (selBits d) (selDbl d) I with hD
    set J := I.toFinset
    have hJ : J.card = j := by rw [List.toFinset_card_of_nodup hnd, hlen]
    -- a good row exists
    obtain ⟨i₀, hi₀J, hi₀⟩ := exists_exScore_le hYY hinv (by rw [hJ]; omega)
    rw [hJ] at hi₀
    have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
    have hsmall : exScore (cm X) J i₀ ≤ 64 / 127 := by
      have h1 : (127 / 128 : ℝ) * d ≤ d - j := by
        have : (128 * j : ℝ) ≤ d := by exact_mod_cast (by omega : 128 * j ≤ d)
        linarith
      have h2 : 0 ≤ exScore (cm X) J i₀ := (sum_exScore_le hYY hinv hdpos).1 i₀
      have h3 : exScore (cm X) J i₀ * ((127 / 128 : ℝ) * d) ≤ d / 2 :=
        (mul_le_mul_of_nonneg_left h1 h2).trans hi₀
      have h4 : exScore (cm X) J i₀ * ((127 / 128 : ℝ) * d) =
          (exScore (cm X) J i₀ * (127 / 128)) * d := by ring
      rw [h4] at h3
      have h5 : exScore (cm X) J i₀ * (127 / 128) ≤ 1 / 2 := by
        by_contra hc
        push Not at hc
        have : (1 / 2 : ℝ) * d < (exScore (cm X) J i₀ * (127 / 128)) * d :=
          mul_lt_mul_of_pos_right hc hdR
        linarith
      linarith
    have herr := apxScore_err hX hs1 (by omega) hnd (by omega) hinv i₀
    have h34 : ((3 / 4 : ℚ) : ℝ) = 3 / 4 := by norm_num
    have hgood : apxScore D (X i₀) < 3 / 4 := by
      have h := (abs_le.1 herr).2
      have : ((apxScore D (X i₀) : ℚ) : ℝ) < 3 / 4 := by linarith
      rw [← h34] at this
      exact (Rat.cast_lt (K := ℝ)).1 this
    have hi₀I : i₀ ∉ I := fun h => hi₀J (List.mem_toFinset.2 h)
    -- the scan returns a row passing the test
    have hsome : (rows.find? fun i => !(I.contains i) && decide (apxScore D (X i) < 3 / 4)).isSome := by
      rw [List.find?_isSome]
      exact ⟨i₀, hrows i₀, by simp [hi₀I, hgood]⟩
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hsome
    have hpi := List.find?_some hi
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hpi
    obtain ⟨hiI', hgi⟩ := hpi
    have hiI : i ∉ I := by simpa using hiI'
    have hsel : selStep X rows dflt d I = i := by
      simp only [selStep]
      rw [← hD, hi]
    rw [hsel]
    have hiJ : i ∉ J := fun h => hiI (List.mem_toFinset.1 h)
    have hexi : exScore (cm X) J i < 1 := by
      have h := (abs_le.1 (apxScore_err hX hs1 (by omega) hnd (by omega) hinv i)).1
      have : ((apxScore D (X i) : ℚ) : ℝ) < 3 / 4 := by
        rw [← h34]; exact (Rat.cast_lt (K := ℝ)).2 hgi
      linarith
    refine ⟨?_, by simp [hlen], ?_⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton i, fun a ha b hb => by
        rw [List.mem_singleton] at hb; rintro rfl; exact hiI (hb ▸ ha)⟩
    · have e : (I ++ [i]).toFinset = insert i J := by
        rw [List.toFinset_append]; ext x; simp [J]
      rw [e]
      exact barrierInv_insert hinv hdpos hiJ hexi

/-- **The selected rows of the frame have small norm**: `‖X_𝓘‖² < 8s/d`. -/
theorem selRows_norm {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {rows : List ρ} (hrows : ∀ i, i ∈ rows) (dflt : ρ) :
    (selRows X rows dflt (Fintype.card ρ) s).Nodup ∧
      (selRows X rows dflt (Fintype.card ρ) s).length = s ∧
      ‖restrictRows (cm X) (selRows X rows dflt (Fintype.card ρ) s).toFinset‖ ^ 2 <
        8 * Fintype.card (Fin s) / Fintype.card ρ := by
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  obtain ⟨hnd, hlen, hinv⟩ := selRows_spec hX hs1 h128 hrows dflt s le_rfl
  refine ⟨hnd, hlen, ?_⟩
  set I := (selRows X rows dflt (Fintype.card ρ) s).toFinset
  have hIc : I.card = Fintype.card (Fin s) := by
    rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_fin]
  have hpd := hinv.1
  change ((4 * Fintype.card (Fin s) + 4 * I.card) / Fintype.card ρ : ℝ) •
    (1 : Matrix (Fin s) (Fin s) ℂ) - rowGram (cm X) I |>.PosDef at hpd
  rw [hIc] at hpd
  rw [← norm_conjTranspose_mul_self', restrictRows_gram]
  have := norm_lt_of_posDef_sub (rowGram_nonneg (cm X) I) hpd
  calc ‖rowGram (cm X) I‖ < (4 * Fintype.card (Fin s) + 4 * Fintype.card (Fin s)) /
      Fintype.card ρ := this
    _ = 8 * Fintype.card (Fin s) / Fintype.card ρ := by ring

end Main

end Exec

end LinearQuerySynthesis
