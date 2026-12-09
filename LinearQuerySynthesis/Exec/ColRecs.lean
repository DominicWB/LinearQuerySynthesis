/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.AmpRecs
import LinearQuerySynthesis.Exec.FeedbackStep

/-!
# The executable column records of a stage (Appendix D.1)

The column state of the index `x = inr i` at the phase point `z` has the success amplitudes
`½ √m conj((Z (DZ)^{m-1} C)_{i a})` for `1 ≤ m ≤ L`. The evaluator computes the row
`u_h ≈ e_i Z (DZ)^h` by rounded vector-matrix products with the computed phases `Z̃`
(`pathRow`), then `g_h ≈ u_h C` (`pathOut`):

* `pathRow_err`: `‖ũ_h - e_i Z (D Z)^h‖ ≤ (h + 1)(ε_Z + ρ)` when `‖D‖ ≤ 9/16`, `‖Z̃ - Z‖ ≤ ε_Z ≤ 1/2`
  and `ρ = (1 + s) 2^{-b}` is the rounding of one row;
* `colAmpQ_err`: the computed amplitudes are within `(L+1)² (2ε_Z + 4ρ')` of the column amplitudes
  of the supplied matrix (exact phases), `ρ' = (1 + s + k) 2^{-b}`.

`colRecsQ` builds the records with `ampRecs` (masses `(m/4)|g|²`, phases from `angleIdx`), and
`colRecsQ_good` gives the stage tolerance: the records are valid and prepare the column state of
the exact `V` within `θ + √(2D₀/Q) + 2(L+1)² e + (L+1)²(2ε_Z + 4ρ')`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Exec

open Matrix

section PathRow

variable {s : ℕ}

/-- The computed rows `ũ_h ≈ e_i Z (DZ)^h`, with `X = D̃ Z̃` and rounding to `b` bits. -/
def pathRow (b : ℕ) (Zt X : QArr s s) (i : Fin s) : ℕ → QArr 1 s
  | 0 => QArr.ofMat (Matrix.of fun _ j => Zt.get i j)
  | h + 1 => QArr.ofMat (rndM b ((pathRow b Zt X i h).get * X.get))

theorem submatrix_mul_id {m n l : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n l ℂ)
    {m' : Type*} (r : m' → m) : (A * B).submatrix r id = A.submatrix r id * B := by
  ext a b; simp [Matrix.mul_apply]

theorem row_inj (i : Fin s) : Function.Injective (fun _ : Fin 1 => i) := fun a b _ =>
  Subsingleton.elim a b

/-- **The rounded rows are accurate**. -/
theorem pathRow_err {D Z : Matrix (Fin s) (Fin s) ℂ} (hD : ‖D‖ ≤ 9 / 16) (hZ : ‖Z‖ ≤ 1)
    {Zt X : QArr s s} {εZ : ℝ} (hZt : ‖cm Zt.get - Z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
    (hX : cm X.get = D * cm Zt.get) (b : ℕ) (i : Fin s) (h : ℕ) :
    ‖cm (pathRow b Zt X i h).get - (Z * (D * Z) ^ h).submatrix (fun _ : Fin 1 => i) id‖ ≤
      (h + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ b) := by
  have hρ0 : (0 : ℝ) ≤ (1 + s) * (1 / 2 : ℝ) ^ b := by positivity
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hZt1 : ‖cm Zt.get‖ ≤ 3 / 2 := by
    have := norm_sub_norm_le (cm Zt.get) Z; linarith
  have hDZt : ‖D * cm Zt.get‖ ≤ 1 :=
    (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D, norm_nonneg (cm Zt.get)])
  have hDZ : ‖D * Z‖ ≤ 1 := (norm_mul_le' _ _).trans (by nlinarith [norm_nonneg D, norm_nonneg Z])
  induction h with
  | zero =>
    have e : cm (pathRow b Zt X i 0).get - (Z * (D * Z) ^ 0).submatrix (fun _ : Fin 1 => i) id =
        (cm Zt.get - Z).submatrix (fun _ : Fin 1 => i) id := by
      ext a j; simp [pathRow, cm]
    rw [e]
    refine (norm_submatrix_le _ (row_inj i) Function.injective_id).trans ?_
    simp only [Nat.cast_zero, zero_add, one_mul]
    linarith
  | succ h ih =>
    have hu : ‖(Z * (D * Z) ^ h).submatrix (fun _ : Fin 1 => i) id‖ ≤ 1 :=
      (norm_submatrix_le _ (row_inj i) Function.injective_id).trans
        (norm_mul_le_of_norm_le_one hZ (norm_pow_le_one hDZ h))
    have hrnd := rndM_err b ((pathRow b Zt X i h).get * X.get)
    simp only [Fintype.card_fin] at hrnd
    have e1 : (Z * (D * Z) ^ (h + 1)).submatrix (fun _ : Fin 1 => i) id =
        (Z * (D * Z) ^ h).submatrix (fun _ : Fin 1 => i) id * (D * Z) := by
      rw [← submatrix_mul_id, pow_succ, Matrix.mul_assoc]
    have e2 : cm ((pathRow b Zt X i h).get * X.get) =
        cm (pathRow b Zt X i h).get * (D * cm Zt.get) := by rw [cm_mul, hX]
    set u := (Z * (D * Z) ^ h).submatrix (fun _ : Fin 1 => i) id with hudef
    set ut := cm (pathRow b Zt X i h).get with hut
    have hsplit : cm (pathRow b Zt X i (h + 1)).get - u * (D * Z) =
        (cm (rndM b ((pathRow b Zt X i h).get * X.get)) -
          cm ((pathRow b Zt X i h).get * X.get)) +
        ((ut - u) * (D * cm Zt.get) + u * (D * (cm Zt.get - Z))) := by
      rw [e2]
      simp only [pathRow, QArr.get_ofMat]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [e1, hsplit]
    have t2 : ‖(ut - u) * (D * cm Zt.get)‖ ≤ (h + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ b) :=
      norm_mul_le_of_norm_le_one_right ih hDZt
    have t3 : ‖u * (D * (cm Zt.get - Z))‖ ≤ εZ := by
      refine norm_mul_le_of_norm_le_one hu ?_
      refine (norm_mul_le' _ _).trans ?_
      nlinarith [norm_nonneg D, norm_nonneg (cm Zt.get - Z)]
    calc _ ≤ ‖cm (rndM b ((pathRow b Zt X i h).get * X.get)) -
          cm ((pathRow b Zt X i h).get * X.get)‖ +
          (‖(ut - u) * (D * cm Zt.get)‖ + ‖u * (D * (cm Zt.get - Z))‖) :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
      _ ≤ (1 + s) * (1 / 2 : ℝ) ^ b + ((h + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ b) + εZ) :=
          add_le_add (by exact_mod_cast hrnd) (add_le_add t2 t3)
      _ = ((h + 1 : ℕ) + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ b) := by push_cast; ring

/-- The computed path row `g_h ≈ u_h C`. -/
def pathOut {k : ℕ} (b : ℕ) (u : QArr 1 s) (C : QArr s k) : QArr 1 k :=
  QArr.ofMat (rndM b (u.get * C.get))

/-- **The path rows are accurate**: `‖g̃_h - (Z (DZ)^h C)_{i,:}‖ ≤ (2h + 3)(ε_Z + ρ')`. -/
theorem pathOut_err {k : ℕ} {D Z : Matrix (Fin s) (Fin s) ℂ} (hD : ‖D‖ ≤ 9 / 16) (hZ : ‖Z‖ ≤ 1)
    {Zt X : QArr s s} {εZ : ℝ} (hZt : ‖cm Zt.get - Z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
    (hX : cm X.get = D * cm Zt.get) {Ct : QArr s k} (hC : ‖cm Ct.get‖ ≤ 2) (b : ℕ) (i : Fin s)
    (h : ℕ) :
    ‖cm (pathOut b (pathRow b Zt X i h) Ct).get -
        (Z * (D * Z) ^ h * cm Ct.get).submatrix (fun _ : Fin 1 => i) id‖ ≤
      (2 * h + 3) * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ b) := by
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hrow := pathRow_err hD hZ hZt hεZ hX b i h
  have hrnd := rndM_err b ((pathRow b Zt X i h).get * Ct.get)
  simp only [Fintype.card_fin] at hrnd
  have e : cm (pathOut b (pathRow b Zt X i h) Ct).get -
      (Z * (D * Z) ^ h * cm Ct.get).submatrix (fun _ : Fin 1 => i) id =
      (cm (rndM b ((pathRow b Zt X i h).get * Ct.get)) - cm ((pathRow b Zt X i h).get * Ct.get)) +
        (cm (pathRow b Zt X i h).get - (Z * (D * Z) ^ h).submatrix (fun _ : Fin 1 => i) id) *
          cm Ct.get := by
    rw [submatrix_mul_id, cm_mul]
    simp only [pathOut, QArr.get_ofMat, Matrix.sub_mul]
    abel
  rw [e]
  have hb0 : (0 : ℝ) ≤ (1 / 2) ^ b := by positivity
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hρ1 : (1 + (s : ℝ)) * (1 / 2) ^ b ≤ (1 + s + k) * (1 / 2) ^ b := by nlinarith
  have hρ2 : (1 + (k : ℝ)) * (1 / 2) ^ b ≤ (1 + s + k) * (1 / 2) ^ b := by nlinarith
  have hpos : (0 : ℝ) ≤ (1 + s + k) * (1 / 2) ^ b := by positivity
  calc _ ≤ ‖cm (rndM b ((pathRow b Zt X i h).get * Ct.get)) -
        cm ((pathRow b Zt X i h).get * Ct.get)‖ +
        ‖(cm (pathRow b Zt X i h).get - (Z * (D * Z) ^ h).submatrix (fun _ : Fin 1 => i) id)‖ *
          ‖cm Ct.get‖ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le' _ _))
    _ ≤ (1 + k) * (1 / 2 : ℝ) ^ b + (h + 1) * (εZ + (1 + s) * (1 / 2 : ℝ) ^ b) * 2 := by
        refine add_le_add (by exact_mod_cast hrnd) ?_
        exact mul_le_mul hrow hC (norm_nonneg _) (by positivity)
    _ ≤ (2 * h + 3) * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ b) := by
        have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
        nlinarith

end PathRow


section ColRecs

variable {k s L : ℕ}

/-- The computed path row of degree `m ≥ 1` for the index `i`, `g̃_{m-1} ≈ (Z (DZ)^{m-1} C)_{i,:}`. -/
def colRow (bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s) (m : ℕ) : QArr 1 k :=
  pathOut bR (pathRow bR Zt X i (m - 1)) Ct

/-- The masses of the computed column state of `inr i`: `(m/4) |g̃_{m-1, a}|²`. -/
def colMassQ (bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) : ℚ :=
  if (ma.1 : ℕ) = 0 then 0
  else ((ma.1 : ℕ) : ℚ) / 4 * QC.normSq ((colRow bR Zt X Ct i ma.1).get 0 ma.2)

/-- The phase residues of the computed column state of `inr i` (`angleIdx` of `conj g̃`). -/
def colPhQ (prec bB bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) : ℕ :=
  if (ma.1 : ℕ) = 0 then 0 else angleIdx prec bB (star ((colRow bR Zt X Ct i ma.1).get 0 ma.2))

/-- The amplitudes of the computed column state, `½ √m conj(g̃_{m-1, a})` (only their masses and
phases are computed). -/
noncomputable def colAmpQ (bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) : ℂ :=
  if (ma.1 : ℕ) = 0 then 0
  else (1 / 2 : ℂ) * ((Real.sqrt (ma.1 : ℕ) : ℝ) : ℂ) *
    star (QC.toC ((colRow bR Zt X Ct i ma.1).get 0 ma.2))

/-- The scan order of the column labels. -/
def colLabels (L k : ℕ) : List ((Fin (L + 1) × Fin k) ⊕ Unit) := labelsOf (prodLabels (L + 1) k)

theorem colLabels_nodup : (colLabels L k).Nodup := labelsOf_nodup (prodLabels_nodup _ _)

theorem mem_colLabels (x : (Fin (L + 1) × Fin k) ⊕ Unit) : x ∈ colLabels L k :=
  mem_labelsOf mem_prodLabels x

/-- The masses of the column state of a kept index `inl b`: `1/4` at `(0, b)`. -/
def keptMass (b : Fin k) (ma : Fin (L + 1) × Fin k) : ℚ :=
  if (ma.1 : ℕ) = 0 ∧ ma.2 = b then 1 / 4 else 0

/-- **The executable column records** of the index `x` at the phase point `z` for the supplied
matrix `Vq` (phases with `bZ` bits on the grid `2^K`, rows with `bR` bits, phase residues at
resolution `2^{bB}` with angle precision `prec`). -/
def colRecsQ (Q prec bB bR bZ K P : ℕ) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) : Recs ((Fin (L + 1) × Fin k) ⊕ Unit) :=
  match x with
  | Sum.inl (Sum.inl b) => ampRecs Q (colLabels L k) (keptMass b) (fun _ => 0)
  | Sum.inl (Sum.inr i) =>
    ampRecs Q (colLabels L k)
      (colMassQ bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
      (colPhQ prec bB bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
  | Sum.inr _ => ampRecs Q (colLabels L k) (fun _ => 0) (fun _ => 0)

theorem colMassQ_eq (bR : ℕ) (Zt X : QArr s s) (Ct : QArr s k) (i : Fin s)
    (ma : Fin (L + 1) × Fin k) :
    ((colMassQ bR Zt X Ct i ma : ℚ) : ℝ) = ‖colAmpQ bR Zt X Ct i ma‖ ^ 2 := by
  unfold colMassQ colAmpQ
  split_ifs with h
  · simp
  · have h4 : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow, norm_sq_ofReal_sqrt (Nat.cast_nonneg _),
      ← QC.normSq_eq, h4, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
    ring

variable (P : ℕ) {K : ℕ}

/-- **The computed column amplitudes are accurate** (exact phases and exact matrix data
excepted): within `(L+1)²(ε_Z + ρ')` of the column amplitudes of `W = cm Vq`. -/
theorem colAmpQ_err {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (hC : ‖blkC (cm Vq)‖ ≤ 2) (z : Grid (2 ^ K) L) {bZ : ℕ}
    {εZ : ℝ} (hZt : ‖cm (phaseQ (s := s) bZ K P z).get - gridPhase P z‖ ≤ εZ)
    (hεZ : εZ ≤ 1 / 2) (bR : ℕ) (i : Fin s) :
    ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma -
      colAmp P (cm Vq) (Sum.inr i) z ma‖ ^ 2 ≤
      (((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR)) ^ 2 := by
  set Zt := phaseQ (s := s) bZ K P z with hZtdef
  set X := QArr.ofMat (Vq.toBlocks₂₂ * Zt.get) with hXdef
  set Ct := QArr.ofMat Vq.toBlocks₂₁ with hCtdef
  set ρ := εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR with hρ
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hρ0 : 0 ≤ ρ := by positivity
  have hZ1 : ‖gridPhase (M := 2 ^ K) (L := L) (s := s) P z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (gridPhase_mem_unitaryGroup P z)
  have hX : cm X.get = blkD (cm Vq) * cm Zt.get := by rw [hXdef, QArr.get_ofMat, cm_mul]; rfl
  have hCt : cm Ct.get = blkC (cm Vq) := by rw [hCtdef, QArr.get_ofMat]; rfl
  have hCt2 : ‖cm Ct.get‖ ≤ 2 := by rw [hCt]; exact hC
  have hterm : ∀ m : Fin (L + 1), ∑ a : Fin k, ‖colAmpQ bR Zt X Ct i (m, a) -
      colAmp P (cm Vq) (Sum.inr i) z (m, a)‖ ^ 2 ≤ (L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2 := by
    intro m
    by_cases hm : (m : ℕ) = 0
    · have h0 : ∀ a : Fin k, colAmpQ bR Zt X Ct i (m, a) - colAmp P (cm Vq) (Sum.inr i) z (m, a) =
          0 := fun a => by simp [colAmpQ, colAmp, inCol, hm]
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    · have hmL : (m : ℕ) ≤ L := Nat.lt_succ_iff.1 m.2
      have hrow := pathOut_err hD hZ1 hZt hεZ hX hCt2 bR i ((m : ℕ) - 1)
      obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin 1) (Fin k) ℂ,
          R = cm (pathOut bR (pathRow bR Zt X i ((m : ℕ) - 1)) Ct).get -
            (gridPhase P z * (blkD (cm Vq) * gridPhase P z) ^ ((m : ℕ) - 1) *
              cm Ct.get).submatrix (fun _ : Fin 1 => i) id := ⟨_, rfl⟩
      rw [← hR] at hrow
      have hRb : ‖R‖ ≤ (2 * L + 1) * ρ := by
        refine hrow.trans ?_
        have h1 : (((m : ℕ) - 1 : ℕ) : ℝ) + 1 ≤ L := by
          have : (m : ℕ) - 1 + 1 ≤ L := by omega
          exact_mod_cast this
        have : (2 * (((m : ℕ) - 1 : ℕ) : ℝ) + 3) ≤ 2 * L + 1 := by linarith
        exact mul_le_mul_of_nonneg_right this hρ0
      have e1 : ∀ a : Fin k, colAmpQ bR Zt X Ct i (m, a) - colAmp P (cm Vq) (Sum.inr i) z (m, a) =
          (1 / 2 : ℂ) * ((Real.sqrt (m : ℕ) : ℝ) : ℂ) * star (R 0 a) := fun a => by
        rw [hR, hCt]
        simp only [colAmpQ, colAmp, inCol, hm, ite_false, hdeg, Matrix.sub_apply,
          Matrix.submatrix_apply, id, star_sub, colRow, pathMatrix, cm, Matrix.map_apply]
        ring
      have hsq : ∀ a : Fin k, ‖(1 / 2 : ℂ) * ((Real.sqrt (m : ℕ) : ℝ) : ℂ) * star (R 0 a)‖ ^ 2 =
          1 / 4 * ((m : ℕ) : ℝ) * ‖R 0 a‖ ^ 2 := fun a => by
        rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow, norm_sq_ofReal_sqrt (Nat.cast_nonneg _)]
        norm_num
      have hsum := sum_row_normSq_le R 0
      have hmR : ((m : ℕ) : ℝ) ≤ L := by exact_mod_cast hmL
      calc ∑ a : Fin k, ‖colAmpQ bR Zt X Ct i (m, a) - colAmp P (cm Vq) (Sum.inr i) z (m, a)‖ ^ 2
          = ∑ a : Fin k, 1 / 4 * ((m : ℕ) : ℝ) * ‖R 0 a‖ ^ 2 :=
            Finset.sum_congr rfl fun a _ => by rw [e1 a, hsq a]
        _ = 1 / 4 * ((m : ℕ) : ℝ) * ∑ a : Fin k, ‖R 0 a‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 1 / 4 * L * ((2 * L + 1) * ρ) ^ 2 := by
            gcongr
            exact hsum.trans (pow_le_pow_left₀ (norm_nonneg _) hRb 2)
        _ = (L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2 := by ring
  rw [Fintype.sum_prod_type]
  calc ∑ m : Fin (L + 1), ∑ a : Fin k, ‖colAmpQ bR Zt X Ct i (m, a) -
        colAmp P (cm Vq) (Sum.inr i) z (m, a)‖ ^ 2
      ≤ ∑ _m : Fin (L + 1), (L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2 :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ((L : ℝ) + 1) * ((L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((L : ℝ) + 1) ^ 2 * ρ) ^ 2 := by
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
        have key : ((L : ℝ) + 1) * ((L : ℝ) / 4 * (2 * L + 1) ^ 2) ≤ ((L : ℝ) + 1) ^ 4 := by
          nlinarith [sq_nonneg (L : ℝ), mul_nonneg hL0 (sq_nonneg (L : ℝ))]
        calc ((L : ℝ) + 1) * ((L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2)
            = ((L : ℝ) + 1) * ((L : ℝ) / 4 * (2 * L + 1) ^ 2) * ρ ^ 2 := by ring
          _ ≤ ((L : ℝ) + 1) ^ 4 * ρ ^ 2 := by gcongr
          _ = (((L : ℝ) + 1) ^ 2 * ρ) ^ 2 := by ring

end ColRecs


section ColGood

variable {k s L : ℕ} (P : ℕ) {K : ℕ}

theorem real_div_norm_of_pos {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    ((c : ℂ) * w) / (((‖(c : ℂ) * w‖ : ℝ)) : ℂ) = w / (((‖w‖ : ℝ)) : ℂ) := by
  have hw' : (0 : ℝ) < ‖w‖ := norm_pos_iff.2 hw
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  push_cast
  rw [mul_div_mul_left _ _ hc']

/-- **The executable column records meet the stage tolerance**: for the exact matrix
`V` with `‖D(V)‖ ≤ 1/2` and the supplied `Vq` with `‖Vq - V‖ ≤ e ≤ 1/16`, the records of a valid
index are valid and prepare the column state of `V` within
`θ + √(2D₀/Q) + ε`, where `θ = π/2^{bB} + 2(bB-1)π·28·2^{-prec}` is the phase error and
`ε ≥ 2(L+1)² e + (L+1)²(ε_Z + (1 + s + k)2^{-bR})` the amplitude error. -/
theorem colRecsQ_good {Q prec bB bR bZ : ℕ} [NeZero Q] {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e) (hVe : ‖cm Vq - V‖ ≤ e) (he16 : e ≤ 1 / 16)
    (hLe : (L : ℝ) * e < 1) {εZ : ℝ}
    (hZt : ∀ z : Grid (2 ^ K) L, ‖cm (phaseQ (s := s) bZ K P z).get - gridPhase P z‖ ≤ εZ)
    (hεZ : εZ ≤ 1 / 2) (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {ε : ℝ}
    (hε : 2 * ((L : ℝ) + 1) ^ 2 * e + ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ ε)
    (hε13 : ε ≤ 1 / 3) (x : Fin k ⊕ Fin s) (z : Grid (2 ^ K) L) :
    (colRecsQ Q prec bB bR bZ K P Vq (Sum.inl x) z).Valid Q (2 ^ bB) ∧
      ∑ ma : Fin (L + 1) × Fin k, ‖recAmp Q (2 ^ bB) (colRecsQ Q prec bB bR bZ K P Vq (Sum.inl x) z)
        (Sum.inl ma) - colVec P V x z (Sum.inl ma)‖ ^ 2 ≤
      (Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
        Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin k) ⊕ Unit) / Q) + ε) ^ 2 := by
  have hpi := Real.pi_pos
  set θ := Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans (hZt z)
  have hA0 : 0 ≤ ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) :=
    mul_nonneg (by positivity) (add_nonneg hεZ0 (by positivity))
  have hB0 : 0 ≤ 2 * ((L : ℝ) + 1) ^ 2 * e := mul_nonneg (by positivity) he
  have hε0 : 0 ≤ ε := le_trans (add_nonneg hB0 hA0) hε
  have hB : 0 < 2 ^ bB := by positivity
  have h49 : ∀ x' : Fin k ⊕ Fin s, ∑ ma : Fin (L + 1) × Fin k, ‖colAmp P V x' z ma‖ ^ 2 ≤ 4 / 9 :=
    fun x' => by rw [Fintype.sum_prod_type]; exact prep_norm_sq_le_four_ninths P V hV hD x' z
  cases x with
  | inl b =>
    have hamp : ∀ ma : Fin (L + 1) × Fin k, colAmp P V (Sum.inl b) z ma =
        if (ma.1 : ℕ) = 0 ∧ ma.2 = b then (1 / 2 : ℂ) else 0 := by
      rintro ⟨m, a⟩
      by_cases hm : (m : ℕ) = 0 <;> by_cases hab : a = b <;>
        simp [colAmp, inCol, hdeg, hm, hab]
    have h := ampRecs_good (Q := Q) (B := 2 ^ bB) colLabels_nodup mem_colLabels
      (amp := fun ma => colAmp P V (Sum.inl b) z ma) (mass := keptMass b)
      (fun ma => by
        rw [hamp ma, keptMass]
        split_ifs <;> norm_num)
      ((h49 _).trans (by norm_num)) (ph := fun _ => 0) (fun _ => hB) hB hθ0
      (fun ma hma => by
        rw [hamp ma] at hma ⊢
        split_ifs at hma ⊢ with hc
        · norm_num [binPhase_zero]; exact hθ0
        · exact absurd rfl hma)
      (fun ma => colAmp P V (Sum.inl b) z ma) le_rfl (by simp)
    refine ⟨h.1, h.2.trans ?_⟩
    have : 0 ≤ θ + Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin k) ⊕ Unit) / Q) := by positivity
    gcongr
  | inr i =>
    set Zt := phaseQ (s := s) bZ K P z with hZtdef
    set X := QArr.ofMat (Vq.toBlocks₂₂ * Zt.get) with hXdef
    set Ct := QArr.ofMat Vq.toBlocks₂₁ with hCtdef
    have hDe : ‖blkD (cm Vq) - blkD V‖ ≤ e := by
      have : blkD (cm Vq) - blkD V = (cm Vq - V).toBlocks₂₂ := by ext a b; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hVe
    have hDq : ‖blkD (cm Vq)‖ ≤ 9 / 16 := by
      have := norm_sub_norm_le (blkD (cm Vq)) (blkD V); linarith
    have hCq : ‖blkC (cm Vq)‖ ≤ 2 := by
      have h1 := norm_toBlocks₂₁_le (cm Vq)
      have h2 := norm_sub_norm_le (cm Vq) V
      have h3 := norm_le_one_of_mem_unitaryGroup hV
      calc ‖blkC (cm Vq)‖ ≤ ‖cm Vq‖ := h1
        _ ≤ 2 := by linarith
    have hcomp := colAmpQ_err P hDq hCq z (hZt z) hεZ bR i (L := L)
    have hin := colAmp_perturb P hV hD he (by linarith) hLe hVe (Sum.inr i) z
    have htgt : ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR Zt X Ct i ma -
        colAmp P V (Sum.inr i) z ma‖ ^ 2 ≤ ε ^ 2 := by
      have h := sum_sq_tri hA0 hB0 hcomp hin
      refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun ma _ => ?_) h) ?_
      · congr 2; ring
      · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hS : ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR Zt X Ct i ma‖ ^ 2 ≤ 1 := by
      have h := sum_sq_tri (show (0 : ℝ) ≤ 2 / 3 by norm_num) hε0
        ((h49 (Sum.inr i)).trans (by norm_num)) htgt
      refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun ma _ => ?_) h) ?_
      · congr 2; ring
      · nlinarith
    have h := ampRecs_good (Q := Q) (B := 2 ^ bB) colLabels_nodup mem_colLabels
      (amp := colAmpQ bR Zt X Ct i) (mass := colMassQ bR Zt X Ct i) (colMassQ_eq bR Zt X Ct i)
      hS (ph := colPhQ prec bB bR Zt X Ct i)
      (fun ma => by unfold colPhQ; split_ifs; exacts [hB, Nat.mod_lt _ hB]) hB hθ0
      (fun ma hma => by
        unfold colAmpQ at hma ⊢
        unfold colPhQ
        split_ifs at hma ⊢ with hm
        · exact absurd rfl hma
        · set g := (colRow bR Zt X Ct i ma.1).get 0 ma.2
          have hg : star (QC.toC g) ≠ 0 := fun h0 => hma (by rw [h0, mul_zero])
          have hgq : star g ≠ 0 := fun h0 => hg (by rw [← QC.toC_star, h0, QC.toC_zero])
          have hc : (0 : ℝ) < 1 / 2 * Real.sqrt (ma.1 : ℕ) := by
            have : (0 : ℝ) < Real.sqrt (ma.1 : ℕ) :=
              Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hm)
            positivity
          have e : (1 / 2 : ℂ) * ((Real.sqrt (ma.1 : ℕ) : ℝ) : ℂ) * star (QC.toC g) =
              (((1 / 2 * Real.sqrt (ma.1 : ℕ) : ℝ)) : ℂ) * star (QC.toC g) := by push_cast; ring
          rw [e, real_div_norm_of_pos hc hg, ← QC.toC_star]
          exact angleIdx_err hprec hbB hgq hbε hε1)
      (colAmp P V (Sum.inr i) z) hε0 htgt
    exact ⟨h.1, h.2⟩

end ColGood

end Exec

end LinearQuerySynthesis
