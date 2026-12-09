/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinEncoderRegisters
import LinearQuerySynthesis.StageCircuit

/-!
# The column and row states of one stage on the binary grid

The port of the grid-specific parts of `LinearQuerySynthesis.StageCircuit` that do not depend on
the stage registers (sections `Data`, `Perturb` and the record lemmas of `Bound`) to the binary
grid. The generic lemmas (`norm_sq_ofReal_sqrt`, `lgC`, `sum_norm_sq_ite`, `norm_pow_le_one`,
`pow_mul_perturb`, `one_add_pow_le_three`) are those of that module.

* `colAmp`, `colVec`, `colVecI` (unit vectors, `colVec_norm`, `colVecI_norm`), `rowState`
  (`rowState_norm`), `tgt₀`;
* `pathMatrix_perturb`, **`colAmp_perturb`**: the column amplitudes move by at most `2(L+1)² e`
  when `V` moves by `e`;
* `sum_gridNorm_sq_le`, **`discRecs_colVec_good`**, **`discRecs_rowState_good`**: the records of
  Corollary D.2 meet the stage tolerances.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix

section Data

variable {L nR s : ℕ} {F : Type*} [Field F] [DecidableEq F] (K : Code F s nR) {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The clean target registers of the encoders. -/
def tgt₀ (a₀ : κ) : BGrid L nR × (Fin (L + 1) × κ) := (0, (0, a₀))

/-- The success amplitudes `½ √h_m u_{m,x}(z)_a` of the column state (eq. (D.3)). -/
noncomputable def colAmp (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (x : κ ⊕ Fin s) (z : BGrid L nR)
    (ma : Fin (L + 1) × κ) : ℂ :=
  (1 / 2 : ℂ) * ((Real.sqrt (hdeg ma.1) : ℝ) : ℂ) * inCol K V ma.1 x z ma.2

/-- The column state with its failure amplitude, a unit vector. -/
noncomputable def colVec (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    (Fin (L + 1) × κ) ⊕ Unit → ℂ
  | Sum.inl ma => colAmp K V x z ma
  | Sum.inr _ => ((Real.sqrt (1 - ∑ ma, ‖colAmp K V x z ma‖ ^ 2) : ℝ) : ℂ)

/-- The column state on the whole index register: a fixed default on invalid indices. -/
noncomputable def colVecI (V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ) (i : (κ ⊕ Fin s) ⊕ Fin L)
    (z : BGrid L nR) : (Fin (L + 1) × κ) ⊕ Unit → ℂ :=
  match i with
  | Sum.inl x => colVec K V x z
  | Sum.inr _ => fun l => if l = Sum.inr () then 1 else 0

theorem colVec_norm {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    ∑ l, ‖colVec K V x z l‖ ^ 2 = 1 := by
  have h49 : ∑ ma, ‖colAmp K V x z ma‖ ^ 2 ≤ 4 / 9 := by
    rw [Fintype.sum_prod_type]; exact prep_norm_sq_le_four_ninths K V hV hD x z
  rw [Fintype.sum_sum_type]
  simp only [colVec, Finset.univ_unique, Finset.sum_singleton]
  rw [norm_sq_ofReal_sqrt (by linarith)]
  ring

theorem colVecI_norm {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (i : (κ ⊕ Fin s) ⊕ Fin L) (z : BGrid L nR) :
    ∑ l, ‖colVecI K V i z l‖ ^ 2 = 1 := by
  cases i with
  | inl x => exact colVec_norm K hV hD x z
  | inr _ =>
    simp only [colVecI]
    rw [Finset.sum_eq_single (Sum.inr ())]
    · simp
    · intro l _ hl; simp [hl]
    · simp

/-- The row states. -/
noncomputable def rowState (t : BGrid L nR × (Fin (L + 1) × κ)) : TgR L s κ → ℂ :=
  rowAmp (s := s) K t.1 t.2.1 t.2.2

/-- **The row states are unit vectors**: `t` distinct visited labels and `m - t` dummies, each with
amplitude `1/√m`, or a basis vector. -/
theorem rowAmp_norm (w : BGrid L nR) {m : ℕ} (hm : m ≤ L) (a : κ) :
    ∑ y : (κ ⊕ Fin s) ⊕ Fin L, ‖rowAmp (s := s) K w m a y‖ ^ 2 = 1 := by
  have hind : ∑ y : (κ ⊕ Fin s) ⊕ Fin L,
      ‖(if y = Sum.inl (Sum.inl a) then (1 : ℂ) else 0)‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Sum.inl (Sum.inl a))]
    · simp
    · intro y _ hy; simp [hy]
    · simp
  unfold rowAmp
  split
  · rename_i μ _
    split_ifs with h
    · obtain ⟨hm0, hμc⟩ := h
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add]
      rw [sum_norm_sq_ite (fun i : Fin s => i ∈ μ), sum_norm_sq_ite (fun k : Fin L => (k : ℕ) < m - μ.toFinset.card)]
      have h1 : (Finset.univ.filter fun i : Fin s => i ∈ μ).card = μ.toFinset.card := by
        congr 1; ext i; simp
      have h2 : (Finset.univ.filter fun k : Fin L => (k : ℕ) < m - μ.toFinset.card).card =
          m - μ.toFinset.card := by
        rw [Fin.card_filter_val_lt]; omega
      have ht : μ.toFinset.card ≤ m := hμc ▸ Multiset.toFinset_card_le μ
      have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      rw [h1, h2, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt hm'.le, Nat.cast_sub ht, ← add_mul, add_sub_cancel, mul_inv_cancel₀ hm'.ne']
    · exact hind
  · exact hind

theorem rowState_norm (t : BGrid L nR × (Fin (L + 1) × κ)) : ∑ y, ‖rowState (s := s) K t y‖ ^ 2 = 1 :=
  rowAmp_norm K t.1 (Nat.lt_succ_iff.1 t.2.1.2) t.2.2

end Data

section Perturb
variable {κ : Type*} [Fintype κ] [DecidableEq κ] {s : ℕ}
variable {L nR : ℕ} {F : Type*} [Field F] [DecidableEq F] (K : Code F s nR)

theorem pathMatrix_perturb {D D' : Matrix (Fin s) (Fin s) ℂ} {C C' : Matrix (Fin s) κ ℂ}
    (hD : ‖D‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1 / 2)
    (hDe : ‖D' - D‖ ≤ e) (hC : ‖C‖ ≤ 1) (hCe : ‖C' - C‖ ≤ e) (h : ℕ) (z : BGrid L nR) :
    ‖pathMatrix K.coord K.α D' C' h z - pathMatrix K.coord K.α D C h z‖ ≤ (h + 1) * e * (1 + e) ^ h := by
  have hZ := norm_le_one_of_mem_unitaryGroup (binPhase_mem_unitaryGroup K z)
  have e1 : pathMatrix K.coord K.α D' C' h z - pathMatrix K.coord K.α D C h z = binPhase K.coord K.α z *
      ((D' * binPhase K.coord K.α z) ^ h * C' - (D * binPhase K.coord K.α z) ^ h * C) := by
    simp only [pathMatrix, Matrix.mul_sub, Matrix.mul_assoc]
  rw [e1]
  exact norm_mul_le_of_norm_le_one hZ (pow_mul_perturb hZ hD he he1 hDe hC hCe h)

/-- **The column amplitudes move by at most `2(L+1)² e`** when `V` moves by `e`. -/
theorem colAmp_perturb {V V' : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1 / 2) (hLe : L * e < 1) (hVe : ‖V' - V‖ ≤ e) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    ∑ ma : Fin (L + 1) × κ, ‖colAmp K V' x z ma - colAmp K V x z ma‖ ^ 2 ≤
      (2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2 := by
  cases x with
  | inl b =>
    have h0 : ∀ ma : Fin (L + 1) × κ, colAmp K V' (Sum.inl b) z ma - colAmp K V (Sum.inl b) z ma = 0 :=
      fun ma => by simp [colAmp, inCol]
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    positivity
  | inr i =>
    have hDe : ‖blkD V' - blkD V‖ ≤ e := by
      have : blkD V' - blkD V = (V' - V).toBlocks₂₂ := by ext a b; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hVe
    have hCe : ‖blkC V' - blkC V‖ ≤ e := by
      have : blkC V' - blkC V = (V' - V).toBlocks₂₁ := by ext a b; rfl
      rw [this]; exact (norm_toBlocks₂₁_le _).trans hVe
    have hC : ‖blkC V‖ ≤ 1 :=
      (norm_toBlocks₂₁_le V).trans (norm_le_one_of_mem_unitaryGroup hV)
    have hm : ∀ m : Fin (L + 1), ∑ a : κ, ‖colAmp K V' (Sum.inr i) z (m, a) -
        colAmp K V (Sum.inr i) z (m, a)‖ ^ 2 ≤ 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := by
      intro m
      by_cases hm0 : (m : ℕ) = 0
      · have h0 : ∀ a : κ, colAmp K V' (Sum.inr i) z (m, a) - colAmp K V (Sum.inr i) z (m, a) = 0 :=
          fun a => by simp [colAmp, inCol, hm0]
        simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          Finset.sum_const_zero]
        positivity
      · have hmL : (m : ℕ) ≤ L := Nat.lt_succ_iff.1 m.2
        have e1 : ∀ a : κ, colAmp K V' (Sum.inr i) z (m, a) - colAmp K V (Sum.inr i) z (m, a) =
            (1 / 2 : ℂ) * ((Real.sqrt (m : ℕ) : ℝ) : ℂ) *
              star ((pathMatrix K.coord K.α (blkD V') (blkC V') ((m : ℕ) - 1) z -
                pathMatrix K.coord K.α (blkD V) (blkC V) ((m : ℕ) - 1) z) i a) := fun a => by
          simp only [colAmp, inCol, hm0, ite_false, hdeg, Matrix.sub_apply, star_sub]
          ring
        simp only [e1, norm_mul, norm_star, mul_pow]
        rw [← Finset.mul_sum]
        have hrow := sum_row_normSq_le (pathMatrix K.coord K.α (blkD V') (blkC V') ((m : ℕ) - 1) z -
          pathMatrix K.coord K.α (blkD V) (blkC V) ((m : ℕ) - 1) z) i
        have hpm := pathMatrix_perturb K hD he he1 hDe hC hCe ((m : ℕ) - 1) z
        have hcast : (((m : ℕ) - 1 : ℕ) : ℝ) + 1 = (m : ℕ) := by
          have : 1 ≤ (m : ℕ) := Nat.one_le_iff_ne_zero.2 hm0
          push_cast [Nat.cast_sub this]; ring
        rw [hcast] at hpm
        have h3 := one_add_pow_le_three he hLe (h := (m : ℕ) - 1) (by omega)
        have hmR : ((m : ℕ) : ℝ) ≤ L := by exact_mod_cast hmL
        have hm0' : (0 : ℝ) ≤ (m : ℕ) := Nat.cast_nonneg _
        have hpm' : ‖pathMatrix K.coord K.α (blkD V') (blkC V') ((m : ℕ) - 1) z -
            pathMatrix K.coord K.α (blkD V) (blkC V) ((m : ℕ) - 1) z‖ ≤ 3 * L * e := by
          refine hpm.trans ?_
          calc ((m : ℕ) : ℝ) * e * (1 + e) ^ ((m : ℕ) - 1) ≤ L * e * 3 := by gcongr
            _ = 3 * L * e := by ring
        have hsq : ‖pathMatrix K.coord K.α (blkD V') (blkC V') ((m : ℕ) - 1) z -
            pathMatrix K.coord K.α (blkD V) (blkC V) ((m : ℕ) - 1) z‖ ^ 2 ≤ (3 * L * e) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpm' 2
        have hhalf : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
        have hsqrt : ‖((Real.sqrt ((m : ℕ) : ℝ) : ℝ) : ℂ)‖ ^ 2 = (m : ℕ) := by
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm0']
        rw [hhalf, hsqrt]
        calc 1 / 4 * ((m : ℕ) : ℝ) * ∑ a, ‖(pathMatrix K.coord K.α (blkD V') (blkC V') ((m : ℕ) - 1) z -
              pathMatrix K.coord K.α (blkD V) (blkC V) ((m : ℕ) - 1) z) i a‖ ^ 2
            ≤ 1 / 4 * L * (3 * L * e) ^ 2 := by
              gcongr
              exact hrow.trans hsq
          _ = 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := by ring
    rw [Fintype.sum_prod_type]
    calc ∑ m : Fin (L + 1), ∑ a : κ, ‖colAmp K V' (Sum.inr i) z (m, a) -
          colAmp K V (Sum.inr i) z (m, a)‖ ^ 2
        ≤ ∑ _m : Fin (L + 1), 9 / 4 * (L : ℝ) ^ 3 * e ^ 2 := Finset.sum_le_sum fun m _ => hm m
      _ = ((L : ℝ) + 1) * (9 / 4 * (L : ℝ) ^ 3 * e ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
      _ ≤ (2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2 := by
          have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
          have he2 : 0 ≤ e ^ 2 := sq_nonneg e
          have h1 : (L : ℝ) ^ 3 ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_left₀ hL0 (by linarith) 3
          have h2 : (0 : ℝ) ≤ (L : ℝ) + 1 := by linarith
          have h3 : ((L : ℝ) + 1) * (9 / 4 * L ^ 3) ≤ 4 * ((L : ℝ) + 1) ^ 4 :=
            calc ((L : ℝ) + 1) * (9 / 4 * L ^ 3) ≤ ((L : ℝ) + 1) * (9 / 4 * ((L : ℝ) + 1) ^ 3) := by
                  gcongr
              _ = 9 / 4 * ((L : ℝ) + 1) ^ 4 := by ring
              _ ≤ 4 * ((L : ℝ) + 1) ^ 4 := by nlinarith [pow_nonneg h2 4]
          calc ((L : ℝ) + 1) * (9 / 4 * (L : ℝ) ^ 3 * e ^ 2)
              = ((L : ℝ) + 1) * (9 / 4 * L ^ 3) * e ^ 2 := by ring
            _ ≤ 4 * ((L : ℝ) + 1) ^ 4 * e ^ 2 := by gcongr
            _ = (2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2 := by ring


theorem colAmp_norm_le_one {V Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1 / 2) (hLe : L * e < 1) (hVe : ‖Vw - V‖ ≤ e)
    (h3 : 2 * ((L : ℝ) + 1) ^ 2 * e ≤ 1 / 3) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    ∑ ma : Fin (L + 1) × κ, ‖colAmp K Vw x z ma‖ ^ 2 ≤ 1 := by
  have hA : ∑ ma : Fin (L + 1) × κ, ‖colAmp K V x z ma‖ ^ 2 ≤ 4 / 9 := by
    rw [Fintype.sum_prod_type]; exact prep_norm_sq_le_four_ninths K V hV hD x z
  have hB := colAmp_perturb K hV hD he he1 hLe hVe x z
  have hpt : ∀ ma, ‖colAmp K Vw x z ma‖ ≤
      ‖colAmp K V x z ma‖ + ‖colAmp K Vw x z ma - colAmp K V x z ma‖ := fun ma => by
    have := norm_add_le (colAmp K V x z ma) (colAmp K Vw x z ma - colAmp K V x z ma)
    rwa [add_sub_cancel] at this
  have hsA : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖colAmp K V x z ma‖ ^ 2) ≤ 2 / 3 := by
    rw [show (2 / 3 : ℝ) = Real.sqrt ((2 / 3) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsB : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖colAmp K Vw x z ma - colAmp K V x z ma‖ ^ 2) ≤
      1 / 3 := by
    have h0 : 0 ≤ 2 * ((L : ℝ) + 1) ^ 2 * e := by positivity
    calc _ ≤ Real.sqrt ((2 * ((L : ℝ) + 1) ^ 2 * e) ^ 2) := Real.sqrt_le_sqrt hB
      _ = 2 * ((L : ℝ) + 1) ^ 2 * e := Real.sqrt_sq h0
      _ ≤ 1 / 3 := h3
  calc ∑ ma, ‖colAmp K Vw x z ma‖ ^ 2
      ≤ ∑ ma, (‖colAmp K V x z ma‖ + ‖colAmp K Vw x z ma - colAmp K V x z ma‖) ^ 2 :=
        Finset.sum_le_sum fun ma _ => pow_le_pow_left₀ (norm_nonneg _) (hpt ma) 2
    _ ≤ (Real.sqrt (∑ ma, ‖colAmp K V x z ma‖ ^ 2) +
          Real.sqrt (∑ ma, ‖colAmp K Vw x z ma - colAmp K V x z ma‖ ^ 2)) ^ 2 :=
        sum_sq_add_le _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ (2 / 3 + 1 / 3) ^ 2 := by gcongr
    _ = 1 := by norm_num

theorem colVec_norm' {Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (x : κ ⊕ Fin s) (z : BGrid L nR)
    (h : ∑ ma : Fin (L + 1) × κ, ‖colAmp K Vw x z ma‖ ^ 2 ≤ 1) :
    ∑ l, ‖colVec K Vw x z l‖ ^ 2 = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [colVec, Finset.univ_unique, Finset.sum_singleton]
  rw [norm_sq_ofReal_sqrt (by linarith)]
  ring

/-- The discretised column of the word matrix `V_w` against the exact column of `V`: the
discretisation error `δ` and the input error add (in `ℓ²`). -/
theorem disc_colVec_err {V Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (x : κ ⊕ Fin s)
    (z : BGrid L nR) {Q B : ℕ} {δ ε₁ : ℝ} (hδ : 0 < δ) (hn : ∑ l, ‖colVec K Vw x z l‖ ^ 2 = 1)
    (hQ : 8 * (Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) : ℝ) / δ ^ 2 ≤ Q)
    (hB : 2 * Real.pi / δ ≤ B)
    (hpert : ∑ ma : Fin (L + 1) × κ, ‖colAmp K Vw x z ma - colAmp K V x z ma‖ ^ 2 ≤ ε₁ ^ 2)
    (hε₁ : 0 ≤ ε₁) :
    ∑ ma : Fin (L + 1) × κ, ‖discAmp (colVec K Vw x z) Q B (Sum.inl ma) -
      colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (δ + ε₁) ^ 2 := by
  have h1 := discretize_error_le hn hδ hQ hB
  have h1' : ∑ ma : Fin (L + 1) × κ, ‖discAmp (colVec K Vw x z) Q B (Sum.inl ma) -
      colVec K Vw x z (Sum.inl ma)‖ ^ 2 ≤ δ ^ 2 :=
    (sum_inl_le (fun l => ‖discAmp (colVec K Vw x z) Q B l - colVec K Vw x z l‖ ^ 2)
      fun _ => by positivity).trans h1
  have hpt : ∀ ma : Fin (L + 1) × κ, ‖discAmp (colVec K Vw x z) Q B (Sum.inl ma) -
      colVec K V x z (Sum.inl ma)‖ ≤ ‖discAmp (colVec K Vw x z) Q B (Sum.inl ma) -
        colVec K Vw x z (Sum.inl ma)‖ + ‖colAmp K Vw x z ma - colAmp K V x z ma‖ := fun ma => by
    have := norm_add_le (discAmp (colVec K Vw x z) Q B (Sum.inl ma) - colVec K Vw x z (Sum.inl ma))
      (colAmp K Vw x z ma - colAmp K V x z ma)
    simp only [colVec] at this ⊢
    rwa [sub_add_sub_cancel] at this
  have hs1 : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖discAmp (colVec K Vw x z) Q B (Sum.inl ma) -
      colVec K Vw x z (Sum.inl ma)‖ ^ 2) ≤ δ :=
    (Real.sqrt_le_sqrt h1').trans (Real.sqrt_sq hδ.le).le
  have hs2 : Real.sqrt (∑ ma : Fin (L + 1) × κ, ‖colAmp K Vw x z ma - colAmp K V x z ma‖ ^ 2) ≤
      ε₁ := (Real.sqrt_le_sqrt hpert).trans (Real.sqrt_sq hε₁).le
  calc _ ≤ ∑ ma : Fin (L + 1) × κ, (‖discAmp (colVec K Vw x z) Q B (Sum.inl ma) -
          colVec K Vw x z (Sum.inl ma)‖ + ‖colAmp K Vw x z ma - colAmp K V x z ma‖) ^ 2 :=
        Finset.sum_le_sum fun ma _ => pow_le_pow_left₀ (norm_nonneg _) (hpt ma) 2
    _ ≤ _ := sum_sq_add_le _ _ _ (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    _ ≤ (δ + ε₁) ^ 2 := by gcongr

end Perturb

section Bound

variable {T : Type*} [DecidableEq T] {L nR s K₁ K₂ Q : ℕ} {F : Type*} [Field F] [DecidableEq F]
  {K : Code F s nR} [NeZero Q]
  {κ CW CWr : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Enum κ] [Fintype CW] [DecidableEq CW]
  {B : ℕ} [NeZero B]

theorem sum_gridNorm_sq_le {f : BGrid L nR → Fin (L + 1) × κ → ℂ} {δ : ℝ}
    (h : ∀ z, ∑ ma, ‖f z ma‖ ^ 2 ≤ δ ^ 2) :
    ∑ t : BGrid L nR × (Fin (L + 1) × κ), ‖bgridNorm L nR * f t.1 t.2‖ ^ 2 ≤ δ ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card (BGrid L nR) := by exact_mod_cast Fintype.card_pos
  simp only [norm_mul, mul_pow, norm_gridNorm_sq]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  calc (Fintype.card (BGrid L nR) : ℝ)⁻¹ * ∑ z, ∑ ma, ‖f z ma‖ ^ 2
      ≤ (Fintype.card (BGrid L nR) : ℝ)⁻¹ * ∑ z : BGrid L nR, δ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => h z) (inv_nonneg.2 hc.le)
    _ = δ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne',
          one_mul]

/-- **The records of Corollary D.2 of a perturbed matrix meet the stage tolerances**:
for `‖V_w - V‖ ≤ e` with `2(L+1)² e ≤ 1/3`, `δ + 2(L+1)² e ≤ η/8` and the interval budgets
`Q ≥ 8D₀/δ²`, `B ≥ 2π/δ`, the records of the column states of `V_w` are valid and prepare the
column states of `V` within `η/8`. -/
theorem discRecs_colVec_good {V Vw : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e)
    (hVe : ‖Vw - V‖ ≤ e) (he3 : 2 * ((L : ℝ) + 1) ^ 2 * e ≤ 1 / 3) {δ η : ℝ} (hδ : 0 < δ)
    (hδe : δ + 2 * ((L : ℝ) + 1) ^ 2 * e ≤ η / 8)
    (hQ : 8 * (Fintype.card ((Fin (L + 1) × κ) ⊕ Unit) : ℝ) / δ ^ 2 ≤ Q)
    (hBB : 2 * Real.pi / δ ≤ B) (x : κ ⊕ Fin s) (z : BGrid L nR) :
    (discRecs Q B (colVecI K Vw (Sum.inl x) z)).Valid Q B ∧
      ∑ ma : Fin (L + 1) × κ, ‖recAmp Q B (discRecs Q B (colVecI K Vw (Sum.inl x) z)) (Sum.inl ma) -
        colVec K V x z (Sum.inl ma)‖ ^ 2 ≤ (η / 8) ^ 2 := by
  have hL0 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ 2 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  have he1 : e ≤ 1 / 2 := by nlinarith
  have hLe : (L : ℝ) * e < 1 := by
    have : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
    nlinarith
  have hn := colVec_norm' K x z (colAmp_norm_le_one K hV hD he he1 hLe hVe he3 x z)
  refine ⟨discRecs_valid hn Q B, ?_⟩
  have hpert := colAmp_perturb K hV hD he he1 hLe hVe x z
  have h := disc_colVec_err K x z hδ hn hQ hBB hpert (by positivity)
  simp only [recAmp_discRecs]
  exact h.trans (pow_le_pow_left₀ (by positivity) hδe 2)

/-- The records of Corollary D.2 of the row states meet the stage tolerances. -/
theorem discRecs_rowState_good {δ η : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8)
    (hQ : 8 * (Fintype.card (TgR L s κ) : ℝ) / δ ^ 2 ≤ Q) (hBB : 2 * Real.pi / δ ≤ B)
    (t : BGrid L nR × (Fin (L + 1) × κ)) :
    (discRecs Q B (rowState (s := s) K t)).Valid Q B ∧
      ∑ y, ‖recAmp Q B (discRecs Q B (rowState (s := s) K t)) y - rowState (s := s) K t y‖ ^ 2 ≤
        (η / 8) ^ 2 := by
  refine ⟨discRecs_valid (rowState_norm K t) Q B, ?_⟩
  simp only [recAmp_discRecs]
  exact (discretize_error_le (rowState_norm K t) hδ hQ hBB).trans (pow_le_pow_left₀ hδ.le hδ8 2)

end Bound

end Bin

end Refined

end LinearQuerySynthesis
