/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.StageCircuit
import LinearQuerySynthesis.Exec.Decode
import LinearQuerySynthesis.Exec.AmpRecs

/-!
# The executable row records (Appendix D.1)

The row state of a phase point `w`, degree `m` and retained index `a` is uniform with amplitude
`1/√m` on the `m` labels of the decoded history of `-w` (its distinct elements and dummy labels),
or the basis vector of `a`. Its records need no discretiser for complex vectors: the masses are the
rationals `1/m` (or `1`), the lengths come from the rounded cumulative masses (`lensQ`, endpoints
`⌊jQ/m⌋`), and the phases are `0`.

* `rowMassQ`: the masses, with the executable decoder `decodeQ`; `rowMassQ_eq`: they are the
  squared moduli of the row state.
* `rowRecsQ`; **`rowRecsQ_good`**: the records are valid and prepare the row state within
  `√(2D₀/Q) ≤ δ/2` (no phase error).
-/

namespace LinearQuerySynthesis

namespace Exec

section RowRecs

variable {M L s : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ] [Enum κ] (P : ℕ)

/-- The masses of the row state of `t = (w, (m, a))`. -/
def rowMassQ (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ) : ℚ :=
  match decodeQ (s := s) P (-t.1) with
  | some μ =>
      if (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1 then
        match y with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => if i ∈ μ then 1 / ((t.2.1 : ℕ) : ℚ) else 0
        | Sum.inr k => if (k : ℕ) < (t.2.1 : ℕ) - μ.toFinset.card then 1 / ((t.2.1 : ℕ) : ℚ) else 0
      else if y = Sum.inl (Sum.inl t.2.2) then 1 else 0
  | none => if y = Sum.inl (Sum.inl t.2.2) then 1 else 0

/-- **The executable row records**: lengths from the rational masses in the order of the
enumeration of the labels, phases `0`. -/
def rowRecsQ (Q : ℕ) (t : Grid M L × (Fin (L + 1) × κ)) : Recs (TgR L s κ) :=
  ⟨lensQ Q (rowMassQ P t) (Enum.labels (TgR L s κ)), fun _ => 0⟩

variable {P}

theorem norm_sq_inv_sqrt {m : ℕ} (hm : m ≠ 0) :
    ‖((Real.sqrt m : ℝ) : ℂ)⁻¹‖ ^ 2 = (((1 / (m : ℚ) : ℚ)) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hm'.le]
  push_cast; ring

/-- The masses are the squared moduli of the row state. -/
theorem rowMassQ_eq (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ) :
    ((rowMassQ P t y : ℚ) : ℝ) = ‖rowState (s := s) P t y‖ ^ 2 := by
  unfold rowMassQ rowState rowAmp
  rw [decodeQ_eq hP hs hLP hM]
  cases hd : decode (M := M) (L := L) (s := s) P (-t.1) with
  | none => dsimp only; split_ifs <;> simp
  | some μ =>
    dsimp only
    by_cases h : (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1
    · rw [ite_eq_left h, ite_eq_left h]
      obtain ⟨hm0, -⟩ := h
      rcases y with (b | i) | k
      · simp
      · dsimp only; split_ifs <;> simp
      · dsimp only; split_ifs <;> simp
    · rw [ite_eq_right h, ite_eq_right h]; split_ifs <;> simp

/-- The row state has nonnegative real amplitudes. -/
theorem rowState_real (t : Grid M L × (Fin (L + 1) × κ)) (y : TgR L s κ) :
    ∃ r : ℝ, 0 ≤ r ∧ rowState (s := s) P t y = r := by
  unfold rowState rowAmp
  have h1 : ∀ m : ℕ, ∃ r : ℝ, 0 ≤ r ∧ ((Real.sqrt m : ℝ) : ℂ)⁻¹ = r :=
    fun m => ⟨(Real.sqrt m)⁻¹, inv_nonneg.2 (Real.sqrt_nonneg _), by push_cast; rfl⟩
  have h0 : ∃ r : ℝ, 0 ≤ r ∧ (0 : ℂ) = r := ⟨0, le_rfl, by simp⟩
  have h1' : ∃ r : ℝ, 0 ≤ r ∧ (1 : ℂ) = r := ⟨1, zero_le_one, by simp⟩
  cases hd : decode (M := M) (L := L) (s := s) P (-t.1) with
  | none => dsimp only; split_ifs; exacts [h1', h0]
  | some μ =>
    dsimp only
    split_ifs
    · rcases y with (b | i) | k
      · exact h0
      · dsimp only; split_ifs; exacts [h1 _, h0]
      · dsimp only; split_ifs; exacts [h1 _, h0]
    · exact h1'
    · exact h0

/-- **The executable row records meet the stage tolerances**: valid, and within `√(2D₀/Q) ≤ δ/2`
of the row state. -/
theorem rowRecsQ_good (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    {Q B : ℕ} [NeZero Q] (hB : 0 < B) {δ η : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8)
    (hQ : 8 * (Fintype.card (TgR L s κ) : ℝ) / δ ^ 2 ≤ Q) (t : Grid M L × (Fin (L + 1) × κ)) :
    (rowRecsQ (s := s) P Q t).Valid Q B ∧
      ∑ y, ‖recAmp Q B (rowRecsQ (s := s) P Q t) y - rowState (s := s) P t y‖ ^ 2 ≤
        (η / 8) ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hv := rowState_norm (s := s) P t
  have hmeq := rowMassQ_eq (κ := κ) hP hs hLP hM t
  have hm0 : ∀ y, 0 ≤ rowMassQ (s := s) P t y := fun y => by
    have : (0 : ℝ) ≤ ((rowMassQ (s := s) P t y : ℚ) : ℝ) := by rw [hmeq]; positivity
    exact_mod_cast this
  have hm1 : ((Enum.labels (TgR L s κ)).map (rowMassQ (s := s) P t)).sum = 1 := by
    have e : ((Enum.labels (TgR L s κ)).map (rowMassQ (s := s) P t)).sum =
        ∑ y, rowMassQ (s := s) P t y := by
      rw [← List.sum_toFinset _ Enum.labels_nodup]; congr 1; ext y; simp [Enum.mem_labels y]
    rw [e]
    have : ((∑ y, rowMassQ (s := s) P t y : ℚ) : ℝ) = 1 := by
      push_cast; simp only [hmeq]; exact hv
    exact_mod_cast this
  have hsum := sum_lensQ (Q := Q) Enum.labels_nodup Enum.mem_labels hm0 hm1
  refine ⟨⟨hsum, fun _ => hB⟩, ?_⟩
  have herr := recAmp_err (B := B) (r := rowRecsQ (s := s) P Q t) hv hsum
    (fun y => by
      have := lensQ_err (Q := Q) Enum.labels_nodup Enum.mem_labels hm0 (NeZero.pos Q) y
      rw [hmeq] at this; exact this)
    (fun y hy => by
      refine lensQ_eq_zero Enum.labels_nodup Enum.mem_labels hm0 ?_
      have : ((rowMassQ (s := s) P t y : ℚ) : ℝ) = 0 := by rw [hmeq, hy]; simp
      exact_mod_cast this)
    le_rfl
    (fun y hy => by
      obtain ⟨r, hr0, hr⟩ := rowState_real (s := s) (P := P) t y
      have hr' : 0 < r := by
        rcases hr0.eq_or_lt with h | h
        · exfalso; apply hy; rw [hr, ← h]; simp
        · exact h
      have e : rowState (s := s) P t y / ((‖rowState (s := s) P t y‖ : ℝ) : ℂ) = 1 := by
        rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
        exact div_self (by exact_mod_cast hr'.ne')
      simp only [rowRecsQ, binPhase_zero, Nat.cast_zero, e, sub_self, norm_zero, le_refl])
  refine herr.trans ?_
  rw [zero_add, Real.sq_sqrt (by positivity)]
  have h8 : 8 * (Fintype.card (TgR L s κ) : ℝ) ≤ Q * δ ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hQ
  have hδ2 : δ ^ 2 ≤ (η / 8) ^ 2 := pow_le_pow_left₀ hδ.le hδ8 2
  rw [div_le_iff₀ hQ0]
  nlinarith

end RowRecs

end Exec

end LinearQuerySynthesis
