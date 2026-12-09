/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Selector
import LinearQuerySynthesis.Exec.QEval

/-!
# The dyadic evaluator with a selector argument

`qTreeSel sel` is the dyadic evaluator `qTree` with the row permutation of each stage supplied by
the selector `sel`.

* **`qTreeSel_good`**: `qTree_good` for any selector; the proof uses the selector only through
  `RowSelector.spec` and `reduceStep_of_blkD`.
* `qTreeSel_greedy`: with the greedy selector this is the evaluator `qTree` of the verified
  construction.

`qTreeSel_good RowSelector.onePass` is the evaluator guarantee with the one-pass selector of
Lemma H.1.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Exec

open Matrix

section Tree

variable {L : ℕ}

/-- **The dyadic evaluator with a selector**: as `qTree`, with the row permutation
`π = sel.perm` of the supplied matrix at each stage. -/
def qTreeSel (sel : RowSelector) (Q prec bB bR bZ K P Dτ : ℕ) (d₀ : ℕ) (hd0 : 1 ≤ d₀)
    (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC → EvalTree (2 ^ K) L d₀ s i
  | 0, Uq => termRecsQ Q prec bB Uq
  | i + 1, Uq =>
    (qOut Q prec bB bR bZ K P (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩)),
      fun z => qTreeSel sel Q prec bB bR bZ K P Dτ d₀ hd0 s i
        (childQ (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩))
          K P (Dτ + 5 * (i + 1)) z).get)

end Tree

/-- With the greedy selector the evaluator is `qTree`. -/
theorem qTreeSel_greedy {L : ℕ} (Q prec bB bR bZ K P Dτ : ℕ) (d₀ : ℕ) (hd0 : 1 ≤ d₀)
    (s : ℕ → ℕ) : ∀ (i : ℕ) (Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC),
      qTreeSel (L := L) RowSelector.greedy Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq =
        qTree Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq := by
  intro i
  induction i with
  | zero => intro Uq; rfl
  | succ i ih =>
    intro Uq
    simp only [qTreeSel, qTree, ih]
    rfl

section Good

variable {L : ℕ}

/-- **The dyadic evaluator with any selector meets the tolerances**: `qTree_good` with the row
permutation supplied by `sel`. Along a schedule with `d_{i+1} ≥ 256` and
`s_{i+1} = ⌊d_{i+1}/128⌋`, for every unitary `U` of level `i` and every supplied `Uq` with
`‖Uq - U‖ ≤ τ₀ 17^{-i}` (`τ₀ = 2^{-Dτ}`), the output `qTreeSel sel Uq` is good for `U`, provided
the record budgets `hcol`, `hterm` hold at every level. -/
theorem qTreeSel_good (sel : RowSelector) {Q prec bB bR bZ K P Dτ : ℕ} [NeZero Q] {d₀ : ℕ}
    (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
    {J : ℕ} (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : Grid (2 ^ K) L,
      ‖cm (phaseQ (s := s (i + 1)) bZ K P z).get - gridPhase P z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
    {τ₀ η ν : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16) (hLτ : (L : ℝ) * τ₀ < 1)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ τ₀ * (1 / 17) ^ i →
        Good (M := 2 ^ K) (L := L) P Q (2 ^ bB) η ν d₀ s i U
          (qTreeSel sel Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq) := by
  have hτ0 : 0 ≤ τ₀ := by rw [hτ₀]; positivity
  intro i
  induction i with
  | zero =>
    intro _ U hU Uq hUe
    have hUe' : ‖cm Uq - U‖ ≤ τ₀ := by simpa using hUe
    have : NeZero (dimR d₀ s 0) := ⟨by simp only [dimR]; omega⟩
    exact termRecsQ_good (L := L) hU hτ0 (hτ1.trans (by norm_num)) hUe' hprec hbB hbε hε1 hterm
  | succ i ih =>
    intro hi U hU Uq hUe
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    simp only [dimR] at h256 hsdef
    set τ := τ₀ * (1 / 17 : ℝ) ^ (i + 1) with hτdef
    have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ ≤ τ₀ := mul_le_of_le_one_right hτ0 hp1
    have hτ0' : 0 ≤ τ := (norm_nonneg _).trans hUe
    set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s i + s (i + 1)) :=
      finSumFinEquiv with he
    set W := Uq.submatrix e e with hW
    set dflt : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) := Sum.inl ⟨0, dimR_pos s hd0 i⟩ with hdflt
    set π := sel.perm W dflt with hπ
    have hUr : U.submatrix e e ∈ unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU e
    have hUre : ‖cm W - U.submatrix e e‖ ≤ τ :=
      (norm_submatrix_le (cm Uq - U) e.injective e.injective).trans hUe
    have hD : ‖blkD (stageMat U π)‖ ≤ 1 / 2 :=
      sel.spec W dflt h256 hsdef (norm_le_one_of_mem_unitaryGroup hUr) hUre (hτle.trans hτ1)
    have hVs : stageMat U π ∈ unitaryGroup _ ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUr
    have hVe : ‖cm (permRowsQ π W) - stageMat U π‖ ≤ τ := by
      show ‖cm (permRowsQ π W) - permMat π⁻¹ * U.submatrix e e‖ ≤ τ
      rw [cm_permRowsQ, ← Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one
        (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUre
    have hV' : (stageMat U π)ᴴ ∈ unitaryGroup _ ℂ := conjTranspose_mem_unitaryGroup hVs
    have hD' : ‖blkD (stageMat U π)ᴴ‖ ≤ 1 / 2 := by
      rw [blkD_conjTranspose, norm_conjTranspose']; exact hD
    have hVe' : ‖cm (permRowsQ π W)ᴴ - (stageMat U π)ᴴ‖ ≤ τ := by
      rw [cm_conjTranspose, ← Matrix.conjTranspose_sub, norm_conjTranspose']; exact hVe
    have hLe : (L : ℝ) * τ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hτle (Nat.cast_nonneg L)) hLτ
    have hε' : 2 * ((L : ℝ) + 1) ^ 2 * τ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤
        2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) := by
      have : 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ 2 * ((L : ℝ) + 1) ^ 2 * τ₀ :=
        mul_le_mul_of_nonneg_left hτle (by positivity)
      linarith
    have : Nonempty (Fin (dimR d₀ s i)) := ⟨⟨0, dimR_pos s hd0 i⟩⟩
    have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans (hZt i (by omega) 0)
    have hθ0 : 0 ≤ Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) := by
      have := Real.pi_pos; positivity
    have hεtot0 : 0 ≤ 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) :=
      add_nonneg (mul_nonneg (by positivity) hτ0) (mul_nonneg (by positivity)
        (add_nonneg hεZ0 (by positivity)))
    have hnn : 0 ≤ Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
        Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
        (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
          (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) :=
      add_nonneg (add_nonneg hθ0 (Real.sqrt_nonneg _)) hεtot0
    refine ⟨⟨hD, fun x z => ?_, fun x z => ?_⟩, fun z => ?_⟩
    · have h := colRecsQ_good P (Q := Q) (prec := prec) (bB := bB) (bR := bR) hVs hD hτ0' hVe
        (hτle.trans hτ1) hLe (hZt i (by omega)) hεZ hprec hbB hbε hε1 hε' (hcol3 i (by omega)) x z
      exact ⟨h.1, h.2.trans (pow_le_pow_left₀ hnn (hcol i (by omega)) 2)⟩
    · have h := colRecsQ_good P (Q := Q) (prec := prec) (bB := bB) (bR := bR) hV' hD' hτ0' hVe'
        (hτle.trans hτ1) hLe (hZt i (by omega)) hεZ hprec hbB hbε hε1 hε' (hcol3 i (by omega)) x z
      exact ⟨h.1, h.2.trans (pow_le_pow_left₀ hnn (hcol i (by omega)) 2)⟩
    · have hred := reduceStep_of_blkD W π hUr hUre (hτle.trans hτ1) hD K P
        (Dτ + 5 * (i + 1)) z
      refine ih (by omega) _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD
        (by norm_num)) _ (hred.trans ?_)
      have h17 := pow_half_le_17 Dτ i
      rw [← hτ₀] at h17
      have e17 : τ₀ * (1 / 17 : ℝ) ^ i = 17 * τ := by rw [hτdef, pow_succ]; ring
      rw [e17]
      linarith

end Good

end Exec

end LinearQuerySynthesis
