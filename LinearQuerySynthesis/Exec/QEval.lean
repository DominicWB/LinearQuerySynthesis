/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.ColRecs
import LinearQuerySynthesis.Evaluator

/-!
# The dyadic evaluator

`qTree` is an executable evaluator: from a Gaussian-rational matrix it computes the whole evaluator
output of `Evaluator.lean`, with no `noncomputable` definition on its path.

* the terminal (`termRecsQ`): the records of the columns `U'_{:,j}/2` from the rational masses
  `|U'_{ij}|²/4` and the phase residues `angleIdx U'_{ij}`;
* a stage (`qOut`): the executable row permutation `π = execPerm`, and the column records
  `colRecsQ` of `P_π⁻¹ U'` and its adjoint;
* the children: at the phase point `z` the output for the rounded child `childQ U' π z`, with
  rounding `2^{-t}`, `t = Dτ + 5(i + 1)`.

**`qTree_good`**: along a schedule with `d_{i+1} ≥ 256`, `s_{i+1} = ⌊d_{i+1}/128⌋`, if the supplied
matrix of level `i` is within `τ₀ 17^{-i}` of the exact unitary (`τ₀ = 2^{-Dτ}`), the output meets the
tolerances `Good`: the contraction test by `execPerm_spec`, the records by `colRecsQ_good` and
`termRecsQ_good`, and the children by `reduceStep_spec` (`16τ + 2^{-t} ≤ 17τ`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Exec

open Matrix

section Terminal

variable {d L : ℕ}

/-- **The executable terminal records** of a supplied matrix `Uq`: column `j` from the masses
`|Uq_{ij}|²/4` and the phase residues `angleIdx Uq_{ij}`. -/
def termRecsQ (Q prec bB : ℕ) (Uq : Matrix (Fin d) (Fin d) QC) : TermOut L d :=
  Sum.elim (fun j => ampRecs Q (labelsOf (List.finRange d)) (fun i => QC.normSq (Uq i j) / 4)
      (fun i => angleIdx prec bB (Uq i j)))
    fun _ => ampRecs Q (labelsOf (List.finRange d)) (fun _ => 0) (fun _ => 0)

/-- **The executable terminal records meet the terminal tolerance**: for `‖Uq - U‖ ≤ e ≤ 1`, the
records of column `j` are valid and prepare `U_{:,j}/2` within `θ + √(2(d+1)/Q) + e/2`. -/
theorem termRecsQ_good {Q prec bB : ℕ} [NeZero Q] {Uq : Matrix (Fin d) (Fin d) QC}
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ unitaryGroup (Fin d) ℂ) {e : ℝ} (he : 0 ≤ e)
    (he1 : e ≤ 1) (hUe : ‖cm Uq - U‖ ≤ e) (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {ν : ℝ}
    (hν : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d ⊕ Unit) / Q) + e / 2 ≤ ν) :
    TermGood (L := L) Q (2 ^ bB) ν d U (termRecsQ Q prec bB Uq) := by
  intro j
  have hpi := Real.pi_pos
  have hB : 0 < 2 ^ bB := by positivity
  set θ := Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hU
  have hUq : ‖cm Uq‖ ≤ 2 := by have := norm_sub_norm_le (cm Uq) U; linarith
  have hnd := labelsOf_nodup (List.nodup_finRange d)
  have hall := mem_labelsOf (xs := List.finRange d) (fun i => List.mem_finRange i)
  have hmass : ∀ i, ((QC.normSq (Uq i j) / 4 : ℚ) : ℝ) = ‖QC.toC (Uq i j) / 2‖ ^ 2 := fun i => by
    rw [norm_div, div_pow, ← QC.normSq_eq]; push_cast; norm_num
  have hS : ∑ i, ‖QC.toC (Uq i j) / 2‖ ^ 2 ≤ 1 := by
    have h := sum_colEntry_normSq_le (cm Uq) j
    have e : ∀ i, ‖QC.toC (Uq i j) / 2‖ ^ 2 = ‖cm Uq i j‖ ^ 2 / 4 := fun i => by
      rw [norm_div, div_pow]; norm_num
    simp only [e, ← Finset.sum_div]
    rw [div_le_one (by norm_num)]
    nlinarith [norm_nonneg (cm Uq)]
  have htgt : ∑ i, ‖QC.toC (Uq i j) / 2 - U i j / 2‖ ^ 2 ≤ (e / 2) ^ 2 := by
    have h := sum_colEntry_normSq_le (cm Uq - U) j
    have e2 : ∀ i, ‖QC.toC (Uq i j) / 2 - U i j / 2‖ ^ 2 = ‖(cm Uq - U) i j‖ ^ 2 / 4 := fun i => by
      rw [Matrix.sub_apply, ← sub_div, norm_div, div_pow]; norm_num
    simp only [e2, ← Finset.sum_div]
    have : ‖cm Uq - U‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hUe 2
    rw [div_pow, show ((2 : ℝ)) ^ 2 = 4 by norm_num, div_le_div_iff_of_pos_right (by norm_num)]
    linarith
  have h := ampRecs_good (Q := Q) (B := 2 ^ bB) hnd hall hmass hS
    (ph := fun i => angleIdx prec bB (Uq i j)) (fun i => Nat.mod_lt _ hB) hB hθ0
    (fun i hi => by
      have hz : Uq i j ≠ 0 := fun h0 => hi (by rw [h0, QC.toC_zero, zero_div])
      have hz' : QC.toC (Uq i j) ≠ 0 := fun h0 => hz (QC.toC_injective (by rw [h0, QC.toC_zero]))
      have e : QC.toC (Uq i j) / 2 = (((1 / 2 : ℝ)) : ℂ) * QC.toC (Uq i j) := by push_cast; ring
      rw [e, real_div_norm_of_pos (by norm_num) hz']
      exact angleIdx_err hprec hbB hz hbε hε1)
    (fun i => U i j / 2) (by positivity) htgt
  refine ⟨h.1, h.2.trans (pow_le_pow_left₀ (by positivity) hν 2)⟩

end Terminal

section Tree

variable {L : ℕ}

/-- **The stage output of the dyadic evaluator** for a supplied matrix `W` on `Fin k ⊕ Fin s` and
the row permutation `π`: the column records of `P_π⁻¹ W` and of its adjoint. -/
def qOut (Q prec bB bR bZ K P : ℕ) {k s : ℕ} (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) : StageOut (2 ^ K) L k s where
  perm := π
  colIn i z := colRecsQ Q prec bB bR bZ K P (permRowsQ π W) i z
  colOut i z := colRecsQ Q prec bB bR bZ K P (permRowsQ π W)ᴴ i z

/-- **The dyadic evaluator**: at level `i + 1`, the executable row permutation `π` of the supplied
matrix, the stage output, and for every phase point the output of level `i` for the rounded child
`childQ` (rounding `2^{-(Dτ + 5(i+1))}`); at level `0` the terminal records. -/
def qTree (Q prec bB bR bZ K P Dτ : ℕ) (d₀ : ℕ) (hd0 : 1 ≤ d₀) (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC → EvalTree (2 ^ K) L d₀ s i
  | 0, Uq => termRecsQ Q prec bB Uq
  | i + 1, Uq =>
    (qOut Q prec bB bR bZ K P (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (execPerm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩)),
      fun z => qTree Q prec bB bR bZ K P Dτ d₀ hd0 s i
        (childQ (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (execPerm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩))
          K P (Dτ + 5 * (i + 1)) z).get)

end Tree


section Good

variable {L : ℕ}

theorem pow_half_le_17 (Dτ i : ℕ) :
    (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ (1 / 2 : ℝ) ^ Dτ * (1 / 17) ^ (i + 1) := by
  rw [pow_add, pow_mul]
  gcongr
  norm_num

/-- **The dyadic evaluator meets the tolerances**: along a schedule with `d_{i+1} ≥ 256` and
`s_{i+1} = ⌊d_{i+1}/128⌋`, for every unitary `U` of level `i` and every supplied `Uq` with
`‖Uq - U‖ ≤ τ₀ 17^{-i}` (`τ₀ = 2^{-Dτ}`), the output `qTree Uq` is good for `U`, provided the record
budgets `hcol`, `hterm` hold at every level. -/
theorem qTree_good {Q prec bB bR bZ K P Dτ : ℕ} [NeZero Q] {d₀ : ℕ} (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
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
          (qTree Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq) := by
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
    set π := execPerm W dflt with hπ
    have hUr : U.submatrix e e ∈ unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU e
    have hUre : ‖cm W - U.submatrix e e‖ ≤ τ :=
      (norm_submatrix_le (cm Uq - U) e.injective e.injective).trans hUe
    have hD : ‖blkD (stageMat U π)‖ ≤ 1 / 2 :=
      execPerm_spec W dflt h256 hsdef (norm_le_one_of_mem_unitaryGroup hUr) hUre (hτle.trans hτ1)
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
    · have hred := (reduceStep_spec W dflt h256 hsdef hUr hUre (hτle.trans hτ1) K P
        (Dτ + 5 * (i + 1)) z).2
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
