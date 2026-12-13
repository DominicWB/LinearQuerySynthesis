/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.RowSelect
import LinearQuerySynthesis.Construction

/-!
# The executable row permutation (Appendix B ordering, auxiliary moving-barrier selector)

The evaluator moves the selected rows to the last `s` indices, keeping the other rows in the scan
order. The permutation is built from lists, with decidable checks only.

* `allRows k s`: the scan order of `Fin k ⊕ Fin s` (first the `inl`, then the `inr` indices).
* `permOfList I`: the permutation with `π(inl a) = a`-th unselected row and `π(inr b) = I[b]`.
* `blkD_permOfList_le`: `‖D(P_π⁻¹ U)‖ ≤ ‖U_{𝓘,S}‖` for a duplicate-free list `𝓘` of length `s`.
* `execFrame`, `execRows`, `execPerm`: the frame `(16/17) V'_{:,S}` of a supplied matrix and the
  executable row choice.
* **`execPerm_spec`**: for every contraction `U` with `‖V' - U‖ ≤ e ≤ 1/16`, dimension `d ≥ 256`
  and `s = ⌊d/128⌋`, the executable permutation of `V'` gives `‖D(P_π⁻¹ U)‖ ≤ 1/2`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {k s : ℕ}

/-- The scan order of `Fin k ⊕ Fin s`. -/
def allRows (k s : ℕ) : List (Fin k ⊕ Fin s) :=
  (List.finRange k).map Sum.inl ++ (List.finRange s).map Sum.inr

theorem mem_allRows (x : Fin k ⊕ Fin s) : x ∈ allRows k s := by
  cases x <;> simp [allRows]

theorem nodup_allRows : (allRows k s).Nodup := by
  rw [allRows, List.nodup_append]
  refine ⟨(List.nodup_finRange k).map Sum.inl_injective,
    (List.nodup_finRange s).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  simp only [List.mem_map] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, rfl⟩ := hb
  exact Sum.inl_ne_inr

/-- The rows in the order `π`: the unselected rows in scan order, then the selected rows. -/
def permList (I : List (Fin k ⊕ Fin s)) : List (Fin k ⊕ Fin s) :=
  (allRows k s).filter (fun x => !(I.contains x)) ++ I

/-- The permutation putting the rows of `I` on the last `s` indices. -/
def permOfList (I : List (Fin k ⊕ Fin s)) : Equiv.Perm (Fin k ⊕ Fin s) :=
  if h : (permList I).Nodup ∧ (∀ x, x ∈ permList I) ∧ (permList I).length = k + s then
    (finSumFinEquiv.trans (finCongr h.2.2.symm)).trans
      (List.Nodup.getEquivOfForallMemList (permList I) h.1 h.2.1)
  else Equiv.refl _

theorem permList_props {I : List (Fin k ⊕ Fin s)} (hI : I.Nodup) :
    (permList I).Nodup ∧ (∀ x, x ∈ permList I) ∧ (permList I).length = k + s := by
  have hnd : (permList I).Nodup := by
    rw [permList, List.nodup_append]
    refine ⟨nodup_allRows.filter _, hI, ?_⟩
    intro a ha b hb hab
    subst hab
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at ha
    exact ha.2 hb
  have hall : ∀ x, x ∈ permList I := by
    intro x
    rw [permList, List.mem_append, List.mem_filter]
    by_cases hx : x ∈ I
    · exact Or.inr hx
    · left; exact ⟨mem_allRows x, by simpa using hx⟩
  refine ⟨hnd, hall, ?_⟩
  have h1 : (permList I).toFinset = Finset.univ := by
    ext x; simp [hall x]
  have h2 := List.toFinset_card_of_nodup hnd
  rw [h1, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h2
  exact h2.symm

/-- The selected rows land on the last `s` indices. -/
theorem permOfList_inr {I : List (Fin k ⊕ Fin s)} (hI : I.Nodup) (hlen : I.length = s)
    (b : Fin s) : permOfList I (Sum.inr b) ∈ I := by
  have h := permList_props (k := k) hI
  have hF : ((allRows k s).filter (fun x => !(I.contains x))).length = k := by
    have := h.2.2
    rw [permList, List.length_append, hlen] at this
    omega
  rw [permOfList, dite_eq_left h]
  simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
    List.Nodup.getEquivOfForallMemList_apply]
  have hidx : k + (b : ℕ) < (permList I).length := by rw [h.2.2]; omega
  show (permList I)[k + (b : ℕ)]'hidx ∈ I
  have e : (permList I)[k + (b : ℕ)]'hidx = I[(b : ℕ)]'(by rw [hlen]; exact b.2) := by
    simp only [permList]
    rw [List.getElem_append_right (by rw [hF]; omega)]
    congr 1
    rw [hF]; omega
  rw [e]
  exact List.getElem_mem _

/-- `‖D(P_π⁻¹ U)‖ ≤ ‖U_{𝓘,S}‖` for the permutation of a duplicate-free list of length `s`. -/
theorem blkD_permOfList_le (U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    {I : List (Fin k ⊕ Fin s)} (hI : I.Nodup) (hlen : I.length = s) :
    ‖blkD (permMat (permOfList I)⁻¹ * U)‖ ≤
      ‖restrictRows (U.submatrix id Sum.inr) I.toFinset‖ := by
  have hmem : ∀ b, permOfList I (Sum.inr b) ∈ I.toFinset := fun b =>
    List.mem_toFinset.2 (permOfList_inr hI hlen b)
  have hb : blkD (permMat (permOfList I)⁻¹ * U) =
      (restrictRows (U.submatrix id Sum.inr) I.toFinset).submatrix
        (fun b => ⟨permOfList I (Sum.inr b), hmem b⟩) id := by
    ext a b
    simp only [blkD, toBlocks₂₂, Matrix.of_apply, permMat_mul_apply, inv_inv, restrictRows,
      Matrix.submatrix_apply, id]
  rw [hb]
  refine norm_submatrix_le _ ?_ Function.injective_id
  intro a a' h
  have := congrArg Subtype.val h
  simpa using (permOfList I).injective this

/-- The rational frame `(16/17) V'_{:,S}` of a supplied matrix. -/
def execFrame (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    Matrix (Fin k ⊕ Fin s) (Fin s) QC :=
  fun i a => QC.ofQ (16 / 17) * V' i (Sum.inr a)

/-- The executable row choice of a supplied matrix: `s` greedy steps on its frame. -/
def execRows (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s) :
    List (Fin k ⊕ Fin s) :=
  selRows (execFrame V') (allRows k s) dflt (k + s) s

/-- The executable row permutation of a supplied matrix. -/
def execPerm (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s) :
    Equiv.Perm (Fin k ⊕ Fin s) :=
  permOfList (execRows V' dflt)

theorem cm_execFrame (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    cm (execFrame V') = (16 / 17 : ℂ) • (cm V').submatrix id Sum.inr := by
  have h := cm_smul_ofQ (16 / 17) (V'.submatrix id Sum.inr)
  have e : ((16 / 17 : ℚ) : ℂ) = (16 / 17 : ℂ) := by push_cast; ring
  rw [e] at h
  exact h

/-- **The executable robust row choice works for every nearby exact matrix**:
for `d = k + s ≥ 256`, `s = ⌊d/128⌋`, a contraction `U` and `‖V' - U‖ ≤ e ≤ 1/16`, the
executable permutation of `V'` gives `‖D(P_π⁻¹ U)‖ ≤ 1/2`. -/
theorem execPerm_spec (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s)
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : ‖U‖ ≤ 1) {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) :
    ‖blkD (permMat (execPerm V' dflt)⁻¹ * U)‖ ≤ 1 / 2 := by
  have hcard : Fintype.card (Fin k ⊕ Fin s) = k + s := by simp
  have hs1 : 1 ≤ s := by omega
  have h128 : 128 * s ≤ k + s := by omega
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
        (cm V' - U).submatrix id Sum.inr := by ext a b; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  have hs1' : 1 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; exact hs1
  have h128' : 128 * Fintype.card (Fin s) ≤ Fintype.card (Fin k ⊕ Fin s) := by
    rw [Fintype.card_fin, hcard]; exact h128
  obtain ⟨hframe, key, -⟩ := robust_selection hY hYe he1 hs1' h128'
  have hX : ‖cm (execFrame V')‖ ≤ 1 := by rw [cm_execFrame]; exact hframe
  obtain ⟨hnd, hlen, hnorm⟩ := selRows_norm hX hs1 (by rw [hcard]; exact h128)
    (rows := allRows k s) mem_allRows dflt
  rw [hcard] at hnd hlen hnorm
  have hnorm' : ‖restrictRows ((16 / 17 : ℂ) • (cm V').submatrix id Sum.inr)
      (execRows V' dflt).toFinset‖ ^ 2 < 8 * Fintype.card (Fin s) / Fintype.card (Fin k ⊕ Fin s) := by
    rw [← cm_execFrame, hcard]
    exact hnorm
  exact (blkD_permOfList_le U hnd hlen).trans (key _ hnorm').le

end Exec

end LinearQuerySynthesis
