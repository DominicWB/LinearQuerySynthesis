/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Angle
import LinearQuerySynthesis.StageCircuit

/-!
# Records from approximate amplitudes (Corollary D.2 for the evaluator)

The evaluator prepares a state `(a_i)_i ⊕ (failure)` from approximate success amplitudes `a_i`
known through their rational masses `|a_i|²` and their phase residues (`angleIdx`); the failure
label takes the remaining mass `1 - ∑|a_i|²` and phase `0` (`ampRecs`).

**`ampRecs_good`**: if `∑|a_i|² ≤ 1` and the phases are within `θ`, the records are valid and,
on the success labels, prepare any target `t` with `‖a - t‖₂ ≤ ε` within `θ + √(2D₀/Q) + ε`.

`labelsOf xs` is the scan order of `ι ⊕ Unit` from a scan order `xs` of `ι`; `prodLabels` is the
scan order of `Fin m × Fin n`.
-/

open scoped BigOperators

namespace LinearQuerySynthesis

namespace Exec

section Labels

variable {ι : Type*}

/-- The scan order of `ι ⊕ Unit`: the success labels in the order `xs`, then the failure label. -/
def labelsOf (xs : List ι) : List (ι ⊕ Unit) := xs.map Sum.inl ++ [Sum.inr ()]

theorem labelsOf_nodup {xs : List ι} (h : xs.Nodup) : (labelsOf xs).Nodup := by
  rw [labelsOf, List.nodup_append]
  refine ⟨h.map Sum.inl_injective, List.nodup_singleton _, ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_singleton] at ha hb
  obtain ⟨x, -, rfl⟩ := ha
  rw [hb]; exact Sum.inl_ne_inr

theorem mem_labelsOf {xs : List ι} (h : ∀ x, x ∈ xs) (y : ι ⊕ Unit) : y ∈ labelsOf xs := by
  rcases y with x | u
  · simp [labelsOf, h x]
  · simp [labelsOf]

/-- The scan order of `Fin m × Fin n`. -/
def prodLabels (m n : ℕ) : List (Fin m × Fin n) := List.product (List.finRange m) (List.finRange n)

theorem prodLabels_nodup (m n : ℕ) : (prodLabels m n).Nodup :=
  (List.nodup_finRange m).product (List.nodup_finRange n)

theorem mem_prodLabels {m n : ℕ} (x : Fin m × Fin n) : x ∈ prodLabels m n := by
  obtain ⟨a, b⟩ := x
  exact List.mem_product.2 ⟨List.mem_finRange a, List.mem_finRange b⟩

end Labels

section AmpRecs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The records of approximate success amplitudes** with rational masses `mass` and phase
residues `ph`: the failure label carries the remaining mass `1 - ∑ mass` and the phase `0`. -/
def ampRecs (Q : ℕ) (xs : List (ι ⊕ Unit)) (mass : ι → ℚ) (ph : ι → ℕ) : Recs (ι ⊕ Unit) where
  len := lensQ Q (Sum.elim mass fun _ => 1 - ∑ i, mass i) xs
  ph := Sum.elim ph fun _ => 0

theorem binPhase_zero (B : ℕ) : binPhase B 0 = 1 := by simp [binPhase]

/-- **The records of approximate amplitudes are valid and accurate**. -/
theorem ampRecs_good {Q B : ℕ} [NeZero Q] {xs : List (ι ⊕ Unit)} (hnd : xs.Nodup)
    (hall : ∀ x, x ∈ xs) {amp : ι → ℂ} {mass : ι → ℚ}
    (hmass : ∀ i, (mass i : ℝ) = ‖amp i‖ ^ 2) (hS : ∑ i, ‖amp i‖ ^ 2 ≤ 1) {ph : ι → ℕ}
    (hphB : ∀ i, ph i < B) (hB : 0 < B) {θ : ℝ} (hθ : 0 ≤ θ)
    (hph : ∀ i, amp i ≠ 0 → ‖binPhase B (ph i) - amp i / ((‖amp i‖ : ℝ) : ℂ)‖ ≤ θ)
    (target : ι → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (htgt : ∑ i, ‖amp i - target i‖ ^ 2 ≤ ε ^ 2) :
    (ampRecs Q xs mass ph).Valid Q B ∧
      ∑ i, ‖recAmp Q B (ampRecs Q xs mass ph) (Sum.inl i) - target i‖ ^ 2 ≤
        (θ + Real.sqrt (2 * Fintype.card (ι ⊕ Unit) / Q) + ε) ^ 2 := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  set S : ℝ := ∑ i, ‖amp i‖ ^ 2 with hSdef
  have hSq : ∑ i, ((mass i : ℚ) : ℝ) = S := by
    rw [hSdef]; exact Finset.sum_congr rfl fun i _ => hmass i
  set m : ι ⊕ Unit → ℚ := Sum.elim mass fun _ => 1 - ∑ i, mass i with hm
  set v : ι ⊕ Unit → ℂ := Sum.elim amp fun _ => ((Real.sqrt (1 - S) : ℝ) : ℂ) with hv
  have hmv : ∀ x, (m x : ℝ) = ‖v x‖ ^ 2 := by
    rintro (i | u)
    · simp [hm, hv, hmass]
    · simp only [hm, hv, Sum.elim_inr]
      rw [norm_sq_ofReal_sqrt (by linarith)]
      push_cast; rw [hSq]
  have hm0 : ∀ x, 0 ≤ m x := fun x => by
    have : (0 : ℝ) ≤ (m x : ℝ) := by rw [hmv]; positivity
    exact_mod_cast this
  have hm1 : (xs.map m).sum = 1 := by
    have e : (xs.map m).sum = ∑ x, m x := by
      rw [← List.sum_toFinset _ hnd]; congr 1; ext x; simp [hall x]
    rw [e, Fintype.sum_sum_type]
    simp [hm]
  have hv1 : ∑ x, ‖v x‖ ^ 2 = 1 := by
    have : ((∑ x, m x : ℚ) : ℝ) = 1 := by
      rw [← List.sum_toFinset _ hnd] at hm1
      have e : ∑ x ∈ xs.toFinset, m x = ∑ x, m x := by congr 1; ext x; simp [hall x]
      rw [← e]; exact_mod_cast hm1
    push_cast at this
    simpa [hmv] using this
  have hsum := sum_lensQ (Q := Q) hnd hall hm0 hm1
  refine ⟨⟨hsum, ?_⟩, ?_⟩
  · rintro (i | u)
    · exact hphB i
    · exact hB
  have hrec := recAmp_err (B := B) hv1 (r := ampRecs Q xs mass ph) hsum
    (fun x => by rw [← hmv]; exact lensQ_err hnd hall hm0 (NeZero.pos Q) x)
    (fun x hx => lensQ_eq_zero hnd hall hm0 (by
      have : (m x : ℝ) = 0 := by rw [hmv, hx, norm_zero]; ring
      exact_mod_cast this)) hθ
    (by
      rintro (i | u) hx
      · exact hph i hx
      · have hpos : 0 < Real.sqrt (1 - S) := by
          rcases (Real.sqrt_nonneg (1 - S)).lt_or_eq with h | h
          · exact h
          · exact absurd (by simp [hv, ← h]) hx
        simp only [hv, Sum.elim_inr, ampRecs, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hpos]
        rw [div_self (by exact_mod_cast hpos.ne'), Nat.cast_zero, binPhase_zero, sub_self,
          norm_zero]
        exact hθ)
  have h1 : ∑ i, ‖recAmp Q B (ampRecs Q xs mass ph) (Sum.inl i) - amp i‖ ^ 2 ≤
      (θ + Real.sqrt (2 * Fintype.card (ι ⊕ Unit) / Q)) ^ 2 :=
    (sum_inl_le' (fun x => ‖recAmp Q B (ampRecs Q xs mass ph) x - v x‖ ^ 2)
      fun _ => by positivity).trans hrec
  have h2 := sum_sq_tri (by positivity) hε h1 htgt
  refine le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) h2
  congr 2; ring

end AmpRecs

end Exec

end LinearQuerySynthesis
