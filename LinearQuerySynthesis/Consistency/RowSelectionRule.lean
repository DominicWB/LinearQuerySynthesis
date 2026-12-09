import LinearQuerySynthesis.Exec.RowSelect

/-!
# Lemma B.1: the deterministic selection rule in the statement

* `Exec.lemma_2_1_rule`: Lemma B.1 (`lem:rows`; Lemma 2.1 in the numbering of the Lean names) with the
  rule itself: from the empty set, while fewer than `s` rows are chosen some unused row has exact
  score below one, taking any such row keeps the barrier invariant, and after `s` steps
  `‖Y_I‖² < 8s/d`.
-/

/-! ## Section definitions (`lemma_2_1_rule`) -/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]

/-- **Lemma 2.1 (B.1) with the selection rule.** -/
theorem lemma_2_1_rule (Y : Matrix ρ σ ℂ) (hY : ‖Y‖ ≤ 1) (hs : 1 ≤ Fintype.card σ)
    (hsd : 2 * Fintype.card σ ≤ Fintype.card ρ) :
    BarrierInv Y ∅ ∧
    (∀ I : Finset ρ, BarrierInv Y I → I.card < Fintype.card σ →
      (∃ i ∉ I, exScore Y I i < 1) ∧
        ∀ i ∉ I, exScore Y I i < 1 → BarrierInv Y (insert i I)) ∧
    (∀ I : Finset ρ, BarrierInv Y I → I.card = Fintype.card σ →
      ‖restrictRows Y I‖ ^ 2 < 8 * Fintype.card σ / Fintype.card ρ) := by
  have : Nonempty σ := Fintype.card_pos_iff.1 hs
  have hd : 0 < Fintype.card ρ := by omega
  have hYY : Yᴴ * Y ≤ 1 := by
    have := (norm_le_iff_conjTranspose_mul_self_le Y zero_le_one).1 hY
    simpa using this
  refine ⟨barrierInv_empty Y hd, fun I hI hIs => ⟨?_, fun i hi hg => barrierInv_insert hI hd hi hg⟩,
    fun I hI hIc => ?_⟩
  · obtain ⟨i, hi, hle⟩ := exists_exScore_le hYY hI (by omega)
    refine ⟨i, hi, ?_⟩
    by_contra hge
    rw [not_lt] at hge
    have h1 : (2 * (I.card : ℝ)) + 2 ≤ Fintype.card ρ := by
      have : 2 * I.card + 2 ≤ Fintype.card ρ := by omega
      exact_mod_cast this
    have h2 : (0 : ℝ) < Fintype.card ρ - I.card := by linarith
    nlinarith
  · have hpd := hI.1
    rw [hIc] at hpd
    rw [← norm_conjTranspose_mul_self', restrictRows_gram]
    have := norm_lt_of_posDef_sub (rowGram_nonneg Y I) hpd
    calc ‖rowGram Y I‖ < (4 * Fintype.card σ + 4 * Fintype.card σ) / Fintype.card ρ := this
      _ = 8 * Fintype.card σ / Fintype.card ρ := by ring

end Exec

end LinearQuerySynthesis
