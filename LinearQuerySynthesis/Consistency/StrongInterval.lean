import LinearQuerySynthesis.Consistency.IntervalF1

/-! # Appendix F.2: the computed-mass proposal bound without `0 <= zeta` -/

/-!
* `tableProposal_ge_of_aug_strong`: `(1 - ζ) A ≤ nodeAug ≤ (1 + ζ) A` with `A ≥ 1` gives `0 ≤ ζ`;
* `tableProposal_ge_of_aug_corollary_strong`: `|est - 1| ≤ ζ · 1` gives `0 ≤ ζ`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Finset Gates

section Table

variable {m : ℕ}

/-- The root of the interval tree as a node. -/
private def rootNode (m : ℕ) : treeNodes m :=
  ⟨prefixInterval 0 (fun _ => false), prefixInterval_mem_treeNodes 0 _⟩

private theorem rootNode_val (m : ℕ) : ((rootNode m : treeNodes m) : Finset (Fin m → Bool)) = univ :=
  prefixInterval_zero _

/-- `tableProposal_ge_of_aug` without `0 ≤ ζ` (it follows from `haug` at the root). -/
theorem tableProposal_ge_of_aug_strong {u : ℕ} {p : (Fin m → Bool) → ℝ} {est : treeNodes m → ℝ}
    {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (haug : ∀ I : treeNodes m,
      (1 - ζ) * augmentedMass (intervalMass p) (I : Finset (Fin m → Bool)) ≤ nodeAug est I ∧
        nodeAug est I ≤ (1 + ζ) * augmentedMass (intervalMass p) (I : Finset (Fin m → Bool)) ∧
        ((I : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m) ≤ nodeAug est I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x := by
  have hζ0 : 0 ≤ ζ := by
    obtain ⟨h1, h2, -⟩ := haug (rootNode m)
    have hA : (1 : ℝ) ≤ augmentedMass (intervalMass p) ((rootNode m : treeNodes m) : Finset (Fin m → Bool)) := by
      rw [rootNode_val]
      unfold augmentedMass intervalMass
      rw [Finset.sum_congr rfl (fun y _ => rfl), hp1]
      have : (0 : ℝ) ≤ ((univ : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m) := by positivity
      linarith
    nlinarith
  exact tableProposal_ge_of_aug hp0 hp1 hζ0 hζ haug htbl x

/-- `tableProposal_ge_of_aug_corollary` without `0 ≤ ζ` (it follows from `hest` at the root). -/
theorem tableProposal_ge_of_aug_corollary_strong {u : ℕ} {p : (Fin m → Bool) → ℝ}
    {est : treeNodes m → ℝ} {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (hest : ∀ I : treeNodes m, |est I - intervalMass p I| ≤ ζ * intervalMass p I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x := by
  have hζ0 : 0 ≤ ζ := by
    have h := hest (rootNode m)
    have h1 : intervalMass p ((rootNode m : treeNodes m) : Finset (Fin m → Bool)) = 1 := by
      rw [rootNode_val]
      exact hp1
    rw [h1] at h
    linarith [abs_nonneg (est (rootNode m) - 1)]
  exact tableProposal_ge_of_aug_corollary hp0 hp1 hζ0 hζ hest htbl x

theorem tableProposal_ge_of_aug_of_strong {u : ℕ} {p : (Fin m → Bool) → ℝ} {est : treeNodes m → ℝ}
    {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (_hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (haug : ∀ I : treeNodes m,
      (1 - ζ) * augmentedMass (intervalMass p) (I : Finset (Fin m → Bool)) ≤ nodeAug est I ∧
        nodeAug est I ≤ (1 + ζ) * augmentedMass (intervalMass p) (I : Finset (Fin m → Bool)) ∧
        ((I : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m) ≤ nodeAug est I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x :=
  tableProposal_ge_of_aug_strong hp0 hp1 hζ haug htbl x

theorem tableProposal_ge_of_aug_corollary_of_strong {u : ℕ} {p : (Fin m → Bool) → ℝ}
    {est : treeNodes m → ℝ} {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y)
    (hp1 : ∑ y, p y = 1) (_hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (hest : ∀ I : treeNodes m, |est I - intervalMass p I| ≤ ζ * intervalMass p I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x :=
  tableProposal_ge_of_aug_corollary_strong hp0 hp1 hζ hest htbl x

example : @tableProposal_ge_of_aug_of_strong = @tableProposal_ge_of_aug := rfl
example : @tableProposal_ge_of_aug_corollary_of_strong = @tableProposal_ge_of_aug_corollary := rfl

end Table

end Sec6

end LinearQuerySynthesis
