/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.Section6

/-!
# Preparing a column from interval estimates

Combines the sketch, storage and Johnson–Lindenstrauss hypotheses with the deterministic table and amplification results. `interval_columns_det` proves the deterministic guarantee for each sketch on the required event.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

open Matrix Gates

/-- **The interval variant of Appendix F.2**, assembled from the deterministic
lemma `interval_columns_det` of `Section6.lean` and named hypotheses for the other blocks. The
conclusion is the statement of `interval_columns` verbatim.

Discharged here from `Section6.lean` (no hypothesis), by `interval_columns_det`: the dyadic table
bound (`dyadicTable_error`), (F.29) (`tableProposal_ge`), the sum
(`sum_tableProposal`), the tree preparation (`treePrep_mem_unitaryGroup`,
`treePrep_mul_ket_zero`) and the exact signed round (`interval_round_exact`).

Block hypotheses (each with the context available at its use):
* `hSketch` (I1): a straight-line program of at most `K₁ t k (k+s) log₂(k+1)` additions
  and subtractions computes the stored arrays `G_I P_I A`, `G_I P_I B` of the tree.
* `hTree` (I2, storage): the tree has at most `K₂ k` intervals.
* `hJLT` (I3): from the cited [jl] tail, the estimates (F.25) hold for every node of the
  tree with probability at least `1 - δ` for `t ≥ c₁ B_λ/ζ²`. -/
theorem interval_columns_proof (hJL : RademacherJL)
    (hSketch : ∃ K₁ : ℝ, ∀ (k s : ℕ), 1 ≤ k → ∀ (t : ℕ) (G : Sketch (Nat.clog 2 k) t),
      ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
          ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)),
        p.WF ∧ (p.addCount : ℝ) ≤ K₁ * t * k * (k + s) * Real.logb 2 (k + 1) ∧
        ∀ x, p.eval x = sketchOut G x)
    (hTree : ∃ K₂ : ℝ, ∀ k : ℕ, 1 ≤ k → ((treeNodes (Nat.clog 2 k)).card : ℝ) ≤ K₂ * k)
    (hJLT : RademacherJL → ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (k s b : ℕ), 1 ≤ k →
        ∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (r : ℝ) (z : (Fin b → Bool) → Fin s → ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → ‖blkD V‖ ≤ r → r < 1 → (∀ l i, ‖z l i‖ = 1) →
          ∀ (δ ζ : ℝ) (t : ℕ), 0 < δ → δ < 1 / 2 → 0 < ζ → ζ ≤ 1 →
            c₁ * Blam b k δ / ζ ^ 2 ≤ t →
            1 - δ ≤ unifProb (Sketch (Nat.clog 2 k) t) fun G =>
              ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
                |intervalEst G V (diagonal (z l)) j I -
                    intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I| ≤
                  ζ * intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I) :
    ∃ (c₁ K : ℝ), 0 < c₁ ∧
      ∀ (k s b : ℕ), 1 ≤ k →
        (∀ (t : ℕ) (G : Sketch (Nat.clog 2 k) t),
          ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
              ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)),
            p.WF ∧ (p.addCount : ℝ) ≤ K * t * k * (k + s) * Real.logb 2 (k + 1) ∧
            ∀ x, p.eval x = sketchOut G x) ∧
        (∀ t : ℕ, (Fintype.card ((treeNodes (Nat.clog 2 k) × Fin t) × (Fin k ⊕ Fin s)) : ℝ) ≤
          K * t * k * (k + s)) ∧
        ∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (r : ℝ) (z : (Fin b → Bool) → Fin s → ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → ‖blkD V‖ ≤ r → r < 1 → (∀ l i, ‖z l i‖ = 1) →
          ∀ (δ ζ : ℝ) (t : ℕ), 0 < δ → δ < 1 / 2 → 0 < ζ → ζ ≤ 1 →
            c₁ * Blam b k δ / ζ ^ 2 ≤ t →
            (1 - δ ≤ unifProb (Sketch (Nat.clog 2 k) t) fun G =>
              ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
                |intervalEst G V (diagonal (z l)) j I -
                    intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I| ≤
                  ζ * intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I) ∧
            ∀ G : Sketch (Nat.clog 2 k) t,
              (∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
                |intervalEst G V (diagonal (z l)) j I -
                    intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I| ≤
                  ζ * intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I) →
              ζ * (16 * max 1 (Nat.clog 2 k : ℝ)) ≤ 1 →
                (∀ (g : (Fin b → Bool) × Fin k) (n : IntNode (Nat.clog 2 k)),
                  |tableVal (intervalTable G V z g n) -
                      nodeBranch (intervalEst G V (diagonal (z g.1)) g.2) n.1 n.leaf| ≤
                    1 / (1024 * 2 ^ Nat.clog 2 k * max 1 (Nat.clog 2 k : ℝ))) ∧
                (∀ g x, 8 / 17 * leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 x +
                    1 / (34 * 2 ^ Nat.clog 2 k) ≤ tableProposal (intervalTable G V z g) x) ∧
                (∀ g, ∑ x, tableProposal (intervalTable G V z g) x = 1) ∧
                (∀ g, treePrep (intervalTable G V z g) ∈
                    unitaryGroup (Fin (Nat.clog 2 k) → Bool) ℂ ∧
                  treePrep (intervalTable G V z g) * ket (zeros (Fin (Nat.clog 2 k))) =
                    proposalState (tableProposal (intervalTable G V z g))) ∧
                permMat flagFlipE *
                    oaaRound
                      (intervalPrep (fun g => treePrep (intervalTable G V z g)) fun g x =>
                        (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1))) x g.2 /
                          (2 * ((Real.sqrt (tableProposal (intervalTable G V z g) x) : ℝ) : ℂ)))
                      intervalIn intervalSucc * intervalIn =
                  intervalTarget V z := by
  obtain ⟨K₁, hK₁⟩ := hSketch
  obtain ⟨K₂, hK₂⟩ := hTree
  obtain ⟨c₁, hc₁, hJ⟩ := hJLT hJL
  refine ⟨c₁, max K₁ K₂, hc₁, fun k s b hk => ⟨fun t G => ?_, fun t => ?_, ?_⟩⟩
  · -- I1: the sketch program, with the common constant
    obtain ⟨p, hp, hcount, heval⟩ := hK₁ k s hk t G
    refine ⟨p, hp, hcount.trans ?_, heval⟩
    have hlog : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
      Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    have hrest : 0 ≤ (t : ℝ) * k * (k + s) * Real.logb 2 ((k : ℝ) + 1) := by positivity
    have e : ∀ K : ℝ, K * t * k * (k + s) * Real.logb 2 ((k : ℝ) + 1) =
        K * ((t : ℝ) * k * (k + s) * Real.logb 2 ((k : ℝ) + 1)) := fun K => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hrest
  · -- I2: the storage `|tree| · t · (k + s)`
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin]
    push_cast
    have hc := hK₂ k hk
    have hts : (0 : ℝ) ≤ (t : ℝ) * (k + s) := by positivity
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    calc ((treeNodes (Nat.clog 2 k)).card : ℝ) * t * (k + s)
        = ((treeNodes (Nat.clog 2 k)).card : ℝ) * ((t : ℝ) * (k + s)) := by ring
      _ ≤ (K₂ * k) * ((t : ℝ) * (k + s)) := mul_le_mul_of_nonneg_right hc hts
      _ ≤ (max K₁ K₂ * k) * ((t : ℝ) * (k + s)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hk0) hts
      _ = max K₁ K₂ * t * k * (k + s) := by ring
  · intro V r z hV hD hr hz δ ζ t hδ hδ' hζ hζ' ht
    -- I3: the event (F.25); on it, the deterministic conjunct
    exact ⟨hJ k s b hk V r z hV hD hr hz δ ζ t hδ hδ' hζ hζ' ht, fun G hest hζ16 =>
      interval_columns_det hk V r z hV hD hr hz ζ hζ G hest hζ16⟩

end Sec6

end LinearQuerySynthesis
