import LinearQuerySynthesis.Consistency.CitedStatements

/-! # Theorem F.1: the interval variant of Appendix F.2 with c1 = 48 -/


set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Machine (LinProg LinOp)

namespace JLTransfer

open Matrix Finset
open LinearQuerySynthesis.Gates

/-- **The probability clause of `interval_columns` at `c₁ = 4 / c_J`** for a named constant
`c_J > 0` of the tail (`JLTail c_J`): the statement of `jl_transfer_family` with its constant
explicit; the proof is that of `jl_transfer_family`. -/
theorem jl_transfer_family_with {cJ : ℝ} (hcJ : 0 < cJ) (hJ : JLTail cJ) :
    ∀ (k s b : ℕ), 1 ≤ k →
      ∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
        (Zf : (Fin b → Bool) → Matrix (Fin s) (Fin s) ℂ) (δ ζ : ℝ) (t : ℕ),
        0 < δ → δ < 1 / 2 → 0 < ζ → ζ ≤ 1 → 4 / cJ * Blam b k δ / ζ ^ 2 ≤ t →
        1 - δ ≤ unifProb (Sketch (Nat.clog 2 k) t) fun G =>
          ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
            |intervalEst G V (Zf l) j I - intervalMass (leafProb (Nat.clog 2 k) V (Zf l) j) I| ≤
              ζ * intervalMass (leafProb (Nat.clog 2 k) V (Zf l) j) I := by
  intro k s b hk V Zf δ ζ t hδ0 hδ1 hζ0 hζ1 ht
  set m := Nat.clog 2 k
  let u : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℂ := fun g a =>
    (padRowsMSB m k * feedback V (Zf g.1)) a g.2
  have hcore := tree_prob_core hJ m t u hζ0 hζ1
  have hcount := union_count_le hcJ k b hk hδ0 hδ1 hζ0 ht
  refine le_trans (by linarith) (hcore.trans (unifProb_mono fun G hG l j I => ?_))
  have := hG (l, j) I
  rw [intervalEst_eq, intervalMass_leafProb]
  exact this

end JLTransfer

open Matrix Gates

/-- **`interval_columns_proved` at `c₁ = 4 / c_J`** from `RademacherJLWith c_J`: its statement
with the constant explicit; the proof is that of `interval_columns_proof` with `sketch_hSketch`,
`sketch_hTree` and `JLTransfer.jl_transfer_family_with`. -/
theorem interval_columns_proved_with {cJ : ℝ} (hcJ : 0 < cJ)
    (hJ : RademacherJLWith cJ) :
    ∃ K : ℝ,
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
            4 / cJ * Blam b k δ / ζ ^ 2 ≤ t →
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
  obtain ⟨K₁, hK₁⟩ := sketch_hSketch
  obtain ⟨K₂, hK₂⟩ := sketch_hTree
  have hJ' := JLTransfer.jl_transfer_family_with hcJ hJ
  refine ⟨max K₁ K₂, fun k s b hk => ⟨fun t G => ?_, fun t => ?_, ?_⟩⟩
  · obtain ⟨p, hp, hcount, heval⟩ := hK₁ k s hk t G
    refine ⟨p, hp, hcount.trans ?_, heval⟩
    have hlog : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
      Real.logb_nonneg one_lt_two (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
    have hrest : 0 ≤ (t : ℝ) * k * (k + s) * Real.logb 2 ((k : ℝ) + 1) := by positivity
    have e : ∀ K : ℝ, K * t * k * (k + s) * Real.logb 2 ((k : ℝ) + 1) =
        K * ((t : ℝ) * k * (k + s) * Real.logb 2 ((k : ℝ) + 1)) := fun K => by ring
    rw [e, e]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hrest
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin,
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
    exact ⟨hJ' k s b hk V (fun l => diagonal (z l)) δ ζ t hδ hδ' hζ hζ' ht, fun G hest hζ16 =>
      interval_columns_det hk V r z hV hD hr hz ζ hζ G hest hζ16⟩

/-- **`interval_columns_proved` with `c₁ = 48` from the published statement** [jl, Lemma 5.1]
(`Cited.Achlioptas_Lemma_5_1`): `interval_columns_proved_with` at `c_J = 1/12`
(`Cited.rademacherJLWith_twelve_of_published`), `4 / (1/12) = 48`. -/
theorem interval_columns_proved_48_of_published (hA : Cited.Achlioptas_Lemma_5_1) :
    ∃ K : ℝ,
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
            48 * Blam b k δ / ζ ^ 2 ≤ t →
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
  have h := interval_columns_proved_with (by norm_num : (0 : ℝ) < 1 / 12)
    (Cited.rademacherJLWith_twelve_of_published hA)
  have e : (4 : ℝ) / (1 / 12) = 48 := by norm_num
  rw [e] at h
  exact h

end Sec6

end LinearQuerySynthesis
