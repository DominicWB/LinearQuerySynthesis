/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Assembly
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_A_transport
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_entry
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_exact
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_phase
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_rec
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_scan
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_C_entry
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_C_rec
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_D_spread
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_E_ideal
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_E_rot
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_E_small
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_F_walsh
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_G_bound
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_G_regime
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_WF
import LinearQuerySynthesis.PaperRoute.S5.IntervalExact
import LinearQuerySynthesis.PaperRoute.S5.Sketch
import LinearQuerySynthesis.PaperRoute.S5.JLTransfer

/-!
# Labelled-column preparation theorems

Assembles the stage specifications for `labelled_columns_proved` and `interval_columns_proved`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates
open LinearQuerySynthesis.Machine (LinProg LinOp)

/-- **Theorem F.1**, the statement of `labelled_columns` verbatim, from the sixteen proved block
interfaces. -/
theorem labelled_columns_proved :
    ∃ Kpre : ℝ,
      (∀ (k s : ℕ), 1 ≤ k →
        (2 ^ Nat.clog 2 k ≤ 2 * k) ∧
        ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool,
          ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
              (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
            p.WF ∧ (p.addCount : ℝ) ≤ Kpre * k * (k + s) * Real.logb 2 (k + 1) ∧
            ∀ x, p.eval x = walshOut σ x) ∧
      ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
      ∃ (K : ℝ) (e : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
        ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s →
        ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
        ∃ P : ℕ,
          (P : ℝ) ≤ K * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε)) ^ e ∧
          (∀ (σ : (Fin (Nat.clog 2 k) → Bool) → Bool)
              (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
            V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
            ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
            ∃ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
              MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem) ∧
          ∀ (KZ cZ : ℕ) (z : (Fin b → Bool) → Fin s → ℂ), (∀ l i, ‖z l i‖ = 1) →
          ∀ ph : PhaseCircuits KZ cZ b s (k + s) z,
            ∃ (w : ℕ) (T : MCirc (ColWire b (Nat.clog 2 k) w) (ColMem k s h (Nat.clog 2 k) P)),
              T.WF ∧
              (T.nonClifford : ℝ) ≤
                K * ((s : ℝ) * h + (s : ℝ) * (ph.cost P) + ((k + s : ℝ)) * Real.sqrt (Blam b k δ)) *
                  (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
                    Real.logb 2 (1 / ε)) ^ e ∧
              (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ),
                V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
                ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r →
                1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) fun σ =>
                  ∀ mem : ColMem k s h (Nat.clog 2 k) P → Bool,
                    MemWithin P (walshSigned σ * padRows (Nat.clog 2 k) k * blkA V)
                        (walshSigned σ * padRows (Nat.clog 2 k) k * blkB V) (blkC V) X Yᴴ σ mem →
                      ‖(T.inst mem).eval * colIn b (Nat.clog 2 k) w k -
                          colTarget b (Nat.clog 2 k) w V z‖ ≤ ε) ∧
              ∀ c : ℕ,
                (h : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (b : ℝ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                Real.logb 2 (1 / δ) ≤ c * (Real.logb 2 ((k + s : ℝ) + 1) + 1) ^ c →
                (ph.cost P : ℝ) ≤
                  c * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ c →
                (T.nonClifford : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  ((b + 2 * Nat.clog 2 k + w : ℕ) : ℝ) ≤ Kreg c KZ cZ * (k + s : ℝ) *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ ∧
                  (Fintype.card (ColMem k s h (Nat.clog 2 k) P) : ℝ) ≤
                    Kreg c KZ cZ * (k + s : ℝ) ^ 2 *
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ :=
  Col.labelled_columns_of_specs
    Col.Spec_D_spread_holds Col.Spec_F_walsh_holds Col.Spec_A_transport_holds
    Col.Spec_B_scan_holds Col.Spec_B_phase_holds Col.Spec_B_rec_holds
    Col.Spec_B_entry_holds Col.Spec_B_exact_holds Col.Spec_E_rot_holds
    Col.Spec_E_small_holds Col.Spec_E_ideal_holds Col.Spec_C_rec_holds
    Col.Spec_C_entry_holds Col.Spec_WF_holds Col.Spec_G_bound_holds
    Col.Spec_G_regime_holds

/-- **The interval variant of Appendix F.2**, the statement of `interval_columns` verbatim. The
probability clause `JLTransfer.jl_transfer` needs no hypothesis on `V`, `r` or `z`; the
adapter drops them. -/
theorem interval_columns_proved (hJL : RademacherJL) :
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
                  intervalTarget V z :=
  interval_columns_proof hJL sketch_hSketch sketch_hTree fun h => by
    obtain ⟨c₁, hc₁, hT⟩ := JLTransfer.jl_transfer h
    exact ⟨c₁, hc₁, fun k s b hk V _ z _ _ _ _ δ ζ t hδ0 hδ1 hζ0 hζ1 ht =>
      hT k s b hk V z δ ζ t hδ0 hδ1 hζ0 hζ1 ht⟩

end Sec6

end LinearQuerySynthesis
