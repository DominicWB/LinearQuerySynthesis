/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.OneEvent

/-!
# Labelled columns and interval estimates

The main statements are `labelled_columns` and `interval_columns`. The latter takes the random-sign Johnson–Lindenstrauss bound as a hypothesis.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates
open LinearQuerySynthesis.Machine (LinProg LinOp)

/-- The working precision satisfies the linear bound of Eq. (F.17). -/
theorem labelled_columns_lin :
    ∃ Kpre : ℝ,
      (∀ (k s : ℕ), 1 ≤ k →
        (2 ^ Nat.clog 2 k ≤ 2 * k) ∧
        ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool,
          ∃ p : LinProg ((Fin k × Fin k) ⊕ (Fin k × Fin s))
              (((Fin (Nat.clog 2 k) → Bool) × Fin k) ⊕ ((Fin (Nat.clog 2 k) → Bool) × Fin s)),
            p.WF ∧ (p.addCount : ℝ) ≤ Kpre * k * (k + s) * Real.logb 2 (k + 1) ∧
            ∀ x, p.eval x = walshOut σ x) ∧
      ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
      ∃ (K : ℝ) (e : ℕ) (K₀ : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
        ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s →
        ∀ (δ ε : ℝ), 0 < δ → δ < 1 / 2 → 0 < ε → ε ≤ 1 →
        ∃ P : ℕ,
          (P : ℝ) ≤ K₀ * (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (Blam b k δ + 1) +
            Real.logb 2 (1 / ε) + 2) ∧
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
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ := by
  obtain ⟨Kpre, hpre⟩ := Col.Spec_F_walsh_holds
  exact ⟨Kpre, hpre, labelled_columns_main_of_one_event_lin⟩

/-- **Theorem F.1 (labelled columns with explicit gate costs)**, with the proof.

1. **Preprocessing** (constant `Kpre`, independent of `r` and of the two standard constructions): for all `k ≥ 1` and `s`, with
   `m = ⌈log₂ k⌉` and `k' = 2^m`, the preprocessing draws `k' ≤ 2k` random signs ("`O(k)` random
   signs"), and for every sign vector a straight-line program with at most
   `Kpre k (k+s) log₂(k+1)` additions and subtractions computes `√k' W A` and `√k' W B` from the
   entries of `A` and `B` (the normalisation by `√k'` is not counted).
2. **Circuit**: given the standard constructions `MulAddCircuits`, `FlagRotCircuits`, for
   fixed `0 ≤ r < 1` there are constants `K, e` (and, for every regime parameter
   `c` and phase-circuit size constants `KZ, cZ`, constants `Kreg c KZ cZ` and `ereg c KZ cZ`) such
   that for all sizes `k ≥ 1` (retained), `s` (eliminated), `h ≤ s` (the width of the supplied
   factors, an upper bound on the rank), `b` (label bits), every `0 < δ < 1/2` and `0 < ε ≤ 1`,
   there is a **working precision `P ≤ K L^e` depending only on these parameters**,
   `L = log₂(d+1) + log₂(B_λ+1) + log₂(1/ε)`, `d = k + s`, such that
   * (non-vacuity) for every sign vector and every unitary `V` with balanced factors
     `D = XY†`, `‖X‖, ‖Y‖ ≤ √r`, some memory holds the stored arrays to `P` bits
     (`exists_memWithin`); the rounding of the normalised preprocessing output is one
     (`memWithin_roundMem_walshOut`);
   * for every family of unit phases `z` with phase circuits of at most
     `KZ (1 + b + ⌈log₂(d+1)⌉ + P)^cZ` gates (`PhaseCircuits`), there are a work size `w`
     and a template `T` reading the memory `ColMem`, **chosen before the unitary, the factors and
     the signs**, such that
     - `T` is well formed and its non-Clifford count obeys (F.5):
       `count ≤ K (sh + s C_Z + (k+s)√B_λ) L^e`, with `C_Z = ph.cost P` the largest non-Clifford
       count of the phase circuits at precision `P`;
     - for every unitary `V = [[A, B], [C, D]]` with balanced factors `D = XY†`,
       `‖X‖, ‖Y‖ ≤ √r`, with probability at least `1 - δ` over the signs ("succeeds … for the
       entire family"), every memory holding the stored arrays to `P` bits makes `T` implement
       (F.1) with operator-norm error at most `ε` on clean inputs, against the target in which every
       work qubit, the flag included, is zero ("including the returned work qubits"). The
       finite circuit is not claimed to return the flag exactly: the exact flag flip is a property
       of the ideal construction (`signed_rounds_flip`);
     - in the polylogarithmic regime with parameter `c` (`h, b_λ, log₂(1/δ) ≤ c (log₂(d+1)+1)^c`
       and `C_Z ≤ c L'^c`, `L' = log₂(d+1) + log₂(1/ε) + 1`), the non-Clifford count and the total
       quantum width `b + 2m + w` are at most `Kreg · d · L'^{ereg}`, and the stored matrix and sign
       data at most `Kreg · d² · L'^{ereg}` bits.

The premise `h ≤ s` is a clarifying restriction of the supplied representation: an `s × s` block of rank at most `h` has `s × min(h, s)` balanced factors, obtained
at the separate factoring cost, and with it `log₂(h+1) ≤ log₂(d+1)` lies in `L`. -/
theorem labelled_columns :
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
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ := by
  exact labelled_columns_proved

/-- **The interval variant of Appendix F.2**, assembled.

Relative to the cited [jl] (`RademacherJL`) there are constants `c₁ > 0` and `K` such that for all
sizes `k ≥ 1`, `s`, `b`, with `m = ⌈log₂ k⌉`, `k' = 2^m`, and output rows labelled
most-significant-bit first (`padRowsMSB`), so that the depth-`j` nodes of the tree are contiguous
dyadic intervals of rows:

1. for every `t` and every choice of sign matrices, a straight-line program with at most
   `K t k (k+s) log₂(k+1)` additions and subtractions computes the stored arrays `G_I P_I A`,
   `G_I P_I B` for all intervals of the tree, and there are at most `K t k (k+s)` stored numbers;
2. for every unitary `V` with `‖D‖ ≤ r < 1`, phases `z`, `0 < δ < 1/2`, `0 < ζ ≤ 1` and
   `t ≥ c₁ B_λ/ζ²`, with probability at least `1 - δ` every node of the tree satisfies (F.24) for
   every label `(λ, j)`;
3. on that event, if `ζ ≤ 1/[16 max(1, h₀)]` (`h₀ = m`), the dyadic table `intervalTable` (one
   numerator over `2^u`, `u = dyadicBits m`, per internal node, the complement for the other child)
   is within `1/[1024 k' max(1, h₀)]` of the computed branch probabilities; the proposal
   `q = tableProposal` it defines obeys (F.27), `qᵢ ≥ (8/17)pᵢ + 1/(34k')`, and is a probability
   distribution; the tree preparation `treePrep` from the same table is unitary and prepares
   `∑ᵢ √qᵢ|i⟩`; and one signed amplification round of the preparation with this proposal and
   acceptance amplitude `fᵢ/(2√qᵢ)`, followed by the flag flip, prepares the ideal column exactly
   (the identity for every proposal unitary is `interval_round_exact`).

Conjunct 3 holds for every sketch `G` by `interval_columns_det`, which uses neither `RademacherJL`
nor any further assumption. -/
theorem interval_columns (hJL : RademacherJL) :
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
  exact interval_columns_proved hJL

end Sec6

end LinearQuerySynthesis
