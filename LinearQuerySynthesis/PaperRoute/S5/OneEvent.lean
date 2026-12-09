/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Final

/-!
# One success event for all requested accuracies

`labelled_columns_one_event` places the high-probability choice of Walsh signs outside the quantifier over requested accuracy. The stored precision and circuit can still depend on that accuracy.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates
open LinearQuerySynthesis.Machine (LinProg LinOp)


namespace Col


end Col

/-- The working precision satisfies the linear bound of Eq. (F.17). -/
theorem labelled_columns_one_event_lin :
    ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
    ∃ (K : ℝ) (e : ℕ) (K₀ : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
      ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ)
            (z : (Fin b → Bool) → Fin s → ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
          ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r → (∀ l i, ‖z l i‖ = 1) →
          1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) (spreadEvent b δ V z)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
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
                ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool, spreadEvent b δ V z σ →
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
  Col.labelled_columns_one_event_of_specs_lin
    Col.Spec_D_spread_holds Col.Spec_A_transport_holds
    Col.Spec_B_scan_holds Col.Spec_B_phase_holds Col.Spec_B_rec_holds
    Col.Spec_B_entry_holds Col.Spec_B_exact_holds Col.Spec_E_rot_holds
    Col.Spec_E_small_holds Col.Spec_E_ideal_holds Col.Spec_C_rec_holds
    Col.Spec_C_entry_holds Col.Spec_WF_holds Col.Spec_G_bound_holds
    Col.Spec_G_regime_holds

/-- **Theorem F.1 with one success event for every accuracy** (the preprocessing
"succeeds with probability at least `1-δ` for the entire family" and, "on success", the column
isometry "can be implemented, for any `0<ε≤1`, with operator-norm error at most `ε`").

Given the two explicit constructions of the root (`MulAddCircuits`, `FlagRotCircuits`) and
`0 ≤ r < 1`, there are constants `K, e, Kreg, ereg` such that for all `k ≥ 1`, `h ≤ s`, `b` and
`0 < δ < 1/2`:
1. every family `(V, z)` with low-rank factors `‖X‖, ‖Y‖ ≤ √r` has
   `P_σ[spreadEvent b δ V z σ] ≥ 1 - δ`; the event does not depend on `ε`;
2. for every `0 < ε ≤ 1` there is a precision `P ≤ K L^e`, roundings within tolerance exist,
   and for every phase evaluator there is a circuit `T` with the gate count and the regime bounds
   of the root such that, for every family and **every `σ` in the event**, every rounding within
   tolerance gives operator-norm error at most `ε` on clean inputs.

The constants are those of the root (`labelled_columns_main_of_one_event`). -/
theorem labelled_columns_one_event :
    ∀ (_ : MulAddCircuits) (_ : FlagRotCircuits) (r : ℝ), 0 ≤ r → r < 1 →
    ∃ (K : ℝ) (e : ℕ) (Kreg : ℕ → ℕ → ℕ → ℝ) (ereg : ℕ → ℕ → ℕ → ℕ),
      ∀ (k s h b : ℕ), 1 ≤ k → h ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
        (∀ (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (X Y : Matrix (Fin s) (Fin h) ℂ)
            (z : (Fin b → Bool) → Fin s → ℂ),
          V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ → blkD V = X * Yᴴ →
          ‖X‖ ≤ Real.sqrt r → ‖Y‖ ≤ Real.sqrt r → (∀ l i, ‖z l i‖ = 1) →
          1 - δ ≤ unifProb ((Fin (Nat.clog 2 k) → Bool) → Bool) (spreadEvent b δ V z)) ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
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
                ∀ σ : (Fin (Nat.clog 2 k) → Bool) → Bool, spreadEvent b δ V z σ →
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
  Col.labelled_columns_one_event_of_specs
    Col.Spec_D_spread_holds Col.Spec_A_transport_holds
    Col.Spec_B_scan_holds Col.Spec_B_phase_holds Col.Spec_B_rec_holds
    Col.Spec_B_entry_holds Col.Spec_B_exact_holds Col.Spec_E_rot_holds
    Col.Spec_E_small_holds Col.Spec_E_ideal_holds Col.Spec_C_rec_holds
    Col.Spec_C_entry_holds Col.Spec_WF_holds Col.Spec_G_bound_holds
    Col.Spec_G_regime_holds

/-- The working precision satisfies the linear bound of Eq. (F.17). -/
theorem labelled_columns_main_of_one_event_lin :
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
  intro hM hR r hr0 hr1
  obtain ⟨K, e, K₀, Kreg, ereg, H⟩ := labelled_columns_one_event_lin hM hR r hr0 hr1
  refine ⟨K, e, K₀, Kreg, ereg, fun k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 => ?_⟩
  obtain ⟨hprob, hall⟩ := H k s h b hk hhs δ hδ0 hδ1
  obtain ⟨P, hPl, hPb, hmem, hT⟩ := hall ε hε0 hε1
  refine ⟨P, hPl, hPb, hmem, fun KZ cZ z hz ph => ?_⟩
  obtain ⟨w, T, hWF, hcnt, hacc, hreg⟩ := hT KZ cZ z hz ph
  exact ⟨w, T, hWF, hcnt, fun V X Y hV hDXY hX hY =>
    (hprob V X Y z hV hDXY hX hY hz).trans
      (Col.unifProb_mono' fun σ hσ mem hm => hacc V X Y hV hDXY hX hY σ hσ mem hm), hreg⟩

/-- **The companion implies the root.** The main clause of `labelled_columns` (everything after
its preprocessing conjunct), with the constants of `labelled_columns_one_event`: the probability
bound for a fixed `ε` is the event's bound, by monotonicity. -/
theorem labelled_columns_main_of_one_event :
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
  intro hM hR r hr0 hr1
  obtain ⟨K, e, K₀, Kreg, ereg, H⟩ := labelled_columns_main_of_one_event_lin hM hR r hr0 hr1
  refine ⟨K, e, Kreg, ereg, fun k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1 => ?_⟩
  obtain ⟨P, -, hrest⟩ := H k s h b hk hhs δ ε hδ0 hδ1 hε0 hε1
  exact ⟨P, hrest⟩

end Sec6

end LinearQuerySynthesis
