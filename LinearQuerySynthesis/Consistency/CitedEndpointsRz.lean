import LinearQuerySynthesis.Consistency.CitedExplicit

/-!
# Theorem F.1 endpoints from `RzSynthesis` alone
-/

/-!
## Overview

Discharges `MulAddCircuits` (`mulAddCircuitsWith_1000_2`, `c = 1000`, `e = 2`) and `FlagAngleArith`
(`FlagRotProof.flagAngleArithWith_4e9_6`, `c = 4·10⁹`, `e = 6`, in `Consistency/CitedExplicit.lean`)
for the Theorem F.1 endpoints (`labelled_columns_{one_event,main}_of_rzSynthesis{,_lin}`, together with
the `_of_lin` aliases calling `labelled_columns_{one_event,main}_of_primitives`), leaving `RzSynthesis`
as the sole hypothesis. The corollaries in `Consistency/CitedEndpoints.lean` follow via
`FlagRotProof.rzSynthesis_of_published` ([vmw, Theorem 4.3], [boykin, Sec. 3]) or
`FlagRotProof.rzSynthesis_of_published_four` ([sk, Sec. 3], [boykin, Sec. 3], exponent `4`).
-/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates
open LinearQuerySynthesis.Machine (LinProg LinOp)

/-- **`labelled_columns_one_event_of_primitives` from `RzSynthesis` alone**: its statement
with `MulAddCircuits` (`c = 1000`, `e = 2`, `mulAddCircuitsWith_1000_2`) and `FlagAngleArith`
(`c = 4·10⁹`, `e = 6`, `FlagRotProof.flagAngleArithWith_4e9_6`) discharged. -/
theorem labelled_columns_one_event_of_rzSynthesis (hR : FlagRotProof.RzSynthesis) :
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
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
  labelled_columns_one_event_of_primitives
    (mulAddCircuits_iff_with.2 ⟨1000, 2, mulAddCircuitsWith_1000_2⟩)
    (FlagRotProof.flagAngleArith_iff_with.2
      ⟨4000000000, 6, FlagRotProof.flagAngleArithWith_4e9_6⟩) hR

/-- **`labelled_columns_main_of_primitives` from `RzSynthesis` alone**: its statement
with `MulAddCircuits` (`c = 1000`, `e = 2`, `mulAddCircuitsWith_1000_2`) and `FlagAngleArith`
(`c = 4·10⁹`, `e = 6`, `FlagRotProof.flagAngleArithWith_4e9_6`) discharged. -/
theorem labelled_columns_main_of_rzSynthesis (hR : FlagRotProof.RzSynthesis) :
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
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
  labelled_columns_main_of_primitives
    (mulAddCircuits_iff_with.2 ⟨1000, 2, mulAddCircuitsWith_1000_2⟩)
    (FlagRotProof.flagAngleArith_iff_with.2
      ⟨4000000000, 6, FlagRotProof.flagAngleArithWith_4e9_6⟩) hR

/-- **`labelled_columns_one_event_of_primitives_lin` from `RzSynthesis` alone**: its statement
with `MulAddCircuits` (`c = 1000`, `e = 2`, `mulAddCircuitsWith_1000_2`) and `FlagAngleArith`
(`c = 4·10⁹`, `e = 6`, `FlagRotProof.flagAngleArithWith_4e9_6`) discharged. -/
theorem labelled_columns_one_event_of_rzSynthesis_lin (hR : FlagRotProof.RzSynthesis) :
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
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
  labelled_columns_one_event_of_primitives_lin
    (mulAddCircuits_iff_with.2 ⟨1000, 2, mulAddCircuitsWith_1000_2⟩)
    (FlagRotProof.flagAngleArith_iff_with.2
      ⟨4000000000, 6, FlagRotProof.flagAngleArithWith_4e9_6⟩) hR

/-- **`labelled_columns_main_of_primitives_lin` from `RzSynthesis` alone**: its statement
with `MulAddCircuits` (`c = 1000`, `e = 2`, `mulAddCircuitsWith_1000_2`) and `FlagAngleArith`
(`c = 4·10⁹`, `e = 6`, `FlagRotProof.flagAngleArithWith_4e9_6`) discharged. -/
theorem labelled_columns_main_of_rzSynthesis_lin (hR : FlagRotProof.RzSynthesis) :
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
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
                    (Real.logb 2 ((k + s : ℝ) + 1) + Real.logb 2 (1 / ε) + 1) ^ ereg c KZ cZ :=
  labelled_columns_main_of_primitives_lin
    (mulAddCircuits_iff_with.2 ⟨1000, 2, mulAddCircuitsWith_1000_2⟩)
    (FlagRotProof.flagAngleArith_iff_with.2
      ⟨4000000000, 6, FlagRotProof.flagAngleArithWith_4e9_6⟩) hR

/-- **Alias of `labelled_columns_one_event_of_rzSynthesis`**: discharges `MulAddCircuits`
(`c = 1000`, `e = 2`, `mulAddCircuitsWith_1000_2`) and `FlagAngleArith`
(`c = 4·10⁹`, `e = 6`, `FlagRotProof.flagAngleArithWith_4e9_6`) directly in
`labelled_columns_one_event_of_primitives`. -/
theorem labelled_columns_one_event_of_rzSynthesis_of_lin (hR : FlagRotProof.RzSynthesis) :
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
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
  labelled_columns_one_event_of_primitives
    (mulAddCircuits_iff_with.2 ⟨1000, 2, mulAddCircuitsWith_1000_2⟩)
    (FlagRotProof.flagAngleArith_iff_with.2
      ⟨4000000000, 6, FlagRotProof.flagAngleArithWith_4e9_6⟩) hR

/-- **Alias of `labelled_columns_main_of_rzSynthesis`**: discharges `MulAddCircuits`
(`c = 1000`, `e = 2`, `mulAddCircuitsWith_1000_2`) and `FlagAngleArith`
(`c = 4·10⁹`, `e = 6`, `FlagRotProof.flagAngleArithWith_4e9_6`) directly in
`labelled_columns_main_of_primitives`. -/
theorem labelled_columns_main_of_rzSynthesis_of_lin (hR : FlagRotProof.RzSynthesis) :
    ∀ (r : ℝ), 0 ≤ r → r < 1 →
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
  labelled_columns_main_of_primitives
    (mulAddCircuits_iff_with.2 ⟨1000, 2, mulAddCircuitsWith_1000_2⟩)
    (FlagRotProof.flagAngleArith_iff_with.2
      ⟨4000000000, 6, FlagRotProof.flagAngleArithWith_4e9_6⟩) hR

end Sec6

end LinearQuerySynthesis
