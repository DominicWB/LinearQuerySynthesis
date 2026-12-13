import LinearQuerySynthesis.CircuitSynthesis
import LinearQuerySynthesis.GateCost

/-!
# Equal-register synthesis: an explicit qubit bound

* `oracle_synthesis_circuit_O`, `oracle_synthesis_circuit_disc_O`: the two logical endpoints of
  the equal-register construction with the closed width bound `480500 (n+1) ℓ (n + ⌈log₂(ℓ+1)⌉)`,
  `ℓ = 1 + p + ⌈log₂(n+1)⌉` (the additive term `Prm.Kx` bounded).
-/

/-!
`Prm.Kx_le` bounds the additive term of the width statement, `Prm.widthForm_ge` compares it with the
manuscript form, and `oracle_synthesis_circuit_O` / `oracle_synthesis_circuit_disc_O` restate the two
logical endpoints with the closed bound
`480500 (n+1) ℓ (n + ⌈log₂(ℓ+1)⌉)`, `ℓ = 1 + p + ⌈log₂(n+1)⌉`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace Prm

/-- The gate-field width is linear in `n + p + 1`. -/
theorem Kx_le_lin (n p : ℕ) : Kx n p ≤ 16000 * (n + p + 1) := by
  have hTG := TG_le n p
  have hTb : Tb n p = 2000 * (n + p + 1) := rfl
  have hKx : Kx n p ≤ TG n p := by unfold TG Kx; omega
  omega

/-- `n + p + 1` is at most the manuscript's width form. -/
theorem widthForm_ge (n p : ℕ) :
    n + p + 1 ≤ (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)) := by
  have h1 : 1 + p ≤ ellN n p := by unfold ellN; omega
  have h2 : 1 ≤ Nat.clog 2 (ellN n p + 1) := Nat.clog_pos (by norm_num) (by omega)
  have h3 : n + p + 1 ≤ (n + 1) * ellN n p := by
    calc n + p + 1 ≤ (n + 1) * (1 + p) := by nlinarith
      _ ≤ (n + 1) * ellN n p := Nat.mul_le_mul_left _ h1
  calc n + p + 1 ≤ (n + 1) * ellN n p * 1 := by omega
    _ ≤ (n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)) :=
        Nat.mul_le_mul_left _ (by omega)

/-- **The gate-field width in the manuscript's form.** -/
theorem Kx_le (n p : ℕ) :
    Kx n p ≤ 16000 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) :=
  (Kx_le_lin n p).trans (Nat.mul_le_mul_left _ (widthForm_ge n p))

end Prm

/-- **Equal-register synthesis with its oracle as one Boolean circuit, clean workspace, closed qubit bound.**
`oracle_synthesis_circuit` with the total width bounded by
`480500 (n+1) ℓ (n + ⌈log₂(ℓ+1)⌉)`. -/
theorem oracle_synthesis_circuit_O (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        480500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit n p
  have hK := Prm.Kx_le n p
  exact ⟨w₀, eR, C, hCU, hCq, by omega, hC⟩

/-- **Equal-register synthesis with its oracle as one Boolean circuit, discarded workspace, closed qubit
bound.** `oracle_synthesis_circuit_disc` with the total width bounded by
`480500 (n+1) ℓ (n + ⌈log₂(ℓ+1)⌉)`. -/
theorem oracle_synthesis_circuit_disc_O (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        480500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc n p
  have hK := Prm.Kx_le n p
  exact ⟨w₀, eR, C, hCU, hCq, by omega, hC⟩

end LinearQuerySynthesis
