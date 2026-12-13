import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.Consistency.DesignatedRegisters

/-! # Input promise: `Consistency.DesignatedRegisters` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix SLC

namespace RegPerm

variable {S T D W : Type*} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T] [Fintype D]
  [DecidableEq D] [Fintype W] [DecidableEq W]

section Circ

variable {A R : Type*} [Fintype A] [DecidableEq A] [Fintype R] [DecidableEq R]

end Circ

end RegPerm

open RegPerm

/--
 **Equal-register synthesis with its oracle as one Boolean circuit, clean workspace, for a designated data
register and work state.** For EVERY splitting `e₀` of the register basis into data and work and
EVERY work basis state `w₁` (in particular the all-zero state): one quantum circuit `C` with at
most `3(4680 n + 106)` queries such that, with every query answered by running the Boolean circuit
`Prm.bitCirc U_in`, `C` maps `ψ ⊗ |w₁⟩` to `(U ψ) ⊗ |w₁⟩` within `2^{-p}` in operator norm, and its
joint channel is within diamond norm `2^{-p}` of `ρ ↦ (U ρ U†) ⊗ |w₁⟩⟨w₁|`.
-/
theorem oracle_synthesis_circuit_reg_w (n p : ℕ)
    (e₀ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
      Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
    (w₁ : Fin (2 ^ (Prm.widthX n p + 3 - n))) :
    ∃ C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          SelC.writeCost (Prm.bitCirc n p Uin) ≤ 2 ^ 41 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 14 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        ‖(C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix e₀.symm e₀.symm *
              basisEmb (fun u => (u, w₁)) -
            basisEmb (fun u => (u, w₁)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval fun a => run (Prm.bitIn n p a)
                (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
                (Prm.bitOut n p Uin)).submatrix e₀.symm e₀.symm *
              basisEmb fun u => (u, w₁)) -
            Channels.conjMap (basisEmb (fun u => (u, w₁)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_w n p
  refine ⟨conjCirc (regPerm eR e₀ w₀ w₁) C, isUnitary_conjCirc _ hCU,
    by rw [queries_conjCirc]; exact hCq, hW, fun U Uin hU => ?_⟩
  obtain ⟨hb, hn, hd⟩ := hC U Uin hU
  refine ⟨hb, ?_, ?_⟩
  · rw [eval_conjCirc, conj_reg, basisEmb_sw_mul w₀ w₁]
    exact (norm_pm_sub_le _ _ _).trans hn
  · rw [eval_conjCirc, conj_reg, basisEmb_sw_mul w₀ w₁]
    exact diamond_pm_mul _ _ _ hd

/--
 **Equal-register synthesis with its oracle as one Boolean circuit, discarded workspace, for a designated
data register and work state.** For EVERY splitting `e₀` of the register basis into data and work
and EVERY work basis state `w₁` (in particular the all-zero state): one quantum circuit with at
most `4680 n + 106` queries such that, with every query answered by running the Boolean circuit
`Prm.bitCirc U_in`, its channel on the data register (work started in `|w₁⟩` and discarded) is
within diamond norm `2^{-p}` of `ρ ↦ U ρ U†`.
-/
theorem oracle_synthesis_circuit_disc_reg_w (n p : ℕ)
    (e₀ : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
      Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
    (w₁ : Fin (2 ^ (Prm.widthX n p + 1 - n))) :
    ∃ C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit,
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((C.eval fun a => run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p)
              (Prm.bitCirc n p Uin) (Prm.bitOut n p Uin)).submatrix e₀.symm e₀.symm *
            basisEmb fun u => (u, w₁))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_circuit_disc_w n p
  refine ⟨conjCirc (regPerm eR e₀ w₀ w₁) C, isUnitary_conjCirc _ hCU,
    by rw [queries_conjCirc]; exact hCq, hW, fun U Uin hU => ?_⟩
  obtain ⟨hb, hd⟩ := hC U Uin hU
  refine ⟨hb, ?_⟩
  rw [eval_conjCirc, conj_reg]
  unfold Channels.HasDiscardedWorkspaceError at hd ⊢
  rw [discard_pm_mul]
  exact hd

/--
 **The existing clean endpoint follows from the designated one** (`oracle_synthesis_circuit`,
re-derived: a splitting exists by counting).
-/
theorem oracle_synthesis_circuit_of_reg_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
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
  have hn := n_le_widthX n p
  obtain ⟨e₀⟩ := exists_split (n := n) (m := Prm.widthX n p + 3 - n)
    (S := ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool)) (by
      rw [← pow_add, show n + (Prm.widthX n p + 3 - n) = Prm.widthX n p + 3 by omega]
      simp [ZMod.card]
      ring)
  obtain ⟨C, hC⟩ := oracle_synthesis_circuit_reg_w n p e₀ ⟨0, Nat.two_pow_pos _⟩
  exact ⟨_, e₀, C, hC⟩

/--
 **The existing discarded-workspace endpoint follows from the designated one**
(`oracle_synthesis_circuit_disc`, re-derived).
-/
theorem oracle_synthesis_circuit_disc_of_reg_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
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
  have hn := n_le_widthX n p
  obtain ⟨e₀⟩ := exists_split (n := n) (m := Prm.widthX n p + 1 - n)
    (S := ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit) (by
      rw [← pow_add, show n + (Prm.widthX n p + 1 - n) = Prm.widthX n p + 1 by omega]
      simp [ZMod.card]
      ring)
  obtain ⟨C, hC⟩ := oracle_synthesis_circuit_disc_reg_w n p e₀ ⟨0, Nat.two_pow_pos _⟩
  exact ⟨_, e₀, C, hC⟩

end LinearQuerySynthesis
