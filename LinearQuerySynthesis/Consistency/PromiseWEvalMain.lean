import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.EvalMain

/-! # Input promise: `EvalMain` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix

section TopG

variable {J L K₁ K₂ : ℕ}

end TopG


namespace Prm

variable (n p : ℕ)

end Prm


section Main

/--
 **Equal-register synthesis for any evaluator meeting the tolerances**. For every `n` and `p`
there is one oracle circuit `C` (fixed gates, at most `4680 n + 106` Boolean queries, register and
addresses in `464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits), a splitting of its register into the
data register and a workspace with clean state `w₀`, and a map `F` from evaluator outputs to
Boolean oracles, such that for **every** unitary `U` on `n` qubits and **every** evaluator output
`o` that meets the widened tolerances `Prm.GoodTopW n p U o` (at every stage, for the exact matrices
along the permutations that the evaluator chose: the contraction test, records within `η/8`, and at
the terminal records within `δ + Prm.capW n p / 2`, using accuracy budget `Prm.acc_capW`), the channel of `C[F o]` is within diamond norm `2^{-p}` of
`ρ ↦ U ρ U†`. The circuit and `F` do not depend on how the output was computed.
-/
theorem oracle_synthesis_goodW (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ o : Prm.Tree n p,
        Prm.GoodTopW n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) o →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F o)).submatrix eR.symm eR.symm * basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.δ n p + Prm.capW n p / 2 := by
    linarith [h.hδ, Prm.capW_nonneg n p]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (hchain.mono ((Prm.acc_capW n p).trans hle) le_rfl).reindex (Prm.topEquiv n).symm
  have : NeZero (2 ^ n) := ⟨by positivity⟩
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := top_of_levelSpecG hJ'
  rw [Nat.clog_pow 2 n (by norm_num)] at hCw
  have hreg : Fintype.card ((A × ZMod 2) × Unit) ≤
      2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) :=
    hCw.trans (Nat.pow_le_pow_right (by norm_num) (by have := h.hwidth; unfold Prm.w at this; omega))
  refine ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, by have := h.hJ; omega, hreg,
    fun U o ho => ?_⟩
  have hf := hC U o ho
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/--
 **The evaluator of `oracle_synthesis` meets the tolerances**: for a unitary `U` on `n` qubits
and a supplied matrix `U'` satisfying the whole-matrix operator-norm bound `‖U' - U‖ ≤ Prm.tolW n p` (for any complex matrix `U'`), the output of
exact arithmetic on `U'` (the robust row choice, the computed feedback targets and the records of
Corollary D.2) is good for `U`.
-/
theorem exEval_goodTopW (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU' : ‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    Prm.GoodTopW n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (Prm.exEval n p U') := by
  have h := Prm.ok n p
  have hnorm : ‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p := hU'
  have hnorm' : ‖Prm.toTop n U' - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.capW n p * (1 / 16) ^ Prm.J n :=
    ((norm_submatrix_le (U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ))
      (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans hnorm).trans
      (Prm.tolW_le_capW16 n p)
  have hUt : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  exact exTree_good (M := Prm.M n p) (L := Prm.L n p) (Prm.P n p) (Prm.Q n p) (Prm.B n p)
    (K₁ := Prm.K₁ n p) h.hd0 h.hstep h.hδ (Prm.capW_nonneg n p) (Prm.capW_le n p) (Prm.capW_3 n p) (Prm.capW_δτ n p)
    (fun i hi => (Nat.mul_le_mul_left _ (h.hDmax i hi)).trans h.hK)
    (fun i hi => (Nat.add_le_add_right (h.hDmax i hi) _).trans h.hK') h.hQ h.hBB (Prm.J n) le_rfl
    _ hUt _ hnorm'

/--
 **Equal-register synthesis through the evaluator interface**: the circuit of `oracle_synthesis_goodW` with the
oracle `F (exEval U')` of the exact evaluator works for every unitary `U` and every supplied `U'`
satisfying `‖U' - U‖ ≤ Prm.tolW n p`.
-/
theorem oracle_synthesis_exEval_w (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := oracle_synthesis_goodW n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U U' hU' =>
    hC U _ (exEval_goodTopW n p U U' hU')⟩

end Main

end LinearQuerySynthesis
