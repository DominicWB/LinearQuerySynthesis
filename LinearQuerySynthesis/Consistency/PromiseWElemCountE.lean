import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Elem.CountE
import LinearQuerySynthesis.Consistency.PromiseWElemMainE

/-! # Input promise: `Elem.CountE` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Params

variable (n p : ℕ)

end Params

section Mono

variable {pp : PPar} {Z : ℕ}

end Mono

section Widths

variable {pp : PPar} {Z : ℕ}

end Widths

section Poly

variable {Z : ℕ}

end Poly

section Final

variable (n p : ℕ)

/--
 **Equal-register synthesis in elementary gates, with polynomial counts.** For every `n`, `p` and rotation
words within `η` of length at most `Lw`, one elementary circuit with `26 J + 106 ≤ 4680 n + 106`
Boolean queries, at most `10⁶ Z⁶` wires and `2·10¹⁰ Z⁶ (Lw + 1)` gates `H`, `T`, `T†`, `CNOT`,
`Z = 1300 (n + p + 1)`, whose block on the clean data codes is within `2^{-(p+1)}/8 + εE n p η` of
`U` with the oracle `F U'` (as `thm11_elementary`).
-/
theorem thm11_elementary_poly_w {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 * (Lw + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η := by
  obtain ⟨Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, hlk, hJ, hw, hg, hb⟩ :=
    thm11_elementary_w n p hwd hwL
  exact ⟨Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, hlk, hJ, hw.trans (widthE_le n p),
    hg.trans (gatesE_le n p Lw), hb⟩

end Final

/--
 **Equal-register synthesis in elementary gates, with the rotation synthesis** (`RzSynth`, the cited result):
there are constants `c ≥ 0` and `e` such that for every `n` and `p` there are rotation words of
length at most `ℓ = ⌈c (4n + 5p + 65)^e⌉` and one elementary circuit whose exported bound is at most
`4680 n + 106` Boolean queries (attained by the constructed witness at `26 J + 106`), at most `10⁶ Z⁶` wires and at most `2·10¹⁰ Z⁶ (ℓ + 1)` gates `H`, `T`, `T†`,
`CNOT`, `Z = 1300 (n + p + 1)`, whose block on the clean data codes is within `2^{-(p+1)}/4` of `U`
with the oracle `F U'`, for every unitary `U` on `n` qubits and every `U'` satisfying the whole-matrix operator-norm bound `‖U' - U‖ ≤ Prm.tolW n p` (for any complex matrix `U'`).
-/
theorem thm11_elementary_rz_w (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), 0 ≤ c ∧ ∀ n p : ℕ,
    ∃ wd : ℝ → List OG,
      (∀ β, (wd β).length ≤ ⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊) ∧
    ∃ (Wr A : Type) (_ : Fintype Wr) (_ : DecidableEq Wr) (_ : Fintype A) (_ : DecidableEq A)
      (K : ℕ) (ops : List (EOp Unit 1 (CW Wr K A))) (cl : Fin (2 ^ n) → St (CW Wr K A))
      (F : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → (Fin K → ZMod 2) × (St A × St Wr) → ZMod 2),
      Function.Injective cl ∧ EOps.looks ops ≤ 4680 * n + 106 ∧
      Fintype.card (CW Wr K A) ≤ 1000000 * (1300 * (n + p + 1)) ^ 6 ∧
      EOps.gates ops ≤ 20000000000 * (1300 * (n + p + 1)) ^ 6 *
        (⌈c * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ + 1) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (‖U' - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        ‖(Matrix.of fun u' u => EOps.eval (qWord (F U')) ops (cl u') (cl u)) -
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ (1 / 2 : ℝ) ^ (p + 1) / 4 := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨max c 0, k, le_max_right _ _, fun n p => ?_⟩
  obtain ⟨wd, hok, hlen⟩ := hw (ηE n p) (ηE_pos n p) (ηE_le_one n p)
  have hlen' : ∀ β, (wd β).length ≤ ⌈max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k⌉₊ := by
    intro β
    refine (hlen β).trans (Nat.ceil_mono ?_)
    have h0 := logb_ηE_nonneg n p
    have h1 : Real.logb 2 (1 / ηE n p) + 1 ≤ ((4 * n + 5 * p + 65 : ℕ) : ℝ) := by
      have := logb_ηE_le n p
      push_cast
      linarith
    calc c * (Real.logb 2 (1 / ηE n p) + 1) ^ k
        ≤ max c 0 * (Real.logb 2 (1 / ηE n p) + 1) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max c 0 * ((4 * n + 5 * p + 65 : ℕ) : ℝ) ^ k := by
          gcongr
  obtain ⟨Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, hlk, hJ, hwi, hg, hb⟩ :=
    thm11_elementary_poly_w n p hok hlen'
  refine ⟨wd, hlen', Wr, A, i1, i2, i3, i4, K, ops, cl, F, hcl, by omega, hwi, hg,
    fun U U' hU' => ?_⟩
  have := hb U U' hU'
  have h2 := εE_ηE n p
  linarith

end Elem

end LinearQuerySynthesis
