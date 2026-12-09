import LinearQuerySynthesis.Consistency.PromiseBaseC
import LinearQuerySynthesis.OracleBit

/-! # Input promise: `OracleBit` re-threaded at the operator tolerance `tolW` (`_w`) -/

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

section Addr

variable {J K N cR : ℕ}

variable {R : Type}

end Addr

section Oracle

variable {J K N cR : ℕ} {R : Type}

end Oracle

section TopBit

variable {J L K₁ K₂ : ℕ}

end TopBit

namespace DyC

variable {E : ℕ}

end DyC

namespace Prm

variable (n p : ℕ)

end Prm

section Main

/--
 **The bit cost of the row choice of the top stage**: for an input `Uin` meeting the hypothesis
of `oracle_synthesis_bit` and any splitting `Fin (2^n) ≃ Fin k ⊕ Fin s` with `2^n ≥ 256` and
`s = ⌊2^n/128⌋` (the top stage of the evaluator uses `finSumFinEquiv` and `topEquiv`), the counted
row choice of the supplied matrix computes `execRows` and costs at most
`2²⁹ 2^{4n} (n + 1)(n + 800(n + p + 1) + 6)²` bit operations: `O(2^{4n} n (n + p)²)`.
-/
theorem top_rowsC_cost_w (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n)) (hd : 256 ≤ k + s)
    (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) (dflt : Fin k ⊕ Fin s) :
    (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).val =
        Exec.execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (Exec.execRowsC ((Prm.inQC n p Uin).submatrix e e) dflt).cost ≤
        2 ^ 29 * (2 ^ n) ^ 4 * (n + 1) * (n + 800 * (n + p + 1) + 6) ^ 2 := by
  have hks : k + s = 2 ^ n := by simpa using Fintype.card_congr e
  have hnorm : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p := hU'
  have hsub : Exec.cm ((Prm.inQC n p Uin).submatrix e e) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e =
      (Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix e e := by
    ext a b; simp [Exec.cm]
  have hUe : ‖Exec.cm ((Prm.inQC n p Uin).submatrix e e) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e‖ ≤
      Prm.tolW n p := by
    rw [hsub]
    exact (norm_submatrix_le _ e.injective e.injective).trans hnorm
  have he1 : Prm.tolW n p ≤ 1 / 16 := Prm.sT_le_sixteenth n p (Prm.J n)
  have hU1 : ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (WCirc.submatrix_equiv_mem_unitaryGroup U.2 e)
  have hV : ∀ i j, Exec.DenC (2 ^ Prm.inExp n p) ((Prm.inQC n p Uin).submatrix e e i j) :=
    fun i j => DyC.denC_toQC _
  refine ⟨Exec.execRowsC_val _ _, ?_⟩
  have h := Exec.execRowsC_cost _ dflt hd hs hU1 hUe he1 hV
  rw [hks, Nat.clog_pow 2 n (by norm_num)] at h
  exact h

end Main

end LinearQuerySynthesis
