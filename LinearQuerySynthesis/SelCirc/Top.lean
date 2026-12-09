/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.SelCirc.Input
import LinearQuerySynthesis.OracleBit

/-!
# The Boolean circuit of the top row-selection stage of the oracle bit

The top stage of the executable oracle bit (`Prm.oracleBit`) chooses its rows on the supplied
dyadic matrix `Uin` (entries with denominator `2^{800(n+p+1)}`), split as `Fin k ⊕ Fin s`
(`top_rowsC_cost`). **`top_stage_circuit`**: under the hypothesis of `oracle_synthesis_bit` on
`Uin`, the generated stage circuit, run on the numerators of `Uin`, chooses the rows
`execRows` of the evaluator in order, holds on the destination word of every row its position in
`permList`, and has at most `2^36 (n + 800(n + p + 1) + 8)³ 2^{4n}` gates: `2^{4n} poly(n + p)`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace SelC

open SLC Exec Matrix

/-- **The top row-selection stage of the oracle bit as a Boolean circuit.** For a supplied dyadic
matrix within `2^{-800(n+p+1)}` of a unitary (entrywise, the hypothesis of
`oracle_synthesis_bit`) and the top splitting `Fin (2^n) ≃ Fin k ⊕ Fin s`, the circuit generated
for `d = 2^n` rows, run on the numerators of the supplied matrix, chooses the evaluator's rows
`execRows` in order, holds on the destination word of every row its position in `permList`, and
has at most `2^36 (n + 800(n + p + 1) + 8)³ 2^{4n}` gates. -/
theorem top_stage_circuit (n p : ℕ) {k s : ℕ} (e : Fin k ⊕ Fin s ≃ Fin (2 ^ n))
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU' : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) (dflt : Fin k ⊕ Fin s) :
    (List.range s).map (fun j => (allRows k s).getD
        ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).pos
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)) j) dflt) =
        execRows ((Prm.inQC n p Uin).submatrix e e) dflt ∧
      (∀ r < k + s, ∃ t < k + s, Holds (run (inBits (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W
          (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn
          (frameNum ((Prm.inQC n p Uin).submatrix e e) dflt (Prm.inExp n p)))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).nIn *
            (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W)
          (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))))
        (stageWord (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))
          ((stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).dI r))
        (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p)).W t ∧
        (permList (execRows ((Prm.inQC n p Uin).submatrix e e) dflt)).getD t dflt =
          (allRows k s).getD r dflt) ∧
      (stageCirc (stagePar (k + s) s (17 * 2 ^ Prm.inExp n p))).length ≤
        2 ^ 36 * (n + 800 * (n + p + 1) + 8) ^ 3 * (2 ^ n) ^ 4 := by
  have hks : k + s = 2 ^ n := by simpa using Fintype.card_congr e
  have hnorm : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by
      rw [Matrix.sub_apply]
      exact hU' i j
  have hsub : Exec.cm ((Prm.inQC n p Uin).submatrix e e) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e =
      (Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix e e := by
    ext a b; simp [Exec.cm]
  have hUe : ‖Exec.cm ((Prm.inQC n p Uin).submatrix e e) -
      (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) := by
    rw [hsub]
    exact (norm_submatrix_le _ e.injective e.injective).trans hnorm
  have he1 : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ 1 / 16 := by
    calc (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ (1 / 2) ^ 4 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 16 := by norm_num
  have hU1 : ‖(U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ).submatrix e e‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (WCirc.submatrix_equiv_mem_unitaryGroup U.2 e)
  have hV : ∀ i j, Exec.DenC (2 ^ Prm.inExp n p) ((Prm.inQC n p Uin).submatrix e e i j) :=
    fun i j => DyC.denC_toQC _
  obtain ⟨hrows, -, hdest, hlen, -⟩ := exec_stage_bits _ dflt hd hs hU1 hUe he1 hV
  refine ⟨hrows, hdest, hlen.trans ?_⟩
  -- `d + s + 1 ≤ 2·2^n` and its size is at most `n + 2`
  have h2n : 256 ≤ 2 ^ n := hks ▸ hd
  have hle : k + s + s + 1 ≤ 2 * 2 ^ n := by omega
  have hsz : (k + s + s + 1).size ≤ n + 2 := by
    rw [Nat.size_le, pow_succ, pow_succ]; omega
  have hexp : Prm.inExp n p = 800 * (n + p + 1) := rfl
  have hA : (k + s + s + 1).size + Prm.inExp n p + 6 ≤ n + 800 * (n + p + 1) + 8 := by
    have h1 : (k + s + s + 1).size + Prm.inExp n p + 6 ≤ (n + 2) + Prm.inExp n p + 6 :=
      Nat.add_le_add_right (Nat.add_le_add_right hsz _) _
    refine h1.trans (le_of_eq ?_)
    rw [hexp]; ring
  calc 2 ^ 32 * ((k + s + s + 1).size + Prm.inExp n p + 6) ^ 3 * (k + s + s + 1) ^ 4
      ≤ 2 ^ 32 * (n + 800 * (n + p + 1) + 8) ^ 3 * (2 * 2 ^ n) ^ 4 := by
        gcongr
    _ = 2 ^ 36 * (n + 800 * (n + p + 1) + 8) ^ 3 * (2 ^ n) ^ 4 := by ring

end SelC

end LinearQuerySynthesis
