/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseWidth

/-!
# Corollary D.2 with H, T, T† and CNOT

**`cor42_elementary`**: with the rotation synthesis `RzSynth` as hypothesis (the cited results),
there are constants `c, k` such that for every `D ≥ 1` and `e` one elementary circuit (gates
`H, T, T†, CNOT` and two Boolean queries), with rotation words within
`η = 2^{-e}/(10(8e + 44))`:

* makes **two queries** to the Boolean function `wordFn (gD y)` of the vector's description `y`,
  and does not otherwise depend on `y`;
* has at most `10^7 (2⌈log₂ D⌉ + 5e + 22 + L)^4` elementary gates, with
  `L = ⌈c (log₂(10(8e + 44) 2^e) + 1)^k⌉` the length of the rotation words;
* has at most `4000 (2⌈log₂ D⌉ + 5e + 22)^3` wires (the register, the clean pools of the gates,
  the word buffer, the address wire and the response; `card_wires_le`);
* maps the clean wires with label `0` to within `2^{-e}` of `∑_x v_x |clean, x⟩` for every unit
  vector `v` and every Gaussian-rational `y` within `2^{-e}/10` of it.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

open _root_.LinearQuerySynthesis.Dense Exec

/-- **Corollary D.2 with H, T, T† and CNOT.** -/
theorem cor42_elementary (hRz : RzSynth) : ∃ (c : ℝ) (k : ℕ), ∀ (D e : ℕ) [NeZero D],
    ∃ wd : ℝ → List OG,
      EOps.looks (circE D e wd) = 2 ∧
      EOps.gates (circE D e wd) ≤
        10 ^ 7 * (K₂ D e + ⌈c * (Real.logb 2 (10 * (8 * e + 44) * 2 ^ e) + 1) ^ k⌉₊) ^ 4 ∧
      Fintype.card (CW (WD D e) (KD D e) Unit) ≤ 4000 * K₂ D e ^ 3 ∧
      ∀ (v : Fin D → ℂ), ∑ x, ‖v x‖ ^ 2 = 1 → ∀ y : Fin D → QC,
        ∑ x, ‖QC.toC (y x) - v x‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ e / 10) ^ 2 →
        ‖EOps.eval (qWord (wordFn (gD y))) (circE D e wd) * ket (clE (D := D) (e := e) 0) -
          ∑ x, v x • ket (clE (D := D) (e := e) x)‖ ≤ (1 / 2 : ℝ) ^ e := by
  obtain ⟨c, k, hw⟩ := hRz.words
  refine ⟨c, k, fun D e _ => ?_⟩
  set η : ℝ := (1 / 2 : ℝ) ^ e / (10 * (8 * e + 44)) with hη
  have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ e := by positivity
  have hden : (0 : ℝ) < 10 * (8 * e + 44) := by positivity
  have hη0 : 0 < η := div_pos hp hden
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one hden]
    have : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (1 : ℝ) ≤ 10 * (8 * e + 44) := by have := (Nat.cast_nonneg e : (0 : ℝ) ≤ e); linarith
    linarith
  obtain ⟨wd, hok, hlen⟩ := hw η hη0 hη1
  have hinv : 1 / η = 10 * (8 * e + 44) * 2 ^ e := by
    rw [hη, one_div_div, div_eq_mul_inv, one_div, inv_pow, inv_inv]
  refine ⟨wd, looks_circE wd, ?_, card_wires_le, fun v hv y hy => circE_err hok ?_ v hv y hy⟩
  · rw [← hinv]
    exact gates_circE_poly hlen
  · apply le_of_eq
    rw [hη]
    have h8 : (8 * (e : ℝ) + 44) ≠ 0 := by positivity
    field_simp

end Elem

end LinearQuerySynthesis
