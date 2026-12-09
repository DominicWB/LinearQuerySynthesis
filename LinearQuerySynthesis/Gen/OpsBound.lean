/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.BitCircC

/-!
# Counted generation: the operation counts are `O(N⁴ T⁵)`

With `N = 2^n` and `T = Tb n p = 2000 (n + p + 1)` (the common bound of the bit-size parameters,
`Prm.params_le`):

* the operations of every block are at most a constant times `N⁴ T⁴`: a frequency decoder
  (`fqOps_le`, in fact `N² T³`), a row-word block (`rowOps_le`, `N² T²`), a column-word block (`colOps_le`,
  `N³ T²`), the terminal block (`termOps_le`, `T²`), one level of the chain of transition blocks (`levOps_le`,
  `N⁴ T`, from the size `32 (K + 1)(d + s + 1)³` of its selection program);
* the decoder costs `O(T⁵)` (`decOps_le`), the output block `O(N T²)` (`outOps_le`);
* **`asmOps_le`**: the operations of the whole assembly are at most `79748491 N⁴ T⁵`, the `J ≤ T` levels each
  contributing `O(N⁴ T⁴)`;
* **`bitCircC_cost_poly`**: the cost of the counted generator is at most
  `79748491 N⁴ T⁵ · cB Z + (211158 N⁴ T⁵ + |P|) · cB Z + C_c N⁴ T¹³ · cB Z_c` (`P = oprog4`), under the bounds on the
  parameters of the blocks and the conditions of the compilation.

The constants are crude; the point is the form `N⁴ poly(n + p)`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm

namespace AsmT

theorem NT_le {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) {i j a b : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    N ^ i * T ^ j ≤ N ^ a * T ^ b :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hN hi) (Nat.pow_le_pow_right hT hj)

/-! ### The blocks, in terms of the bounds of their parameters -/

/-- The operations of a frequency decoder: at most a constant times `N⁴ T⁴` (in fact `N² T³`). -/
theorem fqOps_le (R : FqC.QPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : R.L ≤ T) (hs : R.s ≤ N) :
    FqT.fqOps R ≤ 13720 * (N ^ 4 * T ^ 4) := by
  unfold FqT.fqOps
  have hnR : R.nR ≤ 7 * T + N * (T + 4) + 3 := by rw [FqC.QPar.nR_eq]; gcongr
  calc _ ≤ 1752 + 839 * T + 85 * T ^ 2 + 584 * T * (7 * T + N * (T + 4) + 3) + 85 * T ^ 2 * (7 * T + N * (T + 4) + 3) + 17 * T * (7 * T + N * (T + 4) + 3) * N + 102 * T * N + 635 * N + 17 * N ^ 2 := by gcongr
    _ ≤ 13720 * (N ^ 4 * T ^ 4) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q1_0 q1_1 q1_2 q1_3 q1_4 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-- The operations of a row-word block: at most a constant times `N⁴ T⁴` (in fact `N² T²`). -/
theorem rowOps_le (R : RwC.RPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : R.L ≤ T) (hk : R.k ≤ N) (hs : R.s ≤ N)
    (hq : R.qQ ≤ 3 * T + 3) (hf : R.bF ≤ T + 5) (h1 : R.K₁ ≤ 6 * T + 9) (h2 : R.K₂ ≤ 6 * T + 9)
    (h3 : R.Kh ≤ 6 * T + 9) :
    RowT.rowOps R ≤ 48042 * (N ^ 4 * T ^ 4) := by
  unfold RowT.rowOps
  calc _ ≤ 13930 + 2474 * T + 481 * T * N + 496 * T * N + 295 * T ^ 2 + 2026 * N + 404 * N * N + 196 * N ^ 2 + 2104 * N + 208 * N ^ 2 + 284 * (3 * T + 3) + 12 * (3 * T + 3) ^ 2 + 3136 * (T + 5) + 96 * (T + 5) ^ 2 + 12 * (6 * T + 9) + 32 * (6 * T + 9) + 24 * (6 * T + 9) := by gcongr
    _ ≤ 48042 * (N ^ 4 * T ^ 4) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q1_0 q1_1 q1_2 q1_3 q1_4 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-- The operations of a column-word block: at most a constant times `N⁴ T⁴` (in fact `N³ T²`). -/
theorem colOps_le (C : ClC.CPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : C.L ≤ T) (hk : C.k ≤ N) (hs : C.s ≤ N)
    (hK : C.K ≤ T) (hb : C.bB ≤ T) (hq : C.qQ ≤ 3 * T + 3) (hf : C.bF ≤ T + 5) (h1 : C.K₁ ≤ 6 * T + 9)
    (h2 : C.K₂ ≤ 6 * T + 9) (h3 : C.Kh ≤ 6 * T + 9) :
    ColT.colOps C ≤ 101621 * (N ^ 4 * T ^ 4) := by
  unfold ColT.colOps
  calc _ ≤ 33309 + 5748 * N + 2720 * N * N + 228 * N * N * T + 624 * N * N * T * T + 1592 * N * N * T + 208 * N * N * T ^ 2 + 496 * N * N ^ 2 + 416 * N * N ^ 2 * T + 8317 * N * T + 228 * N ^ 2 + 76 * N ^ 2 * N + 208 * N ^ 2 * N * T + 890 * N ^ 2 * T + 728 * N ^ 2 * T ^ 2 + 7005 * N + 4722 * N * T + 1574 * N * T + 3664 * N ^ 2 + 1032 * N ^ 2 * T + 344 * N ^ 2 * T + 688 * N ^ 3 + 1220 * T + 48 * T ^ 2 + 292 * (3 * T + 3) + 12 * (3 * T + 3) ^ 2 + 3136 * (T + 5) + 96 * (T + 5) ^ 2 + 20 * (6 * T + 9) + 28 * (6 * T + 9) + 24 * (6 * T + 9) := by gcongr
    _ ≤ 101621 * (N ^ 4 * T ^ 4) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q1_0 q1_1 q1_2 q1_3 q1_4 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-- The operations of the terminal block: at most a constant times `N⁴ T⁴` (in fact `T²`). -/
theorem termOps_le (Tp : TmC.TPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hd : Tp.d ≤ 255) (hb : Tp.bB ≤ T)
    (hq : Tp.qQ ≤ 3 * T + 3) (hf : Tp.bF ≤ T + 5) (h1 : Tp.K₁ ≤ 6 * T + 9) (h2 : Tp.K₂ ≤ 6 * T + 9)
    (h3 : Tp.Kh ≤ 6 * T + 9) :
    TermT.termOps Tp ≤ 75455395 * (N ^ 4 * T ^ 4) := by
  unfold TermT.termOps
  calc _ ≤ 19889 + 6038 * 255 + 1136 * 255 ^ 2 + 1220 * T + 48 * T ^ 2 + 292 * (3 * T + 3) + 12 * (3 * T + 3) ^ 2 + 3148 * (T + 5) + 96 * (T + 5) ^ 2 + 30 * (6 * T + 9) + 42 * (6 * T + 9) + 36 * (6 * T + 9) := by gcongr
    _ ≤ 75455395 * (N ^ 4 * T ^ 4) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q1_0 q1_1 q1_2 q1_3 q1_4 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-- The operations of one level of the chain of transition blocks: at most a constant times `N⁴ T⁴` (in fact `N⁴ T`). -/
theorem levF_le (F : FPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hd : F.d ≤ N) (hs : F.s ≤ N) (hk : F.k ≤ N)
    (hPhs : F.Phs ≤ 11 * T) (hL : F.L ≤ T) (hnI : F.nI ≤ 14 * T) (hhsz : F.hsz ≤ 2 * N ^ 2)
    (hnIn : F.P1.nIn ≤ 2 * N ^ 2) (htot : F.P1.total ≤ 1728 * (N ^ 3 * T)) (hnIn0 : F.nIn0 ≤ 4 * (N ^ 2 * T)) :
    10 * F.nIn0 + FPT.tprogOps F + 2 ≤ 4126676 * (N ^ 4 * T ^ 4) := by
  unfold FPT.tprogOps FPT.midOps
  calc _ ≤ 10 * (4 * (N ^ 2 * T)) + (12 * (2 * N ^ 2) + (1728 * (N ^ 3 * T)) * (390 + 106 * N + 1888 * N) + (12 + N ^ 2 * 15 + N ^ 3 * 30 + N * (11 * T) * 271 + N * (11 * T) * T * 9 + N * N * 190 + N * N ^ 2 * 174 + N * (14 * T) * (2 * N ^ 2) * 92 + N * (2 * N ^ 2) * 92 + N ^ 2 * 198 + N ^ 2 * 28 + (14 * T) * (2 * N ^ 2) * 19 + (2 * N ^ 2) * 19) + 1) + 2 := by gcongr
    _ ≤ 4126676 * (N ^ 4 * T ^ 4) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 4) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 4) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q1_0 q1_1 q1_2 q1_3 q1_4 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-! ### The blocks of the oracle program -/

section Prog

variable (n p : ℕ)

theorem Aw_le_T : Aw n p ≤ Tb n p ^ 3 :=
  le_trans (by show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)

/-- The operations of the decoder: at most `2025 N⁴ T⁵` (in fact `T⁵`). -/
theorem decOps_le : DecT.decOps n p ≤ 2025 * ((2 ^ n) ^ 4 * Tb n p ^ 5) := by
  obtain ⟨-, hJ, hL, -, -, -, -, -, hT2⟩ := Tb_facts n p
  have hAw := Aw_le_T n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hJ' : J n ≤ T := by omega
  have hL' : L n p ≤ T := by omega
  unfold DecT.decOps
  calc _ ≤ 924 + T * 924 + T * T * 132 + T * T * T ^ 3 * 3 + T * T ^ 3 * 21 + T ^ 3 * 21 := by gcongr
    _ ≤ 2025 * (N ^ 4 * T ^ 5) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_5 := NT_le hN hT (i := 0) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_5 := NT_le hN hT (i := 1) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_5 := NT_le hN hT (i := 2) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_5 := NT_le hN hT (i := 3) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_5 := NT_le hN hT (i := 4) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q0_5 q1_0 q1_1 q1_2 q1_3 q1_4 q1_5 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-- The operations of the output block with the dimensions at most `N`: at most `952 N⁴ T⁵` (in fact
`N T²`). -/
theorem outOps_le : OutT.outOps n p (2 ^ n) ≤ 952 * ((2 ^ n) ^ 4 * Tb n p ^ 5) := by
  obtain ⟨-, hJ, -, -, hK1, -, -, -, hT2⟩ := Tb_facts n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hJ' : J n ≤ T := by omega
  unfold OutT.outOps
  calc _ ≤ 375 + T * 95 + T * T * 10 + T * N * 51 + T ^ 2 * 4 + T * 105 + T * N * 51 + T ^ 2 * 6 + N * 255 := by
        gcongr
    _ ≤ 952 * (N ^ 4 * T ^ 5) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_2 := NT_le hN hT (i := 0) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_3 := NT_le hN hT (i := 0) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_4 := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q0_5 := NT_le hN hT (i := 0) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_2 := NT_le hN hT (i := 1) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_3 := NT_le hN hT (i := 1) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_4 := NT_le hN hT (i := 1) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q1_5 := NT_le hN hT (i := 1) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_2 := NT_le hN hT (i := 2) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_3 := NT_le hN hT (i := 2) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_4 := NT_le hN hT (i := 2) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q2_5 := NT_le hN hT (i := 2) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_2 := NT_le hN hT (i := 3) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_3 := NT_le hN hT (i := 3) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_4 := NT_le hN hT (i := 3) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q3_5 := NT_le hN hT (i := 3) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_0 := NT_le hN hT (i := 4) (j := 0) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_1 := NT_le hN hT (i := 4) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_2 := NT_le hN hT (i := 4) (j := 2) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_3 := NT_le hN hT (i := 4) (j := 3) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_4 := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num)
      have q4_5 := NT_le hN hT (i := 4) (j := 5) (a := 4) (b := 5) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q0_2 q0_3 q0_4 q0_5 q1_0 q1_1 q1_2 q1_3 q1_4 q1_5 q2_0 q2_1 q3_0 q3_1 q4_0 q4_1
      linarith

/-- The operations of the terminal block. -/
theorem termOps_le' (W : ℕ) : TermT.termOps (tP n p W) ≤ 75455395 * ((2 ^ n) ^ 4 * Tb n p ^ 4) := by
  obtain ⟨-, -, -, hKs⟩ := row_params n p
  obtain ⟨-, -, -, -, -, -, -, -, hT2⟩ := Tb_facts n p
  obtain ⟨hd, hqQ, hbF, -⟩ := term_params n p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbB, -⟩ := params_le n p
  exact termOps_le (tP n p W) Nat.one_le_two_pow (by omega) hd hbB hqQ hbF (by show K₁ n p ≤ _; omega)
    (by show K₂ n p ≤ _; omega) (by show Kh n p ≤ _; omega)

/-- The operations of one level of the chain of transition blocks. -/
theorem levOps_le (W E1 : ℕ) {i : ℕ} (hi : i < J n) :
    ChainT.levOps n p W E1 i ≤ 4126676 * ((2 ^ n) ^ 4 * Tb n p ^ 4) := by
  obtain ⟨hn, hJ, hL, hKM, -, -, -, -, hT2⟩ := Tb_facts n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  set F := trF n p W E1 i with hF
  have hd : F.d ≤ N := dimL_le_top n (c := i + 1) (by omega)
  have hs : F.s ≤ N := s_le_N n hi
  have hk : F.k ≤ N := dimL_le_top n (c := i) (by omega)
  have hPhs : F.Phs ≤ 11 * T := by show 7 * KM n p + 4 ≤ 11 * T; omega
  have hL' : F.L ≤ T := by show L n p ≤ T; omega
  have hnI : F.nI ≤ 14 * T := by
    show 2 * (tLev n p i + 4) ≤ 14 * T
    have := tLev_le n p hi; omega
  have hhsz : F.hsz ≤ 2 * N ^ 2 := by
    show 2 * (F.s * F.k) ≤ 2 * N ^ 2
    calc 2 * (F.s * F.k) ≤ 2 * (N * N) := by gcongr
      _ = 2 * N ^ 2 := by ring
  have hnIn : F.P1.nIn ≤ 2 * N ^ 2 := by
    show 2 * (F.d * F.s) ≤ 2 * N ^ 2
    calc 2 * (F.d * F.s) ≤ 2 * (N * N) := by gcongr
      _ = 2 * N ^ 2 := by ring
  have htot : F.P1.total ≤ 1728 * (N ^ 3 * T) := by
    have h := F.P1.total_le
    have hK : F.P1.K + 1 ≤ 2 * T := by
      show selDbl F.d + 1 ≤ 2 * T
      have h1 := Exec.selDbl_le F.d
      have h2 : Nat.clog 2 F.d ≤ n := clog_dim n (i := i + 1) (by omega)
      omega
    have hns : F.P1.n + F.P1.s + 1 ≤ 3 * N := by show F.d + F.s + 1 ≤ 3 * N; omega
    calc F.P1.total ≤ 32 * ((F.P1.K + 1) * (F.P1.n + F.P1.s + 1) ^ 3) := h
      _ ≤ 32 * ((2 * T) * (3 * N) ^ 3) := by gcongr
      _ = 1728 * (N ^ 3 * T) := by ring
  have hnIn0 : F.nIn0 ≤ 4 * (N ^ 2 * T) := by
    show 2 * (F.d * F.d) + 1 + F.L ≤ 4 * (N ^ 2 * T)
    have a1 : F.d * F.d ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hd hd
    have a2 : N ^ 2 ≤ N ^ 2 * T := Nat.le_mul_of_pos_right _ hT
    have a3 : T ≤ N ^ 2 * T := Nat.le_mul_of_pos_left _ (by positivity)
    have a4 : 1 ≤ N ^ 2 * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  exact levF_le F hN hT hd hs hk hPhs hL' hnI hhsz hnIn htot hnIn0

/-- The operations of the chain below `c ≤ J`. -/
theorem blocksOps_le (W E1 : ℕ) :
    ∀ c ≤ J n, ChainT.blocksOps n p W E1 c ≤ c * (4126676 * ((2 ^ n) ^ 4 * Tb n p ^ 4))
  | 0, _ => by simp [ChainT.blocksOps]
  | c + 1, hc => by
    have ih := blocksOps_le W E1 c (by omega)
    have h := levOps_le n p W E1 (i := c) (by omega)
    simp only [ChainT.blocksOps]
    rw [Nat.add_mul, one_mul]
    omega

/-- The operations of the level block of transition `i`. -/
theorem lvOps_le (W : ℕ) {i : ℕ} (hi : i < J n) : lvOps n p W i ≤ 61779 * ((2 ^ n) ^ 4 * Tb n p ^ 4) := by
  obtain ⟨-, -, -, hKs⟩ := row_params n p
  obtain ⟨-, hJ, hL, -, -, -, -, -, hT2⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, -⟩ := term_params n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hs := s_le_N n hi
  have hk : dimL n i ≤ N := dimL_le_top n (by omega)
  have h1 := fqOps_le (qP n p W i) hN hT (show L n p ≤ T by omega) hs
  have h2 := rowOps_le (rP n p W i) hN hT (show L n p ≤ T by omega) hk hs hqQ hbF
    (by show K₁ n p ≤ _; omega) (by show K₂ n p ≤ _; omega) (by show Kh n p ≤ _; omega)
  have h3 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at h3
  unfold lvOps
  omega

/-- The operations of the level blocks below `c ≤ J`. -/
theorem rowsOps_le (W : ℕ) : ∀ c ≤ J n, rowsOps n p W c ≤ c * (61779 * ((2 ^ n) ^ 4 * Tb n p ^ 4))
  | 0, _ => by simp [rowsOps]
  | c + 1, hc => by
    have ih := rowsOps_le W c (by omega)
    have h := lvOps_le n p W (i := c) (by omega)
    simp only [rowsOps]
    rw [Nat.add_mul, one_mul]
    omega

/-- The operations of the column block of transition `c`. -/
theorem clOps_le (W : ℕ) {c : ℕ} (hc : c < J n) : clOps n p W c ≤ 101646 * ((2 ^ n) ^ 4 * Tb n p ^ 4) := by
  obtain ⟨-, -, -, hKs⟩ := row_params n p
  obtain ⟨-, hJ, hL, hKM, -, -, -, -, hT2⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, -⟩ := term_params n p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbB, -⟩ := params_le n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hs := s_le_N n hc
  have hk : dimL n c ≤ N := dimL_le_top n (by omega)
  have h1 := colOps_le (cP n p W c) hN hT (show L n p ≤ T by omega) hk hs hKM hbB hqQ hbF
    (by show K₁ n p ≤ _; omega) (by show K₂ n p ≤ _; omega) (by show Kh n p ≤ _; omega)
  have h3 := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 4) (by norm_num) (by norm_num)
  simp only [pow_zero, one_mul] at h3
  unfold clOps
  omega

/-- The operations of the column blocks below `c ≤ J`. -/
theorem colsOps_le (W : ℕ) : ∀ c ≤ J n, colsOps n p W c ≤ c * (101646 * ((2 ^ n) ^ 4 * Tb n p ^ 4))
  | 0, _ => by simp [colsOps]
  | c + 1, hc => by
    have ih := colsOps_le W c (by omega)
    have h := clOps_le n p W (c := c) (by omega)
    simp only [colsOps]
    rw [Nat.add_mul, one_mul]
    omega

/-- **The operations of the assembly are `O(N⁴ T⁵)`**: at most `79748491 N⁴ T⁵`, `N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem asmOps_le (W E1 : ℕ) : asmOps n p W E1 (2 ^ n) ≤ 79748491 * ((2 ^ n) ^ 4 * Tb n p ^ 5) := by
  obtain ⟨-, hJ, -, -, -, -, -, -, hT2⟩ := Tb_facts n p
  have hd := decOps_le n p
  have hb := blocksOps_le n p W E1 (J n) le_rfl
  have ho := outOps_le n p
  have ht := termOps_le' n p W
  have hr := rowsOps_le n p W (J n) le_rfl
  have hc := colsOps_le n p W (J n) le_rfl
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  set X4 := N ^ 4 * T ^ 4 with hX4
  set X5 := N ^ 4 * T ^ 5 with hX5
  have hJX : J n * X4 ≤ X5 := by
    calc J n * X4 ≤ T * X4 := Nat.mul_le_mul_right _ (by omega)
      _ = X5 := by rw [hX4, hX5]; ring
  have h45 : X4 ≤ X5 := by
    have := NT_le hN hT (i := 4) (j := 4) (a := 4) (b := 5) (by norm_num) (by norm_num); simpa using this
  have hTX : T ≤ X5 := by
    have := NT_le hN hT (i := 0) (j := 1) (a := 4) (b := 5) (by norm_num) (by norm_num); simpa using this
  have h1X : 1 ≤ X5 := le_trans hT hTX
  have e1 : J n * (4126676 * X4) = 4126676 * (J n * X4) := by ring
  have e2 : J n * (61779 * X4) = 61779 * (J n * X4) := by ring
  have e3 : J n * (101646 * X4) = 101646 * (J n * X4) := by ring
  rw [e1] at hb; rw [e2] at hr; rw [e3] at hc
  unfold asmOps
  omega

end Prog

end AsmT

/-! ### The cost of the generator -/

theorem letsComp_length : ∀ (es : List WExp) (env : ℕ → ℕ) (t m : ℕ),
    (letsComp es env t m).1.length = letsSize es
  | [], _, _, _ => by simp [letsComp, letsSize]
  | e :: es, env, t, m => by
    simp only [letsComp, List.length_append, letsComp_length es, WExp.comp_length, letsSize,
      List.map_cons, List.sum_cons]

/-- The word program of a let-program has one instruction per node. -/
theorem letsProg_length (nIn : ℕ) (es : List WExp) : (letsProg nIn es).length = letsSize es :=
  letsComp_length es id nIn nIn

section Gen

open AsmT

variable (n p : ℕ)

/-- **The cost of the counted generator is `N⁴ poly(n + p)` operations**: at most
`79748491 N⁴ T⁵ · cB Z + (211158 N⁴ T⁵ + |P|) · cB Z + 106444748230 N⁴ T¹³ · cB Z_c`, `P = oprog4`, under the
bounds on the parameters of the blocks (`AsmT.Bnds`, with the dimensions at most `N`) and the conditions of the
compilation. -/
theorem bitCircC_cost_poly (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) {M Z Zc : ℕ}
    (hM : 1 ≤ M) (hZ1 : 1 ≤ Z) (h : 64 * M ^ 3 < 2 ^ Z)
    (hB : Bnds n p (wJ4 n p) (eJ4 n p) Uin M (2 ^ n)) (hZ : Z ≤ Zc) (hWc : wJ4 n p + 2 ≤ Zc)
    (hW1 : wJ4 n p + 1 < 2 ^ Z)
    (hS : widthX n p + letsSize (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) < 2 ^ Z)
    (hL : widthX n p + (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length < 2 ^ Z)
    (hk : widthX n p * wJ4 n p + 2 + (SLC.comp (wJ4 n p) (widthX n p * wJ4 n p) (widthX n p * wJ4 n p + 1)
      (widthX n p * wJ4 n p + 2) (inWords (wJ4 n p)) (widthX n p)
      (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))).1.length < 2 ^ Z)
    (hn : widthX n p + (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin)).length < 2 ^ Z)
    (hs : ∀ ins ∈ letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin), insSmall Z Zc ins) :
    (bitCircC n p Uin).cost ≤
      79748491 * ((2 ^ n) ^ 4 * Tb n p ^ 5) * cB Z +
        (211158 * ((2 ^ n) ^ 4 * Tb n p ^ 5) + (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length) * cB Z +
        106444748230 * ((2 ^ n) ^ 4 * Tb n p ^ 13) * cB Zc := by
  have h0 := bitCircC_cost_le n p Uin hM hZ1 h hB hZ hWc hW1 hS hL hk hn hs
  have hA := asmOps_le n p (wJ4 n p) (eJ4 n p)
  have hLS := letsSize_oprog4_le n p (wJ4 n p) (eJ4 n p) Uin
  have hW := wJ4_le n p
  have hX := widthX_le n p
  rw [letsProg_length] at h0
  obtain ⟨-, -, -, -, -, -, -, -, hT2⟩ := Tb_facts n p
  set P := oprog4 n p (wJ4 n p) (eJ4 n p) Uin with hP
  set T := Tb n p with hTd
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hLS' : letsSize P ≤ 211158 * ((2 ^ n) ^ 4 * T ^ 5) := by rw [← mul_assoc]; exact hLS
  -- the circuit term
  have hW1' : wJ4 n p + 1 ≤ 142 * T ^ 4 := by
    have := Nat.one_le_pow 4 T hT
    omega
  have c1 : letsSize P * (25 * (wJ4 n p + 1) ^ 2) ≤
      211158 * ((2 ^ n) ^ 4 * T ^ 5) * (25 * (142 * T ^ 4) ^ 2) :=
    Nat.mul_le_mul hLS' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW1' 2))
  have e1 : 211158 * ((2 ^ n) ^ 4 * T ^ 5) * (25 * (142 * T ^ 4) ^ 2) =
      106444747800 * ((2 ^ n) ^ 4 * T ^ 13) := by ring
  have c2 : widthX n p * (wJ4 n p + 1) ≤ 2 * T ^ 3 * (142 * T ^ 4) := Nat.mul_le_mul hX hW1'
  have e2 : 2 * T ^ 3 * (142 * T ^ 4) = 284 * T ^ 7 := by ring
  have c3 : T ^ 4 ≤ (2 ^ n) ^ 4 * T ^ 13 := by
    have := NT_le hN hT (i := 0) (j := 4) (a := 4) (b := 13) (by norm_num) (by norm_num); simpa using this
  have c4 : T ^ 7 ≤ (2 ^ n) ^ 4 * T ^ 13 := by
    have := NT_le hN hT (i := 0) (j := 7) (a := 4) (b := 13) (by norm_num) (by norm_num); simpa using this
  have c5 : 1 ≤ (2 ^ n) ^ 4 * T ^ 13 := by
    have := NT_le hN hT (i := 0) (j := 0) (a := 4) (b := 13) (by norm_num) (by norm_num); simpa using this
  have hcirc : wJ4 n p + 1 + widthX n p * (wJ4 n p + 1) + letsSize P * (25 * (wJ4 n p + 1) ^ 2) + 4 ≤
      106444748230 * ((2 ^ n) ^ 4 * T ^ 13) := by omega
  have m1 := Nat.mul_le_mul_right (cB Z) hA
  have m2 : (letsSize P + P.length) * cB Z ≤ (211158 * ((2 ^ n) ^ 4 * T ^ 5) + P.length) * cB Z :=
    Nat.mul_le_mul_right _ (by omega)
  have m3 := Nat.mul_le_mul_right (cB Zc) hcirc
  omega

end Gen

end Gen

end LinearQuerySynthesis
