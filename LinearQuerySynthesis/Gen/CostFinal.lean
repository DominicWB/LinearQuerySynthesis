/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.ParamBnd

/-!
# Counted generation: the cost of generating the oracle circuit

**`bitCircC_cost_final`**: for an input `Uin` within `2^{-800(n+p+1)}` of a unitary (the hypothesis of the correctness
theorem `oracle_bit_circuit4`), the counted generator `bitCircC n p Uin`, which emits the oracle circuit
(`bitCircC_val`), costs at most `2^60 N⁴ T²³` bit operations, `N = 2^n`, `T = Tb n p = 2000 (n + p + 1)`.

The proof discharges the hypotheses of `bitCircC_cost_poly` with the word size `Z = 600 T⁵ + 7` of the counted
arithmetic and `Z_c = Z + W₄ + 2` of the compilation: the parameters of the blocks are at most `M = 2^{200 T⁵}`
(`AsmT.bnds`), so `64 M³ < 2^Z`; the size and the length of the program (`letsSize_oprog4_le`, `oprog4_length_le`) and
the length of the compiled circuit (`oracle_bit_circuit4`) are polynomial in `N` and `T`, so below `2^Z`. Then
`cB Z, cB Z_c = O(T¹⁰)`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm AsmT

section Final

variable (n p : ℕ)

/-- A polynomial `c N^a T^b` with `c ≤ 2^40`, `a ≤ 4`, `b ≤ 16` is below `2^{T⁵}`. -/
theorem poly_lt_two_pow {c a b : ℕ} (hc : c ≤ 2 ^ 40) (ha : a ≤ 4) (hb : b ≤ 16) :
    c * ((2 ^ n) ^ a * Tb n p ^ b) < 2 ^ (Tb n p ^ 5) := by
  obtain ⟨hn, -, -, -, -, -, -, -, hT2⟩ := Tb_facts n p
  set T := Tb n p with hTd
  have h1 : (2 ^ n) ^ a ≤ 2 ^ (4 * T) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h2 : T ^ b ≤ 2 ^ (16 * T) := le_trans (Nat.pow_le_pow_right (by omega) hb) (pow_le_two_pow T 16)
  have h4 : 21 ≤ T ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT2 4)
  have h3 : 40 + 4 * T + 16 * T < T ^ 5 := by
    calc 40 + 4 * T + 16 * T < 21 * T := by omega
      _ ≤ T ^ 4 * T := Nat.mul_le_mul_right _ h4
      _ = T ^ 5 := by ring
  calc c * ((2 ^ n) ^ a * T ^ b) ≤ 2 ^ 40 * (2 ^ (4 * T) * 2 ^ (16 * T)) := by gcongr
    _ = 2 ^ (40 + 4 * T + 16 * T) := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ < 2 ^ (T ^ 5) := Nat.pow_lt_pow_right (by norm_num) h3

set_option maxHeartbeats 1000000 in
/-- **The cost of generating the oracle circuit is `O(N⁴ T²³)`**: for an input within `2^{-800(n+p+1)}` of a
unitary, the counted generator of the circuit of one oracle bit costs at most `2^60 N⁴ T²³` bit operations,
`N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem bitCircC_cost_final (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    (bitCircC n p Uin).cost ≤ 2 ^ 60 * ((2 ^ n) ^ 4 * Tb n p ^ 23) := by
  obtain ⟨hn1, -, -, -, -, -, -, hE, hT2⟩ := Tb_facts n p
  -- the bounds of the parameters
  have htop : ∀ u, (topV n p Uin u).natAbs ≤ 2 ^ (Tb n p ^ 5) := by
    have h5 : inExp n p + 1 ≤ Tb n p ^ 5 := by
      have h4 : 2 ≤ Tb n p ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left hT2 4)
      have : Tb n p * 2 ≤ Tb n p ^ 5 := by
        calc Tb n p * 2 ≤ Tb n p * Tb n p ^ 4 := Nat.mul_le_mul_left _ h4
          _ = Tb n p ^ 5 := by ring
      omega
    have h2 : 2 ^ (inExp n p + 1) ≤ 2 ^ (Tb n p ^ 5) := Nat.pow_le_pow_right (by norm_num) h5
    refine topV_le n p Uin (fun i j => ?_)
    have h := Uin_le n p Uin U hU i j
    exact ⟨h.1.trans h2, h.2.trans h2⟩
  have hB := bnds n p Uin htop
  -- the circuit
  have hcirc := (oracle_bit_circuit4 n p Uin U hU).2.2
  have hLS := letsSize_oprog4_le n p (wJ4 n p) (eJ4 n p) Uin
  have hLen := oprog4_length_le n p (wJ4 n p) (eJ4 n p) Uin
  have hW := wJ4_le n p
  have hX := widthX_le n p
  set P := oprog4 n p (wJ4 n p) (eJ4 n p) Uin with hPd
  set T := Tb n p with hTd
  set W := wJ4 n p with hWd
  set M := (2 ^ (T ^ 5)) ^ 200 with hMd
  set Z := 600 * T ^ 5 + 7 with hZd
  set Zc := Z + W + 2 with hZcd
  have hN : 1 ≤ (2 ^ n) := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by positivity)
  have hM3 : M ^ 3 = 2 ^ (600 * T ^ 5) := by rw [hMd, ← pow_mul, ← pow_mul]; ring_nf
  have h64 : 64 * M ^ 3 < 2 ^ Z := by
    rw [hM3, hZd, pow_add]
    have : 0 < 2 ^ (600 * T ^ 5) := by positivity
    omega
  have hZ1 : 1 ≤ Z := by omega
  have hZZ : Z ≤ Zc := by omega
  have hWc : W + 2 ≤ Zc := by omega
  have hTZ : 2 ^ (T ^ 5) ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpoly : ∀ {c a b : ℕ}, c ≤ 2 ^ 40 → a ≤ 4 → b ≤ 16 → ∀ x, x ≤ c * ((2 ^ n) ^ a * T ^ b) → x < 2 ^ Z :=
    fun hc ha hb x hx => lt_of_lt_of_le (lt_of_le_of_lt hx (poly_lt_two_pow n p hc ha hb)) hTZ
  -- monomials
  have hT34 : T ^ 3 ≤ (2 ^ n) ^ 4 * T ^ 5 := le_trans (Nat.pow_le_pow_right hT (by norm_num)) (Nat.le_mul_of_pos_left _ (by positivity))
  have hT4 : T ^ 4 ≤ (2 ^ n) ^ 0 * T ^ 4 := by simp
  have hN3 : (2 ^ n) ^ 3 * T ^ 3 ≤ (2 ^ n) ^ 4 * T ^ 5 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hN (by norm_num)) (Nat.pow_le_pow_right hT (by norm_num))
  have hLS' : letsSize P ≤ 211158 * ((2 ^ n) ^ 4 * T ^ 5) := by rw [← mul_assoc]; exact hLS
  have hS : widthX n p + letsSize P < 2 ^ Z := @hpoly 211160 4 5 (by norm_num) le_rfl
    (by norm_num) _ (by omega)
  have hL : widthX n p + P.length < 2 ^ Z := @hpoly 4462 4 5 (by norm_num) le_rfl
    (by norm_num) _ (by omega)
  have hW1 : W + 1 < 2 ^ Z := @hpoly 142 0 4 (by norm_num) (by norm_num) (by norm_num) _
    (by have : 1 ≤ T ^ 4 := Nat.one_le_pow _ _ hT; simp only [pow_zero, one_mul]; omega)
  have hn : widthX n p + (letsProg (widthX n p) P).length < 2 ^ Z := by rw [letsProg_length]; exact hS
  have hk : widthX n p * W + 2 + (SLC.comp W (widthX n p * W) (widthX n p * W + 1) (widthX n p * W + 2)
      (inWords W) (widthX n p) (letsProg (widthX n p) P)).1.length < 2 ^ Z := by
    have hc : (SLC.comp W (widthX n p * W) (widthX n p * W + 1) (widthX n p * W + 2) (inWords W) (widthX n p)
        (letsProg (widthX n p) P)).1.length ≤ 6 * W ^ 2 * letsSize P := by
      have : (wcirc W (widthX n p) (letsProg (widthX n p) P)).length =
          2 + (SLC.comp W (widthX n p * W) (widthX n p * W + 1) (widthX n p * W + 2) (inWords W) (widthX n p)
            (letsProg (widthX n p) P)).1.length := by
        simp only [wcirc, List.length_cons]; ring
      omega
    have h1 : widthX n p * W ≤ (2 * T ^ 3) * (141 * T ^ 4) := Nat.mul_le_mul hX hW
    have h2 : 6 * W ^ 2 * letsSize P ≤ 6 * (141 * T ^ 4) ^ 2 * (211158 * ((2 ^ n) ^ 4 * T ^ 5)) := by gcongr
    have e1 : (2 * T ^ 3) * (141 * T ^ 4) = 282 * T ^ 7 := by ring
    have e2 : 6 * (141 * T ^ 4) ^ 2 * (211158 * ((2 ^ n) ^ 4 * T ^ 5)) = 25188193188 * ((2 ^ n) ^ 4 * T ^ 13) := by ring
    have h3 : T ^ 7 ≤ (2 ^ n) ^ 4 * T ^ 13 :=
      le_trans (Nat.pow_le_pow_right hT (by norm_num)) (Nat.le_mul_of_pos_left _ (by positivity))
    have h4 : 1 ≤ (2 ^ n) ^ 4 * T ^ 13 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact @hpoly 25188193472 4 13 (by norm_num) le_rfl (by norm_num) _ (by omega)
  have hs := oprog4_insSmall Uin hM h64 hB hZZ
  have h0 := bitCircC_cost_poly n p Uin hM hZ1 h64 hB hZZ hWc hW1 hS hL hk hn hs
  -- the costs of the operations
  have hcZ : cB Z ≤ 5904900 * T ^ 10 := by
    unfold cB
    have : 2 * Z + 1 ≤ 1215 * T ^ 5 := by
      have : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ hT
      omega
    calc 4 * (2 * Z + 1) ^ 2 ≤ 4 * (1215 * T ^ 5) ^ 2 := by gcongr
      _ = 5904900 * T ^ 10 := by ring
  have hcZc : cB Zc ≤ 5953600 * T ^ 10 := by
    unfold cB
    have : 2 * Zc + 1 ≤ 1220 * T ^ 5 := by
      have h1 : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ hT
      have h2 : 282 * T ^ 4 ≤ T ^ 5 := by
        calc 282 * T ^ 4 ≤ T * T ^ 4 := Nat.mul_le_mul_right _ (by omega)
          _ = T ^ 5 := by ring
      omega
    calc 4 * (2 * Zc + 1) ^ 2 ≤ 4 * (1220 * T ^ 5) ^ 2 := by gcongr
      _ = 5953600 * T ^ 10 := by ring
  have hP : P.length ≤ 4460 * ((2 ^ n) ^ 4 * T ^ 5) := by
    have : 4460 * ((2 ^ n) ^ 3 * T ^ 3) ≤ 4460 * ((2 ^ n) ^ 4 * T ^ 5) := Nat.mul_le_mul_left _ hN3
    omega
  calc (bitCircC n p Uin).cost
      ≤ 79748491 * ((2 ^ n) ^ 4 * T ^ 5) * cB Z + (211158 * ((2 ^ n) ^ 4 * T ^ 5) + P.length) * cB Z +
        106444748230 * ((2 ^ n) ^ 4 * T ^ 13) * cB Zc := h0
    _ ≤ 79748491 * ((2 ^ n) ^ 4 * T ^ 5) * (5904900 * T ^ 10) +
        (211158 * ((2 ^ n) ^ 4 * T ^ 5) + 4460 * ((2 ^ n) ^ 4 * T ^ 5)) * (5904900 * T ^ 10) +
        106444748230 * ((2 ^ n) ^ 4 * T ^ 13) * (5953600 * T ^ 10) := by gcongr
    _ = 472180067234100 * ((2 ^ n) ^ 4 * T ^ 15) + 633729453062128000 * ((2 ^ n) ^ 4 * T ^ 23) := by ring
    _ ≤ 2 ^ 60 * ((2 ^ n) ^ 4 * T ^ 23) := by
      have : (2 ^ n) ^ 4 * T ^ 15 ≤ (2 ^ n) ^ 4 * T ^ 23 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by norm_num))
      norm_num
      omega

end Final

end Gen

end LinearQuerySynthesis
