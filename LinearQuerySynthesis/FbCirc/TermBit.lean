/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.TermOracle

/-!
# One oracle bit with the terminal records as one Boolean circuit

The word sizes `E₂ = size(Σ_i (M_i + Q_i) + 2^{6A_w + K₁ + 10} + 2^{e_T})` (`Prm.eJ2`, with `e_T`
the sum of the word-size conditions of the terminal block, `Prm.eTm`) and `W₂ = 5E₂ + 4`
(`Prm.wJ2`) depend on `n` and `p` only.

* `oprog2_lets`: on **every** address all words of `Prm.oprog2` are in range;
* **`oracle_bit_circuit_term`**: for every supplied matrix within `2^{-800(n+p+1)}` of a unitary
  (entrywise), the straight-line Boolean circuit generated from `Prm.oprog2` is well formed, holds
  every program word on every address, outputs the oracle bit `oracleBitX U_in a` on every address
  whose tag number is out of range (padding), whose tag has field `6` or `7` (any level), or whose
  tag is of level `0` (`τ < 8`: the two terminal records `(0,0)`, `(0,1)` and the other tags of
  level `0`), and has at most `2^{38} N⁴ T^{11}` gates (`N = 2^n`, `T = 2000(n + p + 1)`).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace TmC.TPar.TIn

open SLC SLC.WExp Exec FbC

variable {T : TPar} {pr p1 p2 : ℕ} {msrc : ℕ → WExp} {o : ℕ} {G : ℕ → ℤ} {r : ℕ}
  {Xn Yn : ℕ → ℕ → ℤ} (S : T.TIn pr p1 p2 msrc o G r Xn Yn)
include S

/-- The parities of the record words are at most the mask width. -/
theorem bsum4_bd (v₁ v₂ v₃ v₄ : ℕ) :
    (bsum G v₁ 0 T.K₁ + bsum G v₂ T.K₁ T.K₂ + bsum G v₃ (T.K₁ + T.K₂) T.Kh +
      bsum G v₄ (T.K₁ + T.K₂ + T.Kh) T.bF).natAbs ≤ T.K₁ + T.K₂ + T.Kh + T.bF := by
  have h1 := S.bsum_bd v₁ 0 T.K₁ (by omega)
  have h2 := S.bsum_bd v₂ T.K₁ T.K₂ (by omega)
  have h3 := S.bsum_bd v₃ (T.K₁ + T.K₂) T.Kh (by omega)
  have h4 := S.bsum_bd v₄ (T.K₁ + T.K₂ + T.Kh) T.bF le_rfl
  have e1 := Int.natAbs_add_le (bsum G v₁ 0 T.K₁ + bsum G v₂ T.K₁ T.K₂ +
    bsum G v₃ (T.K₁ + T.K₂) T.Kh) (bsum G v₄ (T.K₁ + T.K₂ + T.Kh) T.bF)
  have e2 := Int.natAbs_add_le (bsum G v₁ 0 T.K₁ + bsum G v₂ T.K₁ T.K₂)
    (bsum G v₃ (T.K₁ + T.K₂) T.Kh)
  have e3 := Int.natAbs_add_le (bsum G v₁ 0 T.K₁) (bsum G v₂ T.K₁ T.K₂)
  omega

theorem P1_bd : (G (T.oT o)).natAbs ≤ T.K₁ + T.K₂ + T.Kh + T.bF := by
  rw [S.P1_val]; exact S.bsum4_bd _ _ _ _

theorem P2_bd : (G (T.oT o + 1)).natAbs ≤ T.K₁ + T.K₂ + T.Kh + T.bF := by
  have h := S.bsum4_bd 0 (TermS.recIdx (2 ^ T.qQ) (2 ^ T.bB)
        (TermS.leftOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r)))
        (TermS.phOf (T.phG Xn Yn r) (T.lab (T.k2 r))))
      (flagH (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r))))
      (flagRes T.bF (TermS.lenOf (2 ^ T.qQ) (T.msG Xn Yn r) (T.lab (T.k2 r))))
  rw [Prm.bsum_zero, zero_add] at h
  rw [S.P2_val]; exact h

/-- **The terminal parity is small.** -/
theorem tw_bd : (G (T.oT o + 2)).natAbs ≤ 2 * (T.K₁ + T.K₂ + T.Kh + T.bF) := by
  have h1 := S.P1_bd
  have h2 := S.P2_bd
  rw [S.tw_val]
  split_ifs <;> simp only [one_mul, zero_mul, zero_add, add_zero, mul_zero] <;> omega

end TmC.TPar.TIn

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The range condition -/

/-- The words of `oprog` are in range. -/
theorem oprog_allIn {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    ∀ ex ∈ oprog n p W E1 Uin,
      ex.AllIn W (letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p)) := by
  obtain ⟨-, -, D, hch, hfB, O⟩ := oprog_setup n p hR hW Uin U hU a
  intro ex hmem
  simp only [oprog, List.mem_append] at hmem
  rcases hmem with (h | h) | h
  · exact Dec_allIn n p D _ h
  · exact blocks_allIn (zsrcD n p) hQB (fun i u => ⟨_, rfl⟩) (J n) le_rfl _ _ _ hch hfB
      (fun u => Or.inr ⟨_, rfl⟩) _ h
  · exact O.out_allIn hbig _ h

/-- **All words of `oprog2` are in range, on every address.** -/
theorem oprog2_lets {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1) (hWT : TermW n p W)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    LetsIn W (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) := by
  have S := tIn n p hR hW hWT Uin U hU a
  dsimp only at S
  have hA := oprog_allIn n p hR hW hQB hbig Uin U hU a
  obtain ⟨-, -, D, -, -, O⟩ := oprog_setup n p hR hW Uin U hU a
  set G := letsEval (oprog2 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G1 := letsEval (oprog n p W E1 Uin) (inOf n p a) (widthX n p) with hG1
  have hag : ∀ u < oT2 n p W E1, G u = G1 u := fun u hu => G2_eq n p W E1 Uin a hu
  apply LetsIn_of_fix _ _ _ _ (oprog2_ok n p W E1 Uin)
  intro j hj
  generalize hex : (oprog2 n p W E1 Uin)[j] = ex
  have hmem : ex ∈ oprog2 n p W E1 Uin := hex ▸ List.getElem_mem hj
  simp only [oprog2, List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (h | h) | h
  · -- the words of `oprog`
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 h
    have hv := oprog_ok n p W E1 Uin k hk
    have hk' : k < nDec n p + bLen n p W E1 (J n) + nOut n p := by rwa [oprog_length] at hk
    exact allIn_congr hv (fun u hu => (hag u (by unfold oT2; omega)).symm)
      (hA _ (List.getElem_mem hk))
  · -- the terminal block
    exact S.allIn _ h
  · -- the final word
    subst h
    have hV : 1 ≤ (tP n p W).V0 := by simp only [TmC.TPar.V0]; omega
    have hv01 : G1 (dV n p) = 0 ∨ G1 (dV n p) = 1 := by rw [D.vld]; split_ifs <;> simp
    have hp1 : 1 ≤ 2 ^ (tP n p W).V0 := Nat.one_le_two_pow
    have h1 : (G (outPos n p W E1)).natAbs ≤ 2 ^ (tP n p W).V0 := by
      rw [hag _ (by unfold outPos oOf bStart oT2 nOut; omega)]
      show (G1 (oOf n p W E1 + 4 + J n + K₁ n p)).natAbs ≤ _
      rw [O.out]
      have := Int.emod_nonneg (G1 (oOf n p W E1 + 3 + J n + K₁ n p)) (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_lt_of_pos (G1 (oOf n p W E1 + 3 + J n + K₁ n p)) (by norm_num : (0 : ℤ) < 2)
      rcases hv01 with h | h <;> rw [h] <;> omega
    have h2 : (G (dV n p)).natAbs ≤ 2 ^ (tP n p W).V0 := by
      rw [hag _ (by unfold oT2 dV nDec; omega)]
      rcases hv01 with h | h <;> rw [h] <;> simp
      omega
    have h3 : (G (tPos n p W E1)).natAbs ≤ 2 ^ (tP n p W).V0 := by
      have hb := S.tw_bd
      have hm := Nat.lt_two_pow_self
        (n := (tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF)
      have hle : 2 ^ ((tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF + 1) ≤
          2 ^ (tP n p W).V0 := Nat.pow_le_pow_right (by norm_num) (by simp only [TmC.TPar.V0]; omega)
      have e : 2 ^ ((tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF + 1) =
          2 * 2 ^ ((tP n p W).K₁ + (tP n p W).K₂ + (tP n p W).Kh + (tP n p W).bF) := by
        rw [pow_succ]; ring
      show (G ((tP n p W).oT (oT2 n p W E1) + 2)).natAbs ≤ _
      omega
    have h4 : (2 : ℤ).natAbs ≤ 2 ^ (tP n p W).V0 := by
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hV
      simpa using this
    have hs : (finE n p W E1).size = 8 := by simp [finE, size]
    refine allIn_crude hV ?_ ?_
    · simp only [finE, CBd]
      exact ⟨⟨h1, h2, h3⟩, h4, h1, h2, h3⟩
    · rw [hs]
      have := hWT.2.2.2
      have e : (tP n p W).V0 = (tP n p 0).V0 := rfl
      omega


/-! ### The word sizes -/

/-- The sum of the word-size conditions of the terminal block. -/
def eTm : ℕ :=
  (Aw n p + qQ n p + 4) + (2 * (eLev n p 0 + 1) + (prec n p + 3) * (bB n p + 1) + 8) +
    (3 * GtC.Ks (qQ n p) (bF n p) + (GtC.pF (bF n p) + 3) * (bF n p + 1) + 8) +
    (41 * (tP n p 0).V0 + dimL n 0 + K₁ n p + K₂ n p + Kh n p + bF n p + 10)

/-- The sum of the static bounds, with the terminal block. -/
def eSum2 : ℕ := eSum n p + 2 ^ eTm n p

/-- The word-size parameter of the oracle bit with the terminal records. -/
@[irreducible] def eJ2 : ℕ := (eSum2 n p).size

/-- The word size of the oracle bit with the terminal records. -/
def wJ2 : ℕ := 5 * eJ2 n p + 4

theorem eJ2_eq : eJ2 n p = (eSum2 n p).size := by unfold eJ2; rfl

theorem eSum2_lt : eSum2 n p < 2 ^ eJ2 n p := by rw [eJ2_eq]; exact Nat.lt_size_self _

theorem wJ2_ranges : ∀ i < J n, (trF n p (wJ2 n p) (eJ2 n p) i).P1.Ranges := fun _ hi =>
  ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans ((MbQB_le n p hi _ _).trans
    (Nat.le_add_right _ _))) (eSum2_lt n p), rfl⟩

theorem wJ2_QB {i : ℕ} (hi : i < J n) :
    (trF n p (wJ2 n p) (eJ2 n p) i).QB < 2 ^ (wJ2 n p - 1) := by
  have h1 := lt_of_le_of_lt ((Nat.le_add_left _ _).trans ((MbQB_le n p hi (wJ2 n p) (eJ2 n p)).trans
    (Nat.le_add_right _ (2 ^ eTm n p)))) (eSum2_lt n p)
  have h2 : 2 ^ eJ2 n p ≤ 2 ^ (wJ2 n p - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold wJ2; omega)
  exact lt_of_lt_of_le h1 h2

theorem eTm_lt : eTm n p < eJ2 n p := by
  have h1 : 2 ^ eTm n p < 2 ^ eJ2 n p :=
    lt_of_le_of_lt (by unfold eSum2; omega) (eSum2_lt n p)
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1

theorem wJ2_big : 6 * Aw n p + K₁ n p + 9 < wJ2 n p - 1 := by
  have h0 := Nat.one_le_two_pow (n := eTm n p)
  have h1 : 2 ^ (6 * Aw n p + K₁ n p + 10) < 2 ^ eJ2 n p :=
    lt_of_le_of_lt (by unfold eSum2 eSum; omega) (eSum2_lt n p)
  have h2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h1
  unfold wJ2; omega

theorem wJ2_dec : 3 * Aw n p + 2 < wJ2 n p - 1 := by have := wJ2_big n p; omega

/-- **The word size meets the conditions of the terminal block.** -/
theorem wJ2_term : TermW n p (wJ2 n p) := by
  have h := eTm_lt n p
  have hw : eTm n p < wJ2 n p - 1 := by unfold wJ2; omega
  unfold eTm at hw
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem inOf_range2 (a : Fin (widthX n p) → ZMod 2) {i : ℕ} (hi : i < widthX n p) :
    InRange (wJ2 n p) (inOf n p a i) := by
  have h2 : (2 : ℤ) ≤ 2 ^ (wJ2 n p - 1) := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ (wJ2 n p - 1) := pow_le_pow_right₀ (by norm_num) (by unfold wJ2; omega)
    simpa using this
  rw [inOf, dite_eq_left hi]
  have := ZMod.val_lt (a ⟨i, hi⟩)
  have h0 : (0 : ℤ) ≤ ((a ⟨i, hi⟩).val : ℤ) := by positivity
  have h1 : ((a ⟨i, hi⟩).val : ℤ) ≤ 1 := by exact_mod_cast (by omega : (a ⟨i, hi⟩).val ≤ 1)
  constructor <;> linarith

/-! ### The circuit -/

/-- **One oracle bit with the terminal records as one Boolean circuit.** For every supplied
matrix within `2^{-800(n+p+1)}` of a unitary entrywise, the circuit generated from `oprog2` is well
formed, holds every word on every address, outputs the oracle bit on every address whose tag number
is out of range, whose tag has field `6` or `7`, or whose tag is of level `0`, and has at most
`2 + 6 W² size(program)` gates. -/
theorem oracle_bit_circuit2 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ2 n p ^ 2 * letsSize P := by
  intro P C
  have hok := oprog2_ok n p (wJ2 n p) (eJ2 n p) Uin
  have hW1 : 1 ≤ wJ2 n p := by unfold wJ2; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ2 n p) P (inOf n p a) (widthX n p) :=
    fun a => oprog2_lets n p (wJ2_ranges n p) (wJ2_dec n p) (fun i hi => wJ2_QB n p hi)
      (wJ2_big n p) (wJ2_term n p) Uin U hU a
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range2 n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, fun ha => ?_⟩, hlen⟩
  have hlen2 : 0 < (oprog2 n p (wJ2 n p) (eJ2 n p) Uin).length := by rw [oprog2_length]; omega
  have hlt : outPos2 n p (wJ2 n p) (eJ2 n p) <
      widthX n p + (oprog2 n p (wJ2 n p) (eJ2 n p) Uin).length := by
    rw [outPos2_eq n p (wJ2 n p) (eJ2 n p) Uin]; omega
  have h := (hspec a).2.1 _ hlt
  rwa [oprog2_val (wJ2_ranges n p) (wJ2_dec n p) (wJ2_term n p) Uin U hU a ha] at h


/-! ### The number of gates -/

/-- The size of `oprog` at any word sizes: at most `211155 N⁴ T⁵`. -/
theorem letsSize_oprog_le' (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    letsSize (oprog n p W E1 Uin) ≤ 211155 * (2 ^ n) ^ 4 * Tb n p ^ 5 := by
  obtain ⟨hn, hJ, hL, -, -, -, -, -, hT⟩ := Tb_facts n p
  set T := Tb n p with hTdef
  have hN1 : 1 ≤ (2 ^ n) := Nat.one_le_two_pow
  have hAw : Aw n p ≤ T ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  unfold oprog
  rw [letsSize_append, letsSize_append]
  have hD := letsSize_Dec n p W
  have hnD : nDec n p ≤ 2 * T ^ 2 := by
    have hL7 : L n p + 7 ≤ T := by
      have := L_le' n p; show L n p + 7 ≤ Tb n p; unfold Tb; omega
    have h1 : J n * LW n p ≤ T * T := Nat.mul_le_mul (by omega) (by unfold LW; omega)
    have h2 : T * T = T ^ 2 := by ring
    have h3 : 7 ≤ T ^ 2 := by nlinarith
    unfold nDec; omega
  have hD' : letsSize (Dec n p W) ≤ 8 * T ^ 5 := by
    have h1 : 3 * Aw n p + 8 ≤ 4 * T ^ 3 := by
      have : 8 ≤ T ^ 3 := by nlinarith
      omega
    calc _ ≤ nDec n p * (3 * Aw n p + 8) := hD
      _ ≤ 2 * T ^ 2 * (4 * T ^ 3) := Nat.mul_le_mul hnD h1
      _ = 8 * T ^ 5 := by ring
  have hB := letsSize_blocks n p W E1 (zsrcD n p) (fun i u => by simp [zsrcD, size])
    (J n) (bStart n p) (vtop n p Uin) fun u => by simp [vtop, size]
  have hB' : letsSize (blocks n p W E1 (zsrcD n p) (J n) (bStart n p) (vtop n p Uin)) ≤
      211000 * (2 ^ n) ^ 4 * T ^ 3 := by
    calc _ ≤ _ := hB
      _ ≤ ∑ _i ∈ Finset.range (J n), 211000 * (2 ^ n) ^ 4 * T ^ 2 :=
          Finset.sum_le_sum fun i hi => block_size_le n p _ _ (Finset.mem_range.1 hi)
      _ = J n * (211000 * (2 ^ n) ^ 4 * T ^ 2) := by simp
      _ ≤ T * (211000 * (2 ^ n) ^ 4 * T ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 211000 * (2 ^ n) ^ 4 * T ^ 3 := by ring
  have hO : letsSize (Out n p W E1 (oOf n p W E1) (bposF n p W E1)) ≤ 147 * (2 ^ n) * T ^ 2 :=
    letsSize_Out_le n p W E1 (oOf n p W E1) (bposF n p W E1)
  have N4 : (2 ^ n) ≤ (2 ^ n) ^ 4 := Nat.le_self_pow (by norm_num) (2 ^ n)
  have T25 : T ^ 2 ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have T35 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have g1 : T ^ 5 ≤ (2 ^ n) ^ 4 * T ^ 5 := Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hN1)
  have g2 : (2 ^ n) ^ 4 * T ^ 3 ≤ (2 ^ n) ^ 4 * T ^ 5 := Nat.mul_le_mul_left _ T35
  have g3 : (2 ^ n) * T ^ 2 ≤ (2 ^ n) ^ 4 * T ^ 5 := Nat.mul_le_mul N4 T25
  have e1 : 211000 * (2 ^ n) ^ 4 * T ^ 3 = 211000 * ((2 ^ n) ^ 4 * T ^ 3) := by ring
  have e2 : 147 * (2 ^ n) * T ^ 2 = 147 * ((2 ^ n) * T ^ 2) := by ring
  have e3 : 211155 * (2 ^ n) ^ 4 * T ^ 5 = 211155 * ((2 ^ n) ^ 4 * T ^ 5) := by ring
  omega

/-- The parameters of the terminal block are polynomial: `d < 256`, `q ≤ 3T + 3`, `b ≤ T + 5`,
`K_h ≤ q + 1`. -/
theorem term_params : dimL n 0 ≤ 255 ∧ qQ n p ≤ 3 * Tb n p + 3 ∧ bF n p ≤ Tb n p + 5 ∧
    Kh n p ≤ qQ n p + 1 := by
  obtain ⟨-, -, hD, -, -, hK1, -⟩ := params_le n p
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (ok n p).hd0'; show d₀ n ≤ 255; omega
  · unfold qQ; omega
  · unfold bF; omega
  · unfold Kh; exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- Polynomial facts for `T ≥ 2000`. -/
theorem poly_T {T : ℕ} (hT : 2000 ≤ T) :
    2070 * (43 * T) ≤ 45 * T ^ 2 ∧ (3 * T + 8) * (3 * T + 20) ≤ 10 * T ^ 2 ∧
      (3 * T + 10) * (9 * T + 16) ≤ 28 * T ^ 2 ∧ (3 * T + 23) * (3 * T + 35) ≤ 10 * T ^ 2 ∧
      75 * T + 377 ≤ T ^ 2 ∧ (T + 3) * (T + 1) ≤ 2 * T ^ 2 ∧ (2 * T + 25) * (T + 6) ≤ 3 * T ^ 2 ∧
      2000 * T ≤ T ^ 2 ∧ 2000 * T ^ 2 ≤ T ^ 3 ∧ 145 ≤ T ^ 3 ∧ 8 ≤ T ^ 2 ∧
      144 * T ^ 2 + 8 ≤ T ^ 5 := by
  have h2 : 2000 * T ≤ T ^ 2 := by nlinarith
  have h3 : 2000 * T ^ 2 ≤ T ^ 3 := by
    have : T ^ 3 = T ^ 2 * T := by ring
    rw [this]; nlinarith
  have h5 : T ^ 5 = T ^ 2 * T ^ 3 := by ring
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, h2, h3, by nlinarith, by nlinarith, ?_⟩
  rw [h5]; nlinarith

/-- The size of the terminal block: at most `144 T²`. -/
theorem letsSize_Term_le (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    letsSize ((tP n p W).Term (dR n p) (dT1 n p) (dT2 n p) (msrc0 n p W E1 Uin) (oT2 n p W E1)) ≤
      144 * Tb n p ^ 2 := by
  have h := TmC.TPar.letsSize_Term (tP n p W) (pr := dR n p) (p1 := dT1 n p) (p2 := dT2 n p)
    (o := oT2 n p W E1) (msrc0_size n p W E1 Uin) (dimR_pos (s n) (ok n p).hd0 0)
  obtain ⟨-, -, -, -, -, hK1, hK2, -, -, -, hbB, -⟩ := params_le n p
  obtain ⟨hd, hqQ, hbF, hKh⟩ := term_params n p
  have hT := Tb_ge n p
  set T := Tb n p with hTdef
  have e1 : (tP n p W).nPre = 25 + 8 * dimL n 0 := rfl
  have e2 : (tP n p W).S0 = 6 * dimL n 0 + 7 * (K₁ n p + K₂ n p + Kh n p + bF n p) + 40 := rfl
  have e3 : (tP n p W).bB = bB n p := rfl
  have e4 : (tP n p W).qQ = qQ n p := rfl
  have e5 : (tP n p W).bF = bF n p := rfl
  rw [e1, e2, e3, e4, e5] at h
  have a1 : (25 + 8 * dimL n 0 + 5) * (6 * dimL n 0 + 7 * (K₁ n p + K₂ n p + Kh n p + bF n p) + 40) ≤
      2070 * (43 * T) := Nat.mul_le_mul (by omega) (by omega)
  have a2 : (3 * bB n p + 8) * (3 * bB n p + 20) ≤ (3 * T + 8) * (3 * T + 20) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a3 : (qQ n p + 7) * (3 * qQ n p + 7) ≤ (3 * T + 10) * (9 * T + 16) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a4 : (3 * bF n p + 8) * (3 * bF n p + 20) ≤ (3 * T + 23) * (3 * T + 35) :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨b1, b2, b3, b4, b5, -⟩ := poly_T hT
  omega

/-- **The size of the program with the terminal records**: at most `211156 N⁴ T⁵`. -/
theorem letsSize_oprog2_le (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    letsSize (oprog2 n p W E1 Uin) ≤ 211156 * (2 ^ n) ^ 4 * Tb n p ^ 5 := by
  have h1 := letsSize_oprog_le' n p W E1 Uin
  have h2 := letsSize_Term_le n p W E1 Uin
  have h3 : letsSize [finE n p W E1] = 8 := by simp [letsSize, finE, size]
  unfold oprog2
  rw [letsSize_append, letsSize_append, h3]
  have hT := Tb_ge n p
  have hN1 : 1 ≤ (2 ^ n) ^ 4 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have h4 : 144 * Tb n p ^ 2 + 8 ≤ Tb n p ^ 5 := (poly_T hT).2.2.2.2.2.2.2.2.2.2.2
  have h5 : Tb n p ^ 5 ≤ (2 ^ n) ^ 4 * Tb n p ^ 5 := Nat.le_mul_of_pos_left _ hN1
  have e : 211156 * (2 ^ n) ^ 4 * Tb n p ^ 5 =
      211155 * (2 ^ n) ^ 4 * Tb n p ^ 5 + (2 ^ n) ^ 4 * Tb n p ^ 5 := by ring
  omega

/-- The sum of the word-size conditions of the terminal block is at most `90 T³`. -/
theorem eTm_le : eTm n p ≤ 90 * Tb n p ^ 3 := by
  obtain ⟨-, -, -, -, -, hK1, hK2, -, -, hprec, hbB, -⟩ := params_le n p
  obtain ⟨hd, hqQ, hbF, hKh⟩ := term_params n p
  have hT := Tb_ge n p
  have hAw : Aw n p ≤ Tb n p ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  have hE : eLev n p 0 ≤ 7 * Tb n p := eLev_le n p (Nat.zero_le _)
  set T := Tb n p with hTdef
  have a1 : (prec n p + 3) * (bB n p + 1) ≤ (T + 3) * (T + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a2 : (GtC.pF (bF n p) + 3) * (bF n p + 1) ≤ (2 * T + 25) * (T + 6) :=
    Nat.mul_le_mul (by unfold GtC.pF; omega) (by omega)
  obtain ⟨-, -, -, -, -, b1, b2, hT2, hT3, -⟩ := poly_T hT
  have eV : (tP n p 0).V0 = 2 * Aw n p + 2 * eLev n p 0 + 2 * qQ n p +
      (2 * K₁ n p + K₂ n p + qQ n p) + bB n p + bF n p + K₁ n p + K₂ n p + Kh n p + 10 := rfl
  have eK : GtC.Ks (qQ n p) (bF n p) = qQ n p + (2 * bF n p + 10) + 2 := rfl
  unfold eTm
  rw [eV, eK]
  omega

/-- **The word size with the terminal records is at most `451 T³`.** -/
theorem wJ2_le : wJ2 n p ≤ 451 * Tb n p ^ 3 := by
  have h1 := eTm_le n p
  have hw := wJ_le n p
  have heJ : eJ n p ≤ 8 * Tb n p ^ 3 := by unfold wJ at hw; omega
  have he : eSum n p < 2 ^ (90 * Tb n p ^ 3) :=
    lt_of_lt_of_le (eSum_lt n p) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ eTm n p ≤ 2 ^ (90 * Tb n p ^ 3) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : eSum2 n p < 2 ^ (90 * Tb n p ^ 3 + 1) := by
    unfold eSum2; rw [pow_succ]; omega
  have hsz : eJ2 n p ≤ 90 * Tb n p ^ 3 + 1 := by rw [eJ2_eq]; exact Nat.size_le.2 h3
  have hT : 9 ≤ Tb n p ^ 3 := by have := (poly_T (Tb_ge n p)).2.2.2.2.2.2.2.2.2.1; omega
  unfold wJ2; omega

/-- **The number of gates of one oracle bit with the terminal records**: at most
`2^{38} N⁴ T^{11}`, `N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem oracle_bit_gates2 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    2 + 6 * wJ2 n p ^ 2 * letsSize (oprog2 n p (wJ2 n p) (eJ2 n p) Uin) ≤
      2 ^ 38 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  have hW := wJ2_le n p
  have hS := letsSize_oprog2_le n p (wJ2 n p) (eJ2 n p) Uin
  set T := Tb n p
  have hN1 : 1 ≤ (2 ^ n) := Nat.one_le_two_pow
  have hT1 : 1 ≤ T := by have := Tb_ge n p; omega
  have hW2 : wJ2 n p ^ 2 ≤ (451 * T ^ 3) ^ 2 := Nat.pow_le_pow_left hW 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hW2) hS
  have e : 6 * (451 * T ^ 3) ^ 2 * (211156 * (2 ^ n) ^ 4 * T ^ 5) =
      257696049336 * ((2 ^ n) ^ 4 * T ^ 11) := by ring
  have e2 : 2 ^ 38 * (2 ^ n) ^ 4 * T ^ 11 = 274877906944 * ((2 ^ n) ^ 4 * T ^ 11) := by
    norm_num; ring
  have h1 : 1 ≤ (2 ^ n) ^ 4 * T ^ 11 := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- **The input wires carry the address bits** (at any word size `W`): wire `u W + j` holds bit
`u` of the address for `j = 0` and `0` otherwise. -/
theorem inBits_inOf_W (W : ℕ) (a : Fin (widthX n p) → ZMod 2) {u j : ℕ} (hu : u < widthX n p)
    (hj : j < W) :
    inBits W (widthX n p) (inOf n p a) (u * W + j) = if j = 0 then a ⟨u, hu⟩ else 0 := by
  have hW : 0 < W := by omega
  have hlt : u * W + j < widthX n p * W := by
    have : (u + 1) * W ≤ widthX n p * W := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, one_mul] at this; omega
  have e1 : (u * W + j) / W = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, zero_add]
  have e2 : (u * W + j) % W = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hv := ZMod.val_lt (a ⟨u, hu⟩)
  have hpow : (a ⟨u, hu⟩).val < 2 ^ W :=
    lt_of_lt_of_le hv (by
      have : 2 ^ 1 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this)
  unfold inBits
  rw [ite_eq_left hlt, e1, e2]
  simp only [inOf, dite_eq_left hu]
  have e3 : ((((a ⟨u, hu⟩).val : ℤ) % 2 ^ W).toNat) = (a ⟨u, hu⟩).val := by
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hpow)]; omega
  rw [e3]
  split_ifs with h
  · subst h
    simp only [pow_zero, Nat.div_one]
    rw [Nat.mod_eq_of_lt hv, ZMod.natCast_zmod_val]
  · have : (a ⟨u, hu⟩).val / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hv (by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this))
    rw [this]; rfl

/-- **One oracle bit from a raw address, at every depth: the acceptance statement for the
padding, the permutation tags and the tags of level `0` (the terminal records).** For every input
matrix `U_in` within `2^{-800(n+p+1)}` of a unitary (entrywise) there is one generated Boolean
circuit (`wcirc` of `oprog2`, its input wires carrying the address bits, `inBits_inOf_W`) which is
well formed, holds every word on every address, outputs `oracleBitX U_in a` on every address whose
tag number is out of range (padding), whose tag has field `6` or `7` (at any level), or whose tag
is of level `0`, and has at most `2^{38} N⁴ T^{11}` gates, `N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem oracle_bit_circuit_term (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog2 n p (wJ2 n p) (eJ2 n p) Uin
    let C := wcirc (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ2 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ2 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 →
          Holds (run (inBits (wJ2 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ2 n p) C)
            (wout (wJ2 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos2 n p (wJ2 n p) (eJ2 n p))))
            (wJ2 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 38 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit2 n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates2 n p Uin)⟩

end Prm

end LinearQuerySynthesis
