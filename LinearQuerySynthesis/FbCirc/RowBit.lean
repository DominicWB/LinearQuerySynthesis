/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.RowOracle

/-!
# One oracle bit with the terminal and row records as one Boolean circuit

The word sizes `E₃ = size(E₂-sum + 2^{e_R})` (`Prm.eJ3`, with `e_R` the sum of the word-size
conditions of the level blocks, `Prm.eRw`) and `W₃ = 5E₃ + 4` (`Prm.wJ3`) depend on `n` and `p`
only.

* `oprog3_lets`: on **every** address all words of `Prm.oprog3` are in range;
* **`oracle_bit_circuit3`**: for every supplied matrix within `2^{-800(n+p+1)}` of a unitary
  (entrywise), the straight-line Boolean circuit generated from `Prm.oprog3` is well formed, holds
  every program word on every address, and outputs the oracle bit `oracleBitX U_in a` on every
  address whose tag number is out of range (padding), whose tag has field `6` or `7` (any level),
  whose tag is of level `0`, or whose tag is a row tag (field `2` or `3`) of any level.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The range condition -/

/-- The size of the final word. -/
theorem size_fin3E (W E1 : ℕ) : (fin3E n p W E1).size ≤ 2 * J n + 8 := by
  have hs := FqC.size_sumE_range (n := J n) (c := 0) (f := fun i => var (selP n p W E1 i))
    (fun i _ => by simp [size])
  simp only [fin3E, xE, size]
  omega

/-- **All words of `oprog3` are in range, on every address.** -/
theorem oprog3_lets {W E1 : ℕ} (hR : ∀ i < J n, (trF n p W E1 i).P1.Ranges)
    (hW : 3 * Aw n p + 2 < W - 1) (hQB : ∀ i < J n, (trF n p W E1 i).QB < 2 ^ (W - 1))
    (hbig : 6 * Aw n p + K₁ n p + 9 < W - 1) (hWT : TermW n p W) (hWR : RowW n p W)
    (hJA : (aR n p + 1) * (2 * J n + 10) < W - 1)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1)))
    (a : Fin (widthX n p) → ZMod 2) :
    LetsIn W (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) := by
  have h2 := oprog2_lets n p hR hW hQB hbig hWT Uin U hU a
  set G := letsEval (oprog3 n p W E1 Uin) (inOf n p a) (widthX n p) with hG
  set G23 := letsEval (oprog2 n p W E1 Uin ++ rowsP n p W E1 (oR3 n p W E1) (J n)) (inOf n p a)
    (widthX n p) with hG23
  have hlen : widthX n p + (oprog2 n p W E1 Uin ++ rowsP n p W E1 (oR3 n p W E1) (J n)).length =
      oR3 n p W E1 + oLv n p (J n) := by
    rw [List.length_append, rowsP_length, oR3_eq n p W E1 Uin]; omega
  have hagR : ∀ u < oR3 n p W E1 + oLv n p (J n), G u = G23 u := fun u hu => by
    rw [hG, hG23]
    unfold oprog3
    rw [letsEval_append, letsEval_lt _ _ _ (by omega)]
  -- the level blocks
  have hRows : ∀ j ≤ J n, ∀ ex ∈ rowsP n p W E1 (oR3 n p W E1) j, ex.AllIn W G := by
    intro j
    induction j with
    | zero => intro _ ex h; simp [rowsP] at h
    | succ j ih =>
      intro hj ex h
      simp only [rowsP, List.mem_append] at h
      rcases h with h | h
      · exact ih (by omega) ex h
      · exact (lvIn3 n p hR hW hWR Uin U hU a (i := j) (by omega)).allIn ex h
  -- the final word
  have hfin : (fin3E n p W E1).AllIn W G := by
    have hA := aR_ge n p
    have hKa : K₁ n p + K₂ n p + Kh n p + bF n p + 1 ≤ 2 ^ aR n p :=
      lt_of_le_of_lt hA.2.2 Nat.lt_two_pow_self
    have e2 : 2 ^ (aR n p + 1) = 2 * 2 ^ aR n p := by rw [pow_succ]; ring
    have hsel : ∀ i < J n, (G (selP n p W E1 i)).natAbs ≤ 2 ^ (aR n p + 1) := fun i hi => by
      have := (lvIn3 n p hR hW hWR Uin U hU a hi).sel_bd
      rw [← hG] at this
      show (G (oR3 n p W E1 + oLv n p i + (nLv n p i - 1))).natAbs ≤ _
      omega
    have ho : (G (outPos2 n p W E1)).natAbs ≤ 2 ^ (aR n p + 1) := by
      have h01 := out2_01 n p W E1 Uin a
      rw [hG, G3_eq n p W E1 Uin a (by unfold oR3; omega)]
      have : 1 ≤ 2 ^ (aR n p + 1) := Nat.one_le_two_pow
      rcases h01 with h | h <;> rw [h] <;> simp
      omega
    have h2c : ((2 : ℤ)).natAbs ≤ 2 ^ (aR n p + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (aR n p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hx : (xE n p W E1).CBd (fun u => (G u).natAbs) (aR n p + 1) := by
      refine ⟨ho, CBd_sumE fun e he => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      exact hsel i (List.mem_range.1 hi)
    refine allIn_crude (by omega) ⟨hx, h2c, hx⟩ ?_
    have := size_fin3E n p W E1
    have : (aR n p + 1) * ((fin3E n p W E1).size + 1) ≤ (aR n p + 1) * (2 * J n + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  unfold oprog3
  rw [LetsIn_append, LetsIn_append]
  refine ⟨⟨h2, ?_⟩, ?_⟩
  · rw [← oR3_eq n p W E1 Uin]
    apply LetsIn_of_fix _ _ _ _ (rowsP_ok n p W E1 le_rfl (J n) le_rfl)
    intro j hj
    have hv := rowsP_ok n p W E1 le_rfl (J n) le_rfl j hj
    have hjl : j < oLv n p (J n) := by rwa [rowsP_length] at hj
    refine allIn_congr hv (fun u hu => ?_) (hRows _ le_rfl _ (List.getElem_mem hj))
    rw [hagR u (by omega), hG23, letsEval_append, ← oR3_eq n p W E1 Uin]
  · rw [List.length_append, rowsP_length, ← Nat.add_assoc, ← oR3_eq n p W E1 Uin]
    refine ⟨?_, trivial⟩
    have hok := oprog3_ok n p W E1 Uin
    have hl := oprog3_length n p W E1 Uin
    have hv := hok ((oprog2 n p W E1 Uin).length + oLv n p (J n)) (by omega)
    have e : (oprog3 n p W E1 Uin)[(oprog2 n p W E1 Uin).length + oLv n p (J n)]'(by omega) =
        fin3E n p W E1 := by
      unfold oprog3
      rw [List.getElem_append_right (by rw [List.length_append, rowsP_length])]
      simp [rowsP_length]
    rw [e, ← Nat.add_assoc, ← oR3_eq n p W E1 Uin] at hv
    exact allIn_congr hv (fun u hu => hagR u hu) hfin

/-! ### The word sizes -/

/-- The sum of the word-size conditions of the level blocks. -/
def eRw : ℕ :=
  (2 * aQ n p + Nat.clog 2 (P n p) + 4) + 25 * (aQ n p + Nat.clog 2 (P n p)) +
    (3 * GtC.Ks (qQ n p) (bF n p) + (GtC.pF (bF n p) + 3) * (bF n p + 1) + 8) +
    tR n p * (11 * L n p + 26) + (aR n p + 1) * (2 * J n + 10)

/-- The sum of the static bounds, with the terminal block and the level blocks. -/
def eSum3 : ℕ := eSum2 n p + 2 ^ eRw n p

/-- The word-size parameter of the oracle bit with the terminal and row records. -/
@[irreducible] def eJ3 : ℕ := (eSum3 n p).size

/-- The word size of the oracle bit with the terminal and row records. -/
def wJ3 : ℕ := 5 * eJ3 n p + 4

theorem eJ3_eq : eJ3 n p = (eSum3 n p).size := by unfold eJ3; rfl

theorem eSum3_lt : eSum3 n p < 2 ^ eJ3 n p := by rw [eJ3_eq]; exact Nat.lt_size_self _

theorem eSum_le3 : eSum n p ≤ eSum3 n p := by
  unfold eSum3 eSum2; exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

theorem wJ3_ranges : ∀ i < J n, (trF n p (wJ3 n p) (eJ3 n p) i).P1.Ranges := fun _ hi =>
  ⟨lt_of_le_of_lt ((Nat.le_add_right _ _).trans ((MbQB_le n p hi _ _).trans (eSum_le3 n p)))
    (eSum3_lt n p), rfl⟩

theorem wJ3_QB {i : ℕ} (hi : i < J n) :
    (trF n p (wJ3 n p) (eJ3 n p) i).QB < 2 ^ (wJ3 n p - 1) := by
  have h1 := lt_of_le_of_lt ((Nat.le_add_left _ _).trans ((MbQB_le n p hi (wJ3 n p) (eJ3 n p)).trans
    (eSum_le3 n p))) (eSum3_lt n p)
  have h2 : 2 ^ eJ3 n p ≤ 2 ^ (wJ3 n p - 1) :=
    Nat.pow_le_pow_right (by norm_num) (by unfold wJ3; omega)
  exact lt_of_lt_of_le h1 h2

theorem lt_eJ3 {x : ℕ} (h : 2 ^ x ≤ eSum3 n p) : x < eJ3 n p :=
  (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h (eSum3_lt n p))

theorem eTm_lt3 : eTm n p < eJ3 n p :=
  lt_eJ3 n p (by unfold eSum3 eSum2; exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

theorem eRw_lt : eRw n p < eJ3 n p := lt_eJ3 n p (by unfold eSum3; exact Nat.le_add_left _ _)

theorem wJ3_big : 6 * Aw n p + K₁ n p + 9 < wJ3 n p - 1 := by
  have h := lt_eJ3 n p (x := 6 * Aw n p + K₁ n p + 10)
    (by have := eSum_le3 n p; unfold eSum at this; omega)
  unfold wJ3; omega

theorem wJ3_dec : 3 * Aw n p + 2 < wJ3 n p - 1 := by have := wJ3_big n p; omega

/-- **The word size meets the conditions of the terminal block.** -/
theorem wJ3_term : TermW n p (wJ3 n p) := by
  have h := eTm_lt3 n p
  have hw : eTm n p < wJ3 n p - 1 := by unfold wJ3; omega
  unfold eTm at hw
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The word size meets the conditions of the level blocks.** -/
theorem wJ3_row : RowW n p (wJ3 n p) ∧ (aR n p + 1) * (2 * J n + 10) < wJ3 n p - 1 := by
  have h := eRw_lt n p
  have hw : eRw n p < wJ3 n p - 1 := by unfold wJ3; omega
  unfold eRw at hw
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩

theorem inOf_range3 (a : Fin (widthX n p) → ZMod 2) {i : ℕ} (hi : i < widthX n p) :
    InRange (wJ3 n p) (inOf n p a i) := by
  have h2 : (2 : ℤ) ≤ 2 ^ (wJ3 n p - 1) := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ (wJ3 n p - 1) := pow_le_pow_right₀ (by norm_num) (by unfold wJ3; omega)
    simpa using this
  rw [inOf, dite_eq_left hi]
  have := ZMod.val_lt (a ⟨i, hi⟩)
  have h0 : (0 : ℤ) ≤ ((a ⟨i, hi⟩).val : ℤ) := by positivity
  have h1 : ((a ⟨i, hi⟩).val : ℤ) ≤ 1 := by exact_mod_cast (by omega : (a ⟨i, hi⟩).val ≤ 1)
  constructor <;> linarith

/-! ### The circuit -/

/-- **One oracle bit with the terminal and row records as one Boolean circuit.** For every
supplied matrix within `2^{-800(n+p+1)}` of a unitary entrywise, the circuit generated from
`oprog3` is well formed, holds every word on every address, outputs the oracle bit on every address
whose tag number is out of range, whose tag has field `6` or `7`, whose tag is of level `0`, or
whose tag is a row tag (field `2` or `3`) of any level, and has at most `2 + 6 W² size(program)`
gates. -/
theorem oracle_bit_circuit3 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog3 n p (wJ3 n p) (eJ3 n p) Uin
    let C := wcirc (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ3 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ3 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3 →
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos3 n p (wJ3 n p) (eJ3 n p))))
            (wJ3 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 + 6 * wJ3 n p ^ 2 * letsSize P := by
  intro P C
  have hok := oprog3_ok n p (wJ3 n p) (eJ3 n p) Uin
  have hW1 : 1 ≤ wJ3 n p := by unfold wJ3; omega
  have hlets : ∀ a : Fin (widthX n p) → ZMod 2, LetsIn (wJ3 n p) P (inOf n p a) (widthX n p) :=
    fun a => oprog3_lets n p (wJ3_ranges n p) (wJ3_dec n p) (fun i hi => wJ3_QB n p hi)
      (wJ3_big n p) (wJ3_term n p) (wJ3_row n p).1 (wJ3_row n p).2 Uin U hU a
  have hspec := fun a => letCirc_spec hW1 hok (inOf n p a) (fun i hi => inOf_range3 n p a hi)
    (hlets a)
  obtain ⟨hwf, -, hlen⟩ := hspec fun _ => 0
  refine ⟨hwf, fun a => ⟨(hspec a).2.1, fun ha => ?_⟩, hlen⟩
  have hlt : outPos3 n p (wJ3 n p) (eJ3 n p) <
      widthX n p + (oprog3 n p (wJ3 n p) (eJ3 n p) Uin).length := by
    rw [outPos3_eq n p (wJ3 n p) (eJ3 n p) Uin]
    have : 0 < (oprog3 n p (wJ3 n p) (eJ3 n p) Uin).length := by rw [oprog3_length]; omega
    omega
  have h := (hspec a).2.1 _ hlt
  rwa [oprog3_val n p (wJ3_ranges n p) (wJ3_dec n p) (wJ3_term n p) (wJ3_row n p).1 Uin U hU a ha]
    at h

/-! ### The number of gates -/

/-- The parameters of the level blocks are polynomial in `T = 2000(n+p+1)`. -/
theorem row_params : aQ n p ≤ 3 * Tb n p ∧ Nat.clog 2 (P n p) ≤ Tb n p ∧
    aR n p ≤ Tb n p ^ 3 + 6 * Tb n p + 9 ∧ K₁ n p + K₂ n p + Kh n p + bF n p ≤ 6 * Tb n p + 9 := by
  obtain ⟨-, -, -, -, hKM, hK1, hK2, hP, -⟩ := params_le n p
  obtain ⟨-, hqQ, hbF, hKh⟩ := term_params n p
  have hAw : Aw n p ≤ Tb n p ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  have hc : Nat.clog 2 (P n p) ≤ (P n p).size := Nat.clog_le_of_le_pow (Nat.lt_size_self _).le
  refine ⟨by unfold aQ; omega, by omega, by unfold aR; omega, by omega⟩

/-- The sum of the word-size conditions of the level blocks is at most `27 T⁴`. -/
theorem eRw_le : eRw n p ≤ 27 * Tb n p ^ 4 := by
  obtain ⟨haQ, hcP, haR, hKs⟩ := row_params n p
  obtain ⟨-, hJ, hL, -, -, -, -, -, hT⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, hKh⟩ := term_params n p
  set T := Tb n p
  have a1 : (GtC.pF (bF n p) + 3) * (bF n p + 1) ≤ (2 * T + 25) * (T + 6) :=
    Nat.mul_le_mul (by unfold GtC.pF; omega) (by omega)
  have eK : GtC.Ks (qQ n p) (bF n p) = qQ n p + (2 * bF n p + 10) + 2 := rfl
  have a2 : tR n p * (11 * L n p + 26) ≤ (2 * T ^ 3 + 12 * T + 20) * (11 * T + 26) :=
    Nat.mul_le_mul (by unfold tR; omega) (by omega)
  have a3 : (aR n p + 1) * (2 * J n + 10) ≤ (T ^ 3 + 6 * T + 10) * (2 * T + 10) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hT2 : 2000 * T ≤ T ^ 2 := by nlinarith
  have hT3 : 2000 * T ^ 2 ≤ T ^ 3 := by
    have : T ^ 3 = T ^ 2 * T := by ring
    rw [this]; nlinarith
  have hT4 : 2000 * T ^ 3 ≤ T ^ 4 := by
    have : T ^ 4 = T ^ 3 * T := by ring
    rw [this]; nlinarith
  have b1 : (2 * T ^ 3 + 12 * T + 20) * (11 * T + 26) ≤ 23 * T ^ 4 := by nlinarith
  have b2 : (T ^ 3 + 6 * T + 10) * (2 * T + 10) ≤ 3 * T ^ 4 := by nlinarith
  have b3 : (2 * T + 25) * (T + 6) ≤ 3 * T ^ 2 := by nlinarith
  unfold eRw
  rw [eK]
  nlinarith

/-- **The word size with the terminal and row records is at most `136 T⁴`.** -/
theorem wJ3_le : wJ3 n p ≤ 136 * Tb n p ^ 4 := by
  have h1 := eRw_le n p
  have hw := wJ2_le n p
  have hT := Tb_ge n p
  set T := Tb n p
  have heJ : eJ2 n p ≤ 91 * T ^ 3 := by unfold wJ2 at hw; omega
  have hT4 : 91 * T ^ 3 ≤ 27 * T ^ 4 := by
    have : T ^ 4 = T ^ 3 * T := by ring
    rw [this]; nlinarith
  have he : eSum2 n p < 2 ^ (27 * T ^ 4) :=
    lt_of_lt_of_le (eSum2_lt n p) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ eRw n p ≤ 2 ^ (27 * T ^ 4) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : eSum3 n p < 2 ^ (27 * T ^ 4 + 1) := by
    unfold eSum3; rw [pow_succ]; omega
  have hsz : eJ3 n p ≤ 27 * T ^ 4 + 1 := by rw [eJ3_eq]; exact Nat.size_le.2 h3
  have h9 : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) T
  unfold wJ3; omega

theorem poly_nQ {L s N T : ℕ} (hL : L + 1 ≤ T) (hs : s ≤ N) (hN : 1 ≤ N) (hT : 2000 ≤ T) :
    L + 2 + L * (7 * L + s * (L + 4) + 3) + s + 1 ≤ 13 * N * T ^ 2 := by
  have x1 : s * (L + 4) ≤ N * (T + 4) := Nat.mul_le_mul hs (by omega)
  have x2 : 7 * L + s * (L + 4) + 3 ≤ 12 * (N * T) := by nlinarith
  have x3 : L * (7 * L + s * (L + 4) + 3) ≤ T * (12 * (N * T)) := Nat.mul_le_mul (by omega) x2
  have y1 : T ^ 2 ≤ N * T ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
  have y2 : 2000 * T ≤ T ^ 2 := by nlinarith
  have y3 : N * 2000 ≤ N * T ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have e : 13 * N * T ^ 2 = T * (12 * (N * T)) + N * T ^ 2 := by ring
  omega

theorem poly_c3 {L s N T : ℕ} (hL : L + 1 ≤ T) (hs : s ≤ N) (hN : 1 ≤ N) (hT : 2000 ≤ T) :
    5 * L + 3 * s + 24 ≤ 9 * N * T := by nlinarith

theorem poly_d1 {L s k N T : ℕ} (hL : L + 1 ≤ T) (hks : k + s ≤ N) (hN : 1 ≤ N) (hT : 2000 ≤ T) :
    26 + L + 4 * (k + s + L) ≤ 10 * N * T := by nlinarith

theorem poly_d2 {L s k N T : ℕ} (hL : L + 1 ≤ T) (hks : k + s ≤ N) (hN : 1 ≤ N) (hT : 2000 ≤ T) :
    11 * L + 3 * (k + s + L) + s + 30 ≤ 20 * N * T := by nlinarith

theorem poly_row {N T : ℕ} (hN : 1 ≤ N) (hT : 2000 ≤ T) :
    200 * (N ^ 2 * T ^ 2) + 300 * T ^ 2 + 39 ≤ N ^ 2 * T ^ 3 := by
  have h1 : T ^ 2 ≤ N ^ 2 * T ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  have h2 : 2000 * T ^ 2 ≤ T ^ 3 := by
    have : T ^ 3 = T ^ 2 * T := by ring
    rw [this]; nlinarith
  have h3 : 1 ≤ T ^ 2 := Nat.one_le_pow _ _ (by omega)
  have h4 : 2000 * (N ^ 2 * T ^ 2) ≤ N ^ 2 * T ^ 3 := by
    have : N ^ 2 * T ^ 3 = N ^ 2 * T ^ 2 * T := by ring
    rw [this]; nlinarith
  omega

/-- The size of a level block: at most `119 N² T³`. -/
theorem letsSize_lvB_le (W E1 : ℕ) {i : ℕ} (hi : i < J n) (o : ℕ) :
    letsSize (lvB n p W E1 i o) ≤ 119 * (2 ^ n) ^ 2 * Tb n p ^ 3 := by
  obtain ⟨-, -, -, hKs⟩ := row_params n p
  obtain ⟨-, hJ, hL, -, -, -, -, -, hT⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, hKh⟩ := term_params n p
  have hs := s_le_N n hi
  have hk := dimL_le_top n (c := i + 1) (by omega)
  have hks : dimL n i + s n (i + 1) = dimL n (i + 1) := rfl
  set T := Tb n p
  set N := 2 ^ n with hN
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  unfold lvB
  rw [letsSize_append, letsSize_append]
  have hD := (qP n p W i).letsSize_Dec (dL n p i 6) o
  have hR := (rP n p W i).letsSize_Row (dL n p i 2) o (o + (qP n p W i).oFin)
    (o + (qP n p W i).oFin + s n (i + 1)) (o + oRw n p i)
  have hsel : letsSize [selE n p W E1 i (o + oRw n p i)] = 39 := by
    simp [letsSize, selE, eqW, geZ, size]
  -- the decoder
  have eQ : (qP n p W i).nQ = L n p + 2 + L n p * (7 * L n p + s n (i + 1) * (L n p + 4) + 3) +
      s n (i + 1) + 1 := by
    simp only [FqC.QPar.nQ, FqC.QPar.nR_eq]; rfl
  have eL : (qP n p W i).L = L n p := rfl
  have es : (qP n p W i).s = s n (i + 1) := rfl
  rw [eQ, eL, es] at hD
  have c2 := poly_nQ (L := L n p) (s := s n (i + 1)) hL hs hN1 hT
  have c3 := poly_c3 (L := L n p) (s := s n (i + 1)) hL hs hN1 hT
  have hD' : letsSize ((qP n p W i).Dec (dL n p i 6) o) ≤ 117 * (N ^ 2 * T ^ 3) := by
    calc _ ≤ _ := hD
      _ ≤ (13 * N * T ^ 2) * (9 * N * T) := Nat.mul_le_mul c2 c3
      _ = 117 * (N ^ 2 * T ^ 3) := by ring
  -- the row-word block
  have eP : (rP n p W i).nPre = 26 + L n p + 4 * (dimL n i + s n (i + 1) + L n p) := by
    simp only [RwC.RPar.nPre, RwC.RPar.oD, RwC.RPar.oC, RwC.RPar.oB, RwC.RPar.nA, RwC.RPar.X]
    show 15 + L n p + 2 * (dimL n i + s n (i + 1) + L n p + 1) +
      2 * (dimL n i + s n (i + 1) + L n p) + 9 = _
    ring
  have eX : (rP n p W i).X = dimL n i + s n (i + 1) + L n p := rfl
  have eL' : (rP n p W i).L = L n p := rfl
  have es' : (rP n p W i).s = s n (i + 1) := rfl
  have eq' : (rP n p W i).qQ = qQ n p := rfl
  have eb' : (rP n p W i).bF = bF n p := rfl
  have eK' : (rP n p W i).K₁ + (rP n p W i).K₂ + (rP n p W i).Kh + (rP n p W i).bF =
      K₁ n p + K₂ n p + Kh n p + bF n p := rfl
  rw [eP, eX, eL', es', eq', eK', eb'] at hR
  have hks' : dimL n i + s n (i + 1) ≤ N := by rw [hks]; exact hk
  have d1 := poly_d1 (L := L n p) (s := s n (i + 1)) (k := dimL n i) hL hks' hN1 hT
  have d2 := poly_d2 (L := L n p) (s := s n (i + 1)) (k := dimL n i) hL hks' hN1 hT
  have d3 : (qQ n p + 7) * (3 * qQ n p + 7) ≤ (3 * T + 10) * (9 * T + 16) :=
    Nat.mul_le_mul (by omega) (by omega)
  have d4 : (3 * bF n p + 8) * (3 * bF n p + 20) ≤ (3 * T + 23) * (3 * T + 35) :=
    Nat.mul_le_mul (by omega) (by omega)
  obtain ⟨-, -, b2, b3, b4, b5, -⟩ := poly_T hT
  have d5 : (26 + L n p + 4 * (dimL n i + s n (i + 1) + L n p)) *
      (11 * L n p + 3 * (dimL n i + s n (i + 1) + L n p) + s n (i + 1) + 30) ≤
      200 * (N ^ 2 * T ^ 2) := by
    calc _ ≤ (10 * N * T) * (20 * N * T) := Nat.mul_le_mul d1 d2
      _ = 200 * (N ^ 2 * T ^ 2) := by ring
  have hT2 : 2000 * T ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hT
  have hpr := poly_row hN1 hT
  rw [show 119 * (2 ^ n) ^ 2 * Tb n p ^ 3 = 119 * (N ^ 2 * T ^ 3) by ring]
  omega

/-- The size of the level blocks below `j ≤ J`: at most `j · 119 N² T³`. -/
theorem letsSize_rowsP_le (W E1 o : ℕ) :
    ∀ j ≤ J n, letsSize (rowsP n p W E1 o j) ≤ j * (119 * (2 ^ n) ^ 2 * Tb n p ^ 3)
  | 0, _ => by simp [rowsP, letsSize]
  | j + 1, hj => by
    simp only [rowsP]
    rw [letsSize_append]
    have h1 := letsSize_rowsP_le W E1 o j (by omega)
    have h2 := letsSize_lvB_le n p W E1 (i := j) (by omega) (o + oLv n p j)
    rw [Nat.add_mul, one_mul]
    omega

/-- **The size of the program with the terminal and row records**: at most `211157 N⁴ T⁵`. -/
theorem letsSize_oprog3_le (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    letsSize (oprog3 n p W E1 Uin) ≤ 211157 * (2 ^ n) ^ 4 * Tb n p ^ 5 := by
  have h1 := letsSize_oprog2_le n p W E1 Uin
  have h2 := letsSize_rowsP_le n p W E1 (oR3 n p W E1) (J n) le_rfl
  have h3 : letsSize [fin3E n p W E1] ≤ 2 * J n + 8 := by
    simp only [letsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact size_fin3E n p W E1
  obtain ⟨-, hJ, -, -, -, -, -, -, hT⟩ := Tb_facts n p
  set T := Tb n p
  set N := 2 ^ n
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  unfold oprog3
  rw [letsSize_append, letsSize_append]
  have a1 : J n * (119 * N ^ 2 * T ^ 3) ≤ 119 * N ^ 2 * T ^ 4 := by
    calc J n * (119 * N ^ 2 * T ^ 3) ≤ T * (119 * N ^ 2 * T ^ 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 119 * N ^ 2 * T ^ 4 := by ring
  have a2 : 119 * N ^ 2 * T ^ 4 + 2 * J n + 8 ≤ N ^ 4 * T ^ 5 := by
    have e1 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
    have e2 : 120 * T ^ 4 ≤ T ^ 5 := by
      have : T ^ 5 = T ^ 4 * T := by ring
      rw [this]; nlinarith [Nat.one_le_pow 4 T (by omega)]
    have e3 : 119 * N ^ 2 * T ^ 4 + 2 * J n + 8 ≤ 120 * (N ^ 4 * T ^ 4) := by
      have f1 : N ^ 2 * T ^ 4 ≤ N ^ 4 * T ^ 4 := Nat.mul_le_mul_right _ e1
      have f2 : T ^ 4 ≤ N ^ 4 * T ^ 4 := Nat.le_mul_of_pos_left _ (by positivity)
      have f3 : 3 * T ≤ T ^ 4 := by
        have : T ^ 4 = T * T ^ 3 := by ring
        rw [this]
        have : 3 ≤ T ^ 3 := by nlinarith [Nat.one_le_pow 3 T (by omega)]
        nlinarith
      have e4 : 119 * N ^ 2 * T ^ 4 = 119 * (N ^ 2 * T ^ 4) := by ring
      omega
    calc _ ≤ 120 * (N ^ 4 * T ^ 4) := e3
      _ = N ^ 4 * (120 * T ^ 4) := by ring
      _ ≤ N ^ 4 * T ^ 5 := Nat.mul_le_mul_left _ e2
  have e : 211157 * N ^ 4 * T ^ 5 = 211156 * N ^ 4 * T ^ 5 + N ^ 4 * T ^ 5 := by ring
  omega

/-- **The number of gates of one oracle bit with the terminal and row records**: at most
`2^{35} N⁴ T^{13}`, `N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem oracle_bit_gates3 (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    2 + 6 * wJ3 n p ^ 2 * letsSize (oprog3 n p (wJ3 n p) (eJ3 n p) Uin) ≤
      2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 := by
  have hW := wJ3_le n p
  have hS := letsSize_oprog3_le n p (wJ3 n p) (eJ3 n p) Uin
  set T := Tb n p
  have hT1 : 1 ≤ T := by have := Tb_ge n p; omega
  have hW2 : wJ3 n p ^ 2 ≤ (136 * T ^ 4) ^ 2 := Nat.pow_le_pow_left hW 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hW2) hS
  have e : 6 * (136 * T ^ 4) ^ 2 * (211157 * (2 ^ n) ^ 4 * T ^ 5) =
      23433359232 * ((2 ^ n) ^ 4 * T ^ 13) := by ring
  have e2 : 2 ^ 35 * (2 ^ n) ^ 4 * T ^ 13 = 34359738368 * ((2 ^ n) ^ 4 * T ^ 13) := by
    norm_num; ring
  have h1 : 1 ≤ (2 ^ n) ^ 4 * T ^ 13 := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-- **One oracle bit from a raw address, at every depth: the acceptance statement for the
padding, the permutation tags, the tags of level `0` (the terminal records) and the row tags of
every level.** For every input matrix `U_in` within `2^{-800(n+p+1)}` of a unitary (entrywise)
there is one generated Boolean circuit (`wcirc` of `oprog3`, its input wires carrying the address
bits, `inBits_inOf_W`) which is well formed, holds every word on every address, outputs
`oracleBitX U_in a` on every address whose tag number is out of range (padding), whose tag has
field `6` or `7` (at any level), whose tag is of level `0`, or whose tag has field `2` or `3`
(the row records, at any level), and has at most `2^{35} N⁴ T^{13}` gates, `N = 2^n`,
`T = 2000 (n + p + 1)`. -/
theorem oracle_bit_circuit_row (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog3 n p (wJ3 n p) (eJ3 n p) Uin
    let C := wcirc (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ3 n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ3 n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 ∨
            tauA n p a < 8 ∨ tauA n p a % 8 = 2 ∨ tauA n p a % 8 = 3 →
          Holds (run (inBits (wJ3 n p) (widthX n p) (inOf n p a)) (widthX n p * wJ3 n p) C)
            (wout (wJ3 n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos3 n p (wJ3 n p) (eJ3 n p))))
            (wJ3 n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Tb n p ^ 13 := by
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit3 n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates3 n p Uin)⟩

end Prm

end LinearQuerySynthesis
