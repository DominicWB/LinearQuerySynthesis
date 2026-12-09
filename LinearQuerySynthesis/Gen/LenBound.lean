/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.OpsBound

/-!
# The length of the oracle program

With `N = 2^n`, `T = Tb n p`: a transition block has at most `1799 N³ T` words (`o2_le`), a level block (frequency
decoder and row-word block) at most `195 N T²` (`nLv_le`), a column block at most `224 N² T` (`nCB_le`), the terminal
block at most `2232 T` (`nTerm_le`). **`outPos4_le`**: the output position of the program is at most `4459 N³ T³`,
so the program has at most `4460 N³ T³` words (`oprog4_length_le`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm

namespace AsmT

/-- The words of a transition block, in terms of the bounds of its fields. -/
theorem o2F_le (F : FPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hk2 : F.k2 ≤ N) (hs2 : F.s2 = 0) (hs : F.s ≤ N)
    (hnI : F.nI ≤ 14 * T) (hK : F.K ≤ T) (hL : F.L ≤ T) (hnIn : F.P1.nIn ≤ 2 * N ^ 2)
    (htot : F.P1.total ≤ 1728 * (N ^ 3 * T)) : F.o2 ≤ 1799 * (N ^ 3 * T) := by
  have e : F.o2 = 1 + F.k2 * F.s2 * 14 + F.k2 * F.s * 14 + F.k2 * F.s * F.nI * 2 + F.k2 ^ 2 * 7 + F.s2 * F.s * 14 + F.s2 * F.s * F.nI * 2 + F.s2 ^ 2 * 7 + F.s * 4 + F.s * F.K * 7 + F.s ^ 2 * 7 + F.L + F.P1.nIn + F.P1.total := by
    simp only [FPar.o2, FPar.oF, FPar.oH, FPar.oN, FPar.oP, FPar.oM, FPar.nIn0, FPar.hsz, FPar.Phs, FPar.d,
      FPar.k]
    ring
  rw [e, hs2]
  calc _ ≤ 1 + N * 0 * 14 + N * N * 14 + N * N * (14 * T) * 2 + N ^ 2 * 7 + 0 * N * 14 + 0 * N * (14 * T) * 2 + 0 ^ 2 * 7 + N * 4 + N * T * 7 + N ^ 2 * 7 + T + (2 * N ^ 2) + (1728 * (N ^ 3 * T)) := by gcongr
    _ ≤ 1799 * (N ^ 3 * T) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q3_0 := NT_le hN hT (i := 3) (j := 0) (a := 3) (b := 1) (by norm_num) (by norm_num)
      have q3_1 := NT_le hN hT (i := 3) (j := 1) (a := 3) (b := 1) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q1_0 q1_1 q2_0 q2_1 q3_0 q3_1
      linarith

/-- The words of a row-word block. -/
theorem nRowR_le (R : RwC.RPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : R.L ≤ T) (hk : R.k ≤ N) (hs : R.s ≤ N)
    (hq : R.qQ ≤ 3 * T + 3) (hf : R.bF ≤ T + 5) (hf1 : R.bF - 1 ≤ T + 5) : R.nRow ≤ 181 * (N * T) := by
  have e : R.nRow = 84 + R.L * 5 + R.k * 4 + R.s * 4 + R.qQ * 4 + R.bF * 4 + (R.bF - 1) * 6 := by
    simp only [RwC.RPar.nRow, RwC.RPar.nPre, RwC.RPar.oD, RwC.RPar.oC, RwC.RPar.oB, RwC.RPar.nA, RwC.RPar.X,
      GtC.nG, GtC.n1, GtC.Ks, GtC.sF, GtC.nC, AngC.nA, AngC.nS]
    ring
  rw [e]
  calc _ ≤ 84 + T * 5 + N * 4 + N * 4 + (3 * T + 3) * 4 + (T + 5) * 4 + (T + 5) * 6 := by gcongr
    _ ≤ 181 * (N * T) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 1) (b := 1) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 1) (b := 1) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 1) (b := 1) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 1) (b := 1) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q1_0 q1_1
      omega

/-- The words of a column-word block. -/
theorem nColC_le (C : ClC.CPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hL : C.L ≤ T) (hk : C.k ≤ N) (hs : C.s ≤ N)
    (hK : C.K ≤ T) (hq : C.qQ ≤ 3 * T + 3) (hf : C.bF ≤ T + 5) (hb1 : C.bB - 1 ≤ T)
    (hf1 : C.bF - 1 ≤ T + 5) :
    C.nCol ≤ 223 * (N ^ 2 * T) := by
  have e : C.nCol = 103 + C.k * 6 + C.k * C.s * 2 + C.k * C.L * 7 + C.s * 3 + C.s * C.K * 6 + C.s * C.L * 2 + C.s ^ 2 * 4 + (C.bB - 1) * 6 + C.qQ * 4 + C.bF * 4 + (C.bF - 1) * 6 := by
    simp only [ClC.CPar.nCol, ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP,
      ClC.CPar.oM, ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs,
      ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D, ClC.CPar.nZ, AngC.nA, AngC.nS, GtC.nG, GtC.n1, GtC.Ks, GtC.sF, GtC.nC]
    ring
  rw [e]
  calc _ ≤ 103 + N * 6 + N * N * 2 + N * T * 7 + N * 3 + N * T * 6 + N * T * 2 + N ^ 2 * 4 + T * 6 + (3 * T + 3) * 4 + (T + 5) * 4 + (T + 5) * 6 := by gcongr
    _ ≤ 223 * (N ^ 2 * T) := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 2) (b := 1) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 2) (b := 1) (by norm_num) (by norm_num)
      have q1_0 := NT_le hN hT (i := 1) (j := 0) (a := 2) (b := 1) (by norm_num) (by norm_num)
      have q1_1 := NT_le hN hT (i := 1) (j := 1) (a := 2) (b := 1) (by norm_num) (by norm_num)
      have q2_0 := NT_le hN hT (i := 2) (j := 0) (a := 2) (b := 1) (by norm_num) (by norm_num)
      have q2_1 := NT_le hN hT (i := 2) (j := 1) (a := 2) (b := 1) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1 q1_0 q1_1 q2_0 q2_1
      linarith

/-- The words of the terminal block. -/
theorem nTermT_le (Tp : TmC.TPar) {N T : ℕ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hd : Tp.d ≤ 255)
    (hq : Tp.qQ ≤ 3 * T + 3) (hf : Tp.bF ≤ T + 5) (hb1 : Tp.bB - 1 ≤ T) (hf1 : Tp.bF - 1 ≤ T + 5) :
    Tp.nTerm ≤ 2232 * T := by
  have e : Tp.nTerm = 102 + Tp.d * 8 + (Tp.bB - 1) * 6 + Tp.qQ * 4 + Tp.bF * 4 + (Tp.bF - 1) * 6 := by
    simp only [TmC.TPar.nTerm, TmC.TPar.nPre, GtC.nG, GtC.n1, GtC.Ks, GtC.sF, GtC.nC, AngC.nA, AngC.nS]
    ring
  rw [e]
  calc _ ≤ 102 + 255 * 8 + T * 6 + (3 * T + 3) * 4 + (T + 5) * 4 + (T + 5) * 6 := by gcongr
    _ ≤ 2232 * T := by
      have q0_0 := NT_le hN hT (i := 0) (j := 0) (a := 0) (b := 1) (by norm_num) (by norm_num)
      have q0_1 := NT_le hN hT (i := 0) (j := 1) (a := 0) (b := 1) (by norm_num) (by norm_num)
      simp only [pow_zero, pow_one, one_mul, mul_one] at q0_0 q0_1
      omega

section Prog

variable (n p : ℕ)

/-- The words of the block of transition `i`: at most `1799 N³ T`. -/
theorem o2_le (W E1 : ℕ) {i : ℕ} (hi : i < J n) : (trF n p W E1 i).o2 ≤ 1799 * ((2 ^ n) ^ 3 * Tb n p) := by
  obtain ⟨hn, hJ, hL, hKM, -, -, -, -, hT2⟩ := Tb_facts n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  set F := trF n p W E1 i with hF
  have hd : F.d ≤ N := dimL_le_top n (c := i + 1) (by omega)
  have hs : F.s ≤ N := s_le_N n hi
  have hk : F.k2 ≤ N := dimL_le_top n (c := i) (by omega)
  have hL' : F.L ≤ T := by show L n p ≤ T; omega
  have hnI : F.nI ≤ 14 * T := by
    show 2 * (tLev n p i + 4) ≤ 14 * T
    have := tLev_le n p hi; omega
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
  exact o2F_le F hN hT hk rfl hs hnI hKM hL' hnIn htot

/-- The words of the transition blocks below `c ≤ J`. -/
theorem bLen_le (W E1 : ℕ) : ∀ c ≤ J n, bLen n p W E1 c ≤ c * (1799 * ((2 ^ n) ^ 3 * Tb n p))
  | 0, _ => by simp [bLen]
  | c + 1, hc => by
    have ih := bLen_le W E1 c (by omega)
    have h := o2_le n p W E1 (i := c) (by omega)
    simp only [bLen, Finset.sum_range_succ] at ih ⊢
    rw [Nat.succ_mul]
    omega

/-- The words of the level block of transition `i`: at most `195 N T²`. -/
theorem nLv_le {i : ℕ} (hi : i < J n) : nLv n p i ≤ 195 * (2 ^ n * Tb n p ^ 2) := by
  obtain ⟨-, hJ, hL, -, -, -, -, -, hT2⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, -⟩ := term_params n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hs := s_le_N n hi
  have hk : dimL n i ≤ N := dimL_le_top n (by omega)
  have h1 : (qP n p 0 i).nQ ≤ 13 * N * T ^ 2 := by
    show L n p + 2 + L n p * (7 * L n p + s n (i + 1) * (L n p + 4) + 3) + s n (i + 1) + 1 ≤ _
    exact poly_nQ hL hs hN hT2
  have h2 := nRowR_le (rP n p 0 i) hN hT (show L n p ≤ T by omega) hk hs hqQ hbF
    (show bF n p - 1 ≤ T + 5 by omega)
  have q1 : N * T ≤ N * T ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  have q2 : 1 ≤ N * T ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : 13 * N * T ^ 2 = 13 * (N * T ^ 2) := by ring
  show (qP n p 0 i).nQ + (rP n p 0 i).nRow + 1 ≤ _
  omega

/-- The start of the level block of transition `i ≤ J`. -/
theorem oLv_le : ∀ i ≤ J n, oLv n p i ≤ i * (195 * (2 ^ n * Tb n p ^ 2))
  | 0, _ => by simp [oLv]
  | i + 1, hi => by
    have ih := oLv_le i (by omega)
    have h := nLv_le n p (i := i) (by omega)
    simp only [oLv]
    rw [Nat.succ_mul]
    omega

/-- The words of the column block of transition `c`: at most `224 N² T`. -/
theorem nCB_le {c : ℕ} (hc : c < J n) : nCB n p c ≤ 224 * ((2 ^ n) ^ 2 * Tb n p) := by
  obtain ⟨-, hJ, hL, hKM, -, -, -, -, hT2⟩ := Tb_facts n p
  obtain ⟨-, hqQ, hbF, -⟩ := term_params n p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbB, -⟩ := params_le n p
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hs := s_le_N n hc
  have hk : dimL n c ≤ N := dimL_le_top n (by omega)
  have h := nColC_le (cP n p 0 c) hN hT (show L n p ≤ T by omega) hk hs hKM hqQ hbF
    (show bB n p - 1 ≤ T by omega) (show bF n p - 1 ≤ T + 5 by omega)
  have q : 1 ≤ N ^ 2 * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  show (cP n p 0 c).nCol + 1 ≤ _
  calc (cP n p 0 c).nCol + 1 ≤ 223 * (N ^ 2 * T) + N ^ 2 * T := Nat.add_le_add h q
    _ = 224 * (N ^ 2 * T) := by ring

/-- The start of the column block of transition `c ≤ J`. -/
theorem oCl_le : ∀ c ≤ J n, oCl n p c ≤ c * (224 * ((2 ^ n) ^ 2 * Tb n p))
  | 0, _ => by simp [oCl]
  | c + 1, hc => by
    have ih := oCl_le c (by omega)
    have h := nCB_le n p (c := c) (by omega)
    simp only [oCl]
    rw [Nat.succ_mul]
    omega

/-- The words of the terminal block: at most `2232 T`. -/
theorem nTerm_le (W : ℕ) : (tP n p W).nTerm ≤ 2232 * Tb n p := by
  obtain ⟨-, -, -, -, -, -, -, -, hT2⟩ := Tb_facts n p
  obtain ⟨hd, hqQ, hbF, -⟩ := term_params n p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hbB, -⟩ := params_le n p
  exact nTermT_le (tP n p W) (N := 1) le_rfl (by omega) hd hqQ hbF (show bB n p - 1 ≤ _ by omega)
    (show bF n p - 1 ≤ _ by omega)

/-- **The output position of the program**: at most `4459 N³ T³`. -/
theorem outPos4_le (W E1 : ℕ) : outPos4 n p W E1 ≤ 4459 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
  obtain ⟨-, hJ, hL, -, hK1, -, -, -, hT2⟩ := Tb_facts n p
  have hX := widthX_le n p
  have hb := bLen_le n p W E1 (J n) le_rfl
  have hl := oLv_le n p (J n) le_rfl
  have hc := oCl_le n p (J n) le_rfl
  have ht := nTerm_le n p W
  set N := 2 ^ n with hNd
  set T := Tb n p with hTd
  have hN : 1 ≤ N := Nat.one_le_two_pow
  have hT : 1 ≤ T := by omega
  have hJT : J n ≤ T := by omega
  have hnD : nDec n p ≤ 2 * T ^ 2 := by
    show 7 + J n * (L n p + 7) ≤ 2 * T ^ 2
    have : J n * (L n p + 7) ≤ T * (T + 6) := Nat.mul_le_mul hJT (by omega)
    nlinarith
  have hb' : bLen n p W E1 (J n) ≤ 1799 * (N ^ 3 * T ^ 2) := by
    calc _ ≤ J n * (1799 * (N ^ 3 * T)) := hb
      _ ≤ T * (1799 * (N ^ 3 * T)) := Nat.mul_le_mul_right _ hJT
      _ = 1799 * (N ^ 3 * T ^ 2) := by ring
  have hl' : oLv n p (J n) ≤ 195 * (N * T ^ 3) := by
    calc _ ≤ J n * (195 * (N * T ^ 2)) := hl
      _ ≤ T * (195 * (N * T ^ 2)) := Nat.mul_le_mul_right _ hJT
      _ = 195 * (N * T ^ 3) := by ring
  have hc' : oCl n p (J n) ≤ 224 * (N ^ 2 * T ^ 2) := by
    calc _ ≤ J n * (224 * (N ^ 2 * T)) := hc
      _ ≤ T * (224 * (N ^ 2 * T)) := Nat.mul_le_mul_right _ hJT
      _ = 224 * (N ^ 2 * T ^ 2) := by ring
  have q1 := NT_le hN hT (i := 0) (j := 3) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have q2 := NT_le hN hT (i := 0) (j := 2) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have q3 := NT_le hN hT (i := 3) (j := 2) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have q4 := NT_le hN hT (i := 1) (j := 3) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have q5 := NT_le hN hT (i := 2) (j := 2) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have q6 := NT_le hN hT (i := 0) (j := 1) (a := 3) (b := 3) (by norm_num) (by norm_num)
  have q7 := NT_le hN hT (i := 0) (j := 0) (a := 3) (b := 3) (by norm_num) (by norm_num)
  simp only [pow_zero, pow_one, one_mul, mul_one] at q1 q2 q3 q4 q5 q6 q7
  show widthX n p + (nDec n p + bLen n p W E1 (J n) + nOut n p) + (tP n p W).nTerm + 1 + oLv n p (J n) + 1 +
    oCl n p (J n) ≤ _
  have hO : nOut n p ≤ 3 * T := by show 5 + J n + K₁ n p ≤ 3 * T; omega
  omega

/-- **The length of the program**: at most `4459 N³ T³` words. -/
theorem oprog4_length_le (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog4 n p W E1 Uin).length ≤ 4460 * ((2 ^ n) ^ 3 * Tb n p ^ 3) := by
  have h1 := outPos4_eq n p W E1 Uin
  have h2 := outPos4_le n p W E1
  have h3 : 1 ≤ (oprog4 n p W E1 Uin).length := by
    rw [oprog4_length]; omega
  have h4 : 1 ≤ (2 ^ n) ^ 3 * Tb n p ^ 3 :=
    Nat.one_le_iff_ne_zero.mpr (by have := Tb_ge n p; positivity)
  omega

end Prog

end AsmT

end Gen

end LinearQuerySynthesis
