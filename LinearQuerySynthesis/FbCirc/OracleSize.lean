/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.OracleCirc

/-!
# The number of gates of one oracle bit: `N⁴ poly(n + p)`

With `N = 2^n` and `T = 2000 (n + p + 1)` (`Prm.Tb`, which bounds every bit-size parameter):

* the program has size at most `211155 N⁴ T⁵` (`letsSize_oprog_le`): the decoder `8T⁵`, the blocks
  of the `J ≤ T` transitions `211000 N⁴ T²` each, the output block `147 N T²`;
* the word size is at most `36 T³` (`wJ_le`): every static bound of a selector is below `2^{396T}`,
  every bound of the feedback words below `2^{48T}`, and the decoder and output bound is
  `2^{6A_w + K₁ + 10}` with `A_w ≤ T³`;
* so the circuit has at most `2^{31} N⁴ T^{11}` gates (**`oracle_bit_gates`**).
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The parameters of the transitions -/

theorem Tb_facts : n + 1 ≤ Tb n p ∧ J n + 1 ≤ Tb n p ∧ L n p + 1 ≤ Tb n p ∧ KM n p ≤ Tb n p ∧
    K₁ n p ≤ Tb n p ∧ Dτ n p ≤ Tb n p ∧ (P n p).size ≤ Tb n p ∧ inExp n p ≤ Tb n p ∧
    2000 ≤ Tb n p := by
  obtain ⟨-, -, -, -, hKM, hK1, -, hP, -, -, -, -, -, hD, -, hn⟩ := params_le n p
  refine ⟨hn, J1_le_T n p, L1_le_T n p, hKM, hK1, hD, hP, ?_, Tb_ge n p⟩
  unfold inExp Tb; omega

theorem n20 : 20 * (n + 1) ≤ Tb n p := by unfold Tb; omega

theorem clog_dim {i : ℕ} (hi : i ≤ J n) : Nat.clog 2 (dimL n i) ≤ n :=
  Nat.clog_le_of_le_pow (dimL_le_top n hi)

theorem tLev_le {i : ℕ} (hi : i < J n) : tLev n p i ≤ 6 * Tb n p := by
  obtain ⟨-, hJ, -, -, -, hD, -⟩ := Tb_facts n p
  unfold tLev; omega

theorem eLev_le {i : ℕ} (hi : i ≤ J n) : eLev n p i ≤ 7 * Tb n p := by
  obtain ⟨hn, -, -, -, -, -, -, hE, -⟩ := Tb_facts n p
  have h20 := n20 n p
  unfold eLev
  split_ifs with h
  · omega
  · have h1 := tLev_le n p (i := i) (by omega)
    have h2 := clog_dim n (i := i + 1) (by omega)
    unfold stepBits
    have : dimL n i + s n (i + 1) = dimL n (i + 1) := rfl
    rw [this]; omega

/-! ### Powers of two -/

theorem p2_mul {a b x y : ℕ} (ha : a ≤ 2 ^ x) (hb : b ≤ 2 ^ y) : a * b ≤ 2 ^ (x + y) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem p2_mono {a x y : ℕ} (ha : a ≤ 2 ^ x) (h : x ≤ y) : a ≤ 2 ^ y :=
  ha.trans (Nat.pow_le_pow_right (by norm_num) h)

/-- **The static bound of a selector** from bounds of its parameters by `2^X`. -/
theorem Par_Mb_le (Q : Par) {X : ℕ} (hX : 16 ≤ X) (hn : Q.n ≤ 2 ^ X) (hs : Q.s ≤ 2 ^ X)
    (hK : Q.K + 1 ≤ X) (hb : Q.b ≤ X) (hD : Q.DX ≤ 2 ^ X) : Q.Mb ≤ 2 ^ (33 * X) := by
  have hA : 2 ^ Q.K + 1 ≤ 2 ^ X := by
    have : 2 ^ Q.K + 1 ≤ 2 ^ (Q.K + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := Q.K); omega
    exact p2_mono this hK
  have hB : 2 ^ Q.b ≤ 2 ^ X := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : (2 : ℕ) ≤ 2 ^ 1 := le_rfl
  have hD' : Q.DX ≤ 2 ^ X := hD
  have t1 : 2 * Q.n * (Q.DX * Q.DX) ≤ 2 ^ (6 * X + 1) :=
    p2_mono (p2_mul (p2_mul h2 hn) (p2_mul hD hD)) (by omega)
  have t2 : 2 * (2 ^ Q.K + 1) * 2 ^ Q.b ≤ 2 ^ (6 * X + 1) :=
    p2_mono (p2_mul (p2_mul h2 hA) hB) (by omega)
  have t3 : (2 ^ Q.K + 1) ^ 2 * (2 ^ Q.b * 2 ^ Q.b) ≤ 2 ^ (6 * X + 1) := by
    rw [sq]; exact p2_mono (p2_mul (p2_mul hA hA) (p2_mul hB hB)) (by omega)
  have t4 : 2 * Q.s * (2 ^ Q.K + 1) * 2 ^ Q.b ≤ 2 ^ (6 * X + 1) :=
    p2_mono (p2_mul (p2_mul (p2_mul h2 hs) hA) hB) (by omega)
  have t5 : Q.s * 2 * ((2 ^ Q.K + 1) * 2 ^ Q.b) * Q.DX ≤ 2 ^ (6 * X + 1) :=
    p2_mono (p2_mul (p2_mul (p2_mul hs h2) (p2_mul hA hB)) hD) (by omega)
  have t6 : Q.s * 2 * ((2 ^ Q.K + 1) ^ 2 * (2 ^ Q.b * 2 ^ Q.b)) * Q.DX ≤ 2 ^ (6 * X + 1) := by
    rw [sq]
    exact p2_mono (p2_mul (p2_mul (p2_mul hs h2) (p2_mul (p2_mul hA hA) (p2_mul hB hB))) hD)
      (by omega)
  have t7 : (2 ^ Q.K + 1) * (2 ^ Q.b * (Q.DX * Q.DX)) ≤ 2 ^ (6 * X + 1) :=
    p2_mono (p2_mul hA (p2_mul hB (p2_mul hD hD))) (by omega)
  have t8 : (2 ^ Q.K + 1) ^ 2 * (2 ^ Q.b * 2 ^ Q.b * (Q.DX * Q.DX)) ≤ 2 ^ (6 * X + 1) := by
    rw [sq]
    exact p2_mono (p2_mul (p2_mul hA hA) (p2_mul (p2_mul hB hB) (p2_mul hD hD))) (by omega)
  have t9 : Q.n + 1 ≤ 2 ^ (6 * X + 1) := by
    have : Q.n + 1 ≤ 2 ^ (X + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := X); omega
    exact p2_mono this (by omega)
  set E := 6 * X + 1 with hE
  have hG : Q.G ≤ 2 ^ (E + 4) := by
    have : Q.G ≤ 9 * 2 ^ E := by unfold Par.G; omega
    rw [pow_add]; omega
  have hg : Q.g + 1 ≤ 2 ^ (E + 5) := by
    unfold Par.g
    have : Q.DX ≤ 2 ^ E := p2_mono hD (by omega)
    have h1 := Nat.one_le_two_pow (n := E)
    rw [pow_add] at hG ⊢; omega
  have hns : Q.n + Q.s + 1 ≤ 2 ^ (X + 2) := by
    rw [pow_add]; have := Nat.one_le_two_pow (n := X); omega
  unfold Par.Mb
  have h32 : (32 : ℕ) ≤ 2 ^ 5 := by norm_num
  calc 32 * ((Q.n + Q.s + 1) ^ 2 * (Q.g + 1) ^ 3)
      ≤ 2 ^ (5 + ((X + 2) + (X + 2) + ((E + 5) + ((E + 5) + (E + 5))))) := by
        rw [sq, pow_three]
        exact p2_mul h32 (p2_mul (p2_mul hns hns) (p2_mul hg (p2_mul hg hg)))
    _ ≤ 2 ^ (33 * X) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The static bound of the selector of transition `i`.** -/
theorem trF_Mb_le (W E1 : ℕ) {i : ℕ} (hi : i < J n) :
    (trF n p W E1 i).P1.Mb ≤ 2 ^ (396 * Tb n p) := by
  obtain ⟨hn, hJ, -, -, -, -, -, -, hT⟩ := Tb_facts n p
  have hd : dimL n (i + 1) ≤ 2 ^ n := dimL_le_top n (by omega)
  have hc : Nat.clog 2 (dimL n (i + 1)) ≤ n := clog_dim n (by omega)
  have hsel := Exec.selDbl_le (dimL n (i + 1))
  have hN : 2 ^ n ≤ 2 ^ (12 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hE := eLev_le n p (i := i + 1) (by omega)
  have h := Par_Mb_le (trF n p W E1 i).P1 (X := 12 * Tb n p) (by omega)
    (show dimL n (i + 1) ≤ _ by omega)
    (show s n (i + 1) ≤ _ by
      have : s n (i + 1) ≤ dimL n (i + 1) := Nat.le_add_left _ _
      omega)
    (show selDbl (dimL n (i + 1)) + 1 ≤ _ by omega)
    (show selBits (dimL n (i + 1)) ≤ _ by unfold selBits; omega)
    (show 17 * 2 ^ eLev n p (i + 1) ≤ _ by
      have : 17 * 2 ^ eLev n p (i + 1) ≤ 2 ^ (eLev n p (i + 1) + 5) := by
        rw [pow_add]; have := Nat.one_le_two_pow (n := eLev n p (i + 1)); omega
      exact p2_mono this (by omega))
  rwa [show 33 * (12 * Tb n p) = 396 * Tb n p by ring] at h

/-- **The bound of the feedback words of transition `i`.** -/
theorem trF_QB_le (W E1 : ℕ) {i : ℕ} (hi : i < J n) :
    (trF n p W E1 i).QB ≤ 2 ^ (48 * Tb n p) := by
  obtain ⟨hn, hJ, hL, hKM, -, -, hP, -, hT⟩ := Tb_facts n p
  have h20 := n20 n p
  have hd : dimL n (i + 1) ≤ 2 ^ n := dimL_le_top n (by omega)
  have hE := eLev_le n p (i := i + 1) (by omega)
  have ht := tLev_le n p hi
  have hc : Nat.clog 2 (dimL n (i + 1)) ≤ n := clog_dim n (by omega)
  have hcs : Nat.clog 2 (s n (i + 1)) ≤ n :=
    (Nat.clog_mono_right 2 (Nat.le_add_left _ _ : s n (i + 1) ≤ dimL n (i + 1))).trans hc
  have hbS : stepBits (dimL n i) (s n (i + 1)) (tLev n p i) ≤ 7 * Tb n p := by
    unfold stepBits
    have : dimL n i + s n (i + 1) = dimL n (i + 1) := rfl
    rw [this]; omega
  have hbph : phaseBits (s n (i + 1)) (KM n p) (tLev n p i) ≤ 9 * Tb n p := by
    unfold phaseBits; omega
  have hd1 : (dimL n (i + 1) + 1) ^ 2 ≤ 2 ^ (2 * Tb n p) := by
    have : dimL n (i + 1) + 1 ≤ 2 ^ (n + 1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := n); omega
    rw [sq, show 2 * Tb n p = Tb n p + Tb n p by ring]
    exact p2_mul (p2_mono this (by omega)) (p2_mono this (by omega))
  have hL1 : L n p + 1 ≤ 2 ^ Tb n p :=
    (by omega : L n p + 1 ≤ Tb n p).trans (Nat.lt_two_pow_self).le
  have hP1 : P n p + 1 ≤ 2 ^ Tb n p := by
    have := Nat.lt_size_self (P n p)
    have h2 : 2 ^ (P n p).size ≤ 2 ^ Tb n p := Nat.pow_le_pow_right (by norm_num) hP
    omega
  unfold FbC.FPar.QB FbC.FPar.QF FbC.FPar.QE
  calc (dimL n (i + 1) + 1) ^ 2 * ((L n p + 1) * (P n p + 1)) *
        2 ^ (eLev n p (i + 1) + 3 * phaseBits (s n (i + 1)) (KM n p) (tLev n p i) +
          stepBits (dimL n i) (s n (i + 1)) (tLev n p i) + 2 * KM n p + 16)
      ≤ 2 ^ (2 * Tb n p + (Tb n p + Tb n p) + 44 * Tb n p) :=
        p2_mul (p2_mul hd1 (p2_mul hL1 hP1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
    _ ≤ 2 ^ (48 * Tb n p) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The word size is at most `36 T³`.** -/
theorem wJ_le : wJ n p ≤ 36 * Tb n p ^ 3 := by
  obtain ⟨-, hJ, -, -, hK1, -, -, -, hT⟩ := Tb_facts n p
  have hAw : Aw n p ≤ Tb n p ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  have hT3 : 398 * Tb n p ≤ Tb n p ^ 3 := by
    have h1 : 398 ≤ Tb n p * Tb n p := by nlinarith
    calc 398 * Tb n p ≤ (Tb n p * Tb n p) * Tb n p := Nat.mul_le_mul_right _ h1
      _ = Tb n p ^ 3 := by ring
  have hsum : ∑ i ∈ Finset.range (J n), ((trF n p 0 0 i).P1.Mb + (trF n p 0 0 i).QB) ≤
      2 ^ (Tb n p ^ 3) := by
    calc _ ≤ ∑ _i ∈ Finset.range (J n), 2 ^ (396 * Tb n p + 1) := Finset.sum_le_sum fun i hi => by
          have h1 := trF_Mb_le n p 0 0 (Finset.mem_range.1 hi)
          have h2 := trF_QB_le n p 0 0 (Finset.mem_range.1 hi)
          have h3 : 2 ^ (48 * Tb n p) ≤ 2 ^ (396 * Tb n p) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_succ]; omega
      _ = J n * 2 ^ (396 * Tb n p + 1) := by simp
      _ ≤ 2 ^ (Tb n p + (396 * Tb n p + 1)) :=
          p2_mul ((by omega : J n ≤ Tb n p).trans (Nat.lt_two_pow_self).le) le_rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlast : 2 ^ (6 * Aw n p + K₁ n p + 10) ≤ 2 ^ (7 * Tb n p ^ 3) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have h1 : 1 ≤ Tb n p ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hT37 : 2 ^ (Tb n p ^ 3) < 2 ^ (7 * Tb n p ^ 3) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ (7 * Tb n p ^ 3 + 1) = 2 * 2 ^ (7 * Tb n p ^ 3) := by rw [pow_succ]; ring
  have he : eSum n p < 2 ^ (7 * Tb n p ^ 3 + 1) := by
    unfold eSum; rw [h2]; omega
  have hsz : eJ n p ≤ 7 * Tb n p ^ 3 + 1 := by rw [eJ_eq]; exact Nat.size_le.2 he
  unfold wJ; omega

/-! ### The size of the program -/

theorem size_eqW (W : ℕ) (x y : WExp) : (eqW W x y).size = 2 * (x.size + y.size) + 9 := by
  simp only [eqW, size, size_geZ]; ring

theorem letsSize_blocks (W E1 : ℕ) (zsrc : ℕ → ℕ → WExp) (hz : ∀ i u, (zsrc i u).size ≤ 1) :
    ∀ (c b : ℕ) (vsrc : ℕ → WExp), (∀ u, (vsrc u).size ≤ 1) →
      letsSize (blocks n p W E1 zsrc c b vsrc) ≤
        ∑ i ∈ Finset.range c, ((trF n p W E1 i).nIn0 + letsSize (trF n p W E1 i).prog)
  | 0, _, _, _ => by simp [blocks, letsSize]
  | c + 1, b, vsrc, hv => by
    rw [blocks, letsSize_append, FPar.letsSize_tblock, Finset.sum_range_succ]
    have h1 : letsSize (List.ofFn fun u : Fin (trF n p W E1 c).nIn0 =>
        srcOf n p W E1 c vsrc zsrc u) ≤ (trF n p W E1 c).nIn0 * 1 :=
      letsSize_ofFn_le fun u => by unfold srcOf; split_ifs <;> simp_all
    have h2 : letsSize (trF n p W E1 c).tprog ≤ letsSize (trF n p W E1 c).prog := by
      rw [FPar.prog_eq, letsSize_append]; omega
    have h3 := letsSize_blocks W E1 zsrc hz c (b + (trF n p W E1 c).o2)
      (fun u => var (b + (trF n p W E1 c).oF + u)) fun _ => Nat.zero_le _
    omega

/-- The size of a block of transition `i`: at most `211000 N⁴ T²`. -/
theorem block_size_le (W E1 : ℕ) {i : ℕ} (hi : i < J n) :
    (trF n p W E1 i).nIn0 + letsSize (trF n p W E1 i).prog ≤
      211000 * (2 ^ n) ^ 4 * Tb n p ^ 2 := by
  obtain ⟨hn, hJ, hL, hKM, -, -, -, -, hT⟩ := Tb_facts n p
  set N := 2 ^ n with hNdef
  set T := Tb n p with hTdef
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hd : dimL n (i + 1) ≤ N := dimL_le_top n (by omega)
  have hk : dimL n i ≤ dimL n (i + 1) := Nat.le_add_right _ _
  have hs : s n (i + 1) ≤ dimL n (i + 1) := Nat.le_add_left _ _
  have hc1 : Nat.clog 2 (dimL n (i + 1)) ≤ n := clog_dim n (by omega)
  have hc0 : Nat.clog 2 (dimL n i) ≤ n := clog_dim n (by omega)
  have hK1 := Exec.selDbl_le (dimL n (i + 1))
  have hK2 := Exec.selDbl_le (dimL n i + 0)
  have ht : tLev n p i ≤ 6 * T := tLev_le n p hi
  have hle := (trF n p W E1 i).letsSize_prog_le (show (trF n p W E1 i).s2 ≤ (trF n p W E1 i).k from
    Nat.zero_le _)
  have eK1 : (trF n p W E1 i).P1.K = selDbl (dimL n (i + 1)) := rfl
  have eK2 : (trF n p W E1 i).P2.K = selDbl (dimL n i + 0) := rfl
  have ed : (trF n p W E1 i).d = dimL n (i + 1) := rfl
  have es : (trF n p W E1 i).s = s n (i + 1) := rfl
  have ek : (trF n p W E1 i).k = dimL n i + 0 := rfl
  have es2 : (trF n p W E1 i).s2 = 0 := rfl
  have enI : (trF n p W E1 i).nI = 2 * (tLev n p i + 4) := rfl
  have ePhs : (trF n p W E1 i).Phs = 7 * KM n p + 4 := rfl
  have eL : (trF n p W E1 i).L = L n p := rfl
  rw [eK1, eK2, ed, es, ek, es2, enI, ePhs, eL] at hle
  have hnIn : (trF n p W E1 i).nIn0 = 2 * (dimL n (i + 1) * dimL n (i + 1)) + 1 + L n p := rfl
  -- the pieces
  have q1 : selDbl (dimL n (i + 1)) + 1 ≤ 2 * T := by omega
  have q2 : selDbl (dimL n i + 0) + 1 ≤ 2 * T := by
    have h := Exec.selDbl_le (dimL n i)
    have e : dimL n i + 0 = dimL n i := rfl
    rw [e]; omega
  have q3 : dimL n (i + 1) + s n (i + 1) + 1 ≤ 3 * N := by omega
  have q4 : dimL n i + 0 + 0 + 1 ≤ 3 * N := by omega
  have q5 : 2 * (tLev n p i + 4) + 3 ≤ 14 * T := by omega
  have q6 : dimL n (i + 1) + 1 ≤ 2 * N := by omega
  have N4 : N ≤ N ^ 4 := Nat.le_self_pow (by norm_num) N
  have N2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have N3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
  have T2 : T ≤ T ^ 2 := Nat.le_self_pow (by norm_num) T
  have a1 : (selDbl (dimL n (i + 1)) + 1) * (dimL n (i + 1) + s n (i + 1) + 1) ^ 4 ≤
      2 * T * (3 * N) ^ 4 := Nat.mul_le_mul q1 (Nat.pow_le_pow_left q3 4)
  have a2 : (selDbl (dimL n i + 0) + 1) * (dimL n i + 0 + 0 + 1) ^ 4 ≤ 2 * T * (3 * N) ^ 4 :=
    Nat.mul_le_mul q2 (Nat.pow_le_pow_left q4 4)
  have a3 : 32 * (2 * (tLev n p i + 4) + 3) * (dimL n (i + 1) + 1) ^ 3 ≤
      32 * (14 * T) * (2 * N) ^ 3 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ q5) (Nat.pow_le_pow_left q6 3)
  have a4 : s n (i + 1) * (7 * KM n p + 4) * (3 * L n p + 5) ≤ N * (8 * T) * (4 * T) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have a5 : (trF n p W E1 i).nIn0 ≤ 3 * (N ^ 2 * T) := by
    rw [hnIn]
    have h1 : dimL n (i + 1) * dimL n (i + 1) ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul hd hd
    have h2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
    have h3 : T ≤ N ^ 2 * T := Nat.le_mul_of_pos_left _ h2
    have h4 : 2000 * N ^ 2 ≤ N ^ 2 * T := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hT
    omega
  have e1 : 2 * T * (3 * N) ^ 4 = 162 * (N ^ 4 * T) := by ring
  have e3 : 32 * (14 * T) * (2 * N) ^ 3 = 3584 * (N ^ 3 * T) := by ring
  have e4 : N * (8 * T) * (4 * T) = 32 * (N * T ^ 2) := by ring
  have f1 : N ^ 4 * T ≤ N ^ 4 * T ^ 2 := Nat.mul_le_mul_left _ T2
  have f3 : N ^ 3 * T ≤ N ^ 4 * T ^ 2 := Nat.mul_le_mul N3 T2
  have f4 : N * T ^ 2 ≤ N ^ 4 * T ^ 2 := Nat.mul_le_mul_right _ N4
  have f5 : N ^ 2 * T ≤ N ^ 4 * T ^ 2 := Nat.mul_le_mul N2 T2
  have e6 : 211000 * N ^ 4 * T ^ 2 = 211000 * (N ^ 4 * T ^ 2) := by ring
  calc (trF n p W E1 i).nIn0 + letsSize (trF n p W E1 i).prog
      ≤ 3 * (N ^ 2 * T) + (640 * (2 * T * (3 * N) ^ 4 + 2 * T * (3 * N) ^ 4) +
          32 * (14 * T) * (2 * N) ^ 3 + N * (8 * T) * (4 * T)) := by
        apply Nat.add_le_add a5
        refine hle.trans ?_
        exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 640 (Nat.add_le_add a1 a2)) a3) a4
    _ ≤ 211000 * N ^ 4 * T ^ 2 := by rw [e1, e3, e4, e6]; omega

/-- The size of the output block: at most `147 N T²`. -/
theorem letsSize_Out_le (W E1 oO : ℕ) (bpos : ℕ → ℕ) :
    letsSize (Out n p W E1 oO bpos) ≤ 147 * 2 ^ n * Tb n p ^ 2 := by
  obtain ⟨hn, hJ, -, -, hK1, -, -, -, hT⟩ := Tb_facts n p
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsz : ∀ u, (outE n p W E1 oO bpos u).size ≤ 49 * (2 ^ n * Tb n p) := by
    intro u
    have hNT : 2 ^ n ≤ 2 ^ n * Tb n p := Nat.le_mul_of_pos_right _ (by omega)
    have hT1 : Tb n p ≤ 2 ^ n * Tb n p := Nat.le_mul_of_pos_left _ hN1
    unfold outE
    split_ifs with h0 h1 h2 h3 h4 h5
    · rw [size_eqW]; simp only [size]; omega
    · rw [size_eqW]; simp only [size]; omega
    · have hc : u - 2 < J n := by omega
      have hd := dimL_le_top n (c := u - 2 + 1) hc
      simp only [wE, w6E, w7E, size, size_eqW, size_sumE, size_geZ, List.map_map,
        Function.comp_def]
      simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      omega
    · simp only [size_sumE, List.map_map, Function.comp_def, size]
      simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      omega
    · simp only [size]; omega
    · simp only [size_sumE, List.map_map, Function.comp_def, size]
      simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
      omega
    · simp only [size]; omega
  have := letsSize_ofFn_le (f := fun u : Fin (nOut n p) => outE n p W E1 oO bpos u)
    fun u => hsz u
  unfold Out
  have h3 : nOut n p ≤ 3 * Tb n p := by unfold nOut; omega
  calc _ ≤ nOut n p * (49 * (2 ^ n * Tb n p)) := this
    _ ≤ 3 * Tb n p * (49 * (2 ^ n * Tb n p)) := Nat.mul_le_mul_right _ h3
    _ = 147 * 2 ^ n * Tb n p ^ 2 := by ring

/-- **The size of the program of one bit**: at most `211155 N⁴ T⁵`. -/
theorem letsSize_oprog_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    letsSize (oprog n p (wJ n p) (eJ n p) Uin) ≤ 211155 * (2 ^ n) ^ 4 * Tb n p ^ 5 := by
  obtain ⟨hn, hJ, hL, -, -, -, -, -, hT⟩ := Tb_facts n p
  set T := Tb n p with hTdef
  have hN1 : 1 ≤ (2 ^ n) := Nat.one_le_two_pow
  have hAw : Aw n p ≤ T ^ 3 := le_trans (by
    show addrW (J n) (2 ^ n) (cRTop n p) ≤ width n p; unfold width; omega) (width_le n p)
  unfold oprog
  rw [letsSize_append, letsSize_append]
  -- the decoder
  have hD := letsSize_Dec n p (wJ n p)
  have hnD : nDec n p ≤ 2 * T ^ 2 := by
    have hL7 : L n p + 7 ≤ T := by
      have := L_le' n p; show L n p + 7 ≤ Tb n p; unfold Tb; omega
    have h1 : J n * LW n p ≤ T * T := Nat.mul_le_mul (by omega) (by unfold LW; omega)
    have h2 : T * T = T ^ 2 := by ring
    have h3 : 7 ≤ T ^ 2 := by nlinarith
    unfold nDec; omega
  have hD' : letsSize (Dec n p (wJ n p)) ≤ 8 * T ^ 5 := by
    have h1 : 3 * Aw n p + 8 ≤ 4 * T ^ 3 := by
      have : 8 ≤ T ^ 3 := by nlinarith
      omega
    calc _ ≤ nDec n p * (3 * Aw n p + 8) := hD
      _ ≤ 2 * T ^ 2 * (4 * T ^ 3) := Nat.mul_le_mul hnD h1
      _ = 8 * T ^ 5 := by ring
  -- the blocks
  have hB := letsSize_blocks n p (wJ n p) (eJ n p) (zsrcD n p) (fun i u => by simp [zsrcD, size])
    (J n) (bStart n p) (vtop n p Uin) fun u => by simp [vtop, size]
  have hB' : letsSize (blocks n p (wJ n p) (eJ n p) (zsrcD n p) (J n) (bStart n p) (vtop n p Uin)) ≤
      211000 * (2 ^ n) ^ 4 * T ^ 3 := by
    calc _ ≤ _ := hB
      _ ≤ ∑ _i ∈ Finset.range (J n), 211000 * (2 ^ n) ^ 4 * T ^ 2 :=
          Finset.sum_le_sum fun i hi => block_size_le n p _ _ (Finset.mem_range.1 hi)
      _ = J n * (211000 * (2 ^ n) ^ 4 * T ^ 2) := by simp
      _ ≤ T * (211000 * (2 ^ n) ^ 4 * T ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = 211000 * (2 ^ n) ^ 4 * T ^ 3 := by ring
  have hO : letsSize (Out n p (wJ n p) (eJ n p) (oOf n p (wJ n p) (eJ n p))
      (bposF n p (wJ n p) (eJ n p))) ≤ 147 * (2 ^ n) * T ^ 2 :=
    letsSize_Out_le n p (wJ n p) (eJ n p) (oOf n p (wJ n p) (eJ n p)) (bposF n p (wJ n p) (eJ n p))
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

/-- **The number of gates of one oracle bit**: at most `2^{31} N⁴ T^{11}`,
`N = 2^n`, `T = 2000 (n + p + 1)`. -/
theorem oracle_bit_gates (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    2 + 6 * wJ n p ^ 2 * letsSize (oprog n p (wJ n p) (eJ n p) Uin) ≤
      2 ^ 31 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  have hW := wJ_le n p
  have hS := letsSize_oprog_le n p Uin
  set T := Tb n p
  have hN1 : 1 ≤ (2 ^ n) := Nat.one_le_two_pow
  have hT1 : 1 ≤ T := by have := (Tb_facts n p).2.2.2.2.2.2.2.2; omega
  have hW2 : wJ n p ^ 2 ≤ (36 * T ^ 3) ^ 2 := Nat.pow_le_pow_left hW 2
  have h := Nat.mul_le_mul (Nat.mul_le_mul_left 6 hW2) hS
  have e : 6 * (36 * T ^ 3) ^ 2 * (211155 * (2 ^ n) ^ 4 * T ^ 5) = 1641941280 * ((2 ^ n) ^ 4 * T ^ 11) := by
    ring
  have e2 : 2 ^ 31 * (2 ^ n) ^ 4 * T ^ 11 = 2147483648 * ((2 ^ n) ^ 4 * T ^ 11) := by norm_num; ring
  have h1 : 1 ≤ (2 ^ n) ^ 4 * T ^ 11 := Nat.one_le_iff_ne_zero.2 (by positivity)
  omega

/-! ### The interface and the acceptance statement -/

/-- **The input wires carry the address bits**: wire `u W + j` holds bit `u` of the address for
`j = 0` and `0` otherwise. -/
theorem inBits_inOf (a : Fin (widthX n p) → ZMod 2) {u j : ℕ} (hu : u < widthX n p)
    (hj : j < wJ n p) :
    inBits (wJ n p) (widthX n p) (inOf n p a) (u * wJ n p + j) = if j = 0 then a ⟨u, hu⟩ else 0 := by
  have hW : 0 < wJ n p := by omega
  have hlt : u * wJ n p + j < widthX n p * wJ n p := by
    have : (u + 1) * wJ n p ≤ widthX n p * wJ n p := Nat.mul_le_mul_right _ hu
    rw [Nat.add_mul, one_mul] at this; omega
  have e1 : (u * wJ n p + j) / wJ n p = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hj, zero_add]
  have e2 : (u * wJ n p + j) % wJ n p = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hv := ZMod.val_lt (a ⟨u, hu⟩)
  have hpow : (a ⟨u, hu⟩).val < 2 ^ wJ n p :=
    lt_of_lt_of_le hv (by
      have : 2 ^ 1 ≤ 2 ^ wJ n p := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this)
  unfold inBits
  rw [ite_eq_left hlt, e1, e2]
  simp only [inOf, dite_eq_left hu]
  have e3 : ((((a ⟨u, hu⟩).val : ℤ) % 2 ^ wJ n p).toNat) = (a ⟨u, hu⟩).val := by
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
permutation tags.** For every input matrix `U_in` within `2^{-800(n+p+1)}` of a unitary
(entrywise) there is one generated Boolean circuit (`wcirc` of `oprog`, its input wires carrying
the address bits, `inBits_inOf`) which is well formed, holds every word on every address, outputs
`oracleBitX U_in a` on every address whose tag number is out of range (padding) or whose tag has
field `6` or `7` (at any level), and has at most `2^{31} N⁴ T^{11}` gates, `N = 2^n`,
`T = 2000 (n + p + 1)`. -/
theorem oracle_bit_circuit_perm (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (hU : ∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    let P := oprog n p (wJ n p) (eJ n p) Uin
    let C := wcirc (wJ n p) (widthX n p) (letsProg (widthX n p) P)
    WF (widthX n p * wJ n p) C ∧
      (∀ a : Fin (widthX n p) → ZMod 2,
        (∀ u < widthX n p + P.length,
          Holds (run (inBits (wJ n p) (widthX n p) (inOf n p a)) (widthX n p * wJ n p) C)
            (wout (wJ n p) (widthX n p) (letsProg (widthX n p) P) (letsReg (widthX n p) P u))
            (wJ n p) (letsEval P (inOf n p a) (widthX n p) u)) ∧
        ((J n + 1) * 8 ≤ tauA n p a ∨ tauA n p a % 8 = 6 ∨ tauA n p a % 8 = 7 →
          Holds (run (inBits (wJ n p) (widthX n p) (inOf n p a)) (widthX n p * wJ n p) C)
            (wout (wJ n p) (widthX n p) (letsProg (widthX n p) P)
              (letsReg (widthX n p) P (outPos n p (wJ n p) (eJ n p))))
            (wJ n p) ((oracleBitX n p Uin a).val : ℤ))) ∧
      C.length ≤ 2 ^ 31 * (2 ^ n) ^ 4 * Tb n p ^ 11 := by
  intro P C
  obtain ⟨h1, h2, h3⟩ := oracle_bit_circuit n p Uin U hU
  exact ⟨h1, h2, h3.trans (oracle_bit_gates n p Uin)⟩

end Prm

end LinearQuerySynthesis
