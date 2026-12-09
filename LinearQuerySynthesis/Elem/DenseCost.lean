/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.DenseAsm

/-!
# Corollary D.2 in elementary gates: the gate count

* `wcirc_len_zero`: a compiled let-program has at most `2 + 6 W² s` gates, `s` its size, when it is
  in range at the zero input.
* the lengths of the gates of `dOps`: `length_subC_le`, `length_decC_le`, `length_phC_le`,
  `length_xorC_le`, `length_dgC_le`, `length_nC_le`, `length_uC_le`, then `gates_dOps_le` and
  **`gates_circE_le`**: the explicit count of the compiled circuit.
* **`gates_circE_poly`**: for rotation words of length at most `L`, at most
  `10^7 (K₂ + L)^4` elementary gates, `K₂ = 2⌈log₂ D⌉ + 5e + 22`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

open _root_.LinearQuerySynthesis.Dense Exec

/-! ### Compiled programs -/

theorem bitsZ_zero (n i : ℕ) : bitsZ (0 : Fin n → ZMod 2) i = 0 := by
  unfold bitsZ; split_ifs <;> rfl

theorem natBits_zero_val (K : ℕ) (j : Fin K) : ((natBits K 0 j).val : ℤ) = 0 := by
  rw [natBits_apply]; simp

/-- **The gates of a compiled let-program** in range at the zero input. -/
theorem wcirc_len_zero {Wd n : ℕ} (hWd : 2 ≤ Wd) {es : List WExp} (hok : LetsOK es n)
    (hL : LetsIn Wd es (bitsZ (0 : Fin n → ZMod 2)) n) :
    (wcirc Wd n (letsProg n es)).length ≤ 2 + 6 * Wd ^ 2 * letsSize es :=
  (letCirc_spec (by omega) hok (bitsZ 0) (fun i _ => bitsZ_inRange hWd 0 i) hL).2.2

/-! ### The lengths of the gates -/

section Lengths

variable {D e : ℕ} [NeZero D]

variable {P : Type*} [Fintype P] [DecidableEq P]

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem length_hadC :
    ((onWs (fun _ : Fin (q D e) => [OG.H])).map (offW D e (P := P))).length ≤ q D e := by
  rw [ECirc.length_map]
  have := length_onWs (fun _ : Fin (q D e) => [OG.H]) (L := 1) (fun _ => le_rfl)
  omega

/-- The bound of a compiled program. -/
abbrev wcB (Wd s : ℕ) : ℕ := 2 + 6 * Wd ^ 2 * s

omit [NeZero D] in
theorem length_subC_le (pa : SubA D e ↪ P) :
    (subC D e pa).length ≤ 19 * (8 * wcB (subWd D e) (3 * K₂ D e + 3 * q D e + 30) +
      5 * (K₂ D e + q D e)) := by
  have hrec := rec_fits D e
  have hlen : ∀ fwd : Bool, (wcirc (subWd D e) (K₂ D e + q D e) (letsProg (K₂ D e + q D e)
      (subProg (K₂ D e) (q D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) ((Qn D e + 1) * Bn e)
        (dl₀ D e) fwd))).length ≤ wcB (subWd D e) (3 * K₂ D e + 3 * q D e + 30) := by
    intro fwd
    have hL := (subProg_spec fwd hrec (by positivity) (m_le_N.trans hrec) q_le_K₂
      (lFld_le (K₂ := K₂ D e) (Q := Qn D e) (B := Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1)))
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (fun _ => by simp) (bitsZ_bounds (0 : Fin (K₂ D e + q D e) → ZMod 2))
      (fun j => by rw [bitsZ_zero, natBits_zero_val])
      (fun j => by rw [bitsZ_zero, natBits_zero_val])).1
    refine (wcirc_len_zero (by omega) (subProg_ok _ _ _ _ _ _) hL).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (letsSize_subProg _ _ _ _ _ _)) _
  unfold subC subRC
  refine (RCirc.length_lower_le _).trans (Nat.mul_le_mul_left _ ?_)
  refine (length_wordPermRC_le _ _ _ _ _ _ _ _ _ _).trans ?_
  have h1 := hlen true
  have h2 := hlen false
  omega

omit [NeZero D] in
theorem length_decC_le (pa : DecA D ↪ P) :
    (decC D e pa).length ≤ 19 * (8 * wcB (decWd D) (6 * K₁ D + 13) + 5 * (K₁ D + K₁ D)) := by
  have hlen : (wcirc (decWd D) (K₁ D + K₁ D) (letsProg (K₁ D + K₁ D)
      (decProg (K₁ D) D))).length ≤ wcB (decWd D) (6 * K₁ D + 13) := by
    have hL := (decProg_spec (card_le D) (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (bitsZ_bounds (0 : Fin (K₁ D + K₁ D) → ZMod 2))
      (fun j => by rw [bitsZ_zero, natBits_zero_val])
      (fun j => by rw [bitsZ_zero, natBits_zero_val])).1
    refine (wcirc_len_zero (by omega) (decProg_ok _ _) hL).trans ?_
    rw [letsSize_decProg]
  unfold decC decRC
  refine (RCirc.length_lower_le _).trans (Nat.mul_le_mul_left _ ?_)
  refine (length_wordPermRC_le _ _ _ _ _ _ _ _ _ _).trans ?_
  omega

omit [NeZero D] in
theorem length_phC_le (pa : PhA D e ↪ P) {wd : ℝ → List OG} {L : ℕ}
    (hwL : ∀ β, (wd β).length ≤ L) :
    (phC D e pa wd).length ≤ 2 * (19 * (4 * wcB (phWd D e) (3 * K₂ D e + 11) + bP e)) +
      bP e * (2 * L + 2) := by
  have hrec := rec_fits D e
  have hB : Bn e ≤ 2 ^ K₂ D e := (Nat.le_mul_of_pos_left _ (by positivity)).trans hrec
  have hk₀ : dk₀ D e < 2 ^ K₂ D e := lt_of_lt_of_le (recDec _ _ _ _).2.2.2 hB
  have hlen : (wcirc (phWd D e) (K₂ D e) (letsProg (K₂ D e)
      (phProg (K₂ D e) ((Qn D e + 1) * (Qn D e + 1) * Bn e) (dk₀ D e)))).length ≤
      wcB (phWd D e) (3 * K₂ D e + 11) := by
    have hL := (phProg_spec hrec hk₀ (Nat.two_pow_pos _)
      (bitsZ_bounds (0 : Fin (K₂ D e) → ZMod 2))
      (fun j => by rw [bitsZ_zero, natBits_zero_val])).1
    refine (wcirc_len_zero (by omega) (phProg_ok _ _ _) hL).trans ?_
    rw [letsSize_phProg]
  unfold phC
  refine (length_wordActC_le _ _ _ _ _ _ _ _ _).trans ?_
  have hc := length_ctwsC_le wd hwL (phList D e pa)
  have hl : (phList D e pa).length = bP e := by simp [phList]
  rw [hl] at hc
  omega

omit [NeZero D] in
theorem length_xorC_le (pa : XorA D e ↪ P) :
    (xorC D e pa).length ≤ 19 * (8 * wcB (xWd D e) (q D e * (6 * Kh D e + 17)) +
      5 * (Kh D e + q D e)) := by
  have hlen : (wcirc (xWd D e) (Kh D e + q D e) (letsProg (Kh D e + q D e)
      (xorEs (Kh D e) (q D e)))).length ≤ wcB (xWd D e) (q D e * (6 * Kh D e + 17)) := by
    have hL := (xorEs_spec (q_lt_two_pow_Kh (D := D) (e := e)) (Nat.two_pow_pos _)
      (bitsZ_bounds (0 : Fin (Kh D e + q D e) → ZMod 2)) (fun j => by rw [bitsZ_zero, natBits_zero_val])).1
    refine (wcirc_len_zero (by omega) (xorEs_blk _ _).letsOK hL).trans ?_
    rw [letsSize_xorEs]
  unfold xorC xorRC
  refine (RCirc.length_lower_le _).trans (Nat.mul_le_mul_left _ ?_)
  refine (length_wordPermRC_le _ _ _ _ _ _ _ _ _ _).trans ?_
  omega

omit [NeZero D] in
theorem length_dgC_le (pa : DgA D e ↪ P) {wd : ℝ → List OG} {L : ℕ}
    (hwL : ∀ β, (wd β).length ≤ L) :
    (dgC D e pa wd).length ≤
      2 * (19 * (4 * wcB (dWd D e) (3 * K₂ D e + 3 * q D e + bF e + 40) + bF e)) +
        bF e * (2 * L + 2) := by
  have hrec := rec_fits D e
  have hQn : Qn D e = 2 ^ q D e := rfl
  have hBn : Bn e = 2 ^ bP e := rfl
  have hm : (Qn D e + 1) * Bn e ≤ 2 ^ K₂ D e := m_le_N.trans hrec
  have hd₀ : dd₀ D e ≤ 2 ^ q D e :=
    Nat.lt_succ_iff.1 (recDec (K₂ D e) (Qn D e) (Bn e) (natBits (K₂ D e) (2 ^ K₂ D e - 1))).2.1.2
  have hlen : (wcirc (dWd D e) (K₂ D e + bF e + q D e) (letsProg (K₂ D e + bF e + q D e)
      (dgP D e))).length ≤ wcB (dWd D e) (3 * K₂ D e + 3 * q D e + bF e + 40) := by
    have hL := (dgProg_spec (b := bF e) hrec (by positivity) hm (by rw [hBn]) q_le_K₂ hd₀
      (by omega)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)
      (bitsZ_bounds (0 : Fin (K₂ D e + bF e + q D e) → ZMod 2))
      (fun j => by rw [bitsZ_zero, natBits_zero_val])
      (fun j => by rw [bitsZ_zero, natBits_zero_val])).1
    refine (wcirc_len_zero (by omega) (dgProg_ok _ _ _ _ _ _ _ _) hL).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (letsSize_dgProg _ _ _ _ _ _ _ _)) _
  unfold dgC
  refine (length_wordActC_le _ _ _ _ _ _ _ _ _).trans ?_
  have hc := length_ctwsC_le wd hwL (dgList D e pa)
  have hl : (dgList D e pa).length = bF e := by simp [dgList]
  rw [hl] at hc
  omega

omit [NeZero D] in
theorem length_nC_le (pa : N0A D e ↪ P) :
    (nC D e pa).length ≤ 2 * (19 * (4 * wcB (nWd D e) (3 * q D e + 7) + 1)) + 4 := by
  have hlen : (wcirc (nWd D e) (q D e + 1) (letsProg (q D e + 1) (n0Prog (q D e)))).length ≤
      wcB (nWd D e) (3 * q D e + 7) := by
    have hL := (n0Prog_spec (Nat.two_pow_pos (q D e)) (bitsZ_bounds (0 : Fin (q D e + 1) → ZMod 2))
      (fun j => by rw [bitsZ_zero, natBits_zero_val])).1
    refine (wcirc_len_zero (by omega) (n0Prog_ok _) hL).trans ?_
    rw [letsSize_n0Prog]
  unfold nC
  refine (length_wordPhaseC_le _ _ _ _ _ _ _ _).trans ?_
  omega

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem length_offWs (w : List OG) :
    ((onWs (fun _ : Fin (q D e) => w)).map (offW D e (P := P))).length = q D e * w.length := by
  rw [ECirc.length_map, onWs, List.length_flatMap]
  simp

omit [NeZero D] [Fintype P] [DecidableEq P] in
theorem length_flagWs (w : List OG) :
    ((onWs (fun _ : Fin 1 => w)).map (flagW D e (P := P))).length = w.length := by
  rw [ECirc.length_map, onWs, List.length_flatMap]
  simp

/-- The bound of `U`. -/
abbrev uB (D e L : ℕ) : ℕ :=
  3 * (8 * q D e + 19 * (8 * wcB (xWd D e) (q D e * (6 * Kh D e + 17)) + 5 * (Kh D e + q D e)) +
    (6 + (2 * (19 * (4 * wcB (dWd D e) (3 * K₂ D e + 3 * q D e + bF e + 40) + bF e)) +
      bF e * (2 * L + 2)))) + 4 + (2 * (19 * (4 * wcB (nWd D e) (3 * q D e + 7) + 1)) + 4) + 6

omit [NeZero D] in
theorem length_uC_le (pD : DgA D e ↪ P) (pX : XorA D e ↪ P) (pN : N0A D e ↪ P)
    {wd : ℝ → List OG} {L : ℕ} (hwL : ∀ β, (wd β).length ≤ L) :
    (uC pD pX pN wd).length ≤ uB D e L := by
  have hA : (aC pD pX wd).length ≤ 8 * q D e + 19 * (8 * wcB (xWd D e) (q D e * (6 * Kh D e + 17)) +
      5 * (Kh D e + q D e)) + (6 + (2 * (19 * (4 * wcB (dWd D e)
        (3 * K₂ D e + 3 * q D e + bF e + 40) + bF e)) + bF e * (2 * L + 2))) := by
    unfold aC hhC crC
    simp only [List.length_append, length_offWs, length_flagWs, length_owAdj]
    have h1 := length_xorC_le pX
    have h2 := length_dgC_le pD hwL
    have hv : vWord.length = 4 := rfl
    have hw : wWord.length = 3 := rfl
    rw [hv, hw]
    omega
  unfold uC
  simp only [List.length_append, ECirc.length_adj, length_zW, length_xW]
  have h3 := length_nC_le pN
  unfold uB
  omega

end Lengths

/-! ### The gate count of the compiled circuit -/

section Count

variable {D e : ℕ} [NeZero D]

omit [NeZero D] in
theorem gates_dOps_le {wd : ℝ → List OG} {L : ℕ} (hwL : ∀ β, (wd β).length ≤ L) :
    EOps.gates (dOps D e wd) ≤ q D e +
      19 * (8 * wcB (subWd D e) (3 * K₂ D e + 3 * q D e + 30) + 5 * (K₂ D e + q D e)) +
      uB D e L +
      (2 * (19 * (4 * wcB (phWd D e) (3 * K₂ D e + 11) + bP e)) + bP e * (2 * L + 2)) +
      19 * (8 * wcB (decWd D) (6 * K₁ D + 13) + 5 * (K₁ D + K₁ D)) := by
  unfold dOps
  simp only [EOps.gates_append, EOps.gates_ofCirc, EOps.gates, ECirc.length_adj]
  have h0 := length_hadC (D := D) (e := e) (P := PoolD D e)
  have h1 := length_subC_le (pSub D e)
  have h2 := length_uC_le (pDg D e) (pXor D e) (pN0 D e) hwL
  have h3 := length_phC_le (pPh D e) hwL
  have h4 := length_decC_le (e := e) (pDec D e)
  omega

omit [NeZero D] in
theorem length_convD (t : Bool) : (convD (D := D) (e := e) t).length ≤ 1 := by
  unfold convD; cases t <;> simp

/-- **The gate count of the compiled circuit.** -/
theorem gates_circE_le {wd : ℝ → List OG} {L : ℕ} (hwL : ∀ β, (wd β).length ≤ L) :
    EOps.gates (circE D e wd) ≤ q D e +
      19 * (8 * wcB (subWd D e) (3 * K₂ D e + 3 * q D e + 30) + 5 * (K₂ D e + q D e)) +
      uB D e L +
      (2 * (19 * (4 * wcB (phWd D e) (3 * K₂ D e + 11) + bP e)) + bP e * (2 * L + 2)) +
      19 * (8 * wcB (decWd D) (6 * K₁ D + 13) + 5 * (K₁ D + K₁ D)) +
      2 * (2 * (19 * (3 * KD D e + 1) + 7 + KD D e)) := by
  have h := gates_ecompile_le (conv := convD (D := D) (e := e)) (c := 1) length_convD (dOps D e wd)
  have hl : EOps.looks (dOps D e wd) = 2 := by
    simp [dOps, EOps.looks_append, EOps.looks_ofCirc, EOps.looks]
  rw [hl] at h
  have h2 := gates_dOps_le (D := D) (e := e) hwL
  unfold circE
  omega

end Count

/-! ### A polynomial bound -/

section Poly

/-- The gate count as a polynomial in the parameters. -/
def costF (q K₁ K₂ Kh bP bF L KD : ℕ) : ℕ :=
  q + 19 * (8 * (2 + 6 * (3 * K₂ + 4) ^ 2 * (3 * K₂ + 3 * q + 30)) + 5 * (K₂ + q)) +
  (3 * (8 * q + 19 * (8 * (2 + 6 * (Kh + 3) ^ 2 * (q * (6 * Kh + 17))) + 5 * (Kh + q)) +
    (6 + (2 * (19 * (4 * (2 + 6 * (3 * K₂ + 4) ^ 2 * (3 * K₂ + 3 * q + bF + 40)) + bF)) +
      bF * (2 * L + 2)))) + 4 +
    (2 * (19 * (4 * (2 + 6 * (q + 4) ^ 2 * (3 * q + 7)) + 1)) + 4) + 6) +
  (2 * (19 * (4 * (2 + 6 * (K₂ + 3) ^ 2 * (3 * K₂ + 11)) + bP)) + bP * (2 * L + 2)) +
  19 * (8 * (2 + 6 * (K₁ + 4) ^ 2 * (6 * K₁ + 13)) + 5 * (K₁ + K₁)) +
  2 * (2 * (19 * (3 * KD + 1) + 7 + KD))

theorem costF_mono {q K₁ K₂ Kh bP bF L KD q' K₁' K₂' Kh' bP' bF' L' KD' : ℕ}
    (h1 : q ≤ q') (h2 : K₁ ≤ K₁') (h3 : K₂ ≤ K₂') (h4 : Kh ≤ Kh') (h5 : bP ≤ bP') (h6 : bF ≤ bF')
    (h7 : L ≤ L') (h8 : KD ≤ KD') :
    costF q K₁ K₂ Kh bP bF L KD ≤ costF q' K₁' K₂' Kh' bP' bF' L' KD' := by
  unfold costF
  gcongr

theorem costF_N {N : ℕ} (hN : 1 ≤ N) : costF N N N N N N N (4 * N) ≤ 10 ^ 7 * N ^ 4 := by
  have h1 : N ≤ N ^ 4 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have h2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have h3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
  have h0 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN
  unfold costF
  ring_nf
  omega

variable {D e : ℕ} [NeZero D]

omit [NeZero D] in
theorem Kh_le_q : Kh D e ≤ q D e := by
  unfold Kh
  exact Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := q D e); omega)

/-- **A polynomial gate count**: for rotation words of length at most `L`, the circuit of
Corollary D.2 has at most `10^7 (K₂ + L)^4` elementary gates, `K₂ = 2⌈log₂ D⌉ + 5e + 22`. -/
theorem gates_circE_poly {wd : ℝ → List OG} {L : ℕ} (hwL : ∀ β, (wd β).length ≤ L) :
    EOps.gates (circE D e wd) ≤ 10 ^ 7 * (K₂ D e + L) ^ 4 := by
  have h := gates_circE_le (D := D) (e := e) hwL
  have hq : q D e ≤ K₂ D e := q_le_K₂
  have hK₁ : K₁ D ≤ q D e := by unfold K₁ q; omega
  have hbP : bP e ≤ K₂ D e := by unfold K₂ q bP; omega
  have hbF : bF e ≤ K₂ D e := by unfold K₂ q bP bF; omega
  have hKh : Kh D e ≤ q D e := Kh_le_q
  have hKD : KD D e ≤ 4 * (K₂ D e + L) := by
    show K₁ D + (K₂ D e + (Kh D e + bF e)) ≤ _
    omega
  have hN : 1 ≤ K₂ D e + L := by unfold K₂; omega
  have hc : EOps.gates (circE D e wd) ≤ costF (q D e) (K₁ D) (K₂ D e) (Kh D e) (bP e) (bF e) L
      (KD D e) := h
  refine hc.trans ((costF_mono (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hKD).trans (costF_N hN))

end Poly

end Elem

end LinearQuerySynthesis
