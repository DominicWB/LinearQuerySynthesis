/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrSize
import LinearQuerySynthesis.Refined.ColSize
import LinearQuerySynthesis.BitCostBound

set_option autoImplicit false

/-!
# Linear envelopes of the parameters

With `X = n + p + 1` and the envelope `U = 16384 X`, every length parameter of the refined
construction is at most `U`: the multiset bound `L`, the precision `D`, the field degree `m`, the
word fields `K₁`, `K₂`, `K_h`, `b_F`, the offsets `q`, the angle and phase precisions, the number
of levels `J`, the input and level scales, and the word length `W_h` of the first stage.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GateX

open Bin

variable (n p : ℕ)

/-- The envelope of the length parameters. -/
def U : ℕ := 16384 * (n + p + 1)

theorem U_ge : n + p + 1 ≤ U n p := by unfold U; omega

theorem one_le_U : 1 ≤ U n p := by unfold U; omega

theorem L_le : Prm.L n p ≤ 191 * (n + p + 1) := by have := Prm.L_le' n p; omega

theorem D_le : Prm.D n p ≤ 275 * (n + p + 1) := by have := Prm.D_le' n p; omega

theorem lam_le : Prm.lam n p ≤ 3 * (n + p + 1) := by have := Prm.lam_le' n p; omega

theorem J_le : Prm.J n ≤ 180 * (n + p + 1) := by have := Prm.J_le n; omega

theorem m_le : fieldDeg n ≤ n + p + 1 := by unfold fieldDeg; omega

theorem K₁_le : Prm.K₁ n p ≤ 195 * (n + p + 1) := by
  have := Prm.K₁_le' n p; have := L_le n p; omega

theorem qQ_le : Prm.qQ n p ≤ 748 * (n + p + 1) := by
  have := K₁_le n p; have := D_le n p; unfold Prm.qQ; omega

theorem K₂_le : Prm.K₂ n p ≤ 1776 * (n + p + 1) := by
  have := Prm.K₂_le' n p; have := K₁_le n p; have := D_le n p; omega

theorem Kh_le : Prm.Kh n p ≤ 748 * (n + p + 1) := by
  have h : Prm.Kh n p ≤ Prm.qQ n p := by
    unfold Prm.Kh
    refine Nat.clog_le_of_le_pow ?_
    have : 1 ≤ Prm.qQ n p := by unfold Prm.qQ; omega
    have := Nat.lt_two_pow_self (n := Prm.qQ n p)
    omega
  have := qQ_le n p; omega

theorem bF_le : Prm.bF n p ≤ 280 * (n + p + 1) := by have := D_le n p; unfold Prm.bF; omega

theorem bB_le : Prm.bB n p ≤ 278 * (n + p + 1) := by have := D_le n p; unfold Prm.bB; omega

theorem prec_le : Prm.prec n p ≤ 570 * (n + p + 1) := by have := D_le n p; unfold Prm.prec; omega

theorem bR_le : Prm.bR n p ≤ 300 * (n + p + 1) := by
  have := D_le n p; have := lam_le n p; unfold Prm.bR; omega

theorem Dτ_le : Prm.Dτ n p ≤ 300 * (n + p + 1) := by
  have := D_le n p; have := lam_le n p; unfold Prm.Dτ; omega

theorem es_le : estar (Prm.L n p) ≤ 383 * (n + p + 1) := by
  have := estar_le (Prm.L n p); have := L_le n p; omega

theorem tP_le : PrmB.tP n p ≤ 1205 * (n + p + 1) := by
  have := Dτ_le n p; have := J_le n p; unfold PrmB.tP; omega

theorem eP_le : PrmB.eP n p ≤ 2020 * (n + p + 1) := by
  have := tP_le n p; unfold PrmB.eP Prm.inExp; omega

theorem eS_le (l : ℕ) : PrmB.eS n p l ≤ 2020 * (n + p + 1) := (PrmB.eS_le n p l).trans (eP_le n p)

theorem bZ_le : PrmB.bZ n p ≤ 1067 * (n + p + 1) := by
  have := D_le n p; have := es_le n p; have := lam_le n p; unfold PrmB.bZ; omega

theorem Wh_le : PrmB.Wh n p ≤ 11182 * (n + p + 1) := PrmB.Wh_le n p

/-- **Every length parameter is at most the envelope `U = 16384 (n + p + 1)`.** -/
theorem env :
    Prm.L n p ≤ U n p ∧ Prm.D n p ≤ U n p ∧ Prm.lam n p ≤ U n p ∧ Prm.J n ≤ U n p ∧
    fieldDeg n ≤ U n p ∧ Prm.K₁ n p ≤ U n p ∧ Prm.qQ n p ≤ U n p ∧ Prm.K₂ n p ≤ U n p ∧
    Prm.Kh n p ≤ U n p ∧ Prm.bF n p ≤ U n p ∧ Prm.bB n p ≤ U n p ∧ Prm.prec n p ≤ U n p ∧
    Prm.bR n p ≤ U n p ∧ estar (Prm.L n p) ≤ U n p ∧ PrmB.eP n p ≤ U n p ∧
    PrmB.bZ n p ≤ U n p ∧ PrmB.Wh n p ≤ U n p ∧ (∀ l, PrmB.eS n p l ≤ U n p) := by
  have hU : U n p = 16384 * (n + p + 1) := rfl
  have := L_le n p; have := D_le n p; have := lam_le n p; have := J_le n p; have := m_le n p
  have := K₁_le n p; have := qQ_le n p; have := K₂_le n p; have := Kh_le n p; have := bF_le n p
  have := bB_le n p; have := prec_le n p; have := bR_le n p; have := es_le n p
  have := eP_le n p; have := bZ_le n p; have := Wh_le n p
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    fun l => by have := eS_le n p l; omega⟩

theorem U_big : 16384 ≤ U n p := by unfold U; omega

/-! ### Monomials in `U` and `N` -/

/-- The monomial `U^a N^b`. -/
def M (U N a b : ℕ) : ℕ := U ^ a * N ^ b

section Mono

variable {U N : ℕ}

theorem M_mono (hU : 1 ≤ U) (hN : 1 ≤ N) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    M U N a b ≤ M U N a' b' :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hU ha) (Nat.pow_le_pow_right hN hb)

theorem M_mul (a b c d : ℕ) : M U N a b * M U N c d = M U N (a + c) (b + d) := by
  unfold M; rw [pow_add, pow_add]; ring

theorem M_00 : M U N 0 0 = 1 := by simp [M]

theorem M_10 : M U N 1 0 = U := by simp [M]

theorem M_01 : M U N 0 1 = N := by simp [M]

theorem M_20 : M U N 2 0 = U * U := by simp [M, sq]

theorem M_pos (hU : 1 ≤ U) (hN : 1 ≤ N) (a b : ℕ) : 1 ≤ M U N a b := by
  have := M_mono hU hN (Nat.zero_le a) (Nat.zero_le b); rw [M_00] at this; exact this

/-- Products of bounded quantities. -/
theorem bmul {x y k k' a b c d : ℕ} (hx : x ≤ k * M U N a b) (hy : y ≤ k' * M U N c d) :
    x * y ≤ (k * k') * M U N (a + c) (b + d) := by
  calc x * y ≤ (k * M U N a b) * (k' * M U N c d) := Nat.mul_le_mul hx hy
    _ = (k * k') * M U N (a + c) (b + d) := by rw [← M_mul]; ring

/-- Raising the exponents. -/
theorem blift (hU : 1 ≤ U) (hN : 1 ≤ N) {x k a b : ℕ} (a' b' : ℕ) (hx : x ≤ k * M U N a b)
    (ha : a ≤ a') (hb : b ≤ b') : x ≤ k * M U N a' b' :=
  hx.trans (Nat.mul_le_mul_left _ (M_mono hU hN ha hb))

/-- Powers of bounded quantities. -/
theorem bpow {x k a b : ℕ} (hx : x ≤ k * M U N a b) (j : ℕ) :
    x ^ j ≤ k ^ j * M U N (a * j) (b * j) := by
  induction j with
  | zero => simp [M]
  | succ j ih =>
    rw [pow_succ, pow_succ, show a * (j + 1) = a * j + a by ring,
      show b * (j + 1) = b * j + b by ring]
    exact bmul ih hx

theorem bU {x : ℕ} (h : x ≤ U) : x ≤ 1 * M U N 1 0 := by rw [M_10]; omega

theorem bN {x : ℕ} (h : x ≤ N) : x ≤ 1 * M U N 0 1 := by rw [M_01]; omega

theorem bkU {x k : ℕ} (h : x ≤ k * U) : x ≤ k * M U N 1 0 := by rw [M_10]; exact h

theorem bkN {x k : ℕ} (h : x ≤ k * N) : x ≤ k * M U N 0 1 := by rw [M_01]; exact h

theorem bC {x c : ℕ} (h : x ≤ c) : x ≤ c * M U N 0 0 := by rw [M_00]; omega

end Mono

/-! ### The word lengths -/

theorem WR_le : AddrR.WR n p ≤ 256 * (U n p * U n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have h1 : AddrR.tD n p ≤ 15 * U n p := by unfold AddrR.tD AddrR.Aq; omega
  have h3 : AddrR.tD n p * (11 * Prm.L n p + 26) ≤ 15 * U n p * (12 * U n p) :=
    Nat.mul_le_mul h1 (by omega)
  have h4 : (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) ≤ (3 * U n p) * (2 * U n p) :=
    Nat.mul_le_mul (by unfold GtC.pF; omega) (by omega)
  have e1 : 15 * U n p * (12 * U n p) = 180 * (U n p * U n p) := by ring
  have e2 : 3 * U n p * (2 * U n p) = 6 * (U n p * U n p) := by ring
  have hUU : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  unfold AddrR.WR; simp only [GtC.Ks, GtC.sF]
  omega

theorem WC_le : AddrC.WC n p ≤ 256 * (U n p * U n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have h1 : AddrC.VC n p ≤ 25 * U n p := by unfold AddrC.VC AddrC.AC AddrC.eScC; omega
  have h3 : (Prm.prec n p + 3) * (Prm.bB n p + 1) ≤ (2 * U n p) * (2 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) ≤ (3 * U n p) * (2 * U n p) :=
    Nat.mul_le_mul (by unfold GtC.pF; omega) (by omega)
  have e1 : 2 * U n p * (2 * U n p) = 4 * (U n p * U n p) := by ring
  have e2 : 3 * U n p * (2 * U n p) = 6 * (U n p * U n p) := by ring
  have hUU : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  unfold AddrC.WC; simp only [GtC.Ks, GtC.sF]
  omega

theorem WT_le : AddrT.WT n p ≤ 256 * (U n p * U n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have hd := (Prm.ok n p).hd0'
  have he0 := heS 0
  have h1 : (AddrT.tP n p 0).V0 ≤ 18 * U n p := by
    simp only [TmC.TPar.V0, AddrT.tP, AddrT.aT, AddrT.eSc, AddrT.eT]; omega
  have h3 : (Prm.prec n p + 3) * (Prm.bB n p + 1) ≤ (2 * U n p) * (2 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (GtC.pF (Prm.bF n p) + 3) * (Prm.bF n p + 1) ≤ (3 * U n p) * (2 * U n p) :=
    Nat.mul_le_mul (by unfold GtC.pF; omega) (by omega)
  have e1 : 2 * U n p * (2 * U n p) = 4 * (U n p * U n p) := by ring
  have e2 : 3 * U n p * (2 * U n p) = 6 * (U n p * U n p) := by ring
  have hUU : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  unfold AddrT.WT; simp only [GtC.Ks, GtC.sF, AddrT.dT, AddrT.eT, AddrT.aT, AddrT.eSc]
  omega

end GateX

end Refined

end LinearQuerySynthesis
