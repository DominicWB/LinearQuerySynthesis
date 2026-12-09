/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ParamX
import LinearQuerySynthesis.Refined.AddrMainR
import LinearQuerySynthesis.Refined.RowSize

set_option autoImplicit false

/-!
# The sizes of the four stage programs in terms of the envelope

With `U = 16384 (n + p + 1)` and `N = 2^n`:

* `AddrT.progT_size`, `GateX.ST_le`: the terminal program has size at most `128 U²`;
* `GateX.SC_le`: the column program has size at most `c U³ N²`;
* `GateX.SR_le`: the erasure program has size at most `c U⁹ N²`;
* `GateX.S1_le`: the program of the first stage has size at most `415552 N³ + c U⁷ N²`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrT

open SLC SLC.WExp XC FbC

variable (n p : ℕ)

theorem size_preW (u : ℕ) : (preW n p u).size ≤ 3 * Prm.K₁ n p + 6 := by
  unfold preW
  split_ifs with h1 h2
  · rw [DecC.size_bitE]; simp [WExp.size]
  · rw [DecC.size_sumF_const (c := 2) (fun _ => by simp [WExp.size])]; omega
  · simp [WExp.size]

theorem size_msrc (u : ℕ) : (msrc n p u).size ≤ 1 := by
  unfold msrc; split_ifs <;> simp [WExp.size]

/-- The size bound of the terminal block. -/
def termB : ℕ :=
  ((T n p).nPre + 5) * (T n p).S0 + 2 * ((3 * Prm.bB n p + 8) * (3 * Prm.bB n p + 20)) +
    2 * ((Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) + 15 * (Prm.qQ n p + 2 * Prm.bF n p + 12) +
      (3 * Prm.bF n p + 8) * (3 * Prm.bF n p + 20) + 2)

/-- **The size of the program of the terminal stage.** -/
theorem progT_size :
    xletsSize (progT n p) ≤ (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 6) + termB n p + 1 := by
  rw [progT, xletsSize_map_e, progW, letsSize_append, letsSize_append]
  have h1 : letsSize (List.ofFn fun u : Fin (Prm.K₁ n p + 2) => preW n p u) ≤
      (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 6) := letsSize_ofFn_le fun u => size_preW n p u
  have h2 := (T n p).letsSize_Term (pr := pr n p) (p1 := KMt n p + 1) (p2 := KMt n p + 2)
    (o := oTm n p) (size_msrc n p) (Prm.ok n p).hd0
  have h3 : letsSize [finW n p] = 1 := by simp [letsSize, finW, WExp.size]
  have e2 : ((T n p).nPre + 5) * (T n p).S0 + 2 * ((3 * (T n p).bB + 8) * (3 * (T n p).bB + 20)) +
      2 * (((T n p).qQ + 7) * (3 * (T n p).qQ + 7) + 15 * ((T n p).qQ + 2 * (T n p).bF + 12) +
        (3 * (T n p).bF + 8) * (3 * (T n p).bF + 20) + 2) = termB n p := rfl
  omega

end AddrT

namespace GateX

variable (n p : ℕ)

/-- **The terminal program has size at most `128 U²`.** -/
theorem ST_le : XC.xletsSize (AddrT.progT n p) ≤ 128 * (U n p * U n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have hd := (Prm.ok n p).hd0'
  have h0 := AddrT.progT_size n p
  have hUU : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  have h1 : (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 6) ≤ (2 * U n p) * (4 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : ((AddrT.T n p).nPre + 5) * (AddrT.T n p).S0 ≤ 2070 * (29 * U n p) := by
    apply Nat.mul_le_mul
    · simp only [TmC.TPar.nPre, AddrT.tP, AddrT.dT]; omega
    · simp only [TmC.TPar.S0, AddrT.tP, AddrT.dT]; omega
  have h3 : (3 * Prm.bB n p + 8) * (3 * Prm.bB n p + 20) ≤ (4 * U n p) * (4 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (Prm.qQ n p + 7) * (3 * Prm.qQ n p + 7) ≤ (2 * U n p) * (4 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : (3 * Prm.bF n p + 8) * (3 * Prm.bF n p + 20) ≤ (4 * U n p) * (4 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 2 * U n p * (4 * U n p) = 8 * (U n p * U n p) := by ring
  have e3 : 4 * U n p * (4 * U n p) = 16 * (U n p * U n p) := by ring
  unfold AddrT.termB at h0
  omega

/-! ### The column stage -/

theorem colB_le {i : ℕ} (hi : i < Prm.J n) :
    AddrC.colB n p i ≤ 4096 * (U n p * U n p * (2 ^ n * 2 ^ n)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hks : AddrC.kL n i + AddrC.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have hk : AddrC.kL n i ≤ 2 ^ n := by omega
  have hs : AddrC.sL n i ≤ 2 ^ n := by omega
  have hK : AddrC.eK n p ≤ U n p := hes
  have hNN : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self _
  have huu : U n p ≤ U n p * U n p := Nat.le_mul_self _
  have hTUU : U n p * U n p ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hTNN : 2 ^ n * 2 ^ n ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_left _ (by have := U_big n p; positivity)
  have hTUNN : U n p * (2 ^ n * 2 ^ n) ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul_right _ huu
  have hTUN : U n p * 2 ^ n ≤ U n p * (2 ^ n * 2 ^ n) := Nat.mul_le_mul_left _ hNN
  have p1 : AddrC.sL n i * AddrC.sL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hs hs
  have p2 : AddrC.sL n i * AddrC.kL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hs hk
  have p3 : AddrC.sL n i * AddrC.eK n p ≤ 2 ^ n * U n p := Nat.mul_le_mul hs hK
  have p4 : Prm.L n p * AddrC.sL n i ≤ U n p * 2 ^ n := Nat.mul_le_mul hL hs
  have p5 : Prm.L n p * AddrC.kL n i ≤ U n p * 2 ^ n := Nat.mul_le_mul hL hk
  have p6 : Prm.L n p * AddrC.sL n i * AddrC.sL n i ≤ U n p * 2 ^ n * 2 ^ n :=
    Nat.mul_le_mul p4 hs
  have p7 : Prm.L n p * AddrC.kL n i * AddrC.sL n i ≤ U n p * 2 ^ n * 2 ^ n :=
    Nat.mul_le_mul p5 hs
  have p8 : Prm.bB n p * Prm.bB n p ≤ U n p * U n p := Nat.mul_le_mul hbB hbB
  have p9 : Prm.qQ n p * Prm.qQ n p ≤ U n p * U n p := Nat.mul_le_mul hqQ hqQ
  have p10 : Prm.bF n p * Prm.bF n p ≤ U n p * U n p := Nat.mul_le_mul hbF hbF
  unfold AddrC.colB
  simp only [ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP,
    ClC.CPar.oM, ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs,
    ClC.CPar.nA, ClC.CPar.d, ClC.CPar.D, ClC.CPar.nZ, AddrC.cP]
  linarith

theorem blkCB_le {i : ℕ} (hi : i < Prm.J n) :
    AddrC.blkCB n p i ≤ 8192 * (U n p * U n p * (2 ^ n * 2 ^ n)) := by
  have h := colB_le n p hi
  have hK₁ := (env n p).2.2.2.2.2.1
  have hU := U_big n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 5) ≤ (2 * U n p) * (4 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 2 * U n p * (4 * U n p) = 8 * (U n p * U n p) := by ring
  have hT : U n p * U n p ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hT1 : 16384 ≤ U n p * U n p := le_trans hU (Nat.le_mul_self _)
  unfold AddrC.blkCB
  omega

/-- **The column program has size at most `8193 U³ N²`.** -/
theorem SC_le : XC.xletsSize (AddrC.progC n p) ≤ 8193 * (U n p * (U n p * U n p * (2 ^ n * 2 ^ n))) := by
  have h0 := AddrC.progC_size n p
  have h1 : ∑ i ∈ Finset.range (Prm.J n), AddrC.blkCB n p i ≤
      ∑ _i ∈ Finset.range (Prm.J n), 8192 * (U n p * U n p * (2 ^ n * 2 ^ n)) :=
    Finset.sum_le_sum fun i hi => blkCB_le n p (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have hJ := (env n p).2.2.2.1
  have hU := U_big n p
  have hT : 16384 ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    le_trans hU (le_trans (Nat.le_mul_self _) (Nat.le_mul_of_pos_right _ (by positivity)))
  have h2 : Prm.J n * (8192 * (U n p * U n p * (2 ^ n * 2 ^ n))) ≤
      U n p * (8192 * (U n p * U n p * (2 ^ n * 2 ^ n))) := Nat.mul_le_mul_right _ hJ
  have h3 : U n p * 16384 ≤ U n p * (U n p * U n p * (2 ^ n * 2 ^ n)) := Nat.mul_le_mul_left _ hT
  have e1 : U n p * (8192 * (U n p * U n p * (2 ^ n * 2 ^ n))) =
      8192 * (U n p * (U n p * U n p * (2 ^ n * 2 ^ n))) := by ring
  omega

/-! ### The erasure stage -/

theorem rowB_le {i : ℕ} (hi : i < Prm.J n) :
    AddrR.rowB n p i ≤ 4096 * (U n p * U n p * (2 ^ n * 2 ^ n)) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hks : AddrR.kL n i + AddrR.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have hk : AddrR.kL n i ≤ 2 ^ n := by omega
  have hs : AddrR.sL n i ≤ 2 ^ n := by omega
  have hNN : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self _
  have huu : U n p ≤ U n p * U n p := Nat.le_mul_self _
  have hTUU : U n p * U n p ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hTNN : 2 ^ n * 2 ^ n ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_left _ (by have := U_big n p; positivity)
  have hTUNN : U n p * (2 ^ n * 2 ^ n) ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.mul_le_mul_right _ huu
  have hTUN : U n p * 2 ^ n ≤ U n p * (2 ^ n * 2 ^ n) := Nat.mul_le_mul_left _ hNN
  have p1 : AddrR.sL n i * AddrR.sL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hs hs
  have p2 : AddrR.sL n i * AddrR.kL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hs hk
  have p3 : AddrR.kL n i * AddrR.kL n i ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hk hk
  have p4 : Prm.L n p * AddrR.sL n i ≤ U n p * 2 ^ n := Nat.mul_le_mul hL hs
  have p5 : Prm.L n p * AddrR.kL n i ≤ U n p * 2 ^ n := Nat.mul_le_mul hL hk
  have p6 : Prm.L n p * Prm.L n p ≤ U n p * U n p := Nat.mul_le_mul hL hL
  have p9 : Prm.qQ n p * Prm.qQ n p ≤ U n p * U n p := Nat.mul_le_mul hqQ hqQ
  have p10 : Prm.bF n p * Prm.bF n p ≤ U n p * U n p := Nat.mul_le_mul hbF hbF
  unfold AddrR.rowB
  simp only [RwC.RPar.nPre, RwC.RPar.oD, RwC.RPar.oC, RwC.RPar.oB, RwC.RPar.nA, RwC.RPar.X, AddrR.rP]
  linarith

theorem decB_le {i : ℕ} (hi : i < Prm.J n) :
    AddrR.decB n p i ≤ 920 * (U n p ^ 8 * (2 ^ n * 2 ^ n)) := by
  have hks : AddrR.kL n i + AddrR.sL n i ≤ 2 ^ n := AddrR.kL_le n hi
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hL := L_le n p
  have hm := m_le n p
  have hUd : U n p = 16384 * (n + p + 1) := rfl
  have h1 : (AddrR.sL n i + 1) * (Prm.L n p + 1) * (Prm.L n p + fieldDeg n + 1) ^ 7 ≤
      (2 * 2 ^ n) * U n p * U n p ^ 7 :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) 7)
  have e1 : 2 * 2 ^ n * U n p * U n p ^ 7 = 2 * (2 ^ n * U n p ^ 8) := by ring
  have h2 : 2 ^ n * U n p ^ 8 ≤ U n p ^ 8 * (2 ^ n * 2 ^ n) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_self _)
  unfold AddrR.decB
  omega

theorem blkB_le {i : ℕ} (hi : i < Prm.J n) :
    AddrR.blkB n p i ≤ 8192 * (U n p ^ 8 * (2 ^ n * 2 ^ n)) := by
  have h1 := rowB_le n p hi
  have h2 := decB_le n p hi
  have hK₁ := (env n p).2.2.2.2.2.1
  have hU := U_big n p
  have h3 : (Prm.K₁ n p + 2) * (3 * Prm.K₁ n p + 11) ≤ (2 * U n p) * (4 * U n p) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : 2 * U n p * (4 * U n p) = 8 * (U n p * U n p) := by ring
  have h4 : U n p * U n p * (2 ^ n * 2 ^ n) ≤ U n p ^ 8 * (2 ^ n * 2 ^ n) := by
    apply Nat.mul_le_mul_right
    rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h5 : U n p * U n p ≤ U n p * U n p * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : 16384 ≤ U n p * U n p := le_trans hU (Nat.le_mul_self _)
  unfold AddrR.blkB
  omega

/-- **The erasure program has size at most `8193 U⁹ N²`.** -/
theorem SR_le : XC.xletsSize (AddrR.progR n p) ≤ 8193 * (U n p * (U n p ^ 8 * (2 ^ n * 2 ^ n))) := by
  have h0 := AddrR.progR_size n p
  have h1 : ∑ i ∈ Finset.range (Prm.J n), AddrR.blkB n p i ≤
      ∑ _i ∈ Finset.range (Prm.J n), 8192 * (U n p ^ 8 * (2 ^ n * 2 ^ n)) :=
    Finset.sum_le_sum fun i hi => blkB_le n p (Finset.mem_range.mp hi)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
  have hJ := (env n p).2.2.2.1
  have hU := U_big n p
  have hT : 16384 ≤ U n p ^ 8 * (2 ^ n * 2 ^ n) :=
    le_trans hU (le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_mul_of_pos_right _ (by positivity)))
  have h2 : Prm.J n * (8192 * (U n p ^ 8 * (2 ^ n * 2 ^ n))) ≤
      U n p * (8192 * (U n p ^ 8 * (2 ^ n * 2 ^ n))) := Nat.mul_le_mul_right _ hJ
  have h3 : U n p * 16384 ≤ U n p * (U n p ^ 8 * (2 ^ n * 2 ^ n)) := Nat.mul_le_mul_left _ hT
  have e1 : U n p * (8192 * (U n p ^ 8 * (2 ^ n * 2 ^ n))) =
      8192 * (U n p * (U n p ^ 8 * (2 ^ n * 2 ^ n))) := by ring
  omega

/-! ### The first stage -/

theorem bgrid_le : bgridBits (Prm.L n p) (fieldDeg n) ≤ U n p + U n p * (U n p * U n p) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  unfold bgridBits
  have h1 : ∑ u : Fin (Prm.L n p), eu (Prm.L n p) (u + 1) ≤ Prm.L n p * estar (Prm.L n p) := by
    calc ∑ u : Fin (Prm.L n p), eu (Prm.L n p) (u + 1)
        ≤ ∑ _u : Fin (Prm.L n p), estar (Prm.L n p) :=
          Finset.sum_le_sum fun u _ => Bin.eu_le_estar (by omega) (by have := u.2; omega)
      _ = Prm.L n p * estar (Prm.L n p) := by simp
  have h2 : fieldDeg n * (∑ u : Fin (Prm.L n p), eu (Prm.L n p) (u + 1)) ≤
      U n p * (U n p * U n p) :=
    Nat.mul_le_mul hm (h1.trans (Nat.mul_le_mul hL hes))
  omega

theorem U4_ge : 16384 * (U n p * U n p) ≤ U n p ^ 4 := by
  have hU := U_big n p
  rw [show U n p ^ 4 = U n p * U n p * (U n p * U n p) by ring]
  exact Nat.mul_le_mul_right _ (le_trans hU (Nat.le_mul_self _))

theorem w_le : Bin.PrmB.w n p ≤ 2 * U n p ^ 4 := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have hb := bgrid_le n p
  have hKW : Prm.KW n p = Prm.K₂ n p + (Prm.Kh n p + Prm.bF n p) := rfl
  have h1 : Prm.J n * (6 * Prm.K₁ n p + 4 * Prm.KW n p + 1 + bgridBits (Prm.L n p) (fieldDeg n)) ≤
      U n p * (20 * U n p + U n p * (U n p * U n p)) :=
    Nat.mul_le_mul hJ (by omega)
  have e1 : U n p * (20 * U n p + U n p * (U n p * U n p)) = 20 * (U n p * U n p) + U n p ^ 4 := by
    ring
  have h2 : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  have h3 := U4_ge n p
  unfold Bin.PrmB.w
  omega

theorem AN_le' : AddrP.AN n p ≤ 3 * U n p ^ 4 := by
  have h := AddrP.AN_le n p
  have hw := w_le n p
  have hJ := (env n p).2.2.2.1
  have hU := U_big n p
  have hn : n ≤ U n p := by unfold U; omega
  have hc : Nat.clog 2 (8 * (Prm.J n + 1) + 1) ≤ 8 * (Prm.J n + 1) + 1 :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2 : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  have h3 := U4_ge n p
  omega

theorem FD_le : AddrP.FD n p ≤ 2 * U n p ^ 3 := by
  rw [AddrP.FD_eq']
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have h1 : Prm.J n * (Prm.L n p * fieldDeg n + 16) ≤ U n p * (U n p * U n p + 16) :=
    Nat.mul_le_mul hJ (by have := Nat.mul_le_mul hL hm; omega)
  have e1 : U n p * (U n p * U n p + 16) = U n p ^ 3 + 16 * U n p := by ring
  have h3 : 16384 * U n p ≤ U n p ^ 3 := by
    rw [show U n p ^ 3 = U n p * U n p * U n p by ring]
    calc 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
      _ ≤ U n p * U n p * U n p := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem nCh_le : AddrP.nCh n p ≤ 2 * U n p ^ 3 + 2 * (2 ^ n * 2 ^ n) := by
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  simp only [AddrP.nCh, ChainC.inCh, Prm.dimR_top]
  have h1 : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ U n p * (1 + U n p * U n p) :=
    Nat.mul_le_mul hJ (by have := Nat.mul_le_mul hL hm; omega)
  have e1 : U n p * (1 + U n p * U n p) = U n p + U n p ^ 3 := by ring
  have hU := U_big n p
  have h3 : U n p ≤ U n p ^ 3 := Nat.le_self_pow (by norm_num) _
  omega

/-- **The program of the first stage has size at most `415552 N³ + 512 U⁷ N²`.** -/
theorem S1_le (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    XC.xletsSize (AddrP.prog n p M) ≤
      415552 * (2 ^ n) ^ 3 + 512 * (U n p ^ 7 * (2 ^ n * 2 ^ n)) := by
  have h0 := AddrP.prog_size n p M
  have hAN := AN_le' n p
  have hFD := FD_le n p
  have hnC := nCh_le n p
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    env n p
  have hU := U_big n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : AddrP.AN n p * AddrP.FD n p ≤ (3 * U n p ^ 4) * (2 * U n p ^ 3) :=
    Nat.mul_le_mul hAN hFD
  have hLm := Nat.mul_le_mul hL hm
  have hUU : 16384 * U n p ≤ U n p * U n p := Nat.mul_le_mul_right _ hU
  have h2 : 2 ^ n * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1) ≤
      2 ^ n * (2 * (U n p * U n p)) := Nat.mul_le_mul_left _ (by omega)
  have h3 : Prm.J n * AddrP.Bsz n ≤ U n p * (7 * 2 ^ n) :=
    Nat.mul_le_mul hJ (by unfold AddrP.Bsz AddrP.Nm; omega)
  have h4 : 3 * 2 ^ n + 7 * Prm.K₁ n p + 8 ≤ 18 * (U n p * 2 ^ n) := by
    have : U n p ≤ U n p * 2 ^ n := Nat.le_mul_of_pos_right _ hN
    have : 2 ^ n ≤ U n p * 2 ^ n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h5 : Prm.J n * AddrP.Bsz n * (3 * 2 ^ n + 7 * Prm.K₁ n p + 8) ≤
      U n p * (7 * 2 ^ n) * (18 * (U n p * 2 ^ n)) := Nat.mul_le_mul h3 h4
  have l1 : U n p ^ 7 ≤ U n p ^ 7 * (2 ^ n * 2 ^ n) := Nat.le_mul_of_pos_right _ (by positivity)
  have l2 : U n p ^ 4 ≤ U n p ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have l3 : U n p ^ 3 ≤ U n p ^ 7 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have l4 : U n p ≤ U n p ^ 7 := Nat.le_self_pow (by norm_num) _
  have l5 : 2 ^ n * 2 ^ n ≤ U n p ^ 7 * (2 ^ n * 2 ^ n) :=
    Nat.le_mul_of_pos_left _ (by have := U_big n p; positivity)
  have l6 : U n p * U n p * (2 ^ n * 2 ^ n) ≤ U n p ^ 7 * (2 ^ n * 2 ^ n) := by
    apply Nat.mul_le_mul_right
    rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have l7 : 2 ^ n * (U n p * U n p) ≤ U n p * U n p * (2 ^ n * 2 ^ n) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_self _)
  have l8 : 1 ≤ U n p := by omega
  linarith

end GateX

end Refined

end LinearQuerySynthesis
