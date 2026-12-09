import LinearQuerySynthesis.Consistency.Generation.CampW9a.ColSize
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.ExactSize
import LinearQuerySynthesis.Refined.ParamX
import LinearQuerySynthesis.Refined.ChanW

/-! Supporting definitions and lemmas (`pW_size`, `TermA_size`, `size_preWA`, `progTA_size`, `WTA_pos`, `WTA_le`, ...). -/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

end Refined

/-! ### The size of the terminal block without angle blocks -/

namespace TmA

open SLC SLC.WExp Exec FbC TmC Refined Refined.XC

variable (T : TPar) (q r β Kh : ℕ)

theorem pW_size (p1 p2 o u : ℕ) : (pW T q p1 p2 o u).size ≤ 7 * (T.K₁ + 2 * (q + 1)) + 40 := by
  have b1 := TPar.size_bitDot (o + T.oS1 + 2) 0 T.K₁
  have b2 := TPar.size_bitDot (o + T.oS1) T.K₁ (q + 1)
  have b3 := TPar.size_bitDot (o + T.oS1 + 1) (T.K₁ + (q + 1)) (q + 1)
  have c2 := TPar.size_bitDot (o + T.oS2) T.K₁ (q + 1)
  have c3 := TPar.size_bitDot (o + T.oS2 + 1) (T.K₁ + (q + 1)) (q + 1)
  unfold pW
  split_ifs
  · simp only [size]; omega
  · simp only [size]; omega
  · simp only [size, Prm.eqW, geZ]; omega

/-- **The size of the terminal block with amplitude-coefficient records.** -/
theorem TermA_size (pr p1 p2 : ℕ) (msrc : ℕ → WExp) (o : ℕ) (hm : ∀ j, (msrc j).size ≤ 1) :
    xletsSize (TermA T q r β Kh pr p1 p2 msrc o) ≤
      T.nPre * T.S0 + 2 * (43 * q + 7 * Kh + 28 * r + 438) +
        3 * (7 * (T.K₁ + 2 * (q + 1)) + 40) := by
  unfold TermA
  simp only [xletsSize_append, TmW.xletsSize_map_e', xletsSize_ofFn]
  have h0 : letsSize (List.ofFn fun u : Fin T.nPre => T.preE pr msrc o u) ≤ T.nPre * T.S0 :=
    letsSize_ofFn_le fun u => T.size_preE hm
  have h1 := CfA.CoefA_size_K1 T.W q r Kh (o + T.oS1 + 1) (o + T.oS1 + 3) (o + T.oS1 + 4)
    (T.K₁ + TmW.KR q β) (oC1 T o)
  have h2 := CfA.CoefA_size_K1 T.W q r Kh (o + T.oS2 + 1) (o + T.oS2 + 2) (o + T.oS2 + 3)
    (T.K₁ + TmW.KR q β) (oC2 T q o)
  have h3 : ∑ u : Fin 3, (XE.e (pW T q p1 p2 o u)).size ≤ 3 * (7 * (T.K₁ + 2 * (q + 1)) + 40) := by
    calc _ ≤ ∑ _u : Fin 3, (7 * (T.K₁ + 2 * (q + 1)) + 40) :=
          Finset.sum_le_sum fun u _ => pW_size T q p1 p2 o u
      _ = _ := by simp
  omega

end TmA

namespace Refined

namespace WireTA

open SLC SLC.WExp XC Exec Bin ChainC

variable (n p r : ℕ)

/-! ### The size of the program and the word length -/

theorem size_preWA (u : ℕ) : (preWA n p r u).size ≤ 3 * Prm.K₁ n p + 6 := by
  unfold preWA
  split_ifs with h0 h1 h2
  · simp only [geZ, WExp.size]; omega
  · simp only [WExp.size]; omega
  · rw [sumF_size]
    have : ∑ i ∈ Finset.range (Prm.K₁ n p),
        ((WExp.mul (cst (2 ^ i)) (var (WireT.KMt n p r + 5 + i))).size + 1) =
        ∑ _i ∈ Finset.range (Prm.K₁ n p), 3 := Finset.sum_congr rfl fun i _ => by
      simp only [WExp.size]
    rw [this, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · simp only [WExp.size]; omega

/-- **The size of the program of the new terminal stage.** -/
theorem progTA_size : xletsSize (progTA n p r) ≤
    4 * (3 * Prm.K₁ n p + 6) +
      ((T n p r).nPre * (T n p r).S0 + 2 * (43 * Prm.qQ n p + 7 * Prm.Kh n p + 28 * r + 438) +
        3 * (7 * ((T n p r).K₁ + 2 * (Prm.qQ n p + 1)) + 40)) + 2 := by
  have h1 : xletsSize (List.ofFn fun u : Fin 4 => XE.e (preWA n p r u)) ≤
      4 * (3 * Prm.K₁ n p + 6) := by
    rw [xletsSize_ofFn]
    calc ∑ u : Fin 4, (XE.e (preWA n p r u)).size ≤ ∑ _u : Fin 4, (3 * Prm.K₁ n p + 6) :=
          Finset.sum_le_sum fun u _ => size_preWA n p r u
      _ = 4 * (3 * Prm.K₁ n p + 6) := by simp
  have h2 : xletsSize (blkTA n p r) ≤
      (T n p r).nPre * (T n p r).S0 + 2 * (43 * Prm.qQ n p + 7 * Prm.Kh n p + 28 * r + 438) +
        3 * (7 * ((T n p r).K₁ + 2 * (Prm.qQ n p + 1)) + 40) :=
    TmA.TermA_size (T n p r) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (WireT.pr n p r)
      (WireT.KMt n p r + 1) (WireT.KMt n p r + 2) (WireT.msrc n p r) (WireT.oTm n p r)
      (WireT.size_msrc n p r)
  have h4 : xletsSize [XE.e (finWA n p r)] = 2 := by
    simp [xletsSize, XE.size, finWA, WExp.size]
  unfold progTA
  rw [xletsSize_append, xletsSize_append]
  omega

theorem WTA_pos : 1 ≤ WTA n p r := by unfold WTA; omega

/-- **The word length of the new terminal stage is linear**: `W_TA ≤ 505000 (n + p + r + 1)`. -/
theorem WTA_le : WTA n p r ≤ 505000 * (n + p + r + 1) := by
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hKh := GateX.Kh_le n p
  have hbB := GateX.bB_le n p
  have heT := GateX.eS_le n p 0
  have hd := (Prm.ok n p).hd0'
  have hV : (WireT.tP n p r 0).V0 = 2 * (Prm.qQ n p + Prm.K₁ n p + Prm.K₁ n p) +
      2 * PrmB.eS n p 0 + 2 * Prm.qQ n p + (Prm.qQ n p + Prm.K₁ n p) + Prm.bB n p + 1 +
      Prm.K₁ n p + ((Prm.qQ n p + 1) + ((Prm.qQ n p + 1) + Prm.bB n p) +
        (((r + 1) + 1) + (((r + 1) + 1) + (((r + 1) + 1) + ((r + 1) + 1)))) - 1) +
      Prm.Kh n p + 10 := rfl
  have hW : WTA n p r = 41 * (WireT.tP n p r 0).V0 + Prm.d₀ n + Prm.K₁ n p +
      ((Prm.qQ n p + 1) + ((Prm.qQ n p + 1) + Prm.bB n p) +
        (((r + 1) + 1) + (((r + 1) + 1) + (((r + 1) + 1) + ((r + 1) + 1)))) - 1) +
      Prm.Kh n p + 1 + 12 + (2 * (PrmB.eS n p 0 + 1) + 8) +
      ((Prm.qQ n p + Prm.K₁ n p + Prm.K₁ n p) + Prm.qQ n p + 4) +
      (4 * (r + PrmB.eS n p 0 + 4) + 2 * r + 3 * Prm.qQ n p + 3 * Prm.Kh n p + 62) := rfl
  rw [hW, hV]
  omega

/-- **The size of the program of the new terminal stage is linear**:
`size(progTA) ≤ 43000000 (n + p + r + 1)`. -/
theorem progTA_size_le : xletsSize (progTA n p r) ≤ 43000000 * (n + p + r + 1) := by
  have h := progTA_size n p r
  have hK₁ := GateX.K₁_le n p
  have hqQ := GateX.qQ_le n p
  have hKh := GateX.Kh_le n p
  have hbB := GateX.bB_le n p
  have hd := (Prm.ok n p).hd0'
  have hnPre : (T n p r).nPre ≤ 2065 := by
    show 25 + 8 * Prm.d₀ n ≤ 2065
    omega
  have hS0 : (T n p r).S0 ≤ 19019 * (n + p + 1) + 28 * r + 1640 := by
    show 6 * Prm.d₀ n + 7 * (Prm.K₁ n p + ((Prm.qQ n p + 1) + ((Prm.qQ n p + 1) + Prm.bB n p) +
      (((r + 1) + 1) + (((r + 1) + 1) + (((r + 1) + 1) + ((r + 1) + 1)))) - 1) + Prm.Kh n p + 1) +
      40 ≤ _
    omega
  have hprod : (T n p r).nPre * (T n p r).S0 ≤ 2065 * (19019 * (n + p + 1) + 28 * r + 1640) :=
    Nat.mul_le_mul hnPre hS0
  have hTK : (T n p r).K₁ = Prm.K₁ n p := rfl
  rw [hTK] at h
  omega

/-- The exact size bound of the compiled stage: `2 + 32 W_TA² · size(progTA)`. -/
theorem circTA_length_le_size :
    (circTA n p r).length ≤ 2 + 32 * WTA n p r ^ 2 * xletsSize (progTA n p r) :=
  XC.xwcirc_length_le_size' (WTA n p r) (WireT.nT n p r) (progTA n p r) (WTA_pos n p r)

/--
 **The terminal stage has at most `4·10²⁰ (n + p + r + 1)³` gates**, for every `n`, `p` and
every coefficient precision `r`.
-/
theorem circTA_length_le : (circTA n p r).length ≤ 400000000000000000000 * (n + p + r + 1) ^ 3 := by
  have h := circTA_length_le_size n p r
  have hW := WTA_le n p r
  have hS := progTA_size_le n p r
  obtain ⟨M, hMdef⟩ : ∃ M, M = n + p + r + 1 := ⟨_, rfl⟩
  rw [← hMdef] at hW hS ⊢
  have hM : 1 ≤ M := by omega
  have h1 : WTA n p r ^ 2 ≤ (505000 * M) ^ 2 := Nat.pow_le_pow_left hW 2
  have h2 : 32 * WTA n p r ^ 2 * xletsSize (progTA n p r) ≤
      32 * (505000 * M) ^ 2 * (43000000 * M) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) hS
  have e : 32 * (505000 * M) ^ 2 * (43000000 * M) = 350914400000000000000 * M ^ 3 := by ring
  have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow _ _ hM
  omega

/-- `rCh n p ≤ p + 2 (n + p + 1) + 125`. -/
theorem rCh_le : RS.rCh n p ≤ p + 2 * (n + p + 1) + 125 := by
  have hc : Nat.clog 2 (16384 * (n + p + 1)) ≤ n + p + 1 + 14 := by
    refine Nat.clog_le_of_le_pow ?_
    have h1 : n + p + 1 < 2 ^ (n + p + 1) := Nat.lt_two_pow_self
    have e : 2 ^ (n + p + 1 + 14) = 16384 * 2 ^ (n + p + 1) := by rw [pow_add]; ring
    omega
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ _
  omega

/-- Auxiliary specification `circTA_rCh_le`. -/
theorem circTA_rCh_le : (circTA n p (RS.rCh n p)).length ≤ 10 ^ 27 * (n + p + 1) ^ 3 := by
  have h := circTA_length_le n p (RS.rCh n p)
  have hr := rCh_le n p
  have hM : n + p + RS.rCh n p + 1 ≤ 129 * (n + p + 1) := by omega
  have h3 : (n + p + RS.rCh n p + 1) ^ 3 ≤ (129 * (n + p + 1)) ^ 3 := Nat.pow_le_pow_left hM 3
  have e : (129 * (n + p + 1)) ^ 3 = 2146689 * (n + p + 1) ^ 3 := by ring
  have e27 : (10 : ℕ) ^ 27 = 1000000000000000000000000000 := by norm_num
  rw [e27]
  have h4 : 400000000000000000000 * (n + p + RS.rCh n p + 1) ^ 3 ≤
      400000000000000000000 * (2146689 * (n + p + 1) ^ 3) :=
    Nat.mul_le_mul_left _ (e ▸ h3)
  omega

end WireTA

end Refined

end LinearQuerySynthesis

