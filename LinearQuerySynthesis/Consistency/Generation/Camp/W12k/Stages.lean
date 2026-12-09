import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.Generation.CampW9i.TermGlueA
import LinearQuerySynthesis.Consistency.Generation.CampW9j.LayA
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2All
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.HwStage
import LinearQuerySynthesis.Consistency.Generation.CampW9b.TermSizeA
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Refined.EnvW

set_option autoImplicit false

/-!
# The five stage terms of `HwG` against `S_{A.2}`, for EVERY `n`

`W1k.HwG STA SCA SRB SQ n p U_in` (`GenAB.lean`; stages of `C2Inter.lean`) is
`N² + |address| + Σ_stages stH(W, nIn, prog)` with `stH W nIn xs = (nIn + |xletsProg| + |xs| + 1)(W + 1)`
and `|xletsProg nIn xs| = size(xs)` (`GenX.xletsProg_length`). With `N = 2ⁿ`, `Y = n + p + 1`,
`Z = N² (N + p) Y` (`ZA2`), `S_{A.2} = Z · Y` (`SA2_eq`), each stage has word length `O(Y)` and
`nIn + size + |prog| = O(Z)` (`stage_le`). `HwStage` bounds (`V¹¹ N²`) are too weak at `n = 0`
(`S_{A.2} = (p + 1)³` there); the sharp counts here (see `ZA2`, `SA2_eq`, `monos`, `stage_le`, `stH_eq`, `sq_le_pow`, ...).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ### Arithmetic glue -/

section Glue

variable (n p : ℕ)

/-- `Z = N² (N + p) (n + p + 1)`. -/
abbrev ZA2 : ℕ := (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1)

theorem SA2_eq : SA2 n p = ZA2 n p * (n + p + 1) := by unfold SA2 ZA2; ring

/-- The monomials used below are at most `Z`. -/
theorem monos : n + p + 1 ≤ ZA2 n p ∧ (2 ^ n) ^ 2 * (n + p + 1) ≤ ZA2 n p ∧
    (2 ^ n) ^ 3 * (n + p + 1) ≤ ZA2 n p ∧ (2 ^ n) ^ 2 * (2 ^ n + p) ≤ ZA2 n p := by
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hN2 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ hN
  have hP : 1 ≤ 2 ^ n + p := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc n + p + 1 = 1 * 1 * (n + p + 1) := by ring
      _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hN2 hP)
  · calc (2 ^ n) ^ 2 * (n + p + 1) = (2 ^ n) ^ 2 * 1 * (n + p + 1) := by ring
      _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hP)
  · calc (2 ^ n) ^ 3 * (n + p + 1) = (2 ^ n) ^ 2 * 2 ^ n * (n + p + 1) := by ring
      _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  · calc (2 ^ n) ^ 2 * (2 ^ n + p) = (2 ^ n) ^ 2 * (2 ^ n + p) * 1 := by ring
      _ ≤ (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) := Nat.mul_le_mul_left _ (by omega)

/-- **One stage**: `A ≤ a Z` and `W + 1 ≤ w Y` give `A (W + 1) ≤ a w S_{A.2}`. -/
theorem stage_le {A W a w : ℕ} (hA : A ≤ a * ZA2 n p) (hW : W + 1 ≤ w * (n + p + 1)) :
    A * (W + 1) ≤ a * w * SA2 n p := by
  rw [SA2_eq]
  calc A * (W + 1) ≤ (a * ZA2 n p) * (w * (n + p + 1)) := Nat.mul_le_mul hA hW
    _ = a * w * (ZA2 n p * (n + p + 1)) := by ring

/-- `stH` through `|xletsProg nIn xs| = size(xs)`. -/
theorem stH_eq (W nIn : ℕ) (xs : List XE) :
    stH W nIn xs = (nIn + xletsSize xs + xs.length + 1) * (W + 1) := by
  unfold stH; rw [GenX.xletsProg_length]

/-- `(n + 2)² ≤ 9 · 2ⁿ`. -/
theorem sq_le_pow : ∀ n : ℕ, (n + 2) ^ 2 ≤ 9 * 2 ^ n
  | 0 => by norm_num
  | 1 => by norm_num
  | n + 2 => by
    have ih := sq_le_pow (n + 1)
    have e : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    have h : (n + 2 + 2) ^ 2 ≤ 2 * (n + 1 + 2) ^ 2 := by ring_nf; omega
    rw [e]
    omega

/--  The envelope at the channel precision: `V ≤ 16511 Y` (`V_ch_le`). -/
theorem V_ch : WireM.V n p (RS.rCh n p) ≤ 16511 * (n + p + 1) := by
  have h := RS.rCh_le n p
  have hV : WireM.V n p (RS.rCh n p) = 16384 * (n + p + 1) + RS.rCh n p := rfl
  omega

end Glue

/-! ### The address width (every `n`) -/

section Width

variable (n p : ℕ)

/-- **A block of the history has at most `765 (n + 1) Y` bits.** -/
theorem gW_le : bgridBits (Prm.L n p) (fieldDeg n) ≤ 765 * ((n + 1) * (n + p + 1)) := by
  have hs := GridQ.sum_fin_eu_lt (Prm.L n p) (Prm.ok n p).hL1
  have hL := GateX.L_le n p
  have hes := GateX.es_le n p
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  unfold bgridBits
  have h1 : fieldDeg n * ∑ u : Fin (Prm.L n p), eu (Prm.L n p) (u + 1) ≤
      (n + 1) * (2 * (191 * (n + p + 1))) := Nat.mul_le_mul hm (by omega)
  have e : (n + 1) * (2 * (191 * (n + p + 1))) = 382 * ((n + 1) * (n + p + 1)) := by ring
  have h2 : n + p + 1 ≤ (n + 1) * (n + p + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- **The address width is at most `420000 N² Y`, for every `n`** (also `n = 0`). -/
theorem width_le : OW.width n p (RS.rCh n p) ≤ 420000 * ((2 ^ n) ^ 2 * (n + p + 1)) := by
  have hK := RS.KM_le n p (RS.rCh n p)
  have hA := RS.addrW_le n p (RS.rCh n p)
  have hV := V_ch n p
  have hg := gW_le n p
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hJg : Prm.J n * OW.gW n p ≤ (180 * n) * (765 * ((n + 1) * (n + p + 1))) :=
    Nat.mul_le_mul hJ hg
  have hnn : n * ((n + 1) * (n + p + 1)) ≤ (2 ^ n) ^ 2 * (n + p + 1) := by
    calc n * ((n + 1) * (n + p + 1)) = (n * (n + 1)) * (n + p + 1) := by ring
      _ ≤ (2 ^ n * 2 ^ n) * (n + p + 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hn)
      _ = (2 ^ n) ^ 2 * (n + p + 1) := by ring
  have e : (180 * n) * (765 * ((n + 1) * (n + p + 1))) = 137700 * (n * ((n + 1) * (n + p + 1))) := by ring
  have hY := (monos n p).2.1
  have hY0 : n + p + 1 ≤ (2 ^ n) ^ 2 * (n + p + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ Nat.one_le_two_pow)
  show OW.KM n p (RS.rCh n p) + (OW.jW n + 3 + OW.locW n p + Prm.J n * OW.gW n p) ≤ _
  omega

end Width

/-! ### The first stage -/

section First

variable (n p : ℕ)

/-- `nCh = J (1 + L m) + 2 N²` (as in `UC3.adP_size_eq`). -/
theorem nCh_eq : AddrP.nCh n p = Prm.J n * WireP.nZ n p + 2 * (2 ^ n * 2 ^ n) := by
  show ChainC.inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) = _
  unfold ChainC.inCh
  rw [Prm.dimR_top]

/-- **The first stage: `nIn + size + |prog| + 1 ≤ 8600000 Z`**, every chain matrix. -/
theorem stP_A (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    WireP.nIn n p (RS.rCh n p) + xletsSize (WireP.prog n p (RS.rCh n p) M) +
      (WireP.prog n p (RS.rCh n p) M).length + 1 ≤ 8600000 * ZA2 n p := by
  have hw : WireP.nIn n p (RS.rCh n p) ≤ 420000 * ((2 ^ n) ^ 2 * (n + p + 1)) := width_le n p
  have hS := UC3W12h.prog_size_table n p (RS.rCh n p) M
  have hl := WireP.prog_length n p (RS.rCh n p) M
  have hc := W1k.chainLen_sharp n p
  have hnCh := nCh_eq n p
  have hnZ : WireP.nZ n p = 1 + Prm.L n p * fieldDeg n := rfl
  obtain ⟨m1, m2, m3, m4⟩ := monos n p
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hL := GateX.L_le n p
  have hes := GateX.es_le n p
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  set N := 2 ^ n with hNd
  set Y := n + p + 1 with hYd
  have hN : 1 ≤ N := by omega
  have hY : 1 ≤ Y := by omega
  have hNY : 1 ≤ N * Y := Nat.mul_pos hN hY
  have hLm : 1 + Prm.L n p * fieldDeg n ≤ 192 * (N * Y) := by
    have : Prm.L n p * fieldDeg n ≤ (191 * Y) * N := Nat.mul_le_mul hL (by omega)
    have e : (191 * Y) * N = 191 * (N * Y) := by ring
    omega
  have hJN : Prm.J n ≤ 180 * N := by omega
  have a1 : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ 34560 * (N ^ 2 * Y) := by
    calc _ ≤ (180 * N) * (192 * (N * Y)) := Nat.mul_le_mul hJN hLm
      _ = 34560 * (N ^ 2 * Y) := by ring
  have a2 : (Prm.J n + 1) * (Prm.J n + 1) * (1 + Prm.L n p * fieldDeg n) ≤ 6290112 * (N ^ 3 * Y) := by
    calc _ ≤ (181 * N) * (181 * N) * (192 * (N * Y)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hLm
      _ = 6290112 * (N ^ 3 * Y) := by ring
  have a3 : 3 * (estar (Prm.L n p) + 1) * N ≤ 1152 * (N ^ 3 * Y) := by
    calc 3 * (estar (Prm.L n p) + 1) * N ≤ 3 * (384 * Y) * N :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = 1152 * (N * Y) := by ring
      _ ≤ 1152 * (N ^ 3 * Y) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) N))
  have a4 : N ^ 3 ≤ N ^ 3 * Y := Nat.le_mul_of_pos_right _ hY
  have a5 : 2 * (N * N) ≤ 2 * (N ^ 2 * Y) := by
    have : N * N ≤ N ^ 2 * Y := by
      calc N * N = N ^ 2 * 1 := by ring
        _ ≤ N ^ 2 * Y := Nat.mul_le_mul_left _ hY
    omega
  have e3 : (N * N) * (N + p) = N ^ 2 * (N + p) := by ring
  rw [hl, hnCh, hnZ]
  rw [e3] at hS
  omega

/-- **The first stage term of `HwG`: at most `8600000 · 11183 · S_{A.2}`**, every `n`, every input. -/
theorem stP_le (M : ChainC.Mat (Prm.d₀ n) (Prm.s n) (Prm.J n)) :
    stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) M) ≤
      8600000 * 11183 * SA2 n p := by
  rw [stH_eq]
  exact stage_le n p (stP_A n p M) (by have := PrmB.Wh_le n p; omega)

end First

/-! ### The permutation stage -/

section Perm

variable (n p : ℕ)

/-- **The permutation stage term: at most `1803000 · 11183 · S_{A.2}`**, every `n`. -/
theorem stQ_le : stH (WireQ.Wq n p) (WireQ.nInq n p) (WireQ.progQ n p) ≤ 1803000 * 11183 * SA2 n p := by
  rw [stH_eq]
  refine stage_le n p ?_ (by show PrmB.Wh n p + 1 ≤ _; have := PrmB.Wh_le n p; omega)
  have hS := UC3W12h.progQ_size_table n p
  have hl := WireQ.progQ_length n p
  have hnI : WireQ.nInq n p = Prm.K₁ n p + 4 + Prm.J n * 2 ^ n := rfl
  have hBq : WireQ.Bq n = 2 * 2 ^ n + 7 := rfl
  obtain ⟨m1, m2, m3, m4⟩ := monos n p
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hK := GateX.K₁_le n p
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  set N := 2 ^ n with hNd
  set Y := n + p + 1 with hYd
  have hN : 1 ≤ N := by omega
  have a1 : Prm.J n * N ≤ 180 * (N ^ 2 * Y) := by
    calc Prm.J n * N ≤ (180 * N) * N := Nat.mul_le_mul_right _ (by omega)
      _ = 180 * (N ^ 2 * 1) := by ring
      _ ≤ 180 * (N ^ 2 * Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have a2 : Prm.J n * (2 * N + 7) ≤ 1620 * (N ^ 2 * Y) := by
    calc Prm.J n * (2 * N + 7) ≤ (180 * N) * (9 * N) := Nat.mul_le_mul (by omega) (by omega)
      _ = 1620 * (N ^ 2 * 1) := by ring
      _ ≤ 1620 * (N ^ 2 * Y) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have e3 : (N * N) * (N + p) = N ^ 2 * (N + p) := by ring
  rw [hl, hnI, hBq]
  rw [e3] at hS
  omega

end Perm

/-! ### The terminal slot -/

section Term

variable (n p : ℕ)


/-- **The terminal slot term: at most `5504300000 · 64640001 · S_{A.2}`**, every `n`. -/
theorem stTA_le : stH (WireTA.WTA n p (RS.rCh n p)) (WireT.nT n p (RS.rCh n p))
    (WireTA.progTA n p (RS.rCh n p)) ≤ 5504300000 * 64640001 * SA2 n p := by
  have hr := RS.rCh_le n p
  have hM : n + p + RS.rCh n p + 1 ≤ 128 * (n + p + 1) := by omega
  have hW := WireTA.WTA_le n p (RS.rCh n p)
  have hS := WireTA.progTA_size_le n p (RS.rCh n p)
  rw [stH_eq]
  refine stage_le n p ?_ (by omega)
  have hl := _root_.LinearQuerySynthesis.Refined.WireTAv.progTA_length n p (RS.rCh n p)
  have hK := RS.KM_le n p (RS.rCh n p)
  have hV := V_ch n p
  have hK₁ := GateX.K₁_le n p
  have hq := GateX.qQ_le n p
  have hd := (Prm.ok n p).hd0'
  have hdd : Prm.d₀ n * Prm.d₀ n ≤ 255 * 255 := Nat.mul_le_mul (by omega) (by omega)
  have hnT : WireT.nT n p (RS.rCh n p) =
      OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p + 2 * (Prm.d₀ n * Prm.d₀ n) := rfl
  have hnTW : TmA.nTW (WireTA.T n p (RS.rCh n p)) (Prm.qQ n p) =
      (25 + 8 * Prm.d₀ n) + 2 * (Prm.qQ n p + 13 + 13 + 8 + 1) + 3 := rfl
  have m1 := (monos n p).1
  rw [hl, hnT, hnTW]
  omega

end Term

/-! ### The column slot -/

section Col

variable (n p r : ℕ)




/-- The prefix of a column-word block is part of its words. -/
theorem nPre_le_nCol (C : ClC.CPar) : C.nPre ≤ C.nCol := by
  unfold ClC.CPar.nCol; omega

/-- A column block with amplitude-coefficient records: `nPre + 2 nB + 2 ≤ nCol + 2 q + 72`. -/
theorem nCW_le (C : ClC.CPar) (q : ℕ) : ClA.nCW C q ≤ C.nCol + 2 * q + 72 := by
  have h := nPre_le_nCol C
  show C.nPre + 2 * (q + 13 + 13 + 8 + 1) + 2 ≤ _
  omega

/-- A level block of the column slot: `nPre + 2 nB + 2 ≤ 223 N² V + 2 q + 72`. -/
theorem nCWLA_le {i : ℕ} (hi : i < Prm.J n) :
    WireCA.nCWL n p r i ≤ 223 * ((2 ^ n) ^ 2 * WireM.V n p r) + 2 * Prm.qQ n p + 72 := by
  obtain ⟨hL, hJ, hm, hK1, hq, hbB, hes, hWh, hU, hX⟩ := W1k.envV n p r
  have hk := _root_.LinearQuerySynthesis.Gen.PrmC.dimR_le_N n (i := i) hi.le
  have hs := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have eq : (WireC.cP n p r 0 i).qQ = Prm.qQ n p := rfl
  have eb : (WireC.cP n p r 0 i).bB = Prm.bB n p := rfl
  have ef : (WireC.cP n p r 0 i).bF = 1 := rfl
  have hq' : (WireC.cP n p r 0 i).qQ ≤ 3 * WireM.V n p r + 3 := by rw [eq]; omega
  have hb' : (WireC.cP n p r 0 i).bB - 1 ≤ WireM.V n p r := by rw [eb]; omega
  have hf' : (WireC.cP n p r 0 i).bF ≤ WireM.V n p r + 5 := by rw [ef]; omega
  have hf1' : (WireC.cP n p r 0 i).bF - 1 ≤ WireM.V n p r + 5 := by rw [ef]; omega
  have hC := AsmT.nColC_le (WireC.cP n p r 0 i) (N := 2 ^ n) (T := WireM.V n p r) hN (by omega) hL hk hs
    hes hq' hf' hb' hf1'
  have hP : WireCA.nCWL n p r i ≤ (WireC.cP n p r 0 i).nCol + 2 * Prm.qQ n p + 72 :=
    nCW_le (WireC.cP n p r 0 i) (Prm.qQ n p)
  generalize (WireC.cP n p r 0 i).nCol = c at hP hC
  omega

theorem ocA_le : ∀ i ≤ Prm.J n, WireCA.oc n p r i ≤
    WireC.nC n p r + 2 + i * (223 * ((2 ^ n) ^ 2 * WireM.V n p r) + 2 * Prm.qQ n p + 75)
  | 0, _ => by show WireC.nC n p r + 2 ≤ _; simp
  | i + 1, hi => by
    have ih := ocA_le i (by omega)
    have h := nCWLA_le n p r (i := i) (by omega)
    show WireCA.oc n p r i + (2 + WireCA.nCWL n p r i + 1) ≤ _
    rw [Nat.succ_mul]
    omega

/-- **The column slot term: at most `100700000000 · 49250001 · S_{A.2}`**, every `n`. -/
theorem stCA_le : stH (WireCA.WWA n p (RS.rCh n p)) (WireC.nC n p (RS.rCh n p))
    (WireCA.progCA n p (RS.rCh n p)) ≤ 100700000000 * 49250001 * SA2 n p := by
  rw [stH_eq]
  refine stage_le n p ?_ (by have := WireCA.WWA_ch n p; omega)
  have hl := _root_.LinearQuerySynthesis.Refined.WireCA.progCA_length n p (RS.rCh n p)
  have hS := WireCA.progCA_size_ch n p
  have ho := ocA_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have hiB := W1k.iB_le n p (RS.rCh n p) (Prm.J n) le_rfl
  have hi0 : WireC.iB n p (RS.rCh n p) 0 = OW.KM n p (RS.rCh n p) + 5 + Prm.K₁ n p := rfl
  have hnC : WireC.nC n p (RS.rCh n p) = WireC.iB n p (RS.rCh n p) (Prm.J n) := rfl
  have hK := RS.KM_le n p (RS.rCh n p)
  have hV := V_ch n p
  have hK₁ := GateX.K₁_le n p
  have hq := GateX.qQ_le n p
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  obtain ⟨m1, m2, m3, m4⟩ := monos n p
  have hout : WireCA.outCA n p (RS.rCh n p) = WireCA.oc n p (RS.rCh n p) (Prm.J n) := rfl
  set N := 2 ^ n with hNd
  set Y := n + p + 1 with hYd
  set V := WireM.V n p (RS.rCh n p) with hVd
  have hN : 1 ≤ N := by omega
  have hY : 1 ≤ Y := by omega
  have hJN : Prm.J n ≤ 180 * N := by omega
  have hlev : 223 * (N ^ 2 * V) + 2 * Prm.qQ n p + 75 ≤ 3683524 * (N ^ 2 * Y) := by
    have : N ^ 2 * V ≤ N ^ 2 * (16511 * Y) := Nat.mul_le_mul_left _ hV
    have e : N ^ 2 * (16511 * Y) = 16511 * (N ^ 2 * Y) := by ring
    have hY2 : Y ≤ N ^ 2 * Y := Nat.le_mul_of_pos_left _ (pow_pos (by omega) 2)
    omega
  have a1 : Prm.J n * (223 * (N ^ 2 * V) + 2 * Prm.qQ n p + 75) ≤ 663034320 * (N ^ 3 * Y) := by
    calc _ ≤ (180 * N) * (3683524 * (N ^ 2 * Y)) := Nat.mul_le_mul hJN hlev
      _ = 663034320 * (N ^ 3 * Y) := by ring
  have a2 : Prm.J n * (3 * (V * N ^ 2)) ≤ 8915940 * (N ^ 3 * Y) := by
    calc _ ≤ (180 * N) * (3 * ((16511 * Y) * N ^ 2)) :=
          Nat.mul_le_mul hJN (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hV))
      _ = 8915940 * (N ^ 3 * Y) := by ring
  have e3 : (N * N) * (N + p) = N ^ 2 * (N + p) := by ring
  rw [e3] at hS
  rw [hout] at hl
  omega

end Col

/-! ### The decoder of a row level, sharply -/

section Dec

variable (D : DecC.DPar)

/-- **One round of the decoder: `nRd j ≤ 26 (t_j + 1)(s + 1)²(m + 1)²`** (`t_j ≤ s`). -/
theorem nRd_sharp (j : ℕ) :
    D.nRd j ≤ (D.tt j + 1) * (26 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 2)) := by
  have ht : D.tt j ≤ D.s := Nat.min_le_left _ _
  show 2 * D.tt j * D.m + 1 + (D.tt j + 1) * (5 * D.tt j + 3 + 3 * ((D.tt j + 1) * D.m) +
      2 * (D.m * D.m) + 3 * (D.tt j * ((D.tt j + 1) * D.m))) + (D.tt j + 2) + (D.tt j + 1) +
      D.s * ((D.tt j + 1) * D.m) + D.s * (D.tt j + 1) + 2 * D.s ≤ _
  generalize D.tt j = t at ht ⊢
  generalize D.s = s at ht ⊢
  generalize D.m = m
  have h1 : 5 * t + 3 + 3 * ((t + 1) * m) + 2 * (m * m) + 3 * (t * ((t + 1) * m)) ≤
      16 * ((s + 1) ^ 2 * (m + 1) ^ 2) := by
    calc _ ≤ 5 * s + 3 + 3 * ((s + 1) * m) + 2 * (m * m) + 3 * (s * ((s + 1) * m)) := by gcongr
      _ ≤ _ := by ring_nf; omega
  have h2 : 2 * t * m + 1 + (t + 2) + (t + 1) + s * ((t + 1) * m) + s * (t + 1) + 2 * s ≤
      (t + 1) * (4 + 2 * m + 3 * s + s * m) := by ring_nf; omega
  have h3 : 4 + 2 * m + 3 * s + s * m ≤ 10 * ((s + 1) ^ 2 * (m + 1) ^ 2) := by ring_nf; omega
  have h4 := Nat.mul_le_mul_left (t + 1) h1
  have h5 := Nat.mul_le_mul_left (t + 1) h3
  have e : (t + 1) * (16 * ((s + 1) ^ 2 * (m + 1) ^ 2)) + (t + 1) * (10 * ((s + 1) ^ 2 * (m + 1) ^ 2)) =
      (t + 1) * (26 * ((s + 1) ^ 2 * (m + 1) ^ 2)) := by ring
  omega

theorem oRd_sharp : ∀ k, D.oRd k ≤
    (∑ j ∈ Finset.range k, (D.tt j + 1)) * (26 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 2))
  | 0 => by simp [DecC.DPar.oRd]
  | k + 1 => by
    have ih := oRd_sharp k
    have h := nRd_sharp D k
    show D.oRd k + D.nRd k ≤ _
    rw [Finset.sum_range_succ, Nat.add_mul]
    omega



/-- **The decoder of a row level: `nLev ≤ 2 L m + 2 s + 4 + 26 (3L + 1)(s + 1)²(m + 1)²`.** -/
theorem nLev_sharp : D.nLev ≤ 2 * (D.L * D.m) + 2 * D.s + 4 +
    (3 * D.L + 1) * (26 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 2)) := by
  have h1 := oRd_sharp D (D.L + 1)
  have h2 := Nat.mul_le_mul_right (26 * ((D.s + 1) ^ 2 * (D.m + 1) ^ 2)) (_root_.LinearQuerySynthesis.Refined.DecC.DPar.sum_tt_le D)
  show D.L * D.m + D.s + D.oRd (D.L + 1) + 4 + D.L * D.m + D.s ≤ _
  omega

end Dec

/-! ### The row stage -/

section Row

variable (n p r : ℕ)



/-- The decoder of level `i + 1` in the form `K + c_D (s + 1)`, `c_D = 26 (3L + 1)(N + 1)(m + 1)²`. -/
theorem nLevR_le {i : ℕ} (hi : i < Prm.J n) :
    (AddrR.dP n p 0 i).nLev ≤ 2 * (Prm.L n p * fieldDeg n) + 2 * 2 ^ n + 4 +
      26 * (3 * Prm.L n p + 1) * (2 ^ n + 1) * (fieldDeg n + 1) ^ 2 * (Prm.s n (i + 1) + 1) := by
  have h := nLev_sharp (AddrR.dP n p 0 i)
  have hs : Prm.s n (i + 1) ≤ 2 ^ n := _root_.LinearQuerySynthesis.Prm.s_le_N n hi
  have hsq : (Prm.s n (i + 1) + 1) ^ 2 ≤ (2 ^ n + 1) * (Prm.s n (i + 1) + 1) := by
    rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (3 * Prm.L n p + 1) * (26 * ((Prm.s n (i + 1) + 1) ^ 2 * (fieldDeg n + 1) ^ 2)) ≤
      26 * (3 * Prm.L n p + 1) * (2 ^ n + 1) * (fieldDeg n + 1) ^ 2 * (Prm.s n (i + 1) + 1) := by
    calc (3 * Prm.L n p + 1) * (26 * ((Prm.s n (i + 1) + 1) ^ 2 * (fieldDeg n + 1) ^ 2)) =
          26 * (3 * Prm.L n p + 1) * (fieldDeg n + 1) ^ 2 * (Prm.s n (i + 1) + 1) ^ 2 := by ring
      _ ≤ 26 * (3 * Prm.L n p + 1) * (fieldDeg n + 1) ^ 2 * ((2 ^ n + 1) * (Prm.s n (i + 1) + 1)) :=
          Nat.mul_le_mul_left _ hsq
      _ = _ := by ring
  have e1 : (AddrR.dP n p 0 i).L = Prm.L n p := rfl
  have e2 : (AddrR.dP n p 0 i).m = fieldDeg n := rfl
  have e3 : (AddrR.dP n p 0 i).s = Prm.s n (i + 1) := rfl
  rw [e1, e2, e3] at h
  omega

/-- The entries before level `i + 1` of the row stage (`WireR.oc`), with the levels' ranges summed
through the dimensions (`dimR (i + 1) = dimR i + s (i + 1)`). -/
theorem ocR_sharp : ∀ i ≤ Prm.J n, WireR.oc n p r i ≤ WireR.nIn n p r + 3 +
    i * (9 + 2 * (Prm.L n p * fieldDeg n) + 2 * 2 ^ n + 200 * (WireM.V n p r * 2 ^ n)) +
    26 * (3 * Prm.L n p + 1) * (2 ^ n + 1) * (fieldDeg n + 1) ^ 2 *
      (dimR (Prm.d₀ n) (Prm.s n) i + i)
  | 0, _ => by show WireR.nIn n p r + 3 ≤ _; omega
  | i + 1, hi => by
    have ih := ocR_sharp i (by omega)
    have hD := nLevR_le n p (i := i) (by omega)
    have hW := W1k.nRWL_le n p r (i := i) (by omega)
    have hd : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) := rfl
    show WireR.oc n p r i + (4 + (AddrR.dP n p 0 i).nLev + WireR.nRWL n p r i + 1) ≤ _
    rw [hd, Nat.succ_mul]
    have e : 26 * (3 * Prm.L n p + 1) * (2 ^ n + 1) * (fieldDeg n + 1) ^ 2 *
        (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + (i + 1)) =
        26 * (3 * Prm.L n p + 1) * (2 ^ n + 1) * (fieldDeg n + 1) ^ 2 * (dimR (Prm.d₀ n) (Prm.s n) i + i) +
        26 * (3 * Prm.L n p + 1) * (2 ^ n + 1) * (fieldDeg n + 1) ^ 2 * (Prm.s n (i + 1) + 1) := by ring
    rw [e]
    omega

/-- **The row stage term (`stRB_le`): at most `C_RB · S_{A.2}`** for every `n`, from the length and
size hypotheses `h1` (`progRB_length`), `h2` (`progRS_length`), and `hS` (`xletsSize_progRB_le`). -/
theorem stRB_le
    (h1 : (WireRB.progRB n p (RS.rCh n p)).length = (WireRS.progRS n p (RS.rCh n p)).length)
    (h2 : (WireRS.progRS n p (RS.rCh n p)).length = (WireR.progR n p (RS.rCh n p)).length)
    (hS : xletsSize (WireRB.progRB n p (RS.rCh n p)) ≤
      1479862280 * ((2 ^ n) ^ 2 * (2 ^ n + WireM.V n p (RS.rCh n p)) * WireM.V n p (RS.rCh n p))) :
    stH (WireRS.WWrS n p (RS.rCh n p)) (WireR.nIn n p (RS.rCh n p)) (WireRB.progRB n p (RS.rCh n p)) ≤
      (1479862280 * 16512 * 16511 + 700000000) * 11574212 * SA2 n p := by
  rw [stH_eq]
  have hV := V_ch n p
  refine stage_le n p ?_ (by have := _root_.LinearQuerySynthesis.Refined.WireRS.WWrS_le_V n p (RS.rCh n p); omega)
  have hl := WireR.progR_length n p (RS.rCh n p)
  have ho := ocR_sharp n p (RS.rCh n p) (Prm.J n) le_rfl
  have htop : dimR (Prm.d₀ n) (Prm.s n) (Prm.J n) = 2 ^ n := Prm.dimR_top n
  rw [htop] at ho
  have hnI : WireR.nIn n p (RS.rCh n p) = OW.KM n p (RS.rCh n p) + 4 + 3 * Prm.K₁ n p +
      Prm.J n * (1 + Prm.L n p * fieldDeg n) := rfl
  have hout : WireR.outR n p (RS.rCh n p) = WireR.oc n p (RS.rCh n p) (Prm.J n) := rfl
  have hK := RS.KM_le n p (RS.rCh n p)
  have hK₁ := GateX.K₁_le n p
  have hJ : Prm.J n ≤ 180 * n := Prm.J_le n
  have hL := GateX.L_le n p
  have hm : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  have hn : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hsq := sq_le_pow n
  obtain ⟨m1, m2, m3, m4⟩ := monos n p
  set N := 2 ^ n with hNd
  set Y := n + p + 1 with hYd
  set V := WireM.V n p (RS.rCh n p) with hVd
  have hN : 1 ≤ N := by omega
  have hY : 1 ≤ Y := by omega
  have hJN : Prm.J n ≤ 180 * N := by omega
  have hNY : 1 ≤ N * Y := Nat.mul_pos hN hY
  have hLm : Prm.L n p * fieldDeg n ≤ 191 * (N * Y) := by
    calc Prm.L n p * fieldDeg n ≤ (191 * Y) * N := Nat.mul_le_mul hL (by omega)
      _ = 191 * (N * Y) := by ring
  -- the size
  have hYN : Y ≤ N + p := by omega
  have s1 : N ^ 2 * (N + V) * V ≤ N ^ 2 * (16512 * (N + p)) * (16511 * Y) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hV
  have s2 : N ^ 2 * (16512 * (N + p)) * (16511 * Y) = 16512 * 16511 * ZA2 n p := by
    show _ = 16512 * 16511 * (N ^ 2 * (N + p) * Y); ring
  have hS' : xletsSize (WireRB.progRB n p (RS.rCh n p)) ≤ 1479862280 * 16512 * 16511 * ZA2 n p := by
    calc _ ≤ 1479862280 * (N ^ 2 * (N + V) * V) := hS
      _ ≤ 1479862280 * (16512 * 16511 * ZA2 n p) := Nat.mul_le_mul_left _ (s1.trans s2.le)
      _ = _ := by ring
  -- the entries
  have a1 : Prm.J n * (1 + Prm.L n p * fieldDeg n) ≤ 34560 * (N ^ 2 * Y) := by
    calc _ ≤ (180 * N) * (192 * (N * Y)) := Nat.mul_le_mul hJN (by omega)
      _ = 34560 * (N ^ 2 * Y) := by ring
  have hK0 : 9 + 2 * (Prm.L n p * fieldDeg n) + 2 * N + 200 * (V * N) ≤ 3302593 * (N * Y) := by
    have : V * N ≤ (16511 * Y) * N := Nat.mul_le_mul_right _ hV
    have e : (16511 * Y) * N = 16511 * (N * Y) := by ring
    have hNY' : N ≤ N * Y := Nat.le_mul_of_pos_right _ hY
    omega
  have a2 : Prm.J n * (9 + 2 * (Prm.L n p * fieldDeg n) + 2 * N + 200 * (V * N)) ≤
      594466740 * (N ^ 2 * Y) := by
    calc _ ≤ (180 * N) * (3302593 * (N * Y)) := Nat.mul_le_mul hJN hK0
      _ = 594466740 * (N ^ 2 * Y) := by ring
  have a3 : 26 * (3 * Prm.L n p + 1) * (N + 1) * (fieldDeg n + 1) ^ 2 * (N + Prm.J n) ≤
      48622392 * (N ^ 3 * Y) := by
    have hm2 : (fieldDeg n + 1) ^ 2 ≤ 9 * N := le_trans (Nat.pow_le_pow_left (by omega) 2) hsq
    calc _ ≤ 26 * (574 * Y) * (2 * N) * (9 * N) * (181 * N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 26 (by omega)) (by omega))
            hm2) (by omega)
      _ = 48622392 * (N ^ 3 * Y) := by ring
  have hN2 : N ^ 2 * Y ≤ N ^ 3 * Y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN (by norm_num))
  rw [h1, h2]
  rw [hout] at hl
  omega

end Row

end W12k

end IBC

end LinearQuerySynthesis

