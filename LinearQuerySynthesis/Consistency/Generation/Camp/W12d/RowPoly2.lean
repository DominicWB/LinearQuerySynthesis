import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowPoly

set_option autoImplicit false

/-!
# The coefficient-block and level numbers of the row stage are polynomial

Continuation of `RowPoly.lean`: the numbers of the two coefficient blocks and of the level words of the cut
environment `envWRBb` are at most `Λ^5000`, and the masked restriction of `envWRBb` is bounded by `Λ^5000`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT

variable {n p r Λ Lg : ℕ}

set_option maxHeartbeats 2000000 in
theorem c1Nums_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) :
    ∀ x ∈ c1Nums n p r i, x ≤ Λ ^ 5000 := by
  have hRW : (Rl n p r i).W ≤ Λ ^ 200 := WWrS_le A
  have hRk : (Rl n p r i).k ≤ Λ := kL_le' A hi
  have hRs : (Rl n p r i).s ≤ Λ := s_le A hi
  have hRL : (Rl n p r i).L ≤ Λ := A.L
  have hRq : (Rl n p r i).qQ ≤ Λ := A.q
  have hRK1 : (Rl n p r i).K₁ ≤ Λ := A.K1
  have hRbF : (Rl n p r i).bF ≤ Λ := by show 1 ≤ Λ; have := A.h2; omega
  have hoc := oc_le A (i := i) hi.le
  have hLev : (AddrR.dP n p 0 i).nLev ≤ Λ ^ 200 := nLev_le A 0 hi
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  intro x hx
  simp only [c1Nums, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem c2Nums_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) :
    ∀ x ∈ c2Nums n p r i, x ≤ Λ ^ 5000 := by
  have hRW : (Rl n p r i).W ≤ Λ ^ 200 := WWrS_le A
  have hRk : (Rl n p r i).k ≤ Λ := kL_le' A hi
  have hRs : (Rl n p r i).s ≤ Λ := s_le A hi
  have hRL : (Rl n p r i).L ≤ Λ := A.L
  have hRq : (Rl n p r i).qQ ≤ Λ := A.q
  have hRK1 : (Rl n p r i).K₁ ≤ Λ := A.K1
  have hRbF : (Rl n p r i).bF ≤ Λ := by show 1 ≤ Λ; have := A.h2; omega
  have hoc := oc_le A (i := i) hi.le
  have hLev : (AddrR.dP n p 0 i).nLev ≤ Λ ^ 200 := nLev_le A 0 hi
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  intro x hx
  simp only [c2Nums, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals lbK

set_option maxHeartbeats 2000000 in
theorem blkNums_le (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) :
    ∀ x ∈ blkNums n p r i, x ≤ Λ ^ 5000 := by
  have hRk : (Rl n p r i).k ≤ Λ := kL_le' A hi
  have hk : AddrC.kL n i ≤ Λ := kL_le' A hi
  have hRs : (Rl n p r i).s ≤ Λ := s_le A hi
  have hRL : (Rl n p r i).L ≤ Λ := A.L
  have hRq : (Rl n p r i).qQ ≤ Λ := A.q
  have hRbF : (Rl n p r i).bF ≤ Λ := by show 1 ≤ Λ; have := A.h2; omega
  have hoc := oc_le A (i := i) hi.le
  have hLev : (AddrR.dP n p 0 i).nLev ≤ Λ ^ 200 := nLev_le A 0 hi
  have hRWL := nRWL_le A hi
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  intro x hx
  simp only [blkNums, List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals lbK

theorem pow_le_5000 (A : Atoms n p r Λ Lg) {k K : ℕ} (hk : k ≤ K) {x : ℕ} (hx : x ≤ Λ ^ k) : x ≤ Λ ^ K := by
  have hΛ : 0 < Λ := by have := A.h2; omega
  exact le_trans hx (Nat.pow_le_pow_right hΛ hk)

/-- **The masked parameters of `envWRBb` are at most `Λ^5000`.** -/
theorem envWRBb_en_le (A : Atoms n p r Λ Lg) : ∀ i, snR i = true → (envWRBb n p r).en i ≤ Λ ^ 5000 := by
  intro i hi
  have hW := WWrS_le A
  have hKM := KMr_le A
  have hg := gB_le A (i := Prm.J n) le_rfl
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  rcases snR_cases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show WireRS.WWrS n p r - 1 ≤ _; lbK
  · show Prm.J n ≤ _; lbK
  · show Prm.L n p ≤ _; lbK
  · show Prm.K₁ n p ≤ _; lbK
  · show WireR.KMr n p r ≤ _; lbK
  · show WireR.gB n p r (Prm.J n) ≤ _; lbK
  · show Prm.qQ n p ≤ _; lbK
  · show Prm.bB n p ≤ _; lbK

set_option maxHeartbeats 2000000 in
/-- **The masked number tables of `envWRBb` are at most `Λ^5000`.** -/
theorem envWRBb_tn_le (A : Atoms n p r Λ Lg) :
    ∀ t, stR t = true → ∀ y, (envWRBb n p r).tn t y ≤ Λ ^ 5000 := by
  intro t ht y
  show tnRb n p r t y ≤ _
  unfold tnRb
  split_ifs with hy
  swap
  · exact Nat.zero_le _
  rcases stR_cases ht with h | h | h | h | h
  · obtain rfl | rfl | rfl | rfl : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    · have hyL : y < Prm.L n p := hy
      show Refined.eu (Prm.L n p) (y + 1) ≤ _
      have h1 := Bin.eu_le_estar (L := Prm.L n p) (u := y + 1) (by omega) (by omega)
      have h2 := A.es
      exact pow_le_5000 A (k := 1) (by norm_num) (by rw [pow_one]; omega)
    · rw [tnRng_rd n p r (by norm_num) (by norm_num)] at hy
      have hL2 : 0 < Prm.L n p + 2 := by omega
      have hi : y / (Prm.L n p + 2) < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)
      have hj : y % (Prm.L n p + 2) < Prm.L n p + 2 := Nat.mod_lt _ hL2
      show (Dl n p r (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)) ≤ _
      exact pow_le_5000 A (by norm_num) (oRdL_le A _ hi (by omega))
    · rw [tnRng_rd n p r (by norm_num) (by norm_num)] at hy
      have hL2 : 0 < Prm.L n p + 2 := by omega
      have hi : y / (Prm.L n p + 2) < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)
      show (Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) ≤ _
      have h1 : (Dl n p r (y / (Prm.L n p + 2))).tt (y % (Prm.L n p + 2)) ≤ Λ :=
        (min_le_left _ _).trans (s_le A hi)
      exact pow_le_5000 A (k := 1) (by norm_num) (by rw [pow_one]; exact h1)
    · rw [tnRng_rd n p r (by norm_num) (by norm_num)] at hy
      have hL2 : 0 < Prm.L n p + 2 := by omega
      have hi : y / (Prm.L n p + 2) < Prm.J n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hy)
      have hj : y % (Prm.L n p + 2) < Prm.L n p + 2 := Nat.mod_lt _ hL2
      show (Dl n p r (y / (Prm.L n p + 2))).pdR (WireR.oDe n p r (y / (Prm.L n p + 2)))
        (y % (Prm.L n p + 2)) ≤ _
      refine (pdR_le _ _ (show y % (Prm.L n p + 2) ≤ (Dl n p r (y / (Prm.L n p + 2))).L + 1 by
        show y % (Prm.L n p + 2) ≤ Prm.L n p + 1; omega)).trans ?_
      set i := y / (Prm.L n p + 2)
      have hs : (Dl n p r i).s ≤ Λ := s_le A hi
      have hLL : (Dl n p r i).L ≤ Λ := A.L
      have hm : (Dl n p r i).m ≤ Λ := A.m
      have hoc := oc_le A (i := i) hi.le
      have hR : (Dl n p r i).oRd ((Dl n p r i).L + 1) ≤ Λ ^ 102 := oRdL_le A _ hi le_rfl
      have hΛ := A.hΛ
      have h2 := A.h2
      have hLg := A.hLg
      lbK
  · rw [tnRng_lv n p r (by omega) (by omega)] at hy
    rw [tnR_hi n p r (by omega)]
    unfold tnN
    rw [ite_eq_left (show t < 20 by omega)]
    exact getD_le_of (decNums_le A hy) _
  · rw [tnRng_lv n p r (by omega) (by omega)] at hy
    rw [tnR_hi n p r (by omega)]
    unfold tnN
    rw [ite_eq_right (show ¬t < 20 by omega), ite_eq_left (show t < 70 by omega)]
    exact rowNums_le A hy _ h.2.2
  · rw [tnRng_lv n p r (by omega) (by omega)] at hy
    rw [tnR_hi n p r (by omega)]
    unfold tnN
    rw [ite_eq_right (show ¬t < 20 by omega), ite_eq_right (show ¬t < 70 by omega)]
    by_cases h8 : t < 80
    · rw [ite_eq_left h8]
      exact getD_le_of (c1Nums_le A hy) _
    · rw [ite_eq_right h8, ite_eq_left (show t < 90 by omega)]
      exact getD_le_of (c2Nums_le A hy) _
  · rw [tnRng_lv n p r (by omega) (by omega)] at hy
    rw [tnR_hi n p r (by omega)]
    unfold tnN
    rw [ite_eq_right (show ¬t < 20 by omega), ite_eq_right (show ¬t < 70 by omega),
      ite_eq_right (show ¬t < 80 by omega), ite_eq_right (show ¬t < 90 by omega)]
    exact getD_le_of (blkNums_le A hy) _

/-- **The restriction of `envWRBb` to the masks is bounded by `Λ^5000`.** -/
theorem envB_restr_envWRBb (A : Atoms n p r Λ Lg) : EnvB (restr snR stR (envWRBb n p r)) (Λ ^ 5000) :=
  envB_restr (envWRBb_en_le A) (envWRBb_tn_le A)

/-- **The basic sizes at the index width of Theorem A.2**: `Λ = 2^(2000 v_{A.2})`, `r = r_Ch`. -/
theorem atoms_vA2 (n p : ℕ) : Atoms n p (RS.rCh n p) (2 ^ (2000 * vA2 n p)) (2000 * vA2 n p) := by
  have hv : vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) := rfl
  have hc : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) _
  have hU : GateX.U n p ≤ 2 ^ (2000 * vA2 n p) := by
    have hU' : GateX.U n p = 16384 * (n + p + 1) := rfl
    have h1 : GateX.U n p ≤ 2 ^ 14 * 2 ^ Nat.clog 2 (n + p + 3) := by rw [hU']; norm_num; omega
    rw [← pow_add] at h1
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hN : 2 ^ n ≤ 2 ^ (2000 * vA2 n p) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨hL, hD, hlam, hJ, hm, hK₁, hqQ, hK₂, hKh, hbF, hbB, hprec, hbR, hes, heP, hbZ, hWh, heS⟩ :=
    GateX.env n p
  have hr := RS.rCh_le n p
  have hjW := jW_le n
  have hU' : GateX.U n p = 16384 * (n + p + 1) := rfl
  exact
    { hΛ := rfl
      h2 := (show 2 ≤ 2 ^ 1 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      hLg := by omega
      J := hJ.trans hU
      L := hL.trans hU
      K1 := hK₁.trans hU
      q := hqQ.trans hU
      b := hbB.trans hU
      Kh := hKh.trans hU
      D := hD.trans hU
      m := hm.trans hU
      es := hes.trans hU
      r := by omega
      jW := (hjW.trans hJ).trans hU
      N := hN }

end W12d

end D12

end IBC

end LinearQuerySynthesis
