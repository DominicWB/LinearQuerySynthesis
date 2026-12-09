import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.Cnt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.RowLtV

set_option autoImplicit false

/-!
# The narrow constants of the row-stage template

The masks `sn2, st2, sz2` extend `snR, stR` (`RowRefs.lean`) by the narrow numbers read inside constants (the
strides `en 10, 11, 12`, the row numbers `c_MA, X - 1` and the powers of `b_F = 1`, the level numbers `k_L - 1, k_L`)
and keep the bit tables `tz 5`–`8` (`rt, bn, ca, cm`, entries in `{-1, 0, 1}`). A constant that reads only these
is **narrow**; the others (integer parameters, the power and root tables `tz 0`–`4`, `c_WB`, `q + K₂ + K₁`, the
multipliers, `B`, `Q`, `Q + 1`) are **flagged**.

* `envB_restr2_envWRBb`: the restriction of `envWRBb` to the masks is bounded by `Λ^5000`;
* **`progRBX_E2_Lt`**: `progRBX.Lt (restr2 sn2 st2 sz2 (envWRBb …)) (157286401 v_{A.2}) []`;
* **`progRBX_xpBg_le`**: `xpBg E (157286401 v_{A.2}) [] progRBX ≤ xpC fR E [] progRBX`, `fR` the flag.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.Bin Refined.WRowBT

/-- The parameters of the narrow constants. -/
def sn2 (i : ℕ) : Bool := snR i || [10, 11, 12].contains i

/-- The number tables of the narrow constants. -/
def st2 (t : ℕ) : Bool := stR t || [32, 46, 53, 54, 55, 56, 57, 90, 92].contains t

/-- The integer tables of the narrow constants (the bit tables). -/
def sz2 (t : ℕ) : Bool := [5, 6, 7, 8].contains t

/-- **The flag of the row stage**: the constant reads a number outside the masks. -/
def fR (z : ZE) : Bool := !zeOK sn2 st2 sz2 z

theorem progRBX_xpOK2 : xpOK sn2 st2 WRowBT.progRBX = true := by decide +kernel

variable {n p r Λ Lg : ℕ}

theorem sB_le' (A : Atoms n p r Λ Lg) : sB n ≤ Λ ^ 2 := by
  have h : sB n ≤ Prm.J n * 2 ^ n := by
    unfold sB
    calc ∑ i ∈ Finset.range (Prm.J n), Prm.s n (i + 1)
        ≤ ∑ _i ∈ Finset.range (Prm.J n), 2 ^ n := Finset.sum_le_sum fun i hi => by
          have := AddrR.kL_le n (Finset.mem_range.1 hi)
          show AddrR.sL n i ≤ _
          omega
      _ = Prm.J n * 2 ^ n := by simp
  have := Nat.mul_le_mul A.J A.N
  rw [pow_two]; omega

set_option maxHeartbeats 2000000 in
theorem rowNums_le2 (A : Atoms n p r Λ Lg) {i : ℕ} (hi : i < Prm.J n) :
    ∀ j ∈ [12, 26, 33, 34, 35, 36, 37], (rowNums n p r i).getD j 0 ≤ Λ ^ 5000 := by
  have hRk : (Rl n p r i).k ≤ Λ := kL_le' A hi
  have hRs : (Rl n p r i).s ≤ Λ := s_le A hi
  have hRL : (Rl n p r i).L ≤ Λ := A.L
  have hcMA : (Rl n p r i).cMA ≤ Λ ^ 3 := by
    show (Prm.L n p + 1) * AddrC.kL n i ≤ _
    have hk := kL_le' A hi
    have hL := A.L
    have h2 := A.h2
    have : (Prm.L n p + 1) ≤ Λ * Λ := by nlinarith
    calc (Prm.L n p + 1) * AddrC.kL n i ≤ (Λ * Λ) * Λ := Nat.mul_le_mul this hk
      _ = Λ ^ 3 := by ring
  have hbF : (Rl n p r i).bF ≤ Lg := by show 1 ≤ Lg; have := A.hLg; omega
  have hΛ := A.hΛ
  have h2 := A.h2
  have hLg := A.hLg
  intro j hj
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [rowNums, RowT.prms, List.getD_cons_succ, List.getD_cons_zero]
  all_goals lbK

theorem tz_bit_le (t y : ℕ) (ht : sz2 t = true) : ((envWRBb n p r).tz t y).natAbs ≤ 1 := by
  have h : t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 := by
    simp only [sz2, List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at ht; omega
  show (tzRb n p r t y).natAbs ≤ 1
  rcases h with rfl | rfl | rfl | rfl
  · rw [show tzRb n p r 5 y = if y < fieldDeg n * fieldDeg n * fieldDeg n then tzR n p r 5 y else 0 from rfl]
    split_ifs
    · exact rt_abs _ _ _ _
    · simp
  · rw [show tzRb n p r 6 y = if y < Prm.J n * S6 n p then tzR n p r 6 y else 0 from rfl]
    split_ifs
    · exact _root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz _ _
    · simp
  · rw [show tzRb n p r 7 y = if y < Prm.J n * S7 n then tzR n p r 7 y else 0 from rfl]
    split_ifs
    · exact _root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz _ _
    · simp
  · rw [show tzRb n p r 8 y = if y < Prm.J n * S8 n then tzR n p r 8 y else 0 from rfl]
    split_ifs
    · exact _root_.LinearQuerySynthesis.Refined.DecC.natAbs_bz _ _
    · simp

theorem envWRBb_en_le2 (A : Atoms n p r Λ Lg) : ∀ i, sn2 i = true → (envWRBb n p r).en i ≤ Λ ^ 5000 := by
  intro i hi
  simp only [sn2, Bool.or_eq_true] at hi
  rcases hi with hi | hi
  · exact envWRBb_en_le A i hi
  have h : i = 10 ∨ i = 11 ∨ i = 12 := by
    simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at hi; omega
  have hsB := sB_le' A
  obtain ⟨hΛ, h2, hLg, hJ, hL, hK1, hq, hb, hKh, hD, hm, hes, hr, hjW, hN⟩ := A
  rcases h with rfl | rfl | rfl
  · show S6 n p ≤ _; lbK
  · show S7 n ≤ _; lbK
  · show S8 n ≤ _; lbK

set_option maxHeartbeats 2000000 in
theorem envWRBb_tn_le2 (A : Atoms n p r Λ Lg) :
    ∀ t, st2 t = true → ∀ y, (envWRBb n p r).tn t y ≤ Λ ^ 5000 := by
  intro t ht y
  simp only [st2, Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact envWRBb_tn_le A t ht y
  have h : t = 32 ∨ t = 46 ∨ t = 53 ∨ t = 54 ∨ t = 55 ∨ t = 56 ∨ t = 57 ∨ t = 90 ∨ t = 92 := by
    simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at ht; omega
  show tnRb n p r t y ≤ _
  unfold tnRb
  split_ifs with hy
  swap
  · exact Nat.zero_le _
  have h10 : 10 ≤ t := by omega
  have h98 : t < 98 := by omega
  rw [tnRng_lv n p r h10 h98] at hy
  rw [tnR_hi n p r (by omega)]
  unfold tnN
  have hrow := rowNums_le2 A hy
  have hblk := blkNums_le A hy
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hrow 12 (by simp)
  · exact hrow 26 (by simp)
  · exact hrow 33 (by simp)
  · exact hrow 34 (by simp)
  · exact hrow 35 (by simp)
  · exact hrow 36 (by simp)
  · exact hrow 37 (by simp)
  · exact getD_le_of hblk (90 - 90)
  · exact getD_le_of hblk (92 - 90)

theorem envB_restr2 {sn st sz : ℕ → Bool} {E : Env} {M : ℕ} (hM : 1 ≤ M) (hn : ∀ i, sn i = true → E.en i ≤ M)
    (ht : ∀ t, st t = true → ∀ i, E.tn t i ≤ M) (hz : ∀ t i, sz t = true → (E.tz t i).natAbs ≤ 1) :
    EnvB (restr2 sn st sz E) M := by
  refine ⟨⟨fun i => ?_, fun t i => ?_⟩, fun _ => by simp [restr2], fun t i => ?_⟩
  · simp only [restr2]; split_ifs with h
    · exact hn i h
    · exact Nat.zero_le _
  · simp only [restr2]; split_ifs with h
    · exact ht t h i
    · exact Nat.zero_le _
  · simp only [restr2]; split_ifs with h
    · exact (hz t i h).trans hM
    · simp

theorem one_le_powK {Λ : ℕ} (h : 2 ≤ Λ) (K : ℕ) : 1 ≤ Λ ^ K := Nat.one_le_pow _ _ (by omega)

/-- **The narrow restriction of the row-stage environment is bounded by `Λ^5000`.** -/
theorem envB_restr2_envWRBb (A : Atoms n p r Λ Lg) :
    EnvB (restr2 sn2 st2 sz2 (envWRBb n p r)) (Λ ^ 5000) :=
  envB_restr2 (one_le_powK A.h2 5000) (envWRBb_en_le2 A) (envWRBb_tn_le2 A)
    (fun t i h => tz_bit_le t i h)

/-- **The row-stage template in the narrow restriction**, at the index width `c v_{A.2}`. -/
theorem progRBX_E2_Lt (n p : ℕ) :
    RT.XP.Lt (restr2 sn2 st2 sz2 (envWRBb n p (RS.rCh n p))) (157286401 * vA2 n p) [] progRBX := by
  have A := atoms_vA2 n p
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hc : 6 * (2000 * vA2 n p * 5000) + 7 ≤ 157286401 * vA2 n p := by omega
  exact progRBX_Lt (one_le_pp _ _) (envB_restr2_envWRBb A) (cd_num _ _ _ hc)

/-- **The wide constants of the row stage are at most its flagged constants** (at `157286401 v_{A.2}`). -/
theorem progRBX_xpBg_le (n p : ℕ) :
    xpBg (envWRBb n p (RS.rCh n p)) (157286401 * vA2 n p) [] progRBX ≤
      xpC fR (envWRBb n p (RS.rCh n p)) [] progRBX :=
  xpBg_le_xpC _ progRBX [] progRBX_xpOK2 (progRBX_E2_Lt n p)

end W12d

end D12

end IBC

end LinearQuerySynthesis

