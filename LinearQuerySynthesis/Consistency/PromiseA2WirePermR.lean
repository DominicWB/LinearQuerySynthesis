import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WirePermR
import LinearQuerySynthesis.Consistency.PromiseA2WireMainT
import LinearQuerySynthesis.Consistency.PromiseA2WirePermO
import LinearQuerySynthesis.Consistency.PromiseA2WirePermV

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WirePermR.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WirePermR` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireQ

open SLC SLC.WExp XC Exec Bin ChainC

section Sources

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

end Sources

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The input words of the stage are in range.** -/
theorem inp_rangeQ_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < nInq n p) :
    InRange (Wq n p) (GQ n p r Uin a q) := by
  rw [GQ_inp a hq]
  exact WireM.G_range_w a hA (srcQ_lt hq)

theorem vx01_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GQ n p r Uin a (vxq n p i) = 0 ∨ GQ n p r Uin a (vxq n p i) = 1 := by
  rw [GQ_vx_w a hA hi]; split_ifs <;> simp

/-- The bit of the column number of a level is in range. -/
theorem vx_allIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (vxE n p i).AllIn (Wq n p) (GQ n p r Uin a) := by
  have hK := AddrP.K₁_le_Wh n p
  have hX := AddrR.X_le n p hi
  have hks : AddrR.kL n i + AddrR.sL n i = nlq n i := rfl
  have hc : |((nlq n i + Prm.L n p - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show nlq n i + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
  have hx : |GQ n p r Uin a (pxq n p)| ≤ 2 ^ Prm.K₁ n p := by
    rw [GQ_X_w a hA, abs_of_nonneg (by positivity)]
    exact_mod_cast (OW.fieldV_lt a _ _).le
  exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct hc) (CfB.BV.vr hx))).allIn
    (by show _ < PrmB.Wh n p - 1; omega)

/-- The parity words of the block of level `i + 1`. -/
theorem par_bdQ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 3))).natAbs ≤ 2 ^ Prm.K₁ n p ∧
      (GQ n p r Uin a (obq n p i + (2 * AddrP.Nm n + 4))).natAbs ≤ 2 ^ Prm.K₁ n p := by
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := (blkH_w a hA hi).par_bd
  have hK := Nat.lt_two_pow_self (n := Prm.K₁ n p)
  constructor <;> omega

/-- The selection word of level `i + 1` is at most `2^{K₁ + 1}`. -/
theorem sel_bdQ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GQ n p r Uin a (selq n p i)).natAbs ≤ 2 ^ (Prm.K₁ n p + 1) := by
  obtain ⟨h0, h1⟩ := par_bdQ_w a hA hi
  have hv : (GQ n p r Uin a (vxq n p i)).natAbs ≤ 1 := by
    rcases vx01_w a hA hi with h | h <;> rw [h] <;> simp
  rw [GQ_selv_w a hA hi, Int.natAbs_mul, Int.natAbs_mul]
  calc _ ≤ 1 * 1 * 2 ^ (Prm.K₁ n p + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (WireC.i01 _) hv) (WireR.sum2_bd _ _ h0 h1)
    _ = 2 ^ (Prm.K₁ n p + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allInQ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (selE n p i).AllIn (Wq n p) (GQ n p r Uin a) := by
  have hK := AddrP.K₁_le_Wh n p
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GQ_depth_w a hA
  have hκ := GQ_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GQ n p r Uin a (pdq n p) := by rw [hl]; positivity
  have hd1 : GQ n p r Uin a (pdq n p) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GQ n p r Uin a (pkq n p) := by rw [hκ]; positivity
  have hk1 : GQ n p r Uin a (pkq n p) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  obtain ⟨e1, a1⟩ := AddrC.eqE_vc (W := Wq n p) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jW_sqQ (n := n) (p := p))
  obtain ⟨e6, a6⟩ := AddrC.eqE_vc (W := Wq n p) (c := 6) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) (h8Q (n := n) (p := p))
  obtain ⟨e7, a7⟩ := AddrC.eqE_vc (W := Wq n p) (c := 7) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) (h8Q (n := n) (p := p))
  obtain ⟨h0, h1⟩ := par_bdQ_w a hA hi
  have hv : (GQ n p r Uin a (vxq n p i)).natAbs ≤ 2 ^ 0 := by
    rcases vx01_w a hA hi with h | h <;> rw [h] <;> simp
  have rr : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ Prm.K₁ n p + 1 →
      InRange (Wq n p) x := fun x k hx hk => inRq hx (by show _ < PrmB.Wh n p - 1; omega)
  have hs := WireR.sum2_bd (GQ n p r Uin a (pkq n p) = 6) (GQ n p r Uin a (pkq n p) = 7) h0 h1
  have hev : ((if GQ n p r Uin a (pdq n p) = ((i + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) *
      GQ n p r Uin a (vxq n p i)).natAbs ≤ 2 ^ 0 := by
    rw [Int.natAbs_mul]
    calc _ ≤ 1 * 1 := Nat.mul_le_mul (WireC.i01 _) hv
      _ = 2 ^ 0 := by norm_num
  simp only [selE, kd6, kd7, WExp.AllIn, WExp.eval]
  rw [e1, e6, e7]
  refine ⟨⟨a1, rr _ 0 hv (by omega), rr _ 0 hev (by omega)⟩,
    ⟨⟨a6, rr _ (Prm.K₁ n p) h0 (by omega),
        rr _ (Prm.K₁ n p) (WireR.mb1 _ _ _ (WireC.i01 _) h0) (by omega)⟩,
      ⟨a7, rr _ (Prm.K₁ n p) h1 (by omega),
        rr _ (Prm.K₁ n p) (WireR.mb1 _ _ _ (WireC.i01 _) h1) (by omega)⟩,
      rr _ (Prm.K₁ n p + 1) hs (by omega)⟩,
    rr _ (Prm.K₁ n p + 1) ?_ (by omega)⟩
  rw [Int.natAbs_mul]
  calc _ ≤ 2 ^ 0 * 2 ^ (Prm.K₁ n p + 1) := Nat.mul_le_mul hev hs
    _ = 2 ^ (Prm.K₁ n p + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **The output word is in range.** -/
theorem fin_allInQ_w (hA : AddrP.AdmW n p Uin) : (finE n p).AllIn (Wq n p) (GQ n p r Uin a) := by
  have hK := AddrP.K₁_le_Wh n p
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GQ n p r Uin a (pvq n p) = 0 ∨ GQ n p r Uin a (pvq n p) = 1 := by
    rw [GQ_valid_w a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GQ n p r Uin a (selq n p i)).natAbs ≤
      j * 2 ^ (Prm.K₁ n p + 1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bdQ_w a hA (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (Prm.K₁ n p + 1) ≤ 2 ^ (Prm.J n + (Prm.K₁ n p + 1)) := by
    have := Nat.mul_le_mul_right (2 ^ (Prm.K₁ n p + 1)) hJp.le
    rwa [← pow_add] at this
  have hr : ∀ j ≤ Prm.J n,
      InRange (Wq n p) (∑ i ∈ Finset.range j, GQ n p r Uin a (selq n p i)) :=
    fun j hj => inRq ((hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb))
      (by show _ < PrmB.Wh n p - 1; omega)
  have hr' : ∀ j ≤ Prm.J n, InRange (Wq n p)
      (∑ i ∈ Finset.range j, (var (selq n p i)).eval (GQ n p r Uin a)) := hr
  refine ⟨inp_rangeQ_w a hA (by have := nInq_ge n p; show Prm.K₁ n p < nInq n p; omega),
    sumF_allIn _ _ (fun i hi => inRq (sel_bdQ_w a hA hi) (by show _ < PrmB.Wh n p - 1; omega)) hr',
    ?_⟩
  rw [sumF_eval]
  show InRange _ (GQ n p r Uin a (pvq n p) *
    ∑ i ∈ Finset.range (Prm.J n), GQ n p r Uin a (selq n p i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

/-- **Every entry of the permutation stage is in range**, and the preconditions hold. -/
theorem allIn_Q_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ progQ n p, y.AllIn (Wq n p) (GQ n p r Uin a) ∧ y.Pre (GQ n p r Uin a) := by
  intro y hy
  unfold progQ at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with hy | rfl
  · obtain ⟨i, hi, hm⟩ := mem_blksQ (n := n) (p := p) _ hy
    have hi' : i < Prm.J n := hi
    unfold blkQ at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with hm | rfl | rfl
    · exact (blkH_w a hA hi').allIn y hm
    · exact ⟨vx_allIn_w a hA hi', trivial⟩
    · exact ⟨sel_allInQ_w a hA hi', trivial⟩
  · exact ⟨fin_allInQ_w a hA, trivial⟩

end Ranges

section Circuit

variable (n p : ℕ)

variable {n p} {r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The circuit of the permutation stage computes its values**: well formed, every word holds
the value of the run and lies below the end of the circuit, and at most `2 + 32 W_h² · size`
gates. -/
theorem stage_circuitQ_w (hA : AddrP.AdmW n p Uin) :
    WF (nInq n p * Wq n p) (circQ n p) ∧
      (∀ u < nInq n p + (progQ n p).length,
        Holds (run (inBits (Wq n p) (nInq n p) (GQ n p r Uin a)) (nInq n p * Wq n p) (circQ n p))
          (outWQ n p u) (Wq n p) (GQ n p r Uin a u)) ∧
      (∀ u < nInq n p + (progQ n p).length,
        Below (nInq n p * Wq n p + (circQ n p).length) (outWQ n p u)) ∧
      (circQ n p).length ≤ 2 + 32 * Wq n p ^ 2 * xletsSize (progQ n p) := by
  have hW : 1 ≤ Wq n p := WireM.Wh_pos
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progQ_ok n p) (x := GQ n p r Uin a)
    (fun _ _ => rfl) (fun u hu => inp_rangeQ_w a hA hu) (GQ_fix a) (allIn_Q_w a hA)
  exact ⟨c1, c2, xletCirc_below hW (progQ_ok n p) (fun u hu => inp_rangeQ_w a hA hu) (GQ_fix a)
    (allIn_Q_w a hA), c3⟩

end Circuit

end WireQ

end Refined

end LinearQuerySynthesis
