import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireRowR
import LinearQuerySynthesis.Consistency.PromiseA2WireRowO
import LinearQuerySynthesis.Consistency.PromiseA2WireRowS
import LinearQuerySynthesis.Consistency.PromiseA2WireRowV

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireRowR.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireRowR` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace WireR

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section ParamFacts

variable (n p r : ℕ)

end ParamFacts

section Inputs

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The input words of the row stage are in range.** -/
theorem inp_rangeR_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < nIn n p r) :
    InRange (WWr n p r) (GR n p r Uin a q) := by
  have hW := WWr_big n p r
  have hWl := WWr_lin n p r
  have hAq : Prm.qQ n p + Prm.L n p + 1 ≤ Aqw n p r := by unfold Aqw; omega
  have e1 : pLb n p r = KMr n p r + 4 := rfl
  have e2 : pMb n p r = KMr n p r + 4 + Prm.K₁ n p := rfl
  have e3 : pAb n p r = KMr n p r + 4 + 2 * Prm.K₁ n p := rfl
  by_cases h1 : q < KMr n p r
  · rw [GR_mask a h1]; exact bitW _
  by_cases h2 : q = KMr n p r
  · subst h2; rw [GR_valid_w a hA]
    split_ifs
    · exact inRWp (k := 1) (by norm_num) (by norm_num) (by omega)
    · exact inRWp (k := 1) (by norm_num) (by norm_num) (by omega)
  by_cases h3 : q = KMr n p r + 1
  · subst h3; rw [GR_depth_w a hA]
    have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
    exact inRWp (k := OW.jW n) (by positivity) (by exact_mod_cast hd) (by omega)
  by_cases h4 : q = KMr n p r + 2
  · subst h4; rw [GR_kind_w a hA]
    have hk8 : (OW.kindW a : ℕ) < 2 ^ 3 := (OW.kindW a).2
    exact inRWp (k := 3) (by positivity) (by exact_mod_cast hk8) (by omega)
  by_cases h5 : q = KMr n p r + 3
  · subst h5; rw [GR_off_w a hA]
    have ho : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact inRWp (k := Prm.qQ n p) (by positivity) (by exact_mod_cast ho) (by omega)
  by_cases h6 : q < pMb n p r
  · obtain ⟨b, rfl⟩ : ∃ b, q = pLb n p r + b := ⟨q - pLb n p r, by omega⟩
    rw [GR_lab a (show b < Prm.K₁ n p by omega)]; exact bitW _
  by_cases h7 : q < pAb n p r
  · obtain ⟨b, rfl⟩ : ∃ b, q = pMb n p r + b := ⟨q - pMb n p r, by omega⟩
    rw [GR_mbit a (show b < Prm.K₁ n p by omega)]; exact bitW _
  by_cases h8 : q < KMr n p r + 4 + 3 * Prm.K₁ n p
  · obtain ⟨b, rfl⟩ : ∃ b, q = pAb n p r + b := ⟨q - pAb n p r, by omega⟩
    rw [GR_abit a (show b < Prm.K₁ n p by omega)]; exact bitW _
  -- the grid words of the history
  have hz := WireP.nZ_pos n p
  set i := (q - (KMr n p r + 4 + 3 * Prm.K₁ n p)) / nZ n p with hi
  set t := (q - (KMr n p r + 4 + 3 * Prm.K₁ n p)) % nZ n p with ht
  have hq' : q = gB n p r i + t := by
    have := Nat.div_add_mod (q - (KMr n p r + 4 + 3 * Prm.K₁ n p)) (nZ n p)
    rw [← hi, ← ht] at this
    unfold gB; rw [Nat.mul_comm i]; omega
  have htz : t < nZ n p := Nat.mod_lt _ hz
  have hiJ : i < Prm.J n := by
    have e : nIn n p r = KMr n p r + 4 + 3 * Prm.K₁ n p + Prm.J n * nZ n p := rfl
    have e' : Prm.J n * nZ n p = nZ n p * Prm.J n := Nat.mul_comm _ _
    have h1 : q - (KMr n p r + 4 + 3 * Prm.K₁ n p) < nZ n p * Prm.J n := by omega
    exact Nat.div_lt_of_lt_mul h1
  rw [hq', GR_grid_w a hA hiJ htz]
  obtain ⟨g0, g1⟩ := AddrR.gridWord_lt (OW.zAt a (i + 1)) t
  have := AddrR.estar_le (n := n) (p := p)
  exact inRWp (k := estar (Prm.L n p)) g0 g1 (by omega)

end Inputs

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The register number of a level is in range. -/
theorem qr_allIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (qrE n p r i).AllIn (WWr n p r) (GR n p r Uin a) := by
  have hW := WWr_big n p r
  have hAq : Prm.qQ n p + K2r n p r + 3 * Prm.K₁ n p ≤ Aqw n p r := by unfold Aqw; omega
  have hX := AddrR.X_le n p hi
  have hks : AddrR.kL n i = AddrC.kL n i := rfl
  have hK1 : 2 ^ Prm.K₁ n p ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hqm : 2 ^ Prm.qQ n p ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have bm : |GR n p r Uin a (pmR n p r i)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GR_mR (Uin := Uin) a hi, abs_of_nonneg (by positivity)]
    have := mRv_le a i
    exact_mod_cast (show mRv a i ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have ba : |GR n p r Uin a (paR n p r i)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GR_aR (Uin := Uin) a hi, abs_of_nonneg (by positivity)]
    have := aRv_lt a i
    exact_mod_cast (show aRv a i ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have bo : |GR n p r Uin a (KMr n p r + 3)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GR_off_w a hA, abs_of_nonneg (by positivity)]
    have : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have bN : |GR n p r Uin a (pN n p r)| ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) := by
    rw [GR_N a, abs_of_nonneg (by positivity)]
    have := bitsNat_lt (OW.labW a)
    exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ (Prm.qQ n p + Prm.K₁ n p) by omega)
  have cW : |((cWBw n p r : ℕ) : ℤ)| ≤ 2 ^ (1 + Prm.qQ n p + K2r n p r + 2 * Prm.K₁ n p) := by
    rw [abs_of_nonneg (by positivity)]; unfold cWBw; push_cast; exact le_rfl
  have ck : |((AddrC.kL n i : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show AddrC.kL n i ≤ 2 ^ Prm.K₁ n p by omega)
  have c2 : |(2 : ℤ)| ≤ 2 ^ 1 := by norm_num
  exact (CfB.BV.ad
    (CfB.BV.ml (CfB.BV.ct cW) (CfB.BV.ad (CfB.BV.ml (CfB.BV.vr bm) (CfB.BV.ct ck)) (CfB.BV.vr ba)))
    (CfB.BV.ml (CfB.BV.ct c2) (CfB.BV.ad (CfB.BV.vr bo)
      (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (Prm.qQ n p + K2r n p r + Prm.K₁ n p)))
        (CfB.BV.vr bN))))).allIn (by omega)

/-- The parity words of the block of level `i + 1`. -/
theorem par_bdR_w (hA : AddrP.AdmW n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < 2) :
    (GR n p r Uin a (RwW.oPW (rP n p r (WWr n p r) i) (Prm.qQ n p) (Prm.bB n p) (oRw n p r i) +
      u)).natAbs ≤ 2 ^ (tDw n p r * 8) := by
  obtain ⟨x₁, V⟩ := row_valid a i (WWr n p r)
  exact (row_setup_w a hA hi).parW_bd V (htAR (n := n) (p := p) (r := r)) (hWrR i)
    (Kt_le n p r) (hmaskR a i) hu

/-- The selection word of level `i + 1` is at most `2^{8 t_D + 1}`. -/
theorem sel_bdR_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GR n p r Uin a (pSel n p r i)).natAbs ≤ 2 ^ (tDw n p r * 8 + 1) := by
  have h0 := par_bdR_w a hA hi (u := 0) (by norm_num)
  have h1 := par_bdR_w a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have hv : (GR n p r Uin a (pv n p r i)).natAbs ≤ 1 := by
    rcases v01 a hi with h | h <;> rw [h] <;> simp
  rw [GR_selv_w a hA hi, Int.natAbs_mul, Int.natAbs_mul]
  calc _ ≤ 1 * 1 * 2 ^ (tDw n p r * 8 + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (WireC.i01 _) hv) (sum2_bd _ _ h0 h1)
    _ = 2 ^ (tDw n p r * 8 + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allInR_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (selE n p r (WWr n p r) i).AllIn (WWr n p r) (GR n p r Uin a) := by
  have hW := WWr_ge n p r
  have hWl := WWr_lin n p r
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GR_depth_w a hA
  have hκ := GR_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GR n p r Uin a (KMr n p r + 1) := by rw [hl]; positivity
  have hd1 : GR n p r Uin a (KMr n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GR n p r Uin a (KMr n p r + 2) := by rw [hκ]; positivity
  have hk1 : GR n p r Uin a (KMr n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WWr n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WWr n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, a1⟩ := AddrC.eqE_vc (W := WWr n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jW_sqR (n := n) (p := p) (r := r))
  obtain ⟨e2, a2⟩ := AddrC.eqE_vc (W := WWr n p r) (c := 2) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e3, a3⟩ := AddrC.eqE_vc (W := WWr n p r) (c := 3) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  have h0 := par_bdR_w a hA hi (u := 0) (by norm_num)
  have h1 := par_bdR_w a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have hv : (GR n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rcases v01 a hi with h | h <;> rw [h] <;> simp
  have rr : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ tDw n p r * 8 + 1 →
      InRange (WWr n p r) x := fun x k hx hk => inRWr hx (by omega)
  have hs := sum2_bd (GR n p r Uin a (KMr n p r + 2) = 2) (GR n p r Uin a (KMr n p r + 2) = 3)
    h0 h1
  have hev : ((if GR n p r Uin a (KMr n p r + 1) = ((i + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) *
      GR n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rw [Int.natAbs_mul]
    calc _ ≤ 1 * 1 := Nat.mul_le_mul (WireC.i01 _) hv
      _ = 2 ^ 0 := by norm_num
  simp only [selE, kd2, kd3, WExp.AllIn, WExp.eval]
  rw [e1, e2, e3]
  refine ⟨⟨a1, rr _ 0 hv (by omega), rr _ 0 hev (by omega)⟩,
    ⟨⟨a2, rr _ (tDw n p r * 8) h0 (by omega),
        rr _ (tDw n p r * 8) (mb1 _ _ _ (WireC.i01 _) h0) (by omega)⟩,
      ⟨a3, rr _ (tDw n p r * 8) h1 (by omega),
        rr _ (tDw n p r * 8) (mb1 _ _ _ (WireC.i01 _) h1) (by omega)⟩,
      rr _ (tDw n p r * 8 + 1) hs (by omega)⟩,
    rr _ (tDw n p r * 8 + 1) ?_ (by omega)⟩
  rw [Int.natAbs_mul]
  calc _ ≤ 2 ^ 0 * 2 ^ (tDw n p r * 8 + 1) := Nat.mul_le_mul hev hs
    _ = 2 ^ (tDw n p r * 8 + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **The output word is in range.** -/
theorem fin_allInR_w (hA : AddrP.AdmW n p Uin) : (finE n p r).AllIn (WWr n p r) (GR n p r Uin a) := by
  have hWl := WWr_lin n p r
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GR n p r Uin a (KMr n p r) = 0 ∨ GR n p r Uin a (KMr n p r) = 1 := by
    rw [GR_valid_w a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GR n p r Uin a (pSel n p r i)).natAbs ≤
      j * 2 ^ (tDw n p r * 8 + 1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bdR_w a hA (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (tDw n p r * 8 + 1) ≤ 2 ^ (Prm.J n + (tDw n p r * 8 + 1)) := by
    have := Nat.mul_le_mul_right (2 ^ (tDw n p r * 8 + 1)) hJp.le
    rwa [← pow_add] at this
  have hr : ∀ j ≤ Prm.J n,
      InRange (WWr n p r) (∑ i ∈ Finset.range j, GR n p r Uin a (pSel n p r i)) :=
    fun j hj => inRWr ((hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb)) (by omega)
  have hr' : ∀ j ≤ Prm.J n, InRange (WWr n p r)
      (∑ i ∈ Finset.range j, (var (pSel n p r i)).eval (GR n p r Uin a)) := hr
  refine ⟨inp_rangeR_w a hA (by have := nIn_ge n p r; omega),
    sumF_allIn _ _ (fun i hi => inRWr (sel_bdR_w a hA hi) (by omega)) hr', ?_⟩
  rw [sumF_eval]
  show InRange _ (GR n p r Uin a (KMr n p r) *
    ∑ i ∈ Finset.range (Prm.J n), GR n p r Uin a (pSel n p r i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

/-- **Every entry of the row stage is in range**, and the preconditions hold. -/
theorem allIn_R_w (hA : AddrP.AdmW n p Uin) :
    ∀ y ∈ progR n p r, y.AllIn (WWr n p r) (GR n p r Uin a) ∧ y.Pre (GR n p r Uin a) := by
  intro y hy
  unfold progR at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (rfl | rfl | rfl) | hy | rfl
  · exact ⟨preN_allIn a, trivial⟩
  · exact ⟨preM_allIn a, trivial⟩
  · exact ⟨preA_allIn a, trivial⟩
  · obtain ⟨i, hi, hm⟩ := mem_blksW (n := n) (p := p) (r := r) _ hy
    have hi' : i < Prm.J n := hi
    unfold blkW at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hm
    rcases hm with (rfl | rfl | rfl | rfl) | ⟨x, hx, rfl⟩ | hm | rfl
    · exact ⟨vr_allIn a hi', trivial⟩
    · exact ⟨mr_allIn a hi', trivial⟩
    · exact ⟨ar_allIn a hi', trivial⟩
    · exact ⟨qr_allIn_w a hA hi', trivial⟩
    · exact ⟨(dec_LIn_w a hA hi').Lev_allIn (Rl_lt hi') x hx, trivial⟩
    · obtain ⟨x₁, V⟩ := row_valid a i (WWr n p r)
      exact (row_setup_w a hA hi').allIn_pre V (htAR (n := n) (p := p) (r := r)) (hWrR i)
        (Kt_le n p r) (by show 1 ≤ tDw n p r; unfold tDw; omega) (hmaskR a i) y hm
    · exact ⟨sel_allInR_w a hA hi', trivial⟩
  · exact ⟨fin_allInR_w a hA, trivial⟩

end Ranges

section Circuit

variable (n p r : ℕ)

variable {n p r} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The circuit of the row stage computes its values**: well formed, every word holds the value
of the run and lies below the end of the circuit, and at most `2 + 32 W_R² · size` gates. -/
theorem stage_circuitR_w (hA : AddrP.AdmW n p Uin) :
    WF (nIn n p r * WWr n p r) (circR n p r) ∧
      (∀ u < nIn n p r + (progR n p r).length,
        Holds (run (inBits (WWr n p r) (nIn n p r) (GR n p r Uin a)) (nIn n p r * WWr n p r)
          (circR n p r)) (outWR n p r u) (WWr n p r) (GR n p r Uin a u)) ∧
      (∀ u < nIn n p r + (progR n p r).length,
        Below (nIn n p r * WWr n p r + (circR n p r).length) (outWR n p r u)) ∧
      (circR n p r).length ≤ 2 + 32 * WWr n p r ^ 2 * xletsSize (progR n p r) := by
  have hW : 1 ≤ WWr n p r := by have := WWr_lin n p r; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progR_ok n p r) (x := GR n p r Uin a)
    (fun _ _ => rfl) (fun u hu => inp_rangeR_w a hA hu) (GR_fix a) (allIn_R_w a hA)
  exact ⟨c1, c2, xletCirc_below hW (progR_ok n p r) (fun u hu => inp_rangeR_w a hA hu) (GR_fix a)
    (allIn_R_w a hA), c3⟩

end Circuit

end WireR

end Refined

end LinearQuerySynthesis
