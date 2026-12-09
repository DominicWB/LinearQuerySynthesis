/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireColO

set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage on wire addresses: ranges and circuit

* `srcC_lt`: every input word of the column stage reads a variable of the first stage on wire
  addresses;
* `allIn_C`: every entry of the program is in range for the word length `W_W`, on every address;
* **`stage_circuitC`**: the compiled column stage computes its values, with at most
  `2 + 32 W_W² · size` gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

/-! ### The sources of the input words -/

section Sources

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}

theorem prog_lenW : WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length =
    WireP.oA n p r + (AddrP.nCh n p + (AddrP.chainP n p).length) := by
  rw [WireP.prog_length]; unfold WireP.oA; omega

/-- The stage block of a level lies in the chain of the first stage. -/
theorem stage_ltW {i v : ℕ} (hi : i < Prm.J n)
    (hv : v < StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
      PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p)) :
    sB n p r i + v < WireP.oA n p r + (AddrP.nCh n p + (AddrP.chainP n p).length) := by
  have h := AddrC.stage_lt (n := n) (p := p) hi hv
  have e : sB n p r i + AddrP.oA n p = AddrC.sB n p i + WireP.oA n p r := by
    simp only [sB, AddrC.sB, AddrC.fB]; omega
  omega

theorem srcL_lt {i u : ℕ} (hi : i < Prm.J n) (hu : u < nB n p i) :
    srcL n p r i u < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length := by
  rw [prog_lenW]
  have hnIn : StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) =
      StageC.nW (AddrC.kL n i) (AddrC.sL n i) + AddrC.nZL n p := rfl
  have hnW : StageC.nW (AddrC.kL n i) (AddrC.sL n i) =
      2 * ((AddrC.kL n i + AddrC.sL n i) * (AddrC.kL n i + AddrC.sL n i)) := rfl
  by_cases h : u < nWL n i
  · rw [srcL, ite_eq_left h]
    have hv : (if u % 2 = 0 then u / 2 else AddrC.dL n i * AddrC.dL n i + u / 2) <
        StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
          PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) := by
      rw [hnIn, hnW]; unfold nWL AddrC.nWL AddrC.dL at h; unfold AddrC.dL; split_ifs <;> omega
    exact stage_ltW hi hv
  · rw [srcL, ite_eq_right h]
    have hj : (u - nWL n i) / AddrC.eK n p < AddrC.sL n i := by
      unfold nB at hu
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have hb : (u - nWL n i) % AddrC.eK n p < AddrC.eK n p := Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos (AddrC.eK n p) with h' | h'
      · unfold nB at hu; rw [h', Nat.mul_zero] at hu; omega
      · exact h')
    have hbI := CholC.lt_block hj hb
    have hv : StageC.nW (AddrC.kL n i) (AddrC.sL n i) + PhaseC.bI (AddrC.nZL n p) (AddrC.sL n i)
        (AddrC.eK n p) ((u - nWL n i) / AddrC.eK n p) ((u - nWL n i) % AddrC.eK n p) <
        StageC.nIn0 (AddrC.kL n i) (AddrC.sL n i) (AddrC.nZL n p) +
          PhaseC.nPh (AddrC.sL n i) (AddrC.eK n p) := by
      rw [hnIn]; unfold PhaseC.bI PhaseC.nPh; omega
    exact stage_ltW hi hv

theorem srcB_lt : ∀ j ≤ Prm.J n, ∀ q, KMc n p r + 5 + Prm.K₁ n p ≤ q → q < iB n p r j →
    srcB n p r j q < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length
  | 0, _, q, h1, h2 => by simp only [iB] at h2; omega
  | j + 1, hj, q, h1, h2 => by
    rw [srcB]
    split_ifs with h
    · simp only [iB] at h2
      exact srcL_lt (Uin := Uin) (by omega) (by omega)
    · exact srcB_lt j (by omega) q h1 (by simp only [iB] at h2; omega)

/-- **Every input word of the column stage reads a variable of the first stage.** -/
theorem srcC_lt {q : ℕ} (hq : q < nC n p r) :
    srcC n p r q < WireP.nIn n p r + (WireP.prog n p r (AddrP.Mtop n p Uin)).length := by
  have hlen := prog_lenW (n := n) (p := p) (r := r) (Uin := Uin)
  have hoA : WireP.oA n p r = WireP.nIn n p r + 5 := rfl
  have hKM : KMc n p r ≤ WireP.nIn n p r := by
    show OW.KM n p r ≤ OW.width n p r
    unfold OW.width; omega
  have hlab : OW.pLb n p r + Prm.K₁ n p ≤ WireP.nIn n p r := by
    simp only [WireP.nIn, OW.width, OW.pLb, OW.pO, OW.pA, OW.pM, OW.pX, OW.pC, OW.pJ, OW.locW]
    omega
  unfold srcC
  split_ifs
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact srcB_lt (Uin := Uin) (Prm.J n) le_rfl q (by omega) hq

end Sources

/-! ### The ranges -/

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem inRW {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k < WW n p r - 1) :
    InRange (WW n p r) x :=
  CfB.inR2 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h) hk

/-- **The input words of the stage are in range.** -/
theorem inp_rangeC (hA : AddrP.Adm n p Uin) {q : ℕ} (hq : q < nC n p r) :
    InRange (WW n p r) (GC n p r Uin a q) := by
  rw [GC_inp a hq]
  exact AddrC.inRange_mono (WireM.G_range a hA (srcC_lt hq))
    (by have := WW_ge (n := n) (p := p) (r := r); omega)

/-- The label number is in range. -/
theorem preN_allIn : (preN n p r).AllIn (WW n p r) (GC n p r Uin a) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  exact WireP.fldE_allIn (o := KMc n p r + 5) (K := Prm.K₁ n p) (by omega) fun i hi => by
    rw [GC_lab a hi]; exact WireT.bit01 _

/-- The register number is in range. -/
theorem preQ_allIn (hA : AddrP.Adm n p Uin) : (preQ n p r).AllIn (WW n p r) (GC n p r Uin a) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  have he : eScW n p r = Prm.qQ n p + K2w n p r + 2 * Prm.K₁ n p := rfl
  have hAW : AW n p r = 2 * eScW n p r + 2 := rfl
  have hO : |GC n p r Uin a (KMc n p r + 3)| ≤ 2 ^ eScW n p r := by
    rw [GC_off a hA, abs_of_nonneg (by positivity)]
    have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    have h2 : 2 ^ Prm.qQ n p ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ eScW n p r by omega)
  have hN : |GC n p r Uin a (pN n p r)| ≤ 2 ^ eScW n p r := by
    rw [GC_N a, abs_of_nonneg (by positivity)]
    have h1 := bitsNat_lt (OW.labW a)
    have h2 : 2 ^ Prm.K₁ n p ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ eScW n p r by omega)
  exact (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (eScW n p r + 1)))
    (CfB.BV.ad (CfB.BV.vr hO) (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2
      (Prm.qQ n p + K2w n p r + Prm.K₁ n p))) (CfB.BV.vr hN)))).allIn (by omega)

theorem X_abs (hA : AddrP.Adm n p Uin) : |GC n p r Uin a (KMc n p r + 4)| ≤ 2 ^ Prm.K₁ n p := by
  rw [GC_X a hA, abs_of_nonneg (by positivity)]
  exact_mod_cast (OW.fieldV_lt a _ _).le

/-- The column bit of a level is in range. -/
theorem vx_allIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (vxE n p r (WW n p r) i).AllIn (WW n p r) (GC n p r Uin a) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hdL := dLL_le (n := n) (p := p) hi
  have hc : |((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show AddrC.dL n i + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
  exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct hc) (CfB.BV.vr (X_abs a hA)))).allIn (by omega)

theorem pv01 (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pv n p r i) = 0 ∨ GC n p r Uin a (pv n p r i) = 1 := by
  rw [GC_vX a hA hi]; split_ifs <;> simp

/-- The padded index of a level is in range. -/
theorem rho_allIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (rhoE n p r i).AllIn (WW n p r) (GC n p r Uin a) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hv : |GC n p r Uin a (pv n p r i)| ≤ 2 ^ Prm.K₁ n p := by
    have h1 : (1 : ℤ) ≤ 2 ^ Prm.K₁ n p := one_le_pow₀ (by norm_num)
    rcases pv01 a hA hi with h | h
    · rw [h, abs_zero]; exact le_trans zero_le_one h1
    · rw [h, abs_one]; exact h1
  exact (CfB.BV.ml (CfB.BV.vr hv) (CfB.BV.vr (X_abs a hA))).allIn (by omega)

/-- The parity words of the block of level `i + 1`. -/
theorem par_bdW (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < 2) :
    (GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) +
      u)).natAbs ≤ 2 ^ (VW n p r * 8) := by
  obtain ⟨S, T, -, R⟩ := col_setup a hA hi
  exact S.parW_bd R hu

theorem i01 (c : Prop) [Decidable c] : ((if c then (1 : ℤ) else 0)).natAbs ≤ 1 := by
  split_ifs <;> simp

theorem i02 (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] :
    ((if c₁ then (1 : ℤ) else 0) + (if c₂ then 1 else 0)).natAbs ≤ 2 := by
  split_ifs <;> simp

theorem mb (x y : ℤ) (k : ℕ) (hx : x.natAbs ≤ 2) (hy : y.natAbs ≤ 2 ^ k) :
    (x * y).natAbs ≤ 2 ^ (k + 1) := by
  rw [Int.natAbs_mul, pow_succ]
  calc x.natAbs * y.natAbs ≤ 2 * 2 ^ k := Nat.mul_le_mul hx hy
    _ = 2 ^ k * 2 := by ring

/-- The selected parity of the block of level `i + 1` is at most `2^{8V + 2}`. -/
theorem sum_bd (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) (c₀ c₄ c₁ c₅ : Prop)
    [Decidable c₀] [Decidable c₄] [Decidable c₁] [Decidable c₅] :
    (((if c₀ then (1 : ℤ) else 0) + (if c₄ then 1 else 0)) *
        GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i)) +
      ((if c₁ then (1 : ℤ) else 0) + (if c₅ then 1 else 0)) *
        GC n p r Uin a (ClW.oPW (cP n p r (WW n p r) i) (Prm.qQ n p) (Prm.bB n p) (oCo n p r i) +
          1)).natAbs ≤ 2 ^ (VW n p r * 8 + 2) := by
  have h0 := par_bdW a hA hi (u := 0) (by norm_num)
  have h1 := par_bdW a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  refine (Int.natAbs_add_le _ _).trans ?_
  refine (Nat.add_le_add (mb _ _ _ (i02 _ _) h0) (mb _ _ _ (i02 _ _) h1)).trans ?_
  rw [pow_succ 2 (VW n p r * 8 + 1)]; omega

/-- The selection word of level `i + 1` is at most `2^{8V + 2}`. -/
theorem sel_bdW (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (GC n p r Uin a (pSel n p r i)).natAbs ≤ 2 ^ (VW n p r * 8 + 2) := by
  have hs := sum_bd a hA hi (((OW.kindW a : ℕ) : ℤ) = 0) (((OW.kindW a : ℕ) : ℤ) = 4)
    (((OW.kindW a : ℕ) : ℤ) = 1) (((OW.kindW a : ℕ) : ℤ) = 5)
  have hv : (GC n p r Uin a (pv n p r i)).natAbs ≤ 1 := by
    rcases pv01 a hA hi with h | h <;> rw [h] <;> simp
  rw [GC_selv a hA hi, Int.natAbs_mul, Int.natAbs_mul]
  calc _ ≤ 1 * 1 * 2 ^ (VW n p r * 8 + 2) := Nat.mul_le_mul (Nat.mul_le_mul (i01 _) hv) hs
    _ = 2 ^ (VW n p r * 8 + 2) := by ring

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allIn (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (selE n p r (WW n p r) i).AllIn (WW n p r) (GC n p r Uin a) := by
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GC_depth a hA
  have hκ := GC_kind a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GC n p r Uin a (KMc n p r + 1) := by rw [hl]; positivity
  have hd1 : GC n p r Uin a (KMc n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GC n p r Uin a (KMc n p r + 2) := by rw [hκ]; positivity
  have hk1 : GC n p r Uin a (KMc n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WW n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WW n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, a1⟩ := AddrC.eqE_vc (W := WW n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jW_sq (n := n) (p := p) (r := r))
  obtain ⟨e0, a0⟩ := AddrC.eqE_vc (W := WW n p r) (c := 0) hk0 hk1 le_rfl (by norm_num)
    (by norm_num) h8
  obtain ⟨e4, a4⟩ := AddrC.eqE_vc (W := WW n p r) (c := 4) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e1', a1'⟩ := AddrC.eqE_vc (W := WW n p r) (c := 1) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e5, a5⟩ := AddrC.eqE_vc (W := WW n p r) (c := 5) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  have h0 := par_bdW a hA hi (u := 0) (by norm_num)
  have h1 := par_bdW a hA hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have hv : (GC n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rcases pv01 a hA hi with h | h <;> rw [h] <;> simp
  have rr : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ VW n p r * 8 + 3 → InRange (WW n p r) x :=
    fun x k hx hk => inRW hx (by omega)
  have hs := sum_bd a hA hi (GC n p r Uin a (KMc n p r + 2) = 0)
    (GC n p r Uin a (KMc n p r + 2) = 4) (GC n p r Uin a (KMc n p r + 2) = 1)
    (GC n p r Uin a (KMc n p r + 2) = 5)
  have hev : ((if GC n p r Uin a (KMc n p r + 1) = ((i + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) *
      GC n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rw [Int.natAbs_mul]
    calc _ ≤ 1 * 1 := Nat.mul_le_mul (i01 _) hv
      _ = 2 ^ 0 := by norm_num
  simp only [selE, kd1, kd2, WExp.AllIn, WExp.eval]
  rw [e1, e0, e4, e1', e5]
  refine ⟨⟨a1, rr _ 0 hv (by omega), rr _ 0 hev (by omega)⟩,
    ⟨⟨⟨a0, a4, rr _ 1 ((i02 _ _).trans (by norm_num)) (by omega)⟩,
      rr _ (VW n p r * 8) h0 (by omega), rr _ (VW n p r * 8 + 1) (mb _ _ _ (i02 _ _) h0) (by omega)⟩,
    ⟨⟨a1', a5, rr _ 1 ((i02 _ _).trans (by norm_num)) (by omega)⟩,
      rr _ (VW n p r * 8) h1 (by omega), rr _ (VW n p r * 8 + 1) (mb _ _ _ (i02 _ _) h1) (by omega)⟩,
    rr _ (VW n p r * 8 + 2) hs (by omega)⟩, rr _ (VW n p r * 8 + 2) ?_ (by omega)⟩
  rw [Int.natAbs_mul]
  calc _ ≤ 2 ^ 0 * 2 ^ (VW n p r * 8 + 2) := Nat.mul_le_mul hev hs
    _ = 2 ^ (VW n p r * 8 + 2) := by ring

set_option maxHeartbeats 2000000 in
/-- **The output word is in range.** -/
theorem fin_allIn (hA : AddrP.Adm n p Uin) : (finE n p r).AllIn (WW n p r) (GC n p r Uin a) := by
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hWg := WW_ge (n := n) (p := p) (r := r)
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GC n p r Uin a (KMc n p r) = 0 ∨ GC n p r Uin a (KMc n p r) = 1 := by
    rw [GC_valid a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GC n p r Uin a (pSel n p r i)).natAbs ≤
      j * 2 ^ (VW n p r * 8 + 2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bdW a hA (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (VW n p r * 8 + 2) ≤ 2 ^ (Prm.J n + (VW n p r * 8 + 2)) := by
    have := Nat.mul_le_mul_right (2 ^ (VW n p r * 8 + 2)) hJp.le
    rwa [← pow_add] at this
  have hr : ∀ j ≤ Prm.J n,
      InRange (WW n p r) (∑ i ∈ Finset.range j, GC n p r Uin a (pSel n p r i)) :=
    fun j hj => inRW ((hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb)) (by omega)
  have hr' : ∀ j ≤ Prm.J n, InRange (WW n p r)
      (∑ i ∈ Finset.range j, (var (pSel n p r i)).eval (GC n p r Uin a)) := hr
  refine ⟨inp_rangeC a hA (by have := nC_ge (n := n) (p := p) (r := r); omega),
    sumF_allIn _ _ (fun i hi => inRW (sel_bdW a hA hi) (by omega)) hr', ?_⟩
  rw [sumF_eval]
  show InRange _ (GC n p r Uin a (KMc n p r) *
    ∑ i ∈ Finset.range (Prm.J n), GC n p r Uin a (pSel n p r i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

theorem mem_blksW {W : ℕ} {e : XE} : ∀ j, e ∈ blksW n p r W j → ∃ i < j, e ∈ blkW n p r W i
  | 0, h => by simp [blksW] at h
  | j + 1, h => by
    simp only [blksW, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := mem_blksW j h
      exact ⟨i, by omega, hm⟩
    · exact ⟨j, by omega, h⟩

/-- **Every entry of the column stage is in range**, and the preconditions hold. -/
theorem allIn_C (hA : AddrP.Adm n p Uin) :
    ∀ y ∈ progC n p r, y.AllIn (WW n p r) (GC n p r Uin a) ∧ y.Pre (GC n p r Uin a) := by
  intro y hy
  unfold progC at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (rfl | rfl) | hy | rfl
  · exact ⟨preN_allIn a, trivial⟩
  · exact ⟨preQ_allIn a hA, trivial⟩
  · obtain ⟨i, hi, hm⟩ := mem_blksW (n := n) (p := p) (r := r) _ hy
    have hi' : i < Prm.J n := hi
    unfold blkW at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl) | hm | rfl
    · exact ⟨vx_allIn a hA hi', trivial⟩
    · exact ⟨rho_allIn a hA hi', trivial⟩
    · obtain ⟨S, T, -, R⟩ := col_setup a hA hi'
      exact S.allIn_pre R y hm
    · exact ⟨sel_allIn a hA hi', trivial⟩
  · exact ⟨fin_allIn a hA, trivial⟩

end Ranges

/-! ### The circuit of the stage -/

section Circuit

variable (n p r : ℕ)

/-- **The circuit of the column stage** (independent of the input matrix). -/
def circC : List Gt := xwcirc (WW n p r) (nC n p r) (xletsProg (nC n p r) (progC n p r))

/-- The output word of variable `u`. -/
def outWC (u : ℕ) : List ℕ :=
  xwout (WW n p r) (nC n p r) (xletsProg (nC n p r) (progC n p r))
    (xletsReg (nC n p r) (progC n p r) u)

variable {n p r} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The circuit of the column stage computes its values**: well formed, every word holds the
value of the run and lies below the end of the circuit, and at most `2 + 32 W_W² · size` gates. -/
theorem stage_circuitC (hA : AddrP.Adm n p Uin) :
    WF (nC n p r * WW n p r) (circC n p r) ∧
      (∀ u < nC n p r + (progC n p r).length,
        Holds (run (inBits (WW n p r) (nC n p r) (GC n p r Uin a)) (nC n p r * WW n p r)
          (circC n p r)) (outWC n p r u) (WW n p r) (GC n p r Uin a u)) ∧
      (∀ u < nC n p r + (progC n p r).length,
        Below (nC n p r * WW n p r + (circC n p r).length) (outWC n p r u)) ∧
      (circC n p r).length ≤ 2 + 32 * WW n p r ^ 2 * xletsSize (progC n p r) := by
  have hW : 1 ≤ WW n p r := by have := WW_ge (n := n) (p := p) (r := r); omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progC_ok n p r) (x := GC n p r Uin a)
    (fun _ _ => rfl) (fun u hu => inp_rangeC a hA hu) (GC_fix a) (allIn_C a hA)
  exact ⟨c1, c2, xletCirc_below hW (progC_ok n p r) (fun u hu => inp_rangeC a hA hu) (GC_fix a)
    (allIn_C a hA), c3⟩

end Circuit

end WireC

end Refined

end LinearQuerySynthesis
