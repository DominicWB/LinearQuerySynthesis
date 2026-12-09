import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ValA
import LinearQuerySynthesis.Consistency.PromiseA2WireColR
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.CampW9j.LayA
import LinearQuerySynthesis.Consistency.PromiseA2WireMainT
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # The ranges and the circuit of the column stage `WireCA` -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireC

section Hyp

variable (n p r : ℕ)

/--
 **The facts of the column-word blocks used by the stage**, at every level `i + 1 ≤ J`: every
entry of the block is in range at the word length `WWA` and meets its precondition, and the two
parity words are at most `2^{8V}` in absolute value.
-/
def ColAOK (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) : Prop :=
  ∀ i < Prm.J n,
    (∀ y ∈ ClA.ColA (cP n p r (WWA n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p) (pq n p r)
        (pρ n p r i) (KMc n p r + 2) (WireC.pW n p r i) (pB n p r i) (oCo n p r i),
        y.AllIn (WWA n p r) (GCA n p r Uin a) ∧ y.Pre (GCA n p r Uin a)) ∧
    ∀ u < 2, (GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) +
      u)).natAbs ≤ 2 ^ (VW n p r * 8)

end Hyp

section Ranges

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem inRWA {x : ℤ} {k : ℕ} (h : x.natAbs ≤ 2 ^ k) (hk : k < WWA n p r - 1) :
    InRange (WWA n p r) x :=
  CfB.inR2 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h) hk

theorem jWA_sq : ((2 ^ OW.jW n : ℕ) : ℤ) * ((2 ^ OW.jW n : ℕ) : ℤ) < 2 ^ (WWA n p r - 1) := by
  have hW := WWA_ge n p r
  have h3 : 2 ^ OW.jW n * 2 ^ OW.jW n < 2 ^ (WWA n p r - 1) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  exact_mod_cast h3

/-- The parity words of the block of level `i + 1`. -/
theorem par_bdW_w (hK : ColAOK n p r Uin a) {i u : ℕ} (hi : i < Prm.J n) (hu : u < 2) :
    (GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) +
      u)).natAbs ≤ 2 ^ (VW n p r * 8) :=
  (hK i hi).2 u hu

/-- The label number is in range. -/
theorem preN_allIn : (preN n p r).AllIn (WWA n p r) (GCA n p r Uin a) := by
  have hW := WWA_ge n p r
  have hV := VW_ge (n := n) (p := p) (r := r)
  exact WireP.fldE_allIn (o := KMc n p r + 5) (K := Prm.K₁ n p) (by omega) fun i hi => by
    rw [GCA_lab a hi]; exact WireT.bit01 _

theorem mem_blksW {W : ℕ} {e : XE} : ∀ j, e ∈ blksW n p r W j → ∃ i < j, e ∈ blkW n p r W i
  | 0, h => by simp [blksW] at h
  | j + 1, h => by
    simp only [blksW, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨i, hi, hm⟩ := mem_blksW j h
      exact ⟨i, by omega, hm⟩
    · exact ⟨j, by omega, h⟩

/-- **The output word**: the validity bit times the sum of the selection words. -/
theorem GCA_finv : GCA n p r Uin a (outCA n p r) =
    GCA n p r Uin a (KMc n p r) * ∑ i ∈ Finset.range (Prm.J n), GCA n p r Uin a (pSel n p r i) := by
  rw [GCA_fin a]
  simp only [finE, WExp.eval, sumF_eval]

/-- **The input words of the stage are in range.** -/
theorem inp_rangeCA_w (hA : AddrP.AdmW n p Uin) {q : ℕ} (hq : q < nC n p r) :
    InRange (WWA n p r) (GCA n p r Uin a q) := by
  rw [GCA_inp a hq]
  exact AddrC.inRange_mono (WireM.G_range_w a hA (srcC_lt hq))
    (by have := WWA_ge n p r; omega)

/-- The register number is in range. -/
theorem preQ_allIn_w (hA : AddrP.AdmW n p Uin) : (preQ n p r).AllIn (WWA n p r) (GCA n p r Uin a) := by
  have hW := WWA_ge n p r
  have hV := VW_ge (n := n) (p := p) (r := r)
  have he : eScW n p r = Prm.qQ n p + K2w n p r + 2 * Prm.K₁ n p := rfl
  have hAW : AW n p r = 2 * eScW n p r + 2 := rfl
  have hO : |GCA n p r Uin a (KMc n p r + 3)| ≤ 2 ^ eScW n p r := by
    rw [GCA_off_w a hA, abs_of_nonneg (by positivity)]
    have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
    have h2 : 2 ^ Prm.qQ n p ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show (OW.offW a : ℕ) ≤ 2 ^ eScW n p r by omega)
  have hN : |GCA n p r Uin a (pN n p r)| ≤ 2 ^ eScW n p r := by
    rw [GCA_N a, abs_of_nonneg (by positivity)]
    have h1 := bitsNat_lt (OW.labW a)
    have h2 : 2 ^ Prm.K₁ n p ≤ 2 ^ eScW n p r := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast (show bitsNat (OW.labW a) ≤ 2 ^ eScW n p r by omega)
  exact (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2 (eScW n p r + 1)))
    (CfB.BV.ad (CfB.BV.vr hO) (CfB.BV.ml (CfB.BV.ct (CfB.abs_pow2
      (Prm.qQ n p + K2w n p r + Prm.K₁ n p))) (CfB.BV.vr hN)))).allIn (by omega)

theorem X_abs_w (hA : AddrP.AdmW n p Uin) : |GCA n p r Uin a (KMc n p r + 4)| ≤ 2 ^ Prm.K₁ n p := by
  rw [GCA_X_w a hA, abs_of_nonneg (by positivity)]
  exact_mod_cast (OW.fieldV_lt a _ _).le

/-- The column bit of a level is in range. -/
theorem vx_allIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (vxE n p r (WWA n p r) i).AllIn (WWA n p r) (GCA n p r Uin a) := by
  have hW := WWA_ge n p r
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hdL := dLL_le (n := n) (p := p) hi
  have hc : |((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ)| ≤ 2 ^ Prm.K₁ n p := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (show AddrC.dL n i + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
  exact (CfB.BV.gz (CfB.BV.sb (CfB.BV.ct hc) (CfB.BV.vr (X_abs_w a hA)))).allIn (by omega)

theorem pv01_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GCA n p r Uin a (pv n p r i) = 0 ∨ GCA n p r Uin a (pv n p r i) = 1 := by
  rw [GCA_vX_w a hA hi]; split_ifs <;> simp

/-- The padded index of a level is in range. -/
theorem rho_allIn_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (rhoE n p r i).AllIn (WWA n p r) (GCA n p r Uin a) := by
  have hW := WWA_ge n p r
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hv : |GCA n p r Uin a (pv n p r i)| ≤ 2 ^ Prm.K₁ n p := by
    have h1 : (1 : ℤ) ≤ 2 ^ Prm.K₁ n p := one_le_pow₀ (by norm_num)
    rcases pv01_w a hA hi with h | h
    · rw [h, abs_zero]; exact le_trans zero_le_one h1
    · rw [h, abs_one]; exact h1
  exact (CfB.BV.ml (CfB.BV.vr hv) (CfB.BV.vr (X_abs_w a hA))).allIn (by omega)

/-- The selected parity of the block of level `i + 1` is at most `2^{8V + 2}`. -/
theorem sum_bd_w (hK : ColAOK n p r Uin a) {i : ℕ} (hi : i < Prm.J n) (c₀ c₄ c₁ c₅ : Prop)
    [Decidable c₀] [Decidable c₄] [Decidable c₁] [Decidable c₅] :
    (((if c₀ then (1 : ℤ) else 0) + (if c₄ then 1 else 0)) *
        GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i)) +
      ((if c₁ then (1 : ℤ) else 0) + (if c₅ then 1 else 0)) *
        GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) +
          1)).natAbs ≤ 2 ^ (VW n p r * 8 + 2) := by
  have h0 := par_bdW_w a hK hi (u := 0) (by norm_num)
  have h1 := par_bdW_w a hK hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  refine (Int.natAbs_add_le _ _).trans ?_
  refine (Nat.add_le_add (mb _ _ _ (i02 _ _) h0) (mb _ _ _ (i02 _ _) h1)).trans ?_
  rw [pow_succ 2 (VW n p r * 8 + 1)]; omega

/-- **The selection word of level `i + 1`**: the depth indicator, the column bit, and the two
parity words of the block selected by the kind. -/
theorem GCA_selv_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GCA n p r Uin a (pSel n p r i) =
      (if (OW.depthW a : ℤ) = ((i + 1 : ℕ) : ℤ) then 1 else 0) * GCA n p r Uin a (pv n p r i) *
        (((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 4 then 1 else 0)) *
            GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i)) +
          ((if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 5 then 1 else 0)) *
            GCA n p r Uin a
              (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) + 1)) := by
  have hW := WWA_ge n p r
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GCA_depth_w a hA
  have hκ := GCA_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GCA n p r Uin a (KMc n p r + 1) := by rw [hl]; positivity
  have hd1 : GCA n p r Uin a (KMc n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GCA n p r Uin a (KMc n p r + 2) := by rw [hκ]; positivity
  have hk1 : GCA n p r Uin a (KMc n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WWA n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WWA n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, -⟩ := AddrC.eqE_vc (W := WWA n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1 (by positivity)
    (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd (jWA_sq (n := n) (p := p) (r := r))
  obtain ⟨e0, -⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 0) hk0 hk1 le_rfl (by norm_num)
    (by norm_num) h8
  obtain ⟨e4, -⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 4) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e1', -⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 1) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e5, -⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 5) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  rw [(GCA_blkParts (Uin := Uin) a hi).2.2.2]
  simp only [selE, kd1, kd2, WExp.eval]
  rw [e1, e0, e4, e1', e5, hl, hκ]

/-- The selection word of level `i + 1` is at most `2^{8V + 2}`. -/
theorem sel_bdW_w (hA : AddrP.AdmW n p Uin) (hK : ColAOK n p r Uin a) {i : ℕ} (hi : i < Prm.J n) :
    (GCA n p r Uin a (pSel n p r i)).natAbs ≤ 2 ^ (VW n p r * 8 + 2) := by
  have hs := sum_bd_w a hK hi (((OW.kindW a : ℕ) : ℤ) = 0) (((OW.kindW a : ℕ) : ℤ) = 4)
    (((OW.kindW a : ℕ) : ℤ) = 1) (((OW.kindW a : ℕ) : ℤ) = 5)
  have hv : (GCA n p r Uin a (pv n p r i)).natAbs ≤ 1 := by
    rcases pv01_w a hA hi with h | h <;> rw [h] <;> simp
  rw [GCA_selv_w a hA hi, Int.natAbs_mul, Int.natAbs_mul]
  calc _ ≤ 1 * 1 * 2 ^ (VW n p r * 8 + 2) := Nat.mul_le_mul (Nat.mul_le_mul (i01 _) hv) hs
    _ = 2 ^ (VW n p r * 8 + 2) := by ring

set_option maxHeartbeats 2000000 in
/-- **The selection word of level `i + 1` is in range.** -/
theorem sel_allIn_w (hA : AddrP.AdmW n p Uin) (hK : ColAOK n p r Uin a) {i : ℕ} (hi : i < Prm.J n) :
    (selE n p r (WWA n p r) i).AllIn (WWA n p r) (GCA n p r Uin a) := by
  have hW := WWA_ge n p r
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hd : OW.depthW a < 2 ^ OW.jW n := OW.fieldV_lt a _ _
  have hJ := WireP.J_lt_jW (n := n)
  have hk8 : (OW.kindW a : ℕ) < 8 := (OW.kindW a).2
  have hl := GCA_depth_w a hA
  have hκ := GCA_kind_w a hA
  have hXd : (1 : ℤ) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  have hd0 : 0 ≤ GCA n p r Uin a (KMc n p r + 1) := by rw [hl]; positivity
  have hd1 : GCA n p r Uin a (KMc n p r + 1) ≤ ((2 ^ OW.jW n : ℕ) : ℤ) := by
    rw [hl]; exact_mod_cast hd.le
  have hk0 : 0 ≤ GCA n p r Uin a (KMc n p r + 2) := by rw [hκ]; positivity
  have hk1 : GCA n p r Uin a (KMc n p r + 2) ≤ ((8 : ℕ) : ℤ) := by
    rw [hκ]; exact_mod_cast hk8.le
  have h8 : ((8 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) < 2 ^ (WWA n p r - 1) := by
    have h : (2 : ℤ) ^ 7 ≤ 2 ^ (WWA n p r - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    push_cast; linarith
  obtain ⟨e1, a1⟩ := AddrC.eqE_vc (W := WWA n p r) (c := ((i + 1 : ℕ) : ℤ)) hd0 hd1
    (by positivity) (by exact_mod_cast (show i + 1 ≤ 2 ^ OW.jW n by omega)) hXd
    (jWA_sq (n := n) (p := p) (r := r))
  obtain ⟨e0, a0⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 0) hk0 hk1 le_rfl (by norm_num)
    (by norm_num) h8
  obtain ⟨e4, a4⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 4) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e1', a1'⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 1) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  obtain ⟨e5, a5⟩ := AddrC.eqE_vc (W := WWA n p r) (c := 5) hk0 hk1 (by norm_num) (by norm_num)
    (by norm_num) h8
  have h0 := par_bdW_w a hK hi (u := 0) (by norm_num)
  have h1 := par_bdW_w a hK hi (u := 1) (by norm_num)
  rw [Nat.add_zero] at h0
  have hv : (GCA n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
    rcases pv01_w a hA hi with h | h <;> rw [h] <;> simp
  have rr : ∀ (x : ℤ) (k : ℕ), x.natAbs ≤ 2 ^ k → k ≤ VW n p r * 8 + 3 → InRange (WWA n p r) x :=
    fun x k hx hk => inRWA hx (by omega)
  have hs := sum_bd_w a hK hi (GCA n p r Uin a (KMc n p r + 2) = 0)
    (GCA n p r Uin a (KMc n p r + 2) = 4) (GCA n p r Uin a (KMc n p r + 2) = 1)
    (GCA n p r Uin a (KMc n p r + 2) = 5)
  have hev : ((if GCA n p r Uin a (KMc n p r + 1) = ((i + 1 : ℕ) : ℤ) then (1 : ℤ) else 0) *
      GCA n p r Uin a (pv n p r i)).natAbs ≤ 2 ^ 0 := by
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
theorem fin_allIn_w (hA : AddrP.AdmW n p Uin) (hK : ColAOK n p r Uin a) : (finE n p r).AllIn (WWA n p r) (GCA n p r Uin a) := by
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hWg := WWA_ge n p r
  have hJp : Prm.J n < 2 ^ Prm.J n := Nat.lt_two_pow_self
  have hval : GCA n p r Uin a (KMc n p r) = 0 ∨ GCA n p r Uin a (KMc n p r) = 1 := by
    rw [GCA_valid_w a hA]; split_ifs <;> simp
  have hs : ∀ j ≤ Prm.J n, (∑ i ∈ Finset.range j, GCA n p r Uin a (pSel n p r i)).natAbs ≤
      j * 2 ^ (VW n p r * 8 + 2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      refine (Int.natAbs_add_le _ _).trans ?_
      have := ih (by omega)
      have := sel_bdW_w a hA hK (i := j) (by omega)
      rw [Nat.succ_mul]; omega
  have hJb : Prm.J n * 2 ^ (VW n p r * 8 + 2) ≤ 2 ^ (Prm.J n + (VW n p r * 8 + 2)) := by
    have := Nat.mul_le_mul_right (2 ^ (VW n p r * 8 + 2)) hJp.le
    rwa [← pow_add] at this
  have hr : ∀ j ≤ Prm.J n,
      InRange (WWA n p r) (∑ i ∈ Finset.range j, GCA n p r Uin a (pSel n p r i)) :=
    fun j hj => inRWA ((hs j hj).trans ((Nat.mul_le_mul_right _ hj).trans hJb)) (by omega)
  have hr' : ∀ j ≤ Prm.J n, InRange (WWA n p r)
      (∑ i ∈ Finset.range j, (var (pSel n p r i)).eval (GCA n p r Uin a)) := hr
  refine ⟨inp_rangeCA_w a hA (by have := nC_ge (n := n) (p := p) (r := r); omega),
    sumF_allIn _ _ (fun i hi => inRWA (sel_bdW_w a hA hK hi) (by omega)) hr', ?_⟩
  rw [sumF_eval]
  show InRange _ (GCA n p r Uin a (KMc n p r) *
    ∑ i ∈ Finset.range (Prm.J n), GCA n p r Uin a (pSel n p r i))
  rcases hval with h0 | h1
  · rw [h0, zero_mul]; exact inRange_zero
  · rw [h1, one_mul]; exact hr _ le_rfl

/-- **Every entry of the column stage is in range**, and the preconditions hold. -/
theorem allIn_CA_w (hA : AddrP.AdmW n p Uin) (hK : ColAOK n p r Uin a) :
    ∀ y ∈ progCA n p r, y.AllIn (WWA n p r) (GCA n p r Uin a) ∧ y.Pre (GCA n p r Uin a) := by
  intro y hy
  unfold progCA at hy
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with (rfl | rfl) | hy | rfl
  · exact ⟨preN_allIn a, trivial⟩
  · exact ⟨preQ_allIn_w a hA, trivial⟩
  · obtain ⟨i, hi, hm⟩ := mem_blksW (n := n) (p := p) (r := r) _ hy
    have hi' : i < Prm.J n := hi
    unfold blkW at hm
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with (rfl | rfl) | hm | rfl
    · exact ⟨vx_allIn_w a hA hi', trivial⟩
    · exact ⟨rho_allIn_w a hA hi', trivial⟩
    · exact (hK i hi').1 y hm
    · exact ⟨sel_allIn_w a hA hK hi', trivial⟩
  · exact ⟨fin_allIn_w a hA hK, trivial⟩


end Ranges

section Circuit

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The circuit of the column stage computes its values**: well formed, every word holds the
value of the run and lies below the end of the circuit, and at most `2 + 32 W_W² · size` gates. -/
theorem stage_circuitCA_w (hA : AddrP.AdmW n p Uin) (hK : ColAOK n p r Uin a) :
    WF (nC n p r * WWA n p r) (circCA n p r) ∧
      (∀ u < nC n p r + (progCA n p r).length,
        Holds (run (inBits (WWA n p r) (nC n p r) (GCA n p r Uin a)) (nC n p r * WWA n p r)
          (circCA n p r)) (outWCA n p r u) (WWA n p r) (GCA n p r Uin a u)) ∧
      (∀ u < nC n p r + (progCA n p r).length,
        Below (nC n p r * WWA n p r + (circCA n p r).length) (outWCA n p r u)) ∧
      (circCA n p r).length ≤ 2 + 32 * WWA n p r ^ 2 * xletsSize (progCA n p r) := by
  have hW : 1 ≤ WWA n p r := by have := WWA_ge n p r; omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW (progCA_ok n p r) (x := GCA n p r Uin a)
    (fun _ _ => rfl) (fun u hu => inp_rangeCA_w a hA hu) (GCA_fix a) (allIn_CA_w a hA hK)
  exact ⟨c1, c2, xletCirc_below hW (progCA_ok n p r) (fun u hu => inp_rangeCA_w a hA hu) (GCA_fix a)
    (allIn_CA_w a hA hK), c3⟩

end Circuit

end WireCA

end Refined

end LinearQuerySynthesis
