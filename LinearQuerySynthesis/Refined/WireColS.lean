/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WireColV

set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage on wire addresses: the blocks along an address

* `GC_N`, `GC_q`: the label number and the register number, `qW_fields`: its fields;
* `GC_blk`, `GC_vX`, `GC_rho`, `GC_colFix`, `GC_sel`, `GC_fin`: the values of the blocks;
* `GC_vX`, `GC_ρ`: the column bit and the padded index of a level;
* `GC_w`, `GC_b`: the matrix words and the bits of the phase exponents of a level;
* `lvl_facts`: the permuted matrix of a level has dyadic entries at the scale of the level, norm at
  most `17/16` and lower-right block of norm at most `9/16`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GC_parts : XIsFix [XE.e (preN n p r), XE.e (preQ n p r)] (GC n p r Uin a) (nC n p r) ∧
    XIsFix (blksW n p r (WW n p r) (Prm.J n)) (GC n p r Uin a) (nC n p r + 2) ∧
    GC n p r Uin a (outC n p r) = (finE n p r).eval (GC n p r Uin a) := by
  have h := GC_fix (Uin := Uin) a
  have hlen := blksW_length n p r (WW n p r) (Prm.J n)
  unfold progC at h
  generalize blksW n p r (WW n p r) (Prm.J n) = B at h hlen ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  refine ⟨h1, h3, ?_⟩
  have := h4 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [show nC n p r + [XE.e (preN n p r), XE.e (preQ n p r)].length + B.length = outC n p r by
    rw [show [XE.e (preN n p r), XE.e (preQ n p r)].length = 2 from rfl, hlen]] at this
  exact this

theorem GC_preN : GC n p r Uin a (pN n p r) = (preN n p r).eval (GC n p r Uin a) := by
  have := (GC_parts (Uin := Uin) a).1 0 (by simp)
  simpa [XE.eval] using this

theorem GC_preQ : GC n p r Uin a (pq n p r) = (preQ n p r).eval (GC n p r Uin a) := by
  have := (GC_parts (Uin := Uin) a).1 1 (by simp)
  simpa [XE.eval] using this

theorem GC_fin : GC n p r Uin a (outC n p r) = (finE n p r).eval (GC n p r Uin a) :=
  (GC_parts (Uin := Uin) a).2.2

theorem blksW_fix {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, XIsFix (blksW n p r W j) G (nC n p r + 2) → ∀ i < j, XIsFix (blkW n p r W i) G (oc n p r i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksW] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksW_fix j (xIsFix_append.1 h).1 i hi'
    · have := (xIsFix_append.1 h).2
      rwa [blksW_length] at this

theorem GC_blk {i : ℕ} (hi : i < Prm.J n) :
    XIsFix (blkW n p r (WW n p r) i) (GC n p r Uin a) (oc n p r i) :=
  blksW_fix (Prm.J n) (GC_parts (Uin := Uin) a).2.1 i hi

/-- The parts of the block of level `i + 1`: the column bit, the padded index, the column-word
block and the selection word. -/
theorem GC_blkParts {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pv n p r i) = (vxE n p r (WW n p r) i).eval (GC n p r Uin a) ∧
    GC n p r Uin a (pρ n p r i) = (rhoE n p r i).eval (GC n p r Uin a) ∧
    XIsFix (ClW.ColW (cP n p r (WW n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
      (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
      (pB n p r i) (oCo n p r i)) (GC n p r Uin a) (oCo n p r i) ∧
    GC n p r Uin a (pSel n p r i) = (selE n p r (WW n p r) i).eval (GC n p r Uin a) := by
  have h := GC_blk (Uin := Uin) a hi
  have hlen := ClW.ColW_length (cP n p r (WW n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i)
  rw [nCW_eq] at hlen
  unfold blkW at h
  generalize ClW.ColW (cP n p r (WW n p r) i) (Prm.qQ n p) r (Prm.bB n p) (Prm.Kh n p)
    (WireT.wrR n p r) (WireT.wiR n p r) (pq n p r) (pρ n p r i) (KMc n p r + 2) (pW n p r i)
    (pB n p r i) (oCo n p r i) = B at h hlen ⊢
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  obtain ⟨h3, h4⟩ := xIsFix_append.1 h2
  have e2 : oc n p r i + [XE.e (vxE n p r (WW n p r) i), XE.e (rhoE n p r i)].length =
      oCo n p r i := rfl
  rw [e2] at h3 h4
  refine ⟨?_, ?_, h3, ?_⟩
  · have := h1 0 (by simp); simpa [XE.eval] using this
  · have := h1 1 (by simp); simpa [XE.eval] using this
  · have := h4 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero, hlen] at this
    exact this

/-! ### The register number -/

/-- The register number of the blocks: offset `t` and the little-endian value `N` of the label
word, as `2^{e_S + 1} (t + 2^{q + K₂ + K₁} N)`. -/
noncomputable abbrev qW : ℕ :=
  2 ^ (eScW n p r + 1) * ((OW.offW a : ℕ) +
    2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) * bitsNat (OW.labW a))

theorem GC_N : GC n p r Uin a (pN n p r) = (bitsNat (OW.labW a) : ℤ) := by
  rw [GC_preN a, preN, sumF_eval, bitsNat_eq_sum, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (WExp.mul (cst (2 ^ i)) (var (KMc n p r + 5 + i))).eval
      (GC n p r Uin a)) (Prm.K₁ n p)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [WExp.eval]
  rw [GC_lab a i.2]
  push_cast; ring

theorem GC_q (hA : AddrP.Adm n p Uin) : GC n p r Uin a (pq n p r) = (qW a : ℤ) := by
  rw [GC_preQ a, preQ]
  simp only [WExp.eval]
  rw [GC_off a hA, GC_N a, qW]
  push_cast; ring

theorem scr_lt : ((OW.offW a : ℕ) : ℕ) +
    2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) * bitsNat (OW.labW a) < 2 ^ eScW n p r := by
  have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
  have h2 := bitsNat_lt (OW.labW a)
  have hq : 2 ^ Prm.qQ n p ≤ 2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ eScW n p r = 2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) * 2 ^ Prm.K₁ n p := by
    rw [← pow_add]; unfold eScW; congr 1; ring
  rw [e]
  have : bitsNat (OW.labW a) + 1 ≤ 2 ^ Prm.K₁ n p := h2
  have h3 := Nat.mul_le_mul_left (2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p)) this
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

/-- **The fields of the register number** read by the blocks. -/
theorem qW_fields (W i : ℕ) :
    (cP n p r W i).tN (qW a) = (OW.offW a : ℕ) ∧ (cP n p r W i).NN (qW a) = bitsNat (OW.labW a) := by
  have hs := scr_lt a
  have h1 : (OW.offW a : ℕ) < 2 ^ Prm.qQ n p := (OW.offW a).2
  have hsc : (cP n p r W i).scN (qW a) = (OW.offW a : ℕ) +
      2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) * bitsNat (OW.labW a) := by
    show 2 ^ (eScW n p r + 1) * _ / 2 ^ (eScW n p r + 1) % 2 ^ eScW n p r = _
    rw [Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt hs]
  have hpow : 2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) =
      2 ^ Prm.qQ n p * 2 ^ (K2w n p r + Prm.K₁ n p) := by
    rw [← pow_add]; congr 1; ring
  constructor
  · show (cP n p r W i).scN (qW a) % 2 ^ Prm.qQ n p = _
    rw [hsc, hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · show (cP n p r W i).scN (qW a) / 2 ^ (Prm.qQ n p + K2w n p r + Prm.K₁ n p) = _
    rw [hsc, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
      zero_add]

theorem qW_lt : qW a < 2 ^ AW n p r := by
  have hs := scr_lt a
  have e : 2 ^ AW n p r = 2 ^ (eScW n p r + 1) * 2 ^ (eScW n p r + 1) := by
    rw [← pow_add]; unfold AW; congr 1; ring
  rw [e]
  unfold qW
  have : 2 ^ eScW n p r ≤ 2 ^ (eScW n p r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs this) (by positivity)

/-! ### The column bit and the padded index of a level -/

/-- The column number of the address. -/
abbrev Xv : ℕ := OW.fieldV a (OW.pX n p r) (Prm.K₁ n p)

/-- The padded index read by the block of level `i + 1`: the column number when it is an index of
the level, else `0`. -/
def Xc (i : ℕ) : ℕ := if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then Xv a else 0

theorem dLL_le {i : ℕ} (hi : i < Prm.J n) : AddrC.dL n i + Prm.L n p ≤ 2 ^ Prm.K₁ n p := by
  have h := Prm.ok n p
  have h1 := h.hDmax (i + 1) (by omega)
  have hK := h.hK
  have e : AddrC.dL n i = dimR (Prm.d₀ n) (Prm.s n) (i + 1) := rfl
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h3 : 2 * (Prm.L n p + 1) * 2 ^ n ≥ Prm.L n p + 2 ^ n := by nlinarith
  omega

theorem WW_ge : PrmB.Wh n p + 20 * VW n p r + 2 * Prm.J n + 4 * OW.jW n + 64 ≤ WW n p r := by
  unfold WW; omega

theorem VW_ge : AW n p r + Prm.qQ n p + eScW n p r + 2 * Prm.K₁ n p + 10 ≤ VW n p r := by
  unfold VW; omega

/-- `v_X = [X ≤ d + L - 1]` at level `i + 1`. -/
theorem GC_vX (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pv n p r i) = if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then 1 else 0 := by
  rw [(GC_blkParts a hi).1, vxE]
  have hX : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hdL := dLL_le (n := n) (p := p) hi
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hev : (sub (cst ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMc n p r + 4))).eval
      (GC n p r Uin a) = ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) - Xv a := by
    simp only [WExp.eval, GC_X a hA]
  have hR : InRange (WW n p r) ((sub (cst ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ))
      (var (KMc n p r + 4))).eval (GC n p r Uin a)) := by
    rw [hev]
    refine CfB.inR2 (K := Prm.K₁ n p) ?_ (by omega)
    have h1 : (Xv a : ℤ) < 2 ^ Prm.K₁ n p := by exact_mod_cast hX
    have h2 : ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) ≤ 2 ^ Prm.K₁ n p := by
      exact_mod_cast (show AddrC.dL n i + Prm.L n p - 1 ≤ 2 ^ Prm.K₁ n p by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℤ) (Xv a),
      Nat.cast_nonneg (α := ℤ) (AddrC.dL n i + Prm.L n p - 1)]
  by_cases hc : Xv a ≤ AddrC.dL n i + Prm.L n p - 1
  · rw [ite_eq_left hc]
    have : (Xv a : ℤ) ≤ ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) := by exact_mod_cast hc
    exact AngC.geZ_one hR (by rw [hev]; linarith)
  · rw [ite_eq_right hc]
    have : ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) < Xv a := by exact_mod_cast (not_le.1 hc)
    exact AngC.geZ_zero hR (by rw [hev]; linarith)

/-- The padded index of level `i + 1`. -/
theorem GC_ρ (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pρ n p r i) = (Xc a i : ℤ) := by
  rw [(GC_blkParts a hi).2.1, rhoE]
  simp only [WExp.eval]
  rw [GC_vX a hA hi, GC_X a hA, Xc]
  split_ifs <;> simp

theorem Xc_lt {i : ℕ} : Xc a i < AddrC.dL n i + Prm.L n p ∨ (Xc a i = 0) := by
  unfold Xc; split_ifs <;> omega

/-! ### The matrix words and the phase bits of a level -/

/-- **The matrix words of level `i + 1`**: the numerators of the permuted matrix, real and
imaginary parts interleaved. -/
theorem GC_w (hA : AddrP.Adm n p Uin) {i x y q : ℕ} (hi : i < Prm.J n) (hx : x < AddrC.dL n i)
    (hy : y < AddrC.dL n i) (hq : q < 2) :
    GC n p r Uin a (pW n p r i + (2 * (x * AddrC.dL n i + y) + q)) =
      if q = 0 then StageC.vrOf (PrmB.eS n p (i + 1)) (WpL n p r Uin a i) x y
      else StageC.viOf (PrmB.eS n p (i + 1)) (WpL n p r Uin a i) x y := by
  have h1 := CholC.lt_block hx hy
  have hr : 2 * (x * AddrC.dL n i + y) + q < nWL n i := by unfold nWL AddrC.nWL; omega
  rw [show pW n p r i + (2 * (x * AddrC.dL n i + y) + q) =
      iB n p r i + (2 * (x * AddrC.dL n i + y) + q) from rfl,
    GC_lvl a hi (by unfold nB; omega), srcL, ite_eq_left hr]
  have hm : (2 * (x * AddrC.dL n i + y) + q) % 2 = q := by omega
  have hd : (2 * (x * AddrC.dL n i + y) + q) / 2 = x * AddrC.dL n i + y := by omega
  rw [hm, hd]
  obtain ⟨g1, g2⟩ := G_mat a hA hi hx hy
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, g1]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), g2]

/-- **The bits of the phase exponents of level `i + 1`.** -/
theorem GC_b (hA : AddrP.Adm n p Uin) {i j b : ℕ} (hi : i < Prm.J n) (hj : j < AddrC.sL n i)
    (hb : b < AddrC.eK n p) :
    GC n p r Uin a (pB n p r i + (j * AddrC.eK n p + b)) = ((czL n p r a i j / 2 ^ b % 2 : ℕ) : ℤ) := by
  have h1 := CholC.lt_block hj hb
  have hd := CholC.div_mod_block (j := j) hb
  rw [show pB n p r i + (j * AddrC.eK n p + b) = iB n p r i + (nWL n i + (j * AddrC.eK n p + b))
      by unfold pB; omega, GC_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega),
    show nWL n i + (j * AddrC.eK n p + b) - nWL n i = j * AddrC.eK n p + b by omega, hd.1, hd.2]
  exact G_bit a hA hi hj hb

/-! ### The matrix of a level -/

/-- **The permuted matrix of level `i + 1`** has dyadic entries at the scale of the level, norm at
most `17/16` and lower-right block of norm at most `9/16`. -/
theorem lvl_facts (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (WpL n p r Uin a i x y)) ∧
      ‖cm (WpL n p r Uin a i)‖ ≤ 17 / 16 ∧ ‖blkD (cm (WpL n p r Uin a i))‖ ≤ 9 / 16 := by
  have h := Prm.ok n p
  obtain ⟨hden, Uc, hUc, hUe⟩ := WireT.Mh_inv a hA (l := i + 1) (by omega)
  obtain ⟨h256, hsdef⟩ := h.hstep i hi
  have hdim : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
    rfl
  rw [hdim] at h256 hsdef
  have hs1 : 1 ≤ Prm.s n (i + 1) := by omega
  set e' : Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1)) ≃
    Fin (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) := finSumFinEquiv with he'
  set V' := VL n p r Uin a i with hV'
  have hden' : ∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (V' x y) := fun x y => hden _ _
  set Uc' := Uc.submatrix e' e' with hUc'
  have hUc'u : Uc' ∈ Matrix.unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
  have hUe' : ‖cm V' - Uc'‖ ≤ Prm.τ₀ n p * (1 / 17) ^ (i + 1) := by
    have e1 : cm V' - Uc' = (cm (WireP.Mh n p r Uin a (i + 1)) - Uc).submatrix e' e' := by
      ext x y; rfl
    rw [e1]
    exact (norm_submatrix_le _ e'.injective e'.injective).trans hUe
  have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hτ0 : 0 ≤ Prm.τ₀ n p := by
    rw [show Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p from rfl]; positivity
  have he1 : Prm.τ₀ n p * (1 / 17) ^ (i + 1) ≤ 1 / 16 := by nlinarith [h.hτ1]
  have hU1 : ‖Uc'‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc'u
  have hD0 : ‖blkD (permMat (onePassPerm V')⁻¹ * Uc')‖ ≤ 1 / 2 :=
    (onePassPerm_spec V' h256 hsdef hU1 hUe' he1).le
  have N := StageC.norms_of_step V' (onePassPerm V') hUc'u hUe' he1 hD0 hs1 (AddrC.KcL n i) 0
    (OW.zAt a (i + 1))
  exact ⟨fun x y => hden' _ y, N.hV, N.hD⟩

end Blocks

end WireC

end Refined

end LinearQuerySynthesis
