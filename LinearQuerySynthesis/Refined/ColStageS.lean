/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColStageV

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage of the raw-address circuit: the blocks along an address

* `GC_blk`, `GC_pre`, `GC_colFix`, `GC_sel`, `GC_fin`: the values of the blocks;
* `GC_bits`, `GC_NN`, `GC_q`: the bits of the label word, its value and the register number;
* `GC_w`, `GC_b`: the matrix words and the bits of the phase exponents of a level;
* `lvl_facts`: the permuted matrix of a level has dyadic entries at the scale of the level, norm at
  most `17/16` and lower-right block of norm at most `9/16`;
* `εL_facts`: the phase error and the rounding of the column records are within budget.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Blocks

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem GC_progW : IsFix (progW n p (WC n p)) (GC n p Uin a) (nC n p) :=
  AddrT.xIsFix_map_e.1 (GC_fix a)

theorem blksW_fix {W : ℕ} {G : ℕ → ℤ} :
    ∀ j, IsFix (blksW n p W j) G (nC n p) → ∀ i < j, IsFix (blkW n p W i) G (oc n p i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksW] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksW_fix j h.left i hi'
    · have := h.right
      rwa [blksW_length] at this

theorem GC_blk {i : ℕ} (hi : i < Prm.J n) :
    IsFix (blkW n p (WC n p) i) (GC n p Uin a) (oc n p i) := by
  have h := (GC_progW (Uin := Uin) a).left
  exact blksW_fix (Prm.J n) h i hi

theorem GC_pre {i u : ℕ} (hi : i < Prm.J n) (hu : u < Prm.K₁ n p + 2) :
    GC n p Uin a (oc n p i + u) = (preC n p i u).eval (GC n p Uin a) :=
  (GC_blk (Uin := Uin) a hi).left.ofFn ⟨u, hu⟩

theorem GC_colFix {i : ℕ} (hi : i < Prm.J n) :
    IsFix ((cP n p (WC n p) i).Col (pq n p i) (iB n p i) (KMc n p + 2) (pW n p i) (pB n p i)
      (oCo n p i)) (GC n p Uin a) (oCo n p i) := by
  have h := (GC_blk (Uin := Uin) a hi).right
  rw [List.length_ofFn] at h
  have := h.left
  rwa [show oc n p i + (Prm.K₁ n p + 2) = oCo n p i by unfold oCo; omega] at this

theorem GC_sel {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (pSel n p i) = (selE n p (WC n p) i).eval (GC n p Uin a) := by
  have h := (GC_blk (Uin := Uin) a hi).right.right
  rw [List.length_ofFn, ClC.CPar.Col_length] at h
  have := h 0 (by simp)
  simp only [List.getElem_singleton, Nat.add_zero] at this
  rw [show pSel n p i = oc n p i + (Prm.K₁ n p + 2) + (cP n p (WC n p) i).nCol by
    rw [nCol_eq]; unfold pSel oCo; omega, this]

theorem GC_fin : GC n p Uin a (outC n p) = (finE n p).eval (GC n p Uin a) := by
  have h := (GC_progW (Uin := Uin) a).right
  rw [blksW_length] at h
  have := h 0 (by simp)
  simp only [List.getElem_singleton, Nat.add_zero] at this
  exact this

/-! ### The register number of a level -/

/-- The register number of the block of level `i + 1`: offset `t` and the little-endian value `N`
of the label word, as `2^{e_S + 1} (t + 2^{q + K₂ + K₁} N)`. -/
noncomputable abbrev qL (i : ℕ) : ℕ :=
  2 ^ (eScC n p + 1) * (((yE n p a i).2.1.2.2.2.1 : ℕ) +
    2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * bitsNat (yE n p a i).2.1.2.2.1.1)

/-- The label `ρ` of the encoder register of level `i + 1`. -/
noncomputable abbrev ρL (i : ℕ) : ℕ := ((Enum.equiv (yE n p a i).1 : Fin _) : ℕ)

theorem GC_bits (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < Prm.K₁ n p) :
    GC n p Uin a (oc n p i + u) =
      (((Enum.equiv (yE n p a i).2.1.2.2.1.1 : Fin _) : ℕ) : ℤ) / 2 ^ (Prm.K₁ n p - 1 - u) % 2 := by
  rw [GC_pre a hi (by omega), preC, ite_eq_left hu, AddrT.bitE_eval]
  simp only [WExp.eval]
  rw [GC_lab a hA hi]

theorem GC_NN (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (oc n p i + Prm.K₁ n p) = (bitsNat (yE n p a i).2.1.2.2.1.1 : ℤ) := by
  rw [GC_pre a hi (by omega), preC, ite_eq_right (lt_irrefl _), ite_eq_left rfl, sumF_eval,
    AddrT.bitsNat_of_index]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [WExp.eval]
  rw [GC_bits a hA hi (Finset.mem_range.1 hb)]

theorem GC_q (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (pq n p i) = (qL a i : ℤ) := by
  show GC n p Uin a (oc n p i + (Prm.K₁ n p + 1)) = _
  rw [GC_pre a hi (by omega), preC, ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [WExp.eval]
  rw [GC_off a hA hi, GC_NN a hA hi, qL]
  push_cast; ring

theorem off_lt (i : ℕ) : ((yE n p a i).2.1.2.2.2.1 : ℕ) < 2 ^ Prm.qQ n p :=
  (yE n p a i).2.1.2.2.2.1.2

theorem scr_lt (i : ℕ) : ((yE n p a i).2.1.2.2.2.1 : ℕ) +
    2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * bitsNat (yE n p a i).2.1.2.2.1.1 <
      2 ^ eScC n p := by
  have h1 := off_lt a i
  have h2 := bitsNat_lt (yE n p a i).2.1.2.2.1.1
  have hq : 2 ^ Prm.qQ n p ≤ 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have e : 2 ^ eScC n p = 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * 2 ^ Prm.K₁ n p := by
    rw [← pow_add]; unfold eScC; congr 1; ring
  rw [e]
  have : bitsNat (yE n p a i).2.1.2.2.1.1 + 1 ≤ 2 ^ Prm.K₁ n p := h2
  have h3 := Nat.mul_le_mul_left (2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p)) this
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

/-- **The fields of the register number** read by the block. -/
theorem qL_fields (i : ℕ) :
    (cP n p 0 i).tN (qL a i) = ((yE n p a i).2.1.2.2.2.1 : ℕ) ∧
      (cP n p 0 i).NN (qL a i) = bitsNat (yE n p a i).2.1.2.2.1.1 := by
  have hs := scr_lt a i
  have h1 := off_lt a i
  have hsc : (cP n p 0 i).scN (qL a i) = ((yE n p a i).2.1.2.2.2.1 : ℕ) +
      2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) * bitsNat (yE n p a i).2.1.2.2.1.1 := by
    show 2 ^ (eScC n p + 1) * _ / 2 ^ (eScC n p + 1) % 2 ^ eScC n p = _
    rw [Nat.mul_div_cancel_left _ (by positivity), Nat.mod_eq_of_lt hs]
  have hpow : 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) =
      2 ^ Prm.qQ n p * 2 ^ (Prm.K₂ n p + Prm.K₁ n p) := by
    rw [← pow_add]; congr 1; ring
  constructor
  · show (cP n p 0 i).scN (qL a i) % 2 ^ Prm.qQ n p = _
    rw [hsc, hpow, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  · show (cP n p 0 i).scN (qL a i) / 2 ^ (Prm.qQ n p + Prm.K₂ n p + Prm.K₁ n p) = _
    rw [hsc, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by omega))),
      zero_add]

theorem qL_lt (i : ℕ) : qL a i < 2 ^ AC n p := by
  have hs := scr_lt a i
  have e : 2 ^ AC n p = 2 ^ (eScC n p + 1) * 2 ^ (eScC n p + 1) := by
    rw [← pow_add]; unfold AC; congr 1; ring
  rw [e]
  unfold qL
  have : 2 ^ eScC n p ≤ 2 ^ (eScC n p + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hs this) (by positivity)

/-! ### The matrix words and the phase bits of a level -/

/-- **The matrix words of level `i + 1`**: the numerators of the permuted matrix, real and
imaginary parts interleaved. -/
theorem GC_w (hA : AddrP.Adm n p Uin) {i x y q : ℕ} (hi : i < Prm.J n) (hx : x < dL n i)
    (hy : y < dL n i) (hq : q < 2) :
    GC n p Uin a (pW n p i + (2 * (x * dL n i + y) + q)) =
      if q = 0 then StageC.vrOf (PrmB.eS n p (i + 1)) (WpL n p Uin a i) x y
      else StageC.viOf (PrmB.eS n p (i + 1)) (WpL n p Uin a i) x y := by
  have h1 := CholC.lt_block hx hy
  have hr : 3 + (2 * (x * dL n i + y) + q) < 3 + nWL n i := by unfold nWL; omega
  rw [show pW n p i + (2 * (x * dL n i + y) + q) = iB n p i + (3 + (2 * (x * dL n i + y) + q)) by
      unfold pW; omega, GC_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr,
    show 3 + (2 * (x * dL n i + y) + q) - 3 = 2 * (x * dL n i + y) + q by omega]
  have hm : (2 * (x * dL n i + y) + q) % 2 = q := by omega
  have hd : (2 * (x * dL n i + y) + q) / 2 = x * dL n i + y := by omega
  rw [hm, hd]
  obtain ⟨g1, g2⟩ := G_mat a hA hi hx hy
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, g1]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), g2]

/-- **The bits of the phase exponents of level `i + 1`.** -/
theorem GC_b (hA : AddrP.Adm n p Uin) {i j b : ℕ} (hi : i < Prm.J n) (hj : j < sL n i)
    (hb : b < eK n p) :
    GC n p Uin a (pB n p i + (j * eK n p + b)) = ((czL n p a i j / 2 ^ b % 2 : ℕ) : ℤ) := by
  have h1 := CholC.lt_block hj hb
  have hd := CholC.div_mod_block (j := j) hb
  rw [show pB n p i + (j * eK n p + b) = iB n p i + (3 + nWL n i + (j * eK n p + b)) by
      unfold pB; omega, GC_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show 3 + nWL n i + (j * eK n p + b) - 3 - nWL n i = j * eK n p + b by omega, hd.1, hd.2]
  exact G_bit a hA hi hj hb

/-! ### The matrix of a level -/

/-- **The permuted matrix of level `i + 1`** has dyadic entries at the scale of the level, norm at
most `17/16` and lower-right block of norm at most `9/16`. -/
theorem lvl_facts (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (WpL n p Uin a i x y)) ∧
      ‖cm (WpL n p Uin a i)‖ ≤ 17 / 16 ∧ ‖blkD (cm (WpL n p Uin a i))‖ ≤ 9 / 16 := by
  have h := Prm.ok n p
  obtain ⟨hden, Uc, hUc, hUe⟩ := AddrP.Mh_inv a hA (l := i + 1) (by omega)
  obtain ⟨h256, hsdef⟩ := h.hstep i hi
  have hdim : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
    rfl
  rw [hdim] at h256 hsdef
  have hs1 : 1 ≤ Prm.s n (i + 1) := by omega
  set e' : Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1)) ≃
    Fin (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) := finSumFinEquiv with he'
  set V' := VL n p Uin a i with hV'
  have hden' : ∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (V' x y) := fun x y => hden _ _
  set Uc' := Uc.submatrix e' e' with hUc'
  have hUc'u : Uc' ∈ Matrix.unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
  have hUe' : ‖cm V' - Uc'‖ ≤ Prm.τ₀ n p * (1 / 17) ^ (i + 1) := by
    have e1 : cm V' - Uc' = (cm (AddrP.Mh n p Uin a (i + 1)) - Uc).submatrix e' e' := by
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
  have N := StageC.norms_of_step V' (onePassPerm V') hUc'u hUe' he1 hD0 hs1 (KcL n i) 0
    (AddrP.zsv n p a (i + 1))
  exact ⟨fun x y => hden' _ y, N.hV, N.hD⟩

end Blocks

/-! ### The budget of the column records -/

section Budget

variable (n p : ℕ)

/-- The phase error of the column records of level `i + 1`. -/
noncomputable def εL (i : ℕ) : ℝ :=
  (sL n i : ℝ) * ((4 : ℝ) ^ eK n p * (30 * (1 / 2) ^ PrmB.bZ n p))

/-- The phase error and the rounding of the column records are within the evaluator's budget. -/
theorem εL_facts {i : ℕ} (hi : i < Prm.J n) : εL n p i ≤ 1 / 2 ∧
    ((Prm.L n p : ℝ) + 1) ^ 2 * (εL n p i + (1 + (sL n i : ℝ) + (kL n i : ℝ)) *
      (1 / 2 : ℝ) ^ Prm.bR n p) ≤ 1 / 64 := by
  have h := Prm.ok n p
  have hd := h.hDmax (i + 1) (by omega)
  have hsd : sL n i + kL n i ≤ 2 ^ n := by
    have : kL n i + sL n i = dimR (Prm.d₀ n) (Prm.s n) (i + 1) := rfl
    omega
  have hs : (sL n i : ℝ) ≤ 2 ^ n := by exact_mod_cast (show sL n i ≤ 2 ^ n by omega)
  have hZ := phase_budget (a := Prm.lam n p) (n := n) (K := eK n p) (D := Prm.D n p) h.hL2
  have hRd := round_budget (a := Prm.lam n p) (n := n) (D := Prm.D n p) (L := Prm.L n p)
    (x := sL n i) (y := kL n i) h.hL2 hsd
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ Prm.D n p := by positivity
  have hu1 : (1 / 2 : ℝ) ^ Prm.D n p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hφ0 : (0 : ℝ) ≤ (4 : ℝ) ^ eK n p * (30 * (1 / 2) ^ PrmB.bZ n p) := by positivity
  have hε : εL n p i ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ eK n p * (30 * (1 / 2) ^ PrmB.bZ n p)) :=
    mul_le_mul_of_nonneg_right hs hφ0
  have hL1 : (1 : ℝ) ≤ ((Prm.L n p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
    nlinarith
  have hε0 : (0 : ℝ) ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ eK n p * (30 * (1 / 2) ^ PrmB.bZ n p)) := by
    positivity
  have hεL0 : 0 ≤ εL n p i := by unfold εL; positivity
  have hL0 : (0 : ℝ) ≤ ((Prm.L n p : ℝ) + 1) ^ 2 := by positivity
  constructor
  · have : (2 : ℝ) ^ n * ((4 : ℝ) ^ eK n p * (30 * (1 / 2) ^ PrmB.bZ n p)) ≤
        (1 / 2) ^ Prm.D n p / 128 :=
      le_trans (le_mul_of_one_le_left hε0 hL1) hZ
    linarith
  · have e : ((Prm.L n p : ℝ) + 1) ^ 2 * (εL n p i + (1 + (sL n i : ℝ) + (kL n i : ℝ)) *
        (1 / 2 : ℝ) ^ Prm.bR n p) = ((Prm.L n p : ℝ) + 1) ^ 2 * εL n p i +
          ((Prm.L n p : ℝ) + 1) ^ 2 * ((1 + (sL n i : ℝ) + (kL n i : ℝ)) *
            (1 / 2 : ℝ) ^ Prm.bR n p) := by ring
    rw [e]
    have h1 : ((Prm.L n p : ℝ) + 1) ^ 2 * εL n p i ≤ (1 / 2) ^ Prm.D n p / 128 :=
      le_trans (mul_le_mul_of_nonneg_left hε hL0) hZ
    have hRd' : ((Prm.L n p : ℝ) + 1) ^ 2 * ((1 + (sL n i : ℝ) + (kL n i : ℝ)) *
        (1 / 2 : ℝ) ^ Prm.bR n p) ≤ (1 / 2) ^ Prm.D n p / 128 := hRd
    linarith

end Budget

end AddrC

end Refined

end LinearQuerySynthesis
