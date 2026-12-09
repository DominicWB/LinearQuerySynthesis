import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WireColS
import LinearQuerySynthesis.Consistency.PromiseA2WireColV
import LinearQuerySynthesis.Consistency.PromiseA2WireTerm

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WireColS.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WireColS` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GC_q_w (hA : AddrP.AdmW n p Uin) : GC n p r Uin a (pq n p r) = (qW a : ℤ) := by
  rw [GC_preQ a, preQ]
  simp only [WExp.eval]
  rw [GC_off_w a hA, GC_N a, qW]
  push_cast; ring

/-- `v_X = [X ≤ d + L - 1]` at level `i + 1`. -/
theorem GC_vX_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pv n p r i) = if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then 1 else 0 := by
  rw [(GC_blkParts a hi).1, vxE]
  have hX : Xv a < 2 ^ Prm.K₁ n p := OW.fieldV_lt a _ _
  have hdL := dLL_le (n := n) (p := p) hi
  have hW := WW_ge (n := n) (p := p) (r := r)
  have hV := VW_ge (n := n) (p := p) (r := r)
  have hev : (sub (cst ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ)) (var (KMc n p r + 4))).eval
      (GC n p r Uin a) = ((AddrC.dL n i + Prm.L n p - 1 : ℕ) : ℤ) - Xv a := by
    simp only [WExp.eval, GC_X_w a hA]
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
theorem GC_ρ_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p r Uin a (pρ n p r i) = (Xc a i : ℤ) := by
  rw [(GC_blkParts a hi).2.1, rhoE]
  simp only [WExp.eval]
  rw [GC_vX_w a hA hi, GC_X_w a hA, Xc]
  split_ifs <;> simp

/-- **The matrix words of level `i + 1`**: the numerators of the permuted matrix, real and
imaginary parts interleaved. -/
theorem GC_w_w (hA : AddrP.AdmW n p Uin) {i x y q : ℕ} (hi : i < Prm.J n) (hx : x < AddrC.dL n i)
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
  obtain ⟨g1, g2⟩ := G_mat_w a hA hi hx hy
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl, g1]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), g2]

/-- **The bits of the phase exponents of level `i + 1`.** -/
theorem GC_b_w (hA : AddrP.AdmW n p Uin) {i j b : ℕ} (hi : i < Prm.J n) (hj : j < AddrC.sL n i)
    (hb : b < AddrC.eK n p) :
    GC n p r Uin a (pB n p r i + (j * AddrC.eK n p + b)) = ((czL n p r a i j / 2 ^ b % 2 : ℕ) : ℤ) := by
  have h1 := CholC.lt_block hj hb
  have hd := CholC.div_mod_block (j := j) hb
  rw [show pB n p r i + (j * AddrC.eK n p + b) = iB n p r i + (nWL n i + (j * AddrC.eK n p + b))
      by unfold pB; omega, GC_lvl a hi (by unfold nB; omega), srcL, ite_eq_right (by omega),
    show nWL n i + (j * AddrC.eK n p + b) - nWL n i = j * AddrC.eK n p + b by omega, hd.1, hd.2]
  exact G_bit_w a hA hi hj hb

/-- **The permuted matrix of level `i + 1`** has dyadic entries at the scale of the level, norm at
most `17/16` and lower-right block of norm at most `9/16`. -/
theorem lvl_facts_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (WpL n p r Uin a i x y)) ∧
      ‖cm (WpL n p r Uin a i)‖ ≤ 17 / 16 ∧ ‖blkD (cm (WpL n p r Uin a i))‖ ≤ 9 / 16 := by
  have h := Prm.ok n p
  obtain ⟨hden, Uc, hUc, hUe⟩ := WireT.Mh_inv_w a hA (l := i + 1) (by omega)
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
  have hUe' : ‖cm V' - Uc'‖ ≤ sT (Prm.aW n p) (Prm.τ₀ n p) (i + 1) := by
    have e1 : cm V' - Uc' = (cm (WireP.Mh n p r Uin a (i + 1)) - Uc).submatrix e' e' := by
      ext x y; rfl
    rw [e1]
    exact (norm_submatrix_le _ e'.injective e'.injective).trans hUe
  have hτ0 : 0 ≤ Prm.τ₀ n p := by
    rw [show Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p from rfl]; positivity
  have he1 : sT (Prm.aW n p) (Prm.τ₀ n p) (i + 1) ≤ 1 / 16 := Prm.sT_le_sixteenth n p (i + 1)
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
