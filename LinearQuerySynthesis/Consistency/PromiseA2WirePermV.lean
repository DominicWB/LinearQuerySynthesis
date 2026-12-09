import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Refined.WirePermV
import LinearQuerySynthesis.Consistency.PromiseA2WireProg
import LinearQuerySynthesis.Consistency.PromiseA2WireTerm

/-! # Theorem A.2 under the operator tolerance: the declarations of `Refined/WirePermV.lean` re-threaded -/

/-! ## `LinearQuerySynthesis.Refined.WirePermV` re-threaded at `tolW` -/
/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireQ

open SLC SLC.WExp XC Exec Bin ChainC

section Source

variable (n p r : ℕ)

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

end Source

section Values

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GQ_valid_w (hA : AddrP.AdmW n p Uin) :
    GQ n p r Uin a (pvq n p) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have h1 := nInq_ge n p
  have e : pvq n p = Prm.K₁ n p := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid_w a hA

theorem GQ_depth_w (hA : AddrP.AdmW n p Uin) :
    GQ n p r Uin a (pdq n p) = (OW.depthW a : ℤ) := by
  have h1 := nInq_ge n p
  have e : pdq n p = Prm.K₁ n p + 1 := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  exact WireP.G_depth_w a hA

theorem GQ_kind_w (hA : AddrP.AdmW n p Uin) :
    GQ n p r Uin a (pkq n p) = ((OW.kindW a : ℕ) : ℤ) := by
  have h1 := nInq_ge n p
  have e : pkq n p = Prm.K₁ n p + 2 := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind_w a hA

theorem GQ_X_w (hA : AddrP.AdmW n p Uin) :
    GQ n p r Uin a (pxq n p) = (Xq n p r a : ℤ) := by
  have h1 := nInq_ge n p
  have e : pxq n p = Prm.K₁ n p + 3 := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_X_w a hA

/-- **The position words of the first stage** along the history of the address. -/
theorem G_posW_w (hA : AddrP.AdmW n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < nlq n i) :
    WireP.G n p r Uin a (posW n p r i u) = ptW n p r Uin a i u := by
  have h1 := AddrP.selPos_lt (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) i hu
  have h2 := AddrP.bL_frame (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) (by omega)
  have h3 := AddrP.chP_succ_length (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p)
    (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) i
  unfold posW
  rw [WireP.G_chain_w a hA _ (by unfold AddrP.nCh AddrP.chainP; omega), WireP.CV,
    AddrS.chV_desc _ _ _ _ _ _ _ _ _ _ _ _ (by omega), AddrS.chV_sel i _ _ hu]

theorem GQ_pos_w (hA : AddrP.AdmW n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < nlq n i) :
    GQ n p r Uin a (pPq n p i u) = ptW n p r Uin a i u := by
  have hnl : nlq n i ≤ AddrP.Nm n := AddrP.nl_le n hi
  rw [GQ_inp a (pPq_lt n p hi (by omega)), srcQ_pos n p r (by omega) hu, G_posW_w a hA hi hu]

end Values

section Levels

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The one-pass selection of level `i + 1` along the history of the address**: the positions
`pos(u) < k + s`, and the indices of `π(ρ)` and `π⁻¹(ρ)` from the positions. -/
theorem lvl_selW_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (∀ u < nlq n i, 0 ≤ ptW n p r Uin a i u ∧ ptW n p r Uin a i u < nlq n i) ∧
    ∀ (ρ : ℕ) (hρ : ρ < nlq n i),
      ∑ u ∈ Finset.range (nlq n i), (u : ℤ) * (if ptW n p r Uin a i u = ρ then 1 else 0) =
        (ChildC.ix (πW n p r Uin a i (ChildC.toIx ρ hρ)) : ℤ) ∧
      ptW n p r Uin a i ρ = (ChildC.ix ((πW n p r Uin a i).symm (ChildC.toIx ρ hρ)) : ℤ) := by
  have h := Prm.ok n p
  obtain ⟨hden, Uc, hUc, hUe⟩ := WireT.Mh_inv_w a hA (l := i + 1) (by omega)
  obtain ⟨h256, hsdef⟩ := h.hstep i hi
  have hdim : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
    rfl
  rw [hdim] at h256 hsdef
  have hs1 : 1 ≤ Prm.s n (i + 1) := by omega
  have h64 : 64 * Prm.s n (i + 1) ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) := by omega
  set e' : Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1)) ≃
    Fin (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) := finSumFinEquiv with he'
  set V' := (WireP.Mh n p r Uin a (i + 1)).submatrix e' e' with hV'
  have hden' : ∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (V' x y) := fun x y => hden _ _
  set Uc' := Uc.submatrix e' e' with hUc'
  have hUc'u : Uc' ∈ Matrix.unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
  have hτ0 : 0 ≤ Prm.τ₀ n p := by
    rw [show Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p from rfl]; positivity
  have hUe' : ‖cm V' - Uc'‖ ≤ sT (Prm.aW n p) (Prm.τ₀ n p) (i + 1) := by
    have e1 : cm V' - Uc' = (cm (WireP.Mh n p r Uin a (i + 1)) - Uc).submatrix e' e' := by
      ext x y; rfl
    rw [e1]
    exact (norm_submatrix_le _ e'.injective e'.injective).trans hUe
  have he1 : sT (Prm.aW n p) (Prm.τ₀ n p) (i + 1) ≤ 1 / 16 := Prm.sT_le_sixteenth n p (i + 1)
  have hU1 : ‖Uc'‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hUc'u
  have hV := StageC.vnum_of_den hden'
  obtain ⟨hInd, hlen, -⟩ := onePassRows_spec V' hs1 h64 hU1 hUe' he1
  rw [← SelC.selRowsI_eq] at hInd hlen
  refine ⟨fun u hu => ?_, fun ρ hρ => ?_⟩
  · obtain ⟨h0, h1, -⟩ := SelC.pos_getD (bs := onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i +
      Prm.s n (i + 1))) (b := onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1))
      (Prm.s n (i + 1))) hV hlen hu
    refine ⟨h0, ?_⟩
    have : (SelC.posT (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) (PrmB.eS n p (i + 1))
      (onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
      (onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1))) V'
      (StageC.vrOf (PrmB.eS n p (i + 1)) V') (StageC.viOf (PrmB.eS n p (i + 1)) V') u) =
        ((SelC.posT (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) (PrmB.eS n p (i + 1))
      (onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
      (onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1))) V'
      (StageC.vrOf (PrmB.eS n p (i + 1)) V') (StageC.viOf (PrmB.eS n p (i + 1)) V') u).toNat : ℤ) :=
      (Int.toNat_of_nonneg h0).symm
    show SelC.posT (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) (PrmB.eS n p (i + 1))
      (onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
      (onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1))) V'
      (StageC.vrOf (PrmB.eS n p (i + 1)) V') (StageC.viOf (PrmB.eS n p (i + 1)) V') u < _
    rw [this]
    exact_mod_cast h1
  · obtain ⟨p1, p2⟩ := AddrS.posT_perm V' hden' hs1 h64 hU1 hUe' he1 hρ
    refine ⟨?_, p2⟩
    rw [← p1]
    refine Finset.sum_congr rfl fun u _ => ?_
    unfold SelC.indV
    rw [mul_comm]

end Levels

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The standing hypotheses of the permutation block of level `i + 1`**, with the label `X` of
the address and the bound `2^{K₁}`. -/
theorem blkH_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    PermG.H (Wq n p) (AddrP.Nm n) (nlq n i) (Prm.K₁ n p) (obq n p i) (pxq n p) (pPq n p i)
      (GQ n p r Uin a) (Xq n p r a) (ptW n p r Uin a i) ((2 : ℤ) ^ Prm.K₁ n p) := by
  have hX := AddrR.X_le n p hi
  have hnl : nlq n i ≤ AddrP.Nm n := AddrP.nl_le n hi
  have hks : AddrR.kL n i + AddrR.sL n i = nlq n i := rfl
  have hcast : ∀ x : ℕ, x ≤ 2 ^ Prm.K₁ n p → (x : ℤ) ≤ (2 : ℤ) ^ Prm.K₁ n p := fun x hx => by
    exact_mod_cast hx
  refine ⟨(GQ_blkParts a hi).1, hnl, GQ_X_w a hA, ?_, fun u hu => ⟨GQ_pos_w a hA hi hu, ?_, ?_⟩,
    fun b hb => ?_, by exact_mod_cast Nat.one_le_two_pow, AddrP.hX_perm n p, hcast _ (by omega),
    hcast _ (Nat.lt_two_pow_self).le⟩
  · exact_mod_cast (OW.fieldV_lt a _ _)
  · exact (lvl_selW_w a hA hi).1 u hu |>.1
  · have h1 := ((lvl_selW_w a hA hi).1 u hu).2
    have h2 : ((nlq n i : ℕ) : ℤ) ≤ (2 : ℤ) ^ Prm.K₁ n p := hcast _ (by omega)
    linarith
  · rw [GQ_mask a hb]; exact WireT.bit01 _

end Blocks

end WireQ

end Refined

end LinearQuerySynthesis
