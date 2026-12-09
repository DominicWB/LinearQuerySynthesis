/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.WirePermP

set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The permutation stage on wire addresses: the inputs and the blocks

* `WireQ.srcQ`: the variable of the wire first stage read by an input word; `WireQ.GQ`: the values
  of the stage at an address;
* the input words: the mask bits, the validity bit, the depth, the kind, the column number, and the
  position words `pos(u)` of the one-pass selection of every level along the history `OW.zAt a`
  (`GQ_pos`);
* `lvl_selW`: the positions are below `n_l`, and they give the indices of `π(ρ)` and `π⁻¹(ρ)` for
  the one-pass permutation `πW` of the level;
* **`blkH`**: the standing hypotheses `PermG.H` of the permutation block of every level, with the
  label `X` of the address and the bound `2^{K₁}`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WireQ

open SLC SLC.WExp XC Exec Bin ChainC

section Source

variable (n p r : ℕ)

/-- The variable of the first stage that holds the position word `pos(u)` of level `i + 1`. -/
def posW (i u : ℕ) : ℕ :=
  WireP.oA n p r + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
    (i * (1 + Prm.L n p * fieldDeg n) + ((1 + Prm.L n p * fieldDeg n) +
      SelC.posI (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) u)))

/-- **The variable of the first stage read by the input word `q`.** -/
def srcQ (q : ℕ) : ℕ :=
  if q < Prm.K₁ n p then q
  else if q = Prm.K₁ n p then WireP.nIn n p r + 4
  else if q = Prm.K₁ n p + 1 then WireP.nIn n p r
  else if q = Prm.K₁ n p + 2 then WireP.nIn n p r + 1
  else if q = Prm.K₁ n p + 3 then WireP.nIn n p r + 2
  else if (q - (Prm.K₁ n p + 4)) % AddrP.Nm n < nlq n ((q - (Prm.K₁ n p + 4)) / AddrP.Nm n) then
    posW n p r ((q - (Prm.K₁ n p + 4)) / AddrP.Nm n) ((q - (Prm.K₁ n p + 4)) % AddrP.Nm n)
  else 0

theorem srcQ_pos {i u : ℕ} (hu : u < AddrP.Nm n) (hul : u < nlq n i) :
    srcQ n p r (pPq n p i u) = posW n p r i u := by
  have hN : 0 < AddrP.Nm n := by omega
  have e : pPq n p i u - (Prm.K₁ n p + 4) = u + AddrP.Nm n * i := by unfold pPq; ring_nf; omega
  have h1 : (pPq n p i u - (Prm.K₁ n p + 4)) / AddrP.Nm n = i := by
    rw [e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt hu, zero_add]
  have h2 : (pPq n p i u - (Prm.K₁ n p + 4)) % AddrP.Nm n = u := by
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
  have hge : Prm.K₁ n p + 4 ≤ pPq n p i u := by unfold pPq; omega
  unfold srcQ
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), h1, h2, ite_eq_left hul]

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The input words of the stage. -/
noncomputable def xQ (q : ℕ) : ℤ :=
  if q < nInq n p then WireP.G n p r Uin a (srcQ n p r q) else 0

/-- **The values of the permutation stage.** -/
noncomputable def GQ : ℕ → ℤ := xletsEval (progQ n p) (xQ n p r Uin a) (nInq n p)

/-- The one-pass permutation of level `i + 1` along the history of the address. -/
noncomputable abbrev πW (i : ℕ) :
    Equiv.Perm (Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1))) :=
  onePassPerm ((WireP.Mh n p r Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)

/-- The position words of the selection of level `i + 1` along the history of the address. -/
noncomputable abbrev ptW (i u : ℕ) : ℤ :=
  SelC.posT (dimR (Prm.d₀ n) (Prm.s n) i) (Prm.s n (i + 1)) (PrmB.eS n p (i + 1))
    (onePassSelBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)))
    (onePassMeshBits (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) (Prm.s n (i + 1)))
    ((WireP.Mh n p r Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)
    (StageC.vrOf (PrmB.eS n p (i + 1)) ((WireP.Mh n p r Uin a (i + 1)).submatrix finSumFinEquiv
      finSumFinEquiv))
    (StageC.viOf (PrmB.eS n p (i + 1)) ((WireP.Mh n p r Uin a (i + 1)).submatrix finSumFinEquiv
      finSumFinEquiv)) u

/-- The column number of the address. -/
abbrev Xq : ℕ := OW.fieldV a (OW.pX n p r) (Prm.K₁ n p)

end Source

section Values

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GQ_fix : XIsFix (progQ n p) (GQ n p r Uin a) (nInq n p) :=
  fix_xletsEval _ _ _ (progQ_ok n p)

theorem GQ_inp {q : ℕ} (hq : q < nInq n p) :
    GQ n p r Uin a q = WireP.G n p r Uin a (srcQ n p r q) := by
  rw [GQ, xletsEval_lt _ _ _ hq, xQ, ite_eq_left hq]

theorem K1_lt_nIn : Prm.K₁ n p ≤ WireP.nIn n p r := by
  show Prm.K₁ n p ≤ OW.width n p r
  have : OW.KM n p r ≤ OW.width n p r := by unfold OW.width; omega
  have : Prm.K₁ n p ≤ OW.KM n p r := by unfold OW.KM; omega
  omega

theorem GQ_mask {b : ℕ} (hb : b < Prm.K₁ n p) :
    GQ n p r Uin a b = ((OW.bitAt a b).val : ℤ) := by
  have h1 := nInq_ge n p
  have h2 := K1_lt_nIn (n := n) (p := p) (r := r)
  rw [GQ_inp a (by omega), srcQ, ite_eq_left hb]
  exact WireP.G_bit a (by omega)

theorem GQ_valid (hA : AddrP.Adm n p Uin) :
    GQ n p r Uin a (pvq n p) = if OW.depthW a ≤ Prm.J n then 1 else 0 := by
  have h1 := nInq_ge n p
  have e : pvq n p = Prm.K₁ n p := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact WireP.G_valid a hA

theorem GQ_depth (hA : AddrP.Adm n p Uin) :
    GQ n p r Uin a (pdq n p) = (OW.depthW a : ℤ) := by
  have h1 := nInq_ge n p
  have e : pdq n p = Prm.K₁ n p + 1 := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  exact WireP.G_depth a hA

theorem GQ_kind (hA : AddrP.Adm n p Uin) :
    GQ n p r Uin a (pkq n p) = ((OW.kindW a : ℕ) : ℤ) := by
  have h1 := nInq_ge n p
  have e : pkq n p = Prm.K₁ n p + 2 := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_kind a hA

theorem GQ_X (hA : AddrP.Adm n p Uin) :
    GQ n p r Uin a (pxq n p) = (Xq n p r a : ℤ) := by
  have h1 := nInq_ge n p
  have e : pxq n p = Prm.K₁ n p + 3 := rfl
  rw [GQ_inp a (by omega), srcQ, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  exact WireP.G_X a hA

/-- **The position words of the first stage** along the history of the address. -/
theorem G_posW (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < nlq n i) :
    WireP.G n p r Uin a (posW n p r i u) = ptW n p r Uin a i u := by
  have h1 := AddrP.selPos_lt (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) i hu
  have h2 := AddrP.bL_frame (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
    (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) (by omega)
  have h3 := AddrP.chP_succ_length (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p)
    (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) i
  unfold posW
  rw [WireP.G_chain a hA _ (by unfold AddrP.nCh AddrP.chainP; omega), WireP.CV,
    AddrS.chV_desc _ _ _ _ _ _ _ _ _ _ _ _ (by omega), AddrS.chV_sel i _ _ hu]

theorem GQ_pos (hA : AddrP.Adm n p Uin) {i u : ℕ} (hi : i < Prm.J n) (hu : u < nlq n i) :
    GQ n p r Uin a (pPq n p i u) = ptW n p r Uin a i u := by
  have hnl : nlq n i ≤ AddrP.Nm n := AddrP.nl_le n hi
  rw [GQ_inp a (pPq_lt n p hi (by omega)), srcQ_pos n p r (by omega) hu, G_posW a hA hi hu]

end Values

/-! ### The one-pass selection along the history -/

section Levels

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The one-pass selection of level `i + 1` along the history of the address**: the positions
`pos(u) < k + s`, and the indices of `π(ρ)` and `π⁻¹(ρ)` from the positions. -/
theorem lvl_selW (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (∀ u < nlq n i, 0 ≤ ptW n p r Uin a i u ∧ ptW n p r Uin a i u < nlq n i) ∧
    ∀ (ρ : ℕ) (hρ : ρ < nlq n i),
      ∑ u ∈ Finset.range (nlq n i), (u : ℤ) * (if ptW n p r Uin a i u = ρ then 1 else 0) =
        (ChildC.ix (πW n p r Uin a i (ChildC.toIx ρ hρ)) : ℤ) ∧
      ptW n p r Uin a i ρ = (ChildC.ix ((πW n p r Uin a i).symm (ChildC.toIx ρ hρ)) : ℤ) := by
  have h := Prm.ok n p
  obtain ⟨hden, Uc, hUc, hUe⟩ := WireT.Mh_inv a hA (l := i + 1) (by omega)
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
  have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hUe' : ‖cm V' - Uc'‖ ≤ Prm.τ₀ n p * (1 / 17) ^ (i + 1) := by
    have e1 : cm V' - Uc' = (cm (WireP.Mh n p r Uin a (i + 1)) - Uc).submatrix e' e' := by
      ext x y; rfl
    rw [e1]
    exact (norm_submatrix_le _ e'.injective e'.injective).trans hUe
  have he1 : Prm.τ₀ n p * (1 / 17) ^ (i + 1) ≤ 1 / 16 := by nlinarith [h.hτ1]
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

/-! ### The blocks -/

section Blocks

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

theorem GQ_parts :
    XIsFix (blksQ n p (Prm.J n)) (GQ n p r Uin a) (nInq n p) ∧
    GQ n p r Uin a (outq n p) = (finE n p).eval (GQ n p r Uin a) := by
  have h := GQ_fix (Uin := Uin) a
  unfold progQ at h
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  refine ⟨h1, ?_⟩
  have := h2 0 (by simp)
  simp only [List.getElem_cons_zero, Nat.add_zero] at this
  rw [blksQ_length] at this
  exact this

theorem blksQ_fix {G : ℕ → ℤ} :
    ∀ j, XIsFix (blksQ n p j) G (nInq n p) → ∀ i < j, XIsFix (blkQ n p i) G (obq n p i)
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | j + 1, h, i, hi => by
    simp only [blksQ] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
    · exact blksQ_fix j (xIsFix_append.1 h).1 i hi'
    · have := (xIsFix_append.1 h).2
      rwa [obq_add_len] at this

/-- The parts of the block of level `i + 1`: the permutation block, the bit of the column number
and the selection word. -/
theorem GQ_blkParts {i : ℕ} (hi : i < Prm.J n) :
    XIsFix (pblk n p i) (GQ n p r Uin a) (obq n p i) ∧
    GQ n p r Uin a (vxq n p i) = (vxE n p i).eval (GQ n p r Uin a) ∧
    GQ n p r Uin a (selq n p i) = (selE n p i).eval (GQ n p r Uin a) := by
  have h := blksQ_fix (n := n) (p := p) (Prm.J n) (GQ_parts (Uin := Uin) a).1 i hi
  unfold blkQ at h
  obtain ⟨h1, h2⟩ := xIsFix_append.1 h
  refine ⟨h1, ?_, ?_⟩
  · have := h2 0 (by simp)
    simp only [List.getElem_cons_zero, PermG.blk_length] at this
    exact this
  · have := h2 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, PermG.blk_length] at this
    rw [show obq n p i + (2 * AddrP.Nm n + 5) + 1 = obq n p i + (2 * AddrP.Nm n + 6) by ring] at this
    exact this

/-- **The standing hypotheses of the permutation block of level `i + 1`**, with the label `X` of
the address and the bound `2^{K₁}`. -/
theorem blkH (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    PermG.H (Wq n p) (AddrP.Nm n) (nlq n i) (Prm.K₁ n p) (obq n p i) (pxq n p) (pPq n p i)
      (GQ n p r Uin a) (Xq n p r a) (ptW n p r Uin a i) ((2 : ℤ) ^ Prm.K₁ n p) := by
  have hX := AddrR.X_le n p hi
  have hnl : nlq n i ≤ AddrP.Nm n := AddrP.nl_le n hi
  have hks : AddrR.kL n i + AddrR.sL n i = nlq n i := rfl
  have hcast : ∀ x : ℕ, x ≤ 2 ^ Prm.K₁ n p → (x : ℤ) ≤ (2 : ℤ) ^ Prm.K₁ n p := fun x hx => by
    exact_mod_cast hx
  refine ⟨(GQ_blkParts a hi).1, hnl, GQ_X a hA, ?_, fun u hu => ⟨GQ_pos a hA hi hu, ?_, ?_⟩,
    fun b hb => ?_, by exact_mod_cast Nat.one_le_two_pow, AddrP.hX_perm n p, hcast _ (by omega),
    hcast _ (Nat.lt_two_pow_self).le⟩
  · exact_mod_cast (OW.fieldV_lt a _ _)
  · exact (lvl_selW a hA hi).1 u hu |>.1
  · have h1 := ((lvl_selW a hA hi).1 u hu).2
    have h2 : ((nlq n i : ℕ) : ℤ) ≤ (2 : ℤ) ^ Prm.K₁ n p := hcast _ (by omega)
    linarith
  · rw [GQ_mask a hb]; exact WireT.bit01 _

end Blocks

end WireQ

end Refined

end LinearQuerySynthesis
