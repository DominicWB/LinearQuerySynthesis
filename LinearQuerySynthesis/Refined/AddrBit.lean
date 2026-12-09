/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrCirc

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The value of the program is the refined oracle bit

At an address `a` with number `v`, tag `τ = ⌊v / (2^n c_R)⌋` and register number `v mod c_R`, the
selected parity of the program (`AddrP.G … outPos`) agrees modulo `2` with
`PrmB.oracleBit n p Uin a`

* when `τ` is not a lookup site (`τ ≥ 8 (J + 1)`): both are `0`;
* at the sites `(0, c)` with `c ≥ 2`: both are `0`;
* at the permutation sites `(l, 6)` and `(l, 6)` of every level `l ≥ 1` (`bit_perm`): the parity of
  the mask with the code of `π(ρ)` (resp. `π⁻¹(ρ)`) for the one-pass permutation `π` of the matrix
  of level `l` along the history of the address and the label `ρ` of its encoder register.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrP

open SLC XC Exec Bin ChainC

section Levels

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The invariant of the matrices along the history of the address. -/
theorem Mh_inv (hA : Adm n p Uin) {l : ℕ} (hl : l ≤ Prm.J n) :
    AddrS.Inv (PrmB.eS n p) (Prm.τ₀ n p) l (Mh n p Uin a l) := by
  obtain ⟨U, hU⟩ := hA
  have hin := (chain_at n p U Uin hU (zsv n p a)).2.2.2.2
  have h := Prm.ok n p
  have heS : ∀ l < Prm.J n, PrmB.eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l)
      (Prm.s n (l + 1)) (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by
    unfold PrmB.eS; rw [ite_eq_left hl]
  exact AddrS.hist_inv (Kf := PrmB.Kf n) rfl h.hτ1 (zsv n p a) (Prm.J n) h.hstep heS _ hin l hl

/-- **The one-pass selection of level `i + 1` along the history of the address**: the positions
`pos(u) < k + s`, and the indices of `π(ρ)` and `π⁻¹(ρ)` from the positions. -/
theorem lvl_sel (hA : Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    (∀ u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1),
      0 ≤ ptv n p Uin a i u ∧ ptv n p Uin a i u < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) ∧
    ∀ (ρ : ℕ) (hρ : ρ < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
      ∑ u ∈ Finset.range (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
          (u : ℤ) * (if ptv n p Uin a i u = ρ then 1 else 0) =
        (ChildC.ix (onePassPerm ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)
          (ChildC.toIx ρ hρ)) : ℤ) ∧
      ptv n p Uin a i ρ =
        (ChildC.ix ((onePassPerm ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv
          finSumFinEquiv)).symm (ChildC.toIx ρ hρ)) : ℤ) := by
  have h := Prm.ok n p
  obtain ⟨hden, Uc, hUc, hUe⟩ := Mh_inv a hA (l := i + 1) (by omega)
  obtain ⟨h256, hsdef⟩ := h.hstep i hi
  have hdim : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
    rfl
  rw [hdim] at h256 hsdef
  have hs1 : 1 ≤ Prm.s n (i + 1) := by omega
  have h64 : 64 * Prm.s n (i + 1) ≤ dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) := by omega
  set e' : Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1)) ≃
    Fin (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)) := finSumFinEquiv with he'
  set V' := (Mh n p Uin a (i + 1)).submatrix e' e' with hV'
  have hden' : ∀ x y, DenC (2 ^ PrmB.eS n p (i + 1)) (V' x y) := fun x y => hden _ _
  set Uc' := Uc.submatrix e' e' with hUc'
  have hUc'u : Uc' ∈ Matrix.unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
  have hτ0 : 0 ≤ Prm.τ₀ n p := by
    rw [show Prm.τ₀ n p = (1 / 2 : ℝ) ^ Prm.Dτ n p from rfl]; positivity
  have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hUe' : ‖cm V' - Uc'‖ ≤ Prm.τ₀ n p * (1 / 17) ^ (i + 1) := by
    have e1 : cm V' - Uc' = (cm (Mh n p Uin a (i + 1)) - Uc).submatrix e' e' := by ext x y; rfl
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

section Words

/-- The parity of a code word followed by zeros with the mask. -/
theorem dot_code {K KW : ℕ} {x : ℕ} (hx : x < 2 ^ K) (m : Fin (K + KW) → ZMod 2) :
    dot (Fin.append (natBits K x) (0 : Fin KW → ZMod 2)) m =
      ∑ b ∈ Finset.range K, ((x / 2 ^ b % 2 : ℕ) : ZMod 2) *
        (if h : b < K then m (Fin.castAdd KW ⟨b, h⟩) else 0) := by
  unfold dot
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
    add_zero]
  rw [← Fin.sum_univ_eq_sum_range (fun b => ((x / 2 ^ b % 2 : ℕ) : ZMod 2) *
    (if h : b < K then m (Fin.castAdd KW ⟨b, h⟩) else 0)) K]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dite_eq_left b.2]
  congr 1
  have h := natBits_apply K x b
  rw [Nat.mod_eq_of_lt hx] at h
  rw [← ZMod.natCast_zmod_val (natBits K x b), h]

theorem cast_bit (x : ℕ) (b : ℕ) :
    (((x : ℤ) / 2 ^ b % 2 : ℤ) : ZMod 2) = ((x / 2 ^ b % 2 : ℕ) : ZMod 2) := by
  have : ((x : ℤ) / 2 ^ b % 2 : ℤ) = ((x / 2 ^ b % 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [this, Int.cast_natCast]

end Words


section Perm

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The one-pass permutation of level `i + 1` along the history of the address. -/
noncomputable abbrev πv (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (PrmB.width n p) → ZMod 2) (i : ℕ) :
    Equiv.Perm (Fin (dimR (Prm.d₀ n) (Prm.s n) i) ⊕ Fin (Prm.s n (i + 1))) :=
  onePassPerm ((Mh n p Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv)

/-- **The index of `π(ρ)` is held by the block.** -/
theorem idx6_eq (hA : Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 1)) =
      ((Enum.equiv (Equiv.sumCongr (πv n p Uin a i) (Equiv.refl (Fin (Prm.L n p)))
        (encY (n := n) (p := p) (Nv n p a) i (enc_lt' (Nv n p a) i)).1) : Fin _) : ℕ) := by
  rw [(blk_idx6 hA hi (blkH_at a hA hi)).1, AddrS.equiv_sumCongr]
  obtain ⟨hpt, hperm⟩ := lvl_sel a hA hi
  by_cases hρ : ρv n p a i < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)
  · rw [dite_eq_left hρ, ite_eq_left hρ, add_zero, (hperm _ hρ).1]
  · rw [dite_eq_right hρ, ite_eq_right hρ]
    have : ∑ u ∈ Finset.range (dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)),
        (u : ℤ) * (if ptv n p Uin a i u = (ρv n p a i : ℤ) then 1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have h1 := (hpt u (Finset.mem_range.1 hu)).2
      have h2 : ptv n p Uin a i u ≠ (ρv n p a i : ℤ) := by
        intro h; rw [h] at h1; exact hρ (by exact_mod_cast h1)
      rw [ite_eq_right h2, mul_zero]
    rw [this, zero_add]

/-- **The index of `π⁻¹(ρ)` is held by the block.** -/
theorem idx7_eq (hA : Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 2)) =
      ((Enum.equiv ((Equiv.sumCongr (πv n p Uin a i) (Equiv.refl (Fin (Prm.L n p)))).symm
        (encY (n := n) (p := p) (Nv n p a) i (enc_lt' (Nv n p a) i)).1) : Fin _) : ℕ) := by
  rw [(blk_idx7 hA hi (blkH_at a hA hi)).1, AddrS.equiv_sumCongr_symm]
  obtain ⟨-, hperm⟩ := lvl_sel a hA hi
  by_cases hρ : ρv n p a i < dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1)
  · rw [dite_eq_left hρ, ite_eq_left hρ, ite_eq_left hρ, add_zero, (hperm _ hρ).2]
  · rw [dite_eq_right hρ, ite_eq_right hρ, ite_eq_right hρ, zero_add]

end Perm


section Tags

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The tag of the address: `⌊v / (2^n c_R)⌋`. -/
abbrev τv (n p : ℕ) (a : Fin (PrmB.width n p) → ZMod 2) : ℕ := Nv n p a / (2 ^ n * PrmB.cRTop n p)

theorem valid_eq (hA : Adm n p Uin) :
    G n p Uin a (oV n p + AN n p) = if τv n p a < (Prm.J n + 1) * 8 then 1 else 0 := by
  rw [G_valid a hA (radOK n p), rads_prod]
  have e : Nv n p a / (PrmB.cRTop n p * (2 ^ n * (8 * (Prm.J n + 1)))) =
      τv n p a / ((Prm.J n + 1) * 8) := by
    rw [τv, Nat.div_div_eq_div_mul]
    congr 1; ring
  rw [e]
  by_cases h : τv n p a < (Prm.J n + 1) * 8
  · rw [ite_eq_left (Nat.div_eq_of_lt h), ite_eq_left h]
  · rw [ite_eq_right (by rw [Nat.div_eq_zero_iff]; omega), ite_eq_right h]

theorem digits_of_tag (h : τv n p a < (Prm.J n + 1) * 8) :
    jdv n p a = τv n p a / 8 ∧ kdv n p a = τv n p a % 8 := by
  have e : Nv n p a / PrmB.cRTop n p / 2 ^ n = τv n p a := by
    rw [τv, Nat.div_div_eq_div_mul, Nat.mul_comm]
  unfold jdv kdv
  rw [e]
  exact ⟨Nat.mod_eq_of_lt (by omega), rfl⟩

theorem out_eq (hA : Adm n p Uin) :
    G n p Uin a (outPos n p) = G n p Uin a (oV n p + AN n p) *
      ∑ i ∈ Finset.range (Prm.J n), (if (jdv n p a : ℤ) = (i + 1 : ℕ) then 1 else 0) *
        ((if (kdv n p a : ℤ) = 6 then 1 else 0) * G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3)) +
          (if (kdv n p a : ℤ) = 7 then 1 else 0) * G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4))) :=
  (fin_vals hA (finH_at a hA)).2.2.1

/-- **Away from the lookup sites** the program and the oracle give `0`. -/
theorem bit_idle (hA : Adm n p Uin) (h : (Prm.J n + 1) * 8 ≤ τv n p a) :
    PrmB.oracleBit n p Uin a = ((G n p Uin a (outPos n p) : ℤ) : ZMod 2) := by
  rw [AddrS.oracle_idle n p Uin a h, out_eq a hA, valid_eq a hA, ite_eq_right (by omega)]
  simp

/-- **At the sites `(0, c)`, `c ≥ 2`,** the program and the oracle give `0`. -/
theorem bit_zero (hA : Adm n p Uin) {c : Fin 8} (hc : 2 ≤ (c : ℕ))
    (htag : τv n p a = 8 * 0 + c) :
    PrmB.oracleBit n p Uin a = ((G n p Uin a (outPos n p) : ℤ) : ZMod 2) := by
  have hlt : τv n p a < (Prm.J n + 1) * 8 := by rw [htag]; have := c.2; omega
  obtain ⟨hj, -⟩ := digits_of_tag a hlt
  have hj0 : jdv n p a = 0 := by rw [hj, htag]; have := c.2; omega
  rw [AddrS.oracle_site n p Uin a (j := 0) (by omega) htag, out_eq a hA]
  have hsum : ∑ i ∈ Finset.range (Prm.J n), (if (jdv n p a : ℤ) = (i + 1 : ℕ) then (1 : ℤ) else 0) *
      ((if (kdv n p a : ℤ) = 6 then 1 else 0) * G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3)) +
        (if (kdv n p a : ℤ) = 7 then 1 else 0) *
          G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hj0, ite_eq_right (by push_cast; omega), zero_mul]
  rw [hsum, mul_zero, Int.cast_zero]
  have hw : Bin.WB (Prm.J n) (Prm.famF n p) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.d₀ n)
      (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p) 0
      (Bin.qTreeB (L := Prm.L n p) RowSelector.onePass (Prm.Q n p) (Prm.prec n p) (Prm.bB n p)
        (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0
        (Prm.s n) 0 (AddrS.matAt n p Uin (AddrS.numOf n p a) 0))
      ((⟨0, by omega⟩ : Fin (Prm.J n + 1)), c)
      (AddrS.numOf n p a % Bin.cRB (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p)
        (Prm.d₀ n) (Prm.s n) 0) = 0 := by
    simp only [Bin.WB]
    unfold Bin.termWordNF
    split_ifs with h1
    · unfold termWordRF
      have h2 : ((⟨0, by omega⟩ : Fin (Prm.J n + 1)), c) ≠ ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) := by
        intro h; have := congrArg (fun x => (x.2 : ℕ)) h; simp at this; omega
      have h3 : ((⟨0, by omega⟩ : Fin (Prm.J n + 1)), c) ≠ ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) := by
        intro h; have := congrArg (fun x => (x.2 : ℕ)) h; simp at this; omega
      rw [ite_eq_right h2, ite_eq_right h3]
    · rfl
  rw [hw, dot_zero_left]

end Tags


section PermBit

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

theorem cast_par (x : ℕ) (K : ℕ) (hK : K ≤ KM n p) :
    ((∑ b ∈ Finset.range K, ((x : ℤ) / 2 ^ b % 2) *
      ((if h : b < KM n p then ((a ⟨b, by show b < KM n p + AN n p; omega⟩).val : ℤ) else 0)) : ℤ) :
        ZMod 2) =
      ∑ b ∈ Finset.range K, ((x / 2 ^ b % 2 : ℕ) : ZMod 2) *
        (if h : b < KM n p then a ⟨b, by show b < KM n p + AN n p; omega⟩ else 0) := by
  push_cast
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' : b < KM n p := by have := Finset.mem_range.1 hb; omega
  rw [dite_eq_left hb', dite_eq_left hb', cast_bit]
  push_cast
  rw [ZMod.natCast_zmod_val]

/-- The label index bound of a permuted label. -/
theorem idx_lt {i : ℕ} (hi : i < Prm.J n) (x : TgR (Prm.L n p) (Prm.s n (i + 1))
    (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) : ((Enum.equiv x : Fin _) : ℕ) < 2 ^ Prm.K₁ n p := by
  have h := Prm.ok n p
  have hd := h.hDmax (i + 1) (by omega)
  have hdim : dimR (Prm.d₀ n) (Prm.s n) (i + 1) = dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) :=
    rfl
  have h1 := (Enum.equiv x).isLt
  have h2 : Enum.card (TgR (Prm.L n p) (Prm.s n (i + 1)) (Fin (dimR (Prm.d₀ n) (Prm.s n) i))) =
      dimR (Prm.d₀ n) (Prm.s n) i + Prm.s n (i + 1) + Prm.L n p := rfl
  have := h.hK'
  omega

/-- **At the permutation sites `(i + 1, 6)` and `(i + 1, 7)`** the parity selected by the program
is the refined oracle bit. -/
theorem bit_perm (hA : Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) {c : Fin 8} (hc : c = 6 ∨ c = 7)
    (htag : τv n p a = 8 * (i + 1) + c) :
    PrmB.oracleBit n p Uin a = ((G n p Uin a (outPos n p) : ℤ) : ZMod 2) := by
  have hlt : τv n p a < (Prm.J n + 1) * 8 := by rw [htag]; have := c.2; omega
  obtain ⟨hj, hk⟩ := digits_of_tag a hlt
  have hji : jdv n p a = i + 1 := by rw [hj, htag]; have := c.2; omega
  have hkc : kdv n p a = c := by rw [hk, htag]; have := c.2; omega
  have hKM : Prm.K₁ n p ≤ KM n p := Nat.le_add_right _ _
  -- the circuit side
  set y := encY (n := n) (p := p) (Nv n p a) i (enc_lt' (Nv n p a) i) with hy
  set x6 : ℕ := ((Enum.equiv (Equiv.sumCongr (πv n p Uin a i) (Equiv.refl (Fin (Prm.L n p))) y.1) :
    Fin _) : ℕ) with hx6
  set x7 : ℕ := ((Enum.equiv ((Equiv.sumCongr (πv n p Uin a i) (Equiv.refl (Fin (Prm.L n p)))).symm
    y.1) : Fin _) : ℕ) with hx7
  have hmask : ∀ b, b < Prm.K₁ n p → G n p Uin a b =
      (if h : b < KM n p then ((a ⟨b, by show b < KM n p + AN n p; omega⟩).val : ℤ) else 0) :=
    fun b hb => by rw [dite_eq_left (by omega), G_mask a (by omega)]
  have hpar : ∀ (x : ℕ) (q : ℕ), G n p Uin a q = x →
      ∑ b ∈ Finset.range (Prm.K₁ n p), (G n p Uin a q / 2 ^ b % 2) * G n p Uin a b =
      ∑ b ∈ Finset.range (Prm.K₁ n p), ((x : ℤ) / 2 ^ b % 2) *
        (if h : b < KM n p then ((a ⟨b, by show b < KM n p + AN n p; omega⟩).val : ℤ) else 0) :=
    fun x q hq => Finset.sum_congr rfl fun b hb => by rw [hq, hmask b (Finset.mem_range.1 hb)]
  have hsel : G n p Uin a (outPos n p) =
      (if (c : ℕ) = 6 then G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 3))
        else G n p Uin a (oP n p + i * Bsz n + (2 * Nm n + 4))) := by
    rw [out_eq a hA, valid_eq a hA, ite_eq_left hlt, one_mul, Finset.sum_eq_single i]
    · rw [hji, hkc, ite_eq_left rfl, one_mul]
      rcases hc with rfl | rfl <;> simp
    · intro j _ hji'
      rw [hji, ite_eq_right (by push_cast; omega), zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  -- the oracle side
  have ht : ((⟨i + 1, by omega⟩ : Fin (Prm.J n + 1)), c) = tgAt (Prm.J n) i c :=
    Prod.ext (Fin.ext (AddrS.tgAt_val (by omega) c).symm) rfl
  rw [AddrS.oracle_site n p Uin a (j := i + 1) (by omega) htag, ht,
    AddrS.WB_perm (Prm.famF n p) (Prm.ok n p).hd0 (PrmB.RR n p) (PrmB.Kf n) (Prm.Q n p)
      (Prm.prec n p) (Prm.bB n p) (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p) (AddrS.numOf n p a)
      (AddrS.cRB_pos' n p (i + 1)), hsel]
  rcases hc with rfl | rfl
  · rw [ite_eq_left rfl, ite_eq_left (show ((6 : Fin 8) : ℕ) = 6 from rfl),
      (blk_par hA hi (blkH_at a hA hi)).1.1,
      hpar x6 _ (idx6_eq a hA hi), cast_par a x6 _ hKM]
    unfold codePerm enumCode
    rw [dot_code (idx_lt hi _)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    rw [dite_eq_left hb', dite_eq_left (by omega)]
    rfl
  · rw [ite_eq_right (by decide), ite_eq_left rfl,
      ite_eq_right (show ¬ ((7 : Fin 8) : ℕ) = 6 by decide),
      (blk_par hA hi (blkH_at a hA hi)).2.1, hpar x7 _ (idx7_eq a hA hi), cast_par a x7 _ hKM]
    unfold codePerm enumCode
    rw [dot_code (idx_lt hi _)]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := Finset.mem_range.1 hb
    rw [dite_eq_left hb', dite_eq_left (by omega)]
    rfl

end PermBit

end AddrP

end Refined

end LinearQuerySynthesis
