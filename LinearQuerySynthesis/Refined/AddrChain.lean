/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrSem

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The values of the chain along a history

* `bL i l`: the base of the frame of level `l` in the values of the chain of `i` levels;
  **`chV_desc`**: from that base on, the values are those of the chain of `l` levels on the
  matrix `histM` reached along the history.
* `chV_sel`: the position words of the one-pass selection of a level in the values of its chain.
* **`hist_inv`**: every matrix along a history has entries at the scale of its level and lies
  within `τ₀ 17^{-l}` of a unitary.
* **`posT_perm`**: the positions `posT` of the selection program are the one-pass permutation:
  `∑_u u [pos(u) = ρ] = π(ρ)` and `pos(ρ) = π⁻¹(ρ)` as indices.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrS

open SLC XC Exec CholE Matrix ChainC Bin

section Bases

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
variable (L m d₀ W Dτ : ℕ) (s : ℕ → ℕ) (Kf : (s : ℕ) → Bin.Code 𝔽 s m) (eS : ℕ → ℕ)

/-- **The base of the frame of level `l`** in the values of the chain of `i` levels. -/
def bL : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, l => if i + 1 = l then 0 else
      inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length + bL i l

/-- **The values of the chain from the base of a level** are those of the chain of that level on
the matrix reached along the history. -/
theorem chV_desc (zs : ℕ → BGrid L m) : ∀ (i : ℕ) (U : Mat d₀ s i) (l : ℕ), l ≤ i → ∀ x,
    chV L m d₀ W Dτ s Kf eS i U zs (bL L m d₀ W Dτ s Kf eS i l + x) =
      chV L m d₀ W Dτ s Kf eS l (histM L m d₀ Dτ s Kf zs i U l) zs x
  | 0, U, l, hl, x => by
    obtain rfl : l = 0 := by omega
    rw [histM_self, bL, zero_add]
  | i + 1, U, l, hl, x => by
    rcases Nat.lt_or_ge i l with h | h
    · obtain rfl : l = i + 1 := by omega
      rw [histM_self, bL, ite_eq_left rfl, zero_add]
    · rw [bL, ite_eq_right (by omega), histM_succ Kf zs i U h, ← chV_desc zs i _ l h x]
      show seqV (inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length) _ _ _ = _
      rw [seqV, ite_eq_right (by omega)]
      congr 1
      omega

variable {L m d₀ W Dτ s Kf eS}

/-- **The position words of the selection of level `i + 1`** in the values of its chain. -/
theorem chV_sel (i : ℕ) (U : Mat d₀ s (i + 1)) (zs : ℕ → BGrid L m) {u : ℕ}
    (hu : u < dimR d₀ s i + s (i + 1)) :
    chV L m d₀ W Dτ s Kf eS (i + 1) U zs
        (i * (1 + L * m) + ((1 + L * m) + SelC.posI (dimR d₀ s i) (s (i + 1)) u)) =
      SelC.posT (dimR d₀ s i) (s (i + 1)) (eS (i + 1)) (onePassSelBits (dimR d₀ s i + s (i + 1)))
        (onePassMeshBits (dimR d₀ s i + s (i + 1)) (s (i + 1)))
        (U.submatrix finSumFinEquiv finSumFinEquiv)
        (StageC.vrOf (eS (i + 1)) (U.submatrix finSumFinEquiv finSumFinEquiv))
        (StageC.viOf (eS (i + 1)) (U.submatrix finSumFinEquiv finSumFinEquiv)) u := by
  have hdim : dimR d₀ s (i + 1) = dimR d₀ s i + s (i + 1) := rfl
  have hsel := SelC.selProg_length (k := dimR d₀ s i) (s := s (i + 1)) (e := eS (i + 1))
    (bs := onePassSelBits (dimR d₀ s i + s (i + 1)))
    (b := onePassMeshBits (dimR d₀ s i + s (i + 1)) (s (i + 1))) (W := W)
    (B := SelC.selB (dimR d₀ s i) (s (i + 1)))
  have hPL : (PL L m d₀ W Dτ s Kf eS i).length =
      (LevelC.selPL (dimR d₀ s i) (s (i + 1)) (eS (i + 1)) W).length +
        (StageC.nIn0 (dimR d₀ s i) (s (i + 1)) (1 + L * m) +
        (LevelC.stPL (dimR d₀ s i) (s (i + 1)) L m (Dτ + 5 * (i + 1)) (eS (i + 1)) W
          (Kf (s (i + 1)))).length) := by
    show (LevelC.lvP (dimR d₀ s i) (s (i + 1)) L m (Dτ + 5 * (i + 1)) (eS (i + 1)) W
      (Kf (s (i + 1)))).length = _
    simp [LevelC.lvP, LevelC.lvProg]
  have hposI : SelC.posI (dimR d₀ s i) (s (i + 1)) u < SelC.oO (dimR d₀ s i) (s (i + 1)) := by
    unfold SelC.posI SelC.oO SelC.oI; omega
  have hnW := LevelC.nW_le_oO (k := dimR d₀ s i) (s := s (i + 1))
  have hin : inCh L m d₀ s (i + 1) =
      (i + 1) * (1 + L * m) + 2 * ((dimR d₀ s i + s (i + 1)) * (dimR d₀ s i + s (i + 1))) := by
    unfold inCh; rw [hdim]
  have hnW' : StageC.nW (dimR d₀ s i) (s (i + 1)) =
      2 * ((dimR d₀ s i + s (i + 1)) * (dimR d₀ s i + s (i + 1))) := rfl
  have hx : i * (1 + L * m) + ((1 + L * m) + SelC.posI (dimR d₀ s i) (s (i + 1)) u) <
      inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length := by
    rw [hin, hPL]
    have : (LevelC.selPL (dimR d₀ s i) (s (i + 1)) (eS (i + 1)) W).length =
        SelC.oO (dimR d₀ s i) (s (i + 1)) +
          2 * ((dimR d₀ s i + s (i + 1)) * (dimR d₀ s i + s (i + 1))) -
          StageC.nW (dimR d₀ s i) (s (i + 1)) := hsel
    rw [this, Nat.succ_mul]
    omega
  have hoB : (1 + L * m) + SelC.posI (dimR d₀ s i) (s (i + 1)) u <
      LevelC.oB (dimR d₀ s i) (s (i + 1)) (1 + L * m) := by
    unfold LevelC.oB; omega
  show seqV (inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length) _ _ _ = _
  rw [seqV, ite_eq_left hx, FAv, ite_eq_right (by omega), Nat.add_sub_cancel_left, LevelC.lvVal,
    LevelC.lvV, ite_eq_right (by omega), ite_eq_left hoB, Nat.add_sub_cancel_left,
    SelC.selV_posI hu]

end Bases

section Inv

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
variable {L m d₀ Dτ : ℕ} {s : ℕ → ℕ} {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

/-- The invariant of a level-`l` matrix: entries at the scale `2^{eS l}`, within `τ₀ 17^{-l}` of a
unitary. -/
def Inv (eS : ℕ → ℕ) (τ₀ : ℝ) (l : ℕ) (U : Mat d₀ s l) : Prop :=
  (∀ x y, DenC (2 ^ eS l) (U x y)) ∧ ∃ Uc : Matrix (Fin (dimR d₀ s l)) (Fin (dimR d₀ s l)) ℂ,
    Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s l)) ℂ ∧ ‖cm U - Uc‖ ≤ τ₀ * (1 / 17) ^ l

/-- **The invariant along a history**: from a level-`i` matrix with the invariant, every matrix
reached along any history has the invariant of its level. -/
theorem hist_inv {τ₀ : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16)
    (zs : ℕ → BGrid L m) : ∀ (i : ℕ),
    (∀ l < i, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128) →
    (∀ l < i, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1))) →
    ∀ (U : Mat d₀ s i), Inv eS τ₀ i U → ∀ l ≤ i, Inv eS τ₀ l (histM L m d₀ Dτ s Kf zs i U l)
  | 0, _, _, U, hU, l, hl => by
    obtain rfl : l = 0 := by omega
    rw [histM_self]; exact hU
  | i + 1, hstep, heS, U, hU, l, hl => by
    rcases Nat.lt_or_ge i l with h | h
    · obtain rfl : l = i + 1 := by omega
      rw [histM_self]; exact hU
    rw [histM_succ Kf zs i U h]
    apply hist_inv hτ₀ hτ1 zs i (fun l hl => hstep l (by omega)) (fun l hl => heS l (by omega))
      _ _ l h
    obtain ⟨hden, Uc, hUc, hUe⟩ := hU
    have hτ0 : 0 ≤ τ₀ := by rw [hτ₀]; positivity
    set k := dimR d₀ s i with hk
    set s' := s (i + 1) with hs'
    set t := Dτ + 5 * (i + 1) with ht
    have hdim : dimR d₀ s (i + 1) = k + s' := rfl
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    rw [hdim] at h256 hsdef
    set e' : Fin k ⊕ Fin s' ≃ Fin (k + s') := finSumFinEquiv with he'
    set V' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC := U.submatrix e' e' with hV'
    set Uc' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') ℂ := Uc.submatrix e' e' with hUc'
    have hUc'u : Uc' ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s') ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
    set τ := τ₀ * (1 / 17 : ℝ) ^ (i + 1) with hτdef
    have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ ≤ τ₀ := mul_le_of_le_one_right hτ0 hp1
    have hUe' : ‖cm V' - Uc'‖ ≤ τ := by
      have e1 : cm V' - Uc' = (cm U - Uc).submatrix e' e' := by ext x y; rfl
      rw [e1]
      exact (norm_submatrix_le (cm U - Uc) e'.injective e'.injective).trans hUe
    set U' := stepM L m d₀ Dτ s Kf i U (zs (i + 1)) with hU'
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        rw [h0, zero_add] at hsdef h256
        rw [← hs'] at hsdef
        omega
      · exact h0
    have hred := Bin.reduceStepB_spec_sel (L := L) RowSelector.onePass V' (Sum.inl ⟨0, hk1⟩)
      h256 hsdef hUc'u hUe' (hτle.trans hτ1) (Kf s') t (zs (i + 1))
    set π := onePassPerm V' with hπ
    set Uc2 := feedback (permMat π⁻¹ * Uc')
      (Refined.binPhase (Kf s').coord (Kf s').α (zs (i + 1))) with hUc2
    have hUc2u : Uc2 ∈ Matrix.unitaryGroup (Fin k) ℂ :=
      feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUc'u)
        (Bin.binPhase_mem_unitaryGroup (Kf s') (zs (i + 1))) hred.1 (by norm_num)
    have hUe2 : ‖cm U' - Uc2‖ ≤ τ₀ * (1 / 17) ^ i := by
      have h17 := pow_half_le_17 Dτ i
      rw [← hτ₀] at h17
      have e17 : τ₀ * (1 / 17 : ℝ) ^ i = 17 * τ := by rw [hτdef, pow_succ]; ring
      rw [e17]
      have h2 : ‖cm U' - Uc2‖ ≤ 16 * τ + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) := hred.2
      linarith
    exact ⟨fun x y => by rw [heS i (by omega)]; exact den_stepM i U (zs (i + 1)) x y,
      Uc2, hUc2u, hUe2⟩

end Inv

section Perm

variable {k s e : ℕ}

/-- **The positions of the selection are the one-pass permutation.** For a supplied matrix `V'`
meeting the hypotheses of the one-pass selection and a label `ρ < k + s`: the sum
`∑_u u [pos(u) = ρ]` is the index of `π(ρ)` and `pos(ρ)` the index of `π⁻¹(ρ)`. -/
theorem posT_perm (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (hden : ∀ x y, DenC (2 ^ e) (V' x y)) (hs1 : 1 ≤ s) (h64 : 64 * s ≤ k + s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : ‖U‖ ≤ 1)
    {ε : ℝ} (hUe : ‖cm V' - U‖ ≤ ε) (he1 : ε ≤ 1 / 16) {ρ : ℕ} (hρ : ρ < k + s) :
    ∑ u ∈ Finset.range (k + s), SelC.indV k s e (onePassSelBits (k + s))
        (onePassMeshBits (k + s) s) V' (StageC.vrOf e V') (StageC.viOf e V') ρ u * (u : ℤ) =
      (ChildC.ix (onePassPerm V' (ChildC.toIx ρ hρ)) : ℤ) ∧
    SelC.posT k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V' (StageC.vrOf e V')
        (StageC.viOf e V') ρ = (ChildC.ix ((onePassPerm V').symm (ChildC.toIx ρ hρ)) : ℤ) := by
  have hV := StageC.vnum_of_den hden
  obtain ⟨hInd, hlen, -⟩ := onePassRows_spec V' hs1 h64 hU hUe he1
  rw [← SelC.selRowsI_eq] at hInd hlen
  have hπ : permOfList (SelC.selRowsI k s (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V') =
      onePassPerm V' := by rw [SelC.selRowsI_eq]; rfl
  refine ⟨?_, ?_⟩
  · rw [SelC.perm_sum hV hInd hlen hρ (fun u => (u : ℤ)), ← SelC.ix_perm hV hInd hρ, hπ]
  · obtain ⟨h0, h1, h2⟩ := SelC.pos_getD (bs := onePassSelBits (k + s))
      (b := onePassMeshBits (k + s) s) hV hlen hρ
    set q := (SelC.posT k s e (onePassSelBits (k + s)) (onePassMeshBits (k + s) s) V'
      (StageC.vrOf e V') (StageC.viOf e V') ρ).toNat with hq
    have hix := SelC.ix_perm hV hInd h1
    rw [h2, hπ] at hix
    have e1 : onePassPerm V' (ChildC.toIx q h1) = ChildC.toIx ρ hρ := by
      apply SelC.ix_injective
      rw [hix, ChildC.ix_toIx]
    have e2 : (onePassPerm V').symm (ChildC.toIx ρ hρ) = ChildC.toIx q h1 := by
      rw [← e1, Equiv.symm_apply_apply]
    rw [e2, ChildC.ix_toIx, hq, Int.toNat_of_nonneg h0]

end Perm

end AddrS

end Refined

end LinearQuerySynthesis
