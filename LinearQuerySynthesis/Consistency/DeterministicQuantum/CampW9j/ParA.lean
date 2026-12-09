import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.SetupA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.OutA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.BridgeA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.WordA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9d.ColAVal
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ValA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # The parity words of the column-word blocks and `col_bitA` -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined

namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireC ColS ClC

section Parity

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- The package's masses `msC` with the selection written out. -/
theorem msC_ite (i : ℕ) :
    msC (Uin := Uin) a i = ColZ.cMassZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p)
      (Prm.bR n p) (ZtL a i)
      (if (OW.kindW a : ℕ) < 4 then WpL n p r Uin a i else (WpL n p r Uin a i)ᴴ) (xL a i) := rfl

/-- The masses of a setting of the completed block with the selection written out. -/
theorem ms_ite {i : ℕ} {G' : ℕ → ℤ} {qr ρ A : ℕ}
    {SC : (ClA.aux (cP n p r (WWA n p r) i)).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2)
      (pW n p r i) (pB n p r i) (oCo n p r i) G' qr ρ (OW.kindW a : ℕ) A}
    (T : SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    T.ms = ColZ.cMassZ (k := AddrC.kL n i) (s := AddrC.sL n i) (L := Prm.L n p)
      (Prm.bR n p) (ZtL a i)
      (if (OW.kindW a : ℕ) < 4 then WpL n p r Uin a i else (WpL n p r Uin a i)ᴴ) (xL a i) := rfl

/-- The selected matrix of the completed block with the selection written out. -/
theorem vselA_ite (i : ℕ) :
    (ClA.aux (cP n p r (WWA n p r) i)).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) =
      if (OW.kindW a : ℕ) < 4 then WpL n p r Uin a i else (WpL n p r Uin a i)ᴴ := rfl

/-- The package's selected matrix `VsC` with the selection written out. -/
theorem VsC_ite (i : ℕ) :
    VsC (Uin := Uin) a i =
      if (OW.kindW a : ℕ) < 4 then WpL n p r Uin a i else (WpL n p r Uin a i)ᴴ := rfl

/-- The mask words of the stage (the package's `WireC.mask_hC` for `GCA`). -/
theorem mask_hCA : ∀ (m : ℕ)
    (hm : m < Prm.K₁ n p + CoefW.KW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)),
    GCA n p r Uin a m = ((OW.maskW a ⟨m, hm⟩).val : ℤ) := fun m hm => by
  rw [GCA_mask a (show m < KMc n p r from hm)]
  have hw : m < OW.width n p r := lt_of_lt_of_le hm (Nat.le_add_right _ _)
  unfold OW.bitAt OW.maskW
  rw [dite_eq_left hw]
  rfl

/-- The outputs of the completed block vanish off the eliminated labels (the package's
`CIn.g_zero`). -/
theorem gzeroA {i : ℕ} {G' : ℕ → ℤ}
    {SC : (ClA.aux (cP n p r (WWA n p r) i)).CIn (pq n p r) (pρ n p r i) (KMc n p r + 2)
      (pW n p r i) (pB n p r i) (oCo n p r i) G' (qW a) (Xc a i) (OW.kindW a : ℕ) (AW n p r)}
    (T : SC.SpecZ (WpL n p r Uin a i) (czL n p r a i) (ZtL a i) (xL a i)) :
    (∀ i' : Fin (ClA.aux (cP n p r (WWA n p r) i)).s, xL a i ≠ Sum.inl (Sum.inr i')) →
      ∀ h < (ClA.aux (cP n p r (WWA n p r) i)).L, ∀ a' < (ClA.aux (cP n p r (WWA n p r) i)).k,
        ∀ q < 2, G' ((ClA.aux (cP n p r (WWA n p r) i)).gP (oCo n p r i) h a' q) = 0 := by
  intro hx h hL a' ha' q hq
  refine SC.g_zero ?_ hL ha' hq
  have hk' : (ClA.aux (cP n p r (WWA n p r) i)).k = AddrC.kL n i := rfl
  have hd' : (ClA.aux (cP n p r (WWA n p r) i)).d = AddrC.kL n i + AddrC.sL n i := rfl
  have hρ := T.hρx
  revert hρ hx
  rcases xL a i with (b | i') | l <;> intro hx hρ
  · have hb := b.2
    have e : Xc a i = (b : ℕ) := hρ
    omega
  · exact absurd rfl (hx i')
  · have e : Xc a i = AddrC.kL n i + AddrC.sL n i + (l : ℕ) := hρ
    omega

/--
 **The first parity word of the block of level `i + 1`** is the parity of the mask with the
first column word of `oracleBitWireA` (`par_col1_w`).
-/
theorem par_col1A (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordA₁ (OWA.cwP n p r) (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (amsC (Uin := Uin) a i)
        (lgC (0 : Fin (AddrC.kL n i))) (OW.offW a)) (OW.maskW a)).val : ℤ) =
      GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i)) % 2 := by
  obtain ⟨S, T, hsum, -⟩ := col_setupA a hA hi
  have hms : T.ms = msC (Uin := Uin) a i := (ms_ite a T).trans (msC_ite a i).symm
  have hm : ∀ y, 0 ≤ msC (Uin := Uin) a i y := ColZ.cMassZ_nonneg _ _ _ _
  have hph : ∀ y, phC (Uin := Uin) a i y < Prm.B n p := ColZ.cPhZ_lt _ _ _ _ _ _
  have hS : ∑ y, msC (Uin := Uin) a i y ≤ 1 := by rw [← hms]; exact hsum
  obtain ⟨hk1D, hk1a, hk1b⟩ := ClC.CPar.k1N_spec (C := ClA.aux (cP n p r (WWA n p r) i))
    (ρ := Xc a i) (gv := S.cin.gW) S.cin.tQ
  have hk1c : S.cin.k1 < Enum.card ((Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) :=
    Nat.lt_succ_of_le hk1D
  have hx₁ : ((Enum.equiv (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩ :
      (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) : Fin _) : ℕ) = S.cin.k1 := by
    rw [Equiv.apply_symm_apply]
  have hFN : (ClA.aux (cP n p r (WWA n p r) i)).FN (Xc a i) S.cin.gW S.cin.k1 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) S.cin.k1 := by
    rw [← hms]; exact T.FN_Fc hk1D
  have hFR : (ClA.aux (cP n p r (WWA n p r) i)).FRN (Xc a i) S.cin.gW S.cin.k1 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) (S.cin.k1 + 1) := by
    rw [← hms]; exact T.FRN_Fc hk1D
  have ht : ((OW.offW a : Fin _) : ℕ) = (ClA.aux (cP n p r (WWA n p r) i)).tN (qW a) :=
    (qW_fields a (WWA n p r) i).1.symm
  have h1 : ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i)
      (Enum.equiv (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩ :
        (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit)) ≤ (OW.offW a : ℕ) := by
    rw [hx₁, ← hFN, ht]; exact hk1a
  have h2 : ((OW.offW a : Fin _) : ℕ) < ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i)
      ((Enum.equiv (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩ :
        (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) : ℕ) + 1) := by
    rw [hx₁, ← hFR, ht]; exact hk1b
  obtain ⟨r1, r2, -⟩ := recOfR_col (Q := Prm.Q n p) (B := Prm.B n p) hm hS hph
    (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩)
  rw [hx₁, ← hFN] at r1
  rw [hx₁, ← hFR, ← hFN] at r2
  -- the amplitude bridge
  have hz : zOfB (cP n p r (WWA n p r) i).bR (GCA n p r Uin a)
      ((cP n p r (WWA n p r) i).sP (oCo n p r i) 4) ((cP n p r (WWA n p r) i).sP (oCo n p r i) 5) =
      amsC (Uin := Uin) a i (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩) := by
    rw [← S.z1_ext]
    refine (ampC_zOfB (C := ClA.aux (cP n p r (WWA n p r) i)) (κ := (OW.kindW a : ℕ))
      (Wm := WpL n p r Uin a i) (AddrC.KcL n i) (OW.zAt a (i + 1)) (x := xL a i) S.cin.hk
      (fun i' hx h hL a' q hq => T.g_mid hx hL a' hq) (gzeroA a T) hk1c
      ((S.sP_eq (j := 4) (by norm_num)).trans S.X1)
      ((S.sP_eq (j := 5) (by norm_num)).trans S.Y1)).trans ?_
    exact congrArg (fun V => colAmpsQB (L := Prm.L n p) (Prm.bR n p) (PrmB.bZ n p)
      (AddrC.KcL n i) V (xL a i) (OW.zAt a (i + 1)) (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩))
      ((vselA_ite a i).trans (VsC_ite a i).symm)
  have hw : wordA₁ (OWA.cwP n p r) (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (amsC (Uin := Uin) a i)
        (lgC (0 : Fin (AddrC.kL n i))) (OW.offW a) =
      Fin.append (natBits (Prm.K₁ n p) (ColS.codeV ((Prm.L n p + 1) * AddrC.kL n i) S.cin.k1))
        (OWA.cwP n p r (recOfR (Prm.Q n p) (Prm.B n p) (recsC (Uin := Uin) a i)
          (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩))
          (amsC (Uin := Uin) a i (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩))) := by
    have := wordA₁_col (K₁ := Prm.K₁ n p) (OWA.cwP n p r) hm hS (phC (Uin := Uin) a i)
      (amsC (Uin := Uin) a i) (OW.offW a) (Enum.equiv.symm ⟨S.cin.k1, hk1c⟩) h1 h2
    rw [hx₁] at this
    exact this
  rw [hw]
  refine (dot_cwA' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ _ r1 r2 (OW.maskW a) (GCA n p r Uin a) (mask_hCA a)).trans ?_
  rw [S.P1W_val, hz]
  rfl

/--
 **The second parity word of the block of level `i + 1`** is the parity of the mask with the
second column word of `oracleBitWireA` (`par_col2_w`).
-/
theorem par_col2A (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) [NeZero (AddrC.kL n i)] :
    ((dot (wordA₂ (OWA.cwP n p r) (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (amsC (Uin := Uin) a i) (OW.labW a))
        (OW.maskW a)).val : ℤ) =
      GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) + 1) % 2 := by
  obtain ⟨S, T, hsum, -⟩ := col_setupA a hA hi
  have hms : T.ms = msC (Uin := Uin) a i := (ms_ite a T).trans (msC_ite a i).symm
  have hm : ∀ y, 0 ≤ msC (Uin := Uin) a i y := ColZ.cMassZ_nonneg _ _ _ _
  have hph : ∀ y, phC (Uin := Uin) a i y < Prm.B n p := ColZ.cPhZ_lt _ _ _ _ _ _
  have hS : ∑ y, msC (Uin := Uin) a i y ≤ 1 := by rw [← hms]; exact hsum
  have hk2D : S.cin.k2 ≤ (ClA.aux (cP n p r (WWA n p r) i)).D := ClC.CPar.x2N_le (qW a)
  have hk2c : S.cin.k2 < Enum.card ((Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) :=
    Nat.lt_succ_of_le hk2D
  have hlb : bitsNat (OW.labW a) = (ClA.aux (cP n p r (WWA n p r) i)).NN (qW a) :=
    (qW_fields a (WWA n p r) i).2.symm
  have hx2 : ColS.x2V ((Prm.L n p + 1) * AddrC.kL n i) (bitsNat (OW.labW a)) = S.cin.k2 := by
    rw [hlb]; rfl
  have hdec : decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p) (0 : Fin (AddrC.kL n i)) (OW.labW a) =
      Enum.equiv.symm ⟨S.cin.k2, hk2c⟩ := by
    rw [Equiv.eq_symm_apply]; apply Fin.ext; rw [ColS.decCol_idx, hx2]
  have hx₂ : ((Enum.equiv (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩ :
      (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit) : Fin _) : ℕ) = S.cin.k2 := by
    rw [Equiv.apply_symm_apply]
  have hFN : (ClA.aux (cP n p r (WWA n p r) i)).FN (Xc a i) S.cin.gW S.cin.k2 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) S.cin.k2 := by
    rw [← hms]; exact T.FN_Fc hk2D
  have hFR : (ClA.aux (cP n p r (WWA n p r) i)).FRN (Xc a i) S.cin.gW S.cin.k2 =
      ColS.Fc (Prm.Q n p) (msC (Uin := Uin) a i) (S.cin.k2 + 1) := by
    rw [← hms]; exact T.FRN_Fc hk2D
  obtain ⟨r1, r2, -⟩ := recOfR_col (Q := Prm.Q n p) (B := Prm.B n p) hm hS hph
    (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩)
  rw [hx₂, ← hFN] at r1
  rw [hx₂, ← hFR, ← hFN] at r2
  -- the amplitude bridge
  have hz : zOfB (cP n p r (WWA n p r) i).bR (GCA n p r Uin a)
      ((cP n p r (WWA n p r) i).sP (oCo n p r i) 10)
      ((cP n p r (WWA n p r) i).sP (oCo n p r i) 11) =
      amsC (Uin := Uin) a i (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩) := by
    rw [← S.z2_ext]
    refine (ampC_zOfB (C := ClA.aux (cP n p r (WWA n p r) i)) (κ := (OW.kindW a : ℕ))
      (Wm := WpL n p r Uin a i) (AddrC.KcL n i) (OW.zAt a (i + 1)) (x := xL a i) S.cin.hk
      (fun i' hx h hL a' q hq => T.g_mid hx hL a' hq) (gzeroA a T) hk2c
      ((S.sP_eq (j := 10) (by norm_num)).trans S.X2)
      ((S.sP_eq (j := 11) (by norm_num)).trans S.Y2)).trans ?_
    exact congrArg (fun V => colAmpsQB (L := Prm.L n p) (Prm.bR n p) (PrmB.bZ n p)
      (AddrC.KcL n i) V (xL a i) (OW.zAt a (i + 1)) (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩))
      ((vselA_ite a i).trans (VsC_ite a i).symm)
  have hw : wordA₂ (OWA.cwP n p r) (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
        (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (amsC (Uin := Uin) a i) (OW.labW a) =
      Fin.append (natBits (Prm.K₁ n p) 0)
        (OWA.cwP n p r (recOfR (Prm.Q n p) (Prm.B n p) (recsC (Uin := Uin) a i)
          (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩))
          (amsC (Uin := Uin) a i (Enum.equiv.symm ⟨S.cin.k2, hk2c⟩))) := by
    rw [wordA₂_eq, hdec]
  rw [hw]
  refine (dot_cwA' (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r)
    (β := Prm.D n p + 3) _ _ _ r1 r2 (OW.maskW a) (GCA n p r Uin a) (mask_hCA a)).trans ?_
  rw [S.P2W_val, hz, Prm.bsum_zero, zero_add]
  rfl

/-- **The hypothesis `ColAPar` holds at every level `i + 1 ≤ J`.** -/
theorem colAPar_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) : ColAPar n p r Uin a i := by
  have : NeZero (AddrC.kL n i) := ⟨(kL_pos (n := n) i).ne'⟩
  exact ⟨par_col1A a hA hi, par_col2A a hA hi⟩

/--
 **`WireBA.col_bitA`** (unfolded): the column slot computes the new oracle on the
column kinds at the depths `1, …, J`.
-/
theorem col_bitA_w (hA : AddrP.AdmW n p Uin) (h1 : 1 ≤ OW.depthW a)
    (hk : (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
      (OW.kindW a : ℕ) = 5) :
    OWA.oracleBitWireA n p r Uin a = ((GCA n p r Uin a (outCA n p r) : ℤ) : ZMod 2) :=
  col_bitA_of a hA h1 hk fun _ hi _ => colAPar_w a hA hi

end Parity

end WireCA

end Refined

end LinearQuerySynthesis
