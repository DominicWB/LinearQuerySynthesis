/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.ColStageP

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# The column stage of the raw-address circuit: the inputs

* `AddrC.srcC`: the variable of the first stage read by an input word of the column stage;
* `AddrC.GC`: the values of the column stage at an address;
* the input words: the mask, the validity bit, the level and kind digits, and for every level
  `i + 1 ≤ J` the label `ρ`, the offset, the label word of the encoder register, the numerators of
  the permuted matrix `P_π⁻¹ V` of the level (`GC_w`) and the bits of the phase exponents `c_j` of
  the grid point of the level (`GC_b`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace AddrC

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC

section Source

variable (n p : ℕ)

/-- The number of grid words of a level. -/
abbrev nZL : ℕ := 1 + Prm.L n p * fieldDeg n

/-- The base of the frame of the program of level `i + 1` in the values of the first stage. -/
abbrev fB (i : ℕ) : ℕ :=
  AddrP.oA n p + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
    (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) + i * nZL n p)

/-- The base of the stage block of level `i + 1` in the values of the first stage. -/
abbrev sB (i : ℕ) : ℕ := fB n p i + LevelC.oB (kL n i) (sL n i) (nZL n p)

/-- **The variable of the first stage read by the input word `r` of level `i + 1`**: the digits of
the label, the offset and the label word of the encoder register, the input words of the stage
block (interleaved real and imaginary parts), the bits of the phase exponents. -/
def srcL (i r : ℕ) : ℕ :=
  if r = 0 then AddrP.pρ n p (i + 1)
  else if r = 1 then AddrP.dg n p (AddrP.lbase n p (i + 1) + 7)
  else if r = 2 then AddrP.dg n p (AddrP.lbase n p (i + 1) + 10)
  else if r < 3 + nWL n i then
    sB n p i + (if (r - 3) % 2 = 0 then (r - 3) / 2 else dL n i * dL n i + (r - 3) / 2)
  else sB n p i + (StageC.nW (kL n i) (sL n i) + PhaseC.bI (nZL n p) (sL n i) (eK n p)
    ((r - 3 - nWL n i) / eK n p) ((r - 3 - nWL n i) % eK n p))

/-- The variable read by the input word `q` of the levels below `i`. -/
def srcB : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, q => if iB n p i ≤ q then srcL n p i (q - iB n p i) else srcB i q

/-- **The variable of the first stage read by the input word `q`.** -/
def srcC (q : ℕ) : ℕ :=
  if q < KMc n p then q
  else if q = KMc n p then AddrP.oV n p + AddrP.AN n p
  else if q = KMc n p + 1 then AddrP.dg n p (AddrP.fU n p + 2)
  else if q = KMc n p + 2 then AddrP.dg n p (AddrP.fU n p + 1)
  else srcB n p (Prm.J n) q

theorem srcB_at {i r : ℕ} (hr : r < nB n p i) :
    ∀ j, i < j → srcB n p j (iB n p i + r) = srcL n p i r
  | 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, h => by
    rw [srcB]
    rcases Nat.lt_or_ge i j with h' | h'
    · have : iB n p (i + 1) ≤ iB n p j := iB_mono n p h'
      simp only [iB] at this
      rw [ite_eq_right (by omega)]
      exact srcB_at hr j h'
    · obtain rfl : i = j := by omega
      rw [ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem srcC_at {i r : ℕ} (hi : i < Prm.J n) (hr : r < nB n p i) :
    srcC n p (iB n p i + r) = srcL n p i r := by
  have := iB_ge n p i
  rw [srcC, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  exact srcB_at n p hr _ hi

variable (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- The input words of the stage. -/
noncomputable def xC (q : ℕ) : ℤ := if q < nC n p then AddrP.G n p Uin a (srcC n p q) else 0

/-- **The values of the column stage.** -/
noncomputable def GC : ℕ → ℤ := xletsEval (progC n p) (xC n p Uin a) (nC n p)

/-- The encoder register of level `i + 1` of the address. -/
noncomputable abbrev yE (i : ℕ) :
    AddrS.ERg (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.KW n p) (Prm.Q n p) (Prm.d₀ n) (Prm.s n) i :=
  AddrP.encY (n := n) (p := p) (AddrP.Nv n p a) i (AddrP.enc_lt' (AddrP.Nv n p a) i)

/-- The matrix of level `i + 1` along the history of the address, as a block matrix. -/
noncomputable abbrev VL (i : ℕ) :
    Matrix (Fin (kL n i) ⊕ Fin (sL n i)) (Fin (kL n i) ⊕ Fin (sL n i)) QC :=
  (AddrP.Mh n p Uin a (i + 1)).submatrix finSumFinEquiv finSumFinEquiv

/-- The permuted matrix `P_π⁻¹ V` of level `i + 1` (one-pass permutation `π`). -/
noncomputable abbrev WpL (i : ℕ) :
    Matrix (Fin (kL n i) ⊕ Fin (sL n i)) (Fin (kL n i) ⊕ Fin (sL n i)) QC :=
  permRowsQ (onePassPerm (VL n p Uin a i)) (VL n p Uin a i)

/-- The code of level `i + 1`. -/
abbrev KcL (i : ℕ) := PrmB.Kf n (sL n i)

/-- The phase exponents of level `i + 1` at the grid point of the address. -/
noncomputable def czL (i j : ℕ) : ℕ :=
  if h : j < sL n i then
    (pairB (freqB (L := Prm.L n p) (KcL n i).coord (KcL n i).α ⟨j, h⟩) (AddrP.zsv n p a (i + 1))).val
  else 0

variable {n p Uin}

theorem GC_fix : XIsFix (progC n p) (GC n p Uin a) (nC n p) :=
  fix_xletsEval _ _ _ (progC_ok n p)

theorem GC_inp {q : ℕ} (hq : q < nC n p) : GC n p Uin a q = AddrP.G n p Uin a (srcC n p q) := by
  rw [GC, xletsEval_lt _ _ _ hq, xC, ite_eq_left hq]

theorem nC_ge : KMc n p + 3 ≤ nC n p := iB_ge n p _

theorem GC_mask {b : ℕ} (hb : b < KMc n p) :
    GC n p Uin a b = ((a ⟨b, by
      have e : KMc n p = AddrP.KM n p := rfl
      show b < AddrP.KM n p + AddrP.AN n p; omega⟩).val : ℤ) := by
  have e : KMc n p = AddrP.KM n p := rfl
  have := nC_ge (n := n) (p := p)
  rw [GC_inp a (by omega), srcC, ite_eq_left hb]
  exact AddrP.G_mask a (by omega)

theorem GC_valid (hA : AddrP.Adm n p Uin) :
    GC n p Uin a (KMc n p) = if AddrP.τv n p a < (Prm.J n + 1) * 8 then 1 else 0 := by
  have := nC_ge (n := n) (p := p)
  rw [GC_inp a (by omega), srcC, ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  exact AddrP.valid_eq a hA

theorem GC_level (hA : AddrP.Adm n p Uin) : GC n p Uin a (KMc n p + 1) = AddrP.jdv n p a := by
  have := nC_ge (n := n) (p := p)
  rw [GC_inp a (by omega), srcC, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    AddrP.G_dg a hA (AddrP.radOK n p) (by rw [AddrP.FD_eq]; omega), AddrP.digits_tag]
  rfl

theorem GC_kind (hA : AddrP.Adm n p Uin) : GC n p Uin a (KMc n p + 2) = AddrP.kdv n p a := by
  have := nC_ge (n := n) (p := p)
  rw [GC_inp a (by omega), srcC, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl, AddrP.G_dg a hA (AddrP.radOK n p) (by rw [AddrP.FD_eq]; omega), AddrP.digits_tag]
  rfl

theorem nB_pos (i : ℕ) : 3 ≤ nB n p i := by unfold nB; omega

theorem GC_lvl {i r : ℕ} (hi : i < Prm.J n) (hr : r < nB n p i) :
    GC n p Uin a (iB n p i + r) = AddrP.G n p Uin a (srcL n p i r) := by
  have := iB_le n p hi
  rw [GC_inp a (by omega), srcC_at n p hi hr]

theorem dg_enc {i j : ℕ} (hi : i < Prm.J n) (hj : j < Prm.L n p * fieldDeg n + 16) :
    AddrP.lbase n p (i + 1) + j < AddrP.FD n p := by
  have := AddrP.lbase_add n p (l := i + 1) (by omega) (by omega) hj
  rw [AddrP.FD_eq]; omega

/-- The label `ρ` of the encoder register of level `i + 1`. -/
theorem GC_rho (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (iB n p i) = (((Enum.equiv (yE n p a i).1 : Fin _) : ℕ) : ℤ) := by
  have h := GC_lvl (Uin := Uin) a hi (r := 0) (by have := nB_pos (n := n) (p := p) i; omega)
  rw [Nat.add_zero] at h
  rw [h, srcL, ite_eq_left rfl]
  unfold AddrP.pρ
  rw [AddrP.G_dg a hA (AddrP.radOK n p) (dg_enc hi (by omega)), AddrP.digits_label _ hi]

/-- The offset of the encoder register of level `i + 1`. -/
theorem GC_off (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (iB n p i + 1) = (((yE n p a i).2.1.2.2.2.1 : ℕ) : ℤ) := by
  rw [GC_lvl a hi (by have := nB_pos (n := n) (p := p) i; omega), srcL, ite_eq_right (by omega),
    ite_eq_left rfl, AddrP.G_dg a hA (AddrP.radOK n p) (dg_enc hi (by omega)),
    AddrP.digits_encAt _ hi (by omega), (Dig.encD_small _).2.2.1]

/-- The label word of the encoder register of level `i + 1`. -/
theorem GC_lab (hA : AddrP.Adm n p Uin) {i : ℕ} (hi : i < Prm.J n) :
    GC n p Uin a (iB n p i + 2) = (((Enum.equiv (yE n p a i).2.1.2.2.1.1 : Fin _) : ℕ) : ℤ) := by
  rw [GC_lvl a hi (by have := nB_pos (n := n) (p := p) i; omega), srcL, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl, AddrP.G_dg a hA (AddrP.radOK n p) (dg_enc hi (by omega)),
    AddrP.digits_encAt _ hi (by omega), (Dig.encD_small _).2.2.2.1]

end Source

/-! ### The stage block of a level in the first stage -/

section Frame

variable {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (PrmB.width n p) → ZMod 2)

/-- **The values of the stage block of level `i + 1`** in the first stage: the values `stV` of the
stage program on the permuted matrix and the grid point of the level. -/
theorem G_stage (hA : AddrP.Adm n p Uin) {i v : ℕ} (hi : i < Prm.J n)
    (hv : v < StageC.nIn0 (kL n i) (sL n i) (nZL n p) + PhaseC.nPh (sL n i) (eK n p)) :
    AddrP.G n p Uin a (sB n p i + v) =
      LevelC.lvVal (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
        (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i)) (VL n p Uin a i)
        (AddrP.zsv n p a (i + 1)) (LevelC.oB (kL n i) (sL n i) (nZL n p) + v) := by
  have h2 := AddrP.bL_frame (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n) (W := PrmB.Wh n p)
    (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) (Prm.J n) (i + 1)
    (by omega)
  have h3 := AddrP.chP_succ_length (L := Prm.L n p) (m := fieldDeg n) (d₀ := Prm.d₀ n)
    (W := PrmB.Wh n p) (Dτ := Prm.Dτ n p) (s := Prm.s n) (Kf := PrmB.Kf n) (eS := PrmB.eS n p) i
  have hPL : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) i).length =
      (LevelC.selPL (kL n i) (sL n i) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)).length +
        (StageC.nIn0 (kL n i) (sL n i) (nZL n p) +
        (LevelC.stPL (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
          (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i))).length) := by
    show (LevelC.lvP (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
      (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i))).length = _
    simp [LevelC.lvP, LevelC.lvProg]
  have hsel := SelC.selProg_length (k := kL n i) (s := sL n i) (e := PrmB.eS n p (i + 1))
    (bs := onePassSelBits (kL n i + sL n i))
    (b := onePassMeshBits (kL n i + sL n i) (sL n i)) (W := PrmB.Wh n p)
    (B := SelC.selB (kL n i) (sL n i))
  have hst := StageC.stProg_length (k := kL n i) (s := sL n i) (nZ := nZL n p) (K := eK n p)
    (q := phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1)))
    (a := PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (sL n i)))
    (wr := PhaseC.rootRe (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1))) (eK n p))
    (wi := PhaseC.rootIm (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1))) (eK n p))
    (e := PrmB.eS n p (i + 1)) (f := cholBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1)))
    (b := stepBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1))) (w := PrmB.Wh n p)
  have hstL : (LevelC.stPL (kL n i) (sL n i) (Prm.L n p) (fieldDeg n) (Prm.Dτ n p + 5 * (i + 1))
      (PrmB.eS n p (i + 1)) (PrmB.Wh n p) (PrmB.Kf n (sL n i))).length =
      PhaseC.nPh (sL n i) (eK n p) + ChildC.nI (kL n i) (sL n i) +
        (ChildC.childProg (kL n i) (sL n i) (PrmB.eS n p (i + 1))
          (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1)))
          (cholBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1)))
          (stepBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1))) (PrmB.Wh n p)).length := hst
  have hselL : (LevelC.selPL (kL n i) (sL n i) (PrmB.eS n p (i + 1)) (PrmB.Wh n p)).length =
      SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i)) -
        StageC.nW (kL n i) (sL n i) := hsel
  have hnW : StageC.nW (kL n i) (sL n i) = 2 * ((kL n i + sL n i) * (kL n i + sL n i)) := rfl
  have hin : inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) =
      (i + 1) * nZL n p + 2 * ((kL n i + sL n i) * (kL n i + sL n i)) := rfl
  have hoB : LevelC.oB (kL n i) (sL n i) (nZL n p) =
      nZL n p + (SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i))) := rfl
  have hnIn : StageC.nIn0 (kL n i) (sL n i) (nZL n p) = StageC.nW (kL n i) (sL n i) + nZL n p := rfl
  have hx : i * nZL n p + (LevelC.oB (kL n i) (sL n i) (nZL n p) + v) <
      inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
        (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
          (PrmB.eS n p) i).length := by
    have hlen : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
        (PrmB.Kf n) (PrmB.eS n p) i).length =
        (SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i)) -
          StageC.nW (kL n i) (sL n i)) + (StageC.nIn0 (kL n i) (sL n i) (nZL n p) +
          (PhaseC.nPh (sL n i) (eK n p) + ChildC.nI (kL n i) (sL n i) +
            (ChildC.childProg (kL n i) (sL n i) (PrmB.eS n p (i + 1))
              (phaseBits (sL n i) (eK n p) (Prm.Dτ n p + 5 * (i + 1)))
              (cholBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1)))
              (stepBits (kL n i) (sL n i) (Prm.Dτ n p + 5 * (i + 1))) (PrmB.Wh n p)).length)) := by
      rw [hPL, hselL, hstL]
    have hq : (i + 1) * nZL n p = i * nZL n p + nZL n p := Nat.succ_mul _ _
    rw [hnIn] at hv
    omega
  have e : sB n p i + v = AddrP.oA n p + (AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p)
      (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
        (i * nZL n p + (LevelC.oB (kL n i) (sL n i) (nZL n p) + v))) := by
    unfold sB fB; ring
  have hlt : AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
      (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
        (i * nZL n p + (LevelC.oB (kL n i) (sL n i) (nZL n p) + v)) <
      AddrP.nCh n p + (AddrP.chainP n p).length := by
    have h4 : (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
        (PrmB.Kf n) (PrmB.eS n p) i).length ≤ (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p)
        (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (i + 1)).length := by
      rw [h3]; exact Nat.le_add_right _ _
    calc _ < AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
          (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
            (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
              (PrmB.Kf n) (PrmB.eS n p) i).length) := Nat.add_lt_add_left hx _
      _ ≤ AddrS.bL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (i + 1) +
          (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
            (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
              (PrmB.Kf n) (PrmB.eS n p) (i + 1)).length) := by
          have := Nat.add_le_add_left h4 (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1))
          exact Nat.add_le_add_left this _
      _ ≤ _ := h2
  rw [e, AddrP.G_chain a hA (AddrP.radOK n p) _ hlt, AddrP.CV,
    AddrS.chV_desc _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
  show seqV (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (i + 1) +
    (PL (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n)
      (PrmB.eS n p) i).length) _ _ _ = _
  have hz : i * (1 + Prm.L n p * fieldDeg n) = i * nZL n p := rfl
  rw [seqV, ite_eq_left hx, FAv, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The values of the program of one level from the stage block on are those of the stage. -/
theorem lvVal_oB {𝔽 : Type*} [Field 𝔽] {k s L m t e W : ℕ} (Kc : Bin.Code 𝔽 s m)
    (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (z : BGrid L m) (v : ℕ) :
    LevelC.lvVal k s L m t e W Kc V' z (LevelC.oB k s (1 + L * m) + v) =
      StageC.stV k s (1 + L * m) (estar L) (phaseBits s (estar L) t) e (cholBits k s t)
        (stepBits k s t) W (PhaseC.codeCoef (L := L) Kc) (rootQ (phaseBits s (estar L) t) (estar L))
        (PhaseC.gridWord z) (StageC.vrOf e (permRowsQ (onePassPerm V') V'))
        (StageC.viOf e (permRowsQ (onePassPerm V') V')) v := by
  unfold LevelC.lvVal LevelC.lvV
  rw [ite_eq_right (by unfold LevelC.oB; omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- **The matrix words of the stage block of level `i + 1`**: the numerators of the permuted
matrix. -/
theorem G_mat (hA : AddrP.Adm n p Uin) {i x y : ℕ} (hi : i < Prm.J n) (hx : x < dL n i)
    (hy : y < dL n i) :
    AddrP.G n p Uin a (sB n p i + (x * dL n i + y)) =
        StageC.vrOf (PrmB.eS n p (i + 1)) (WpL n p Uin a i) x y ∧
      AddrP.G n p Uin a (sB n p i + (dL n i * dL n i + (x * dL n i + y))) =
        StageC.viOf (PrmB.eS n p (i + 1)) (WpL n p Uin a i) x y := by
  unfold dL at hx hy ⊢
  have h1 := CholC.lt_block hx hy
  have hnIn : StageC.nIn0 (kL n i) (sL n i) (nZL n p) = StageC.nW (kL n i) (sL n i) + nZL n p := rfl
  have hnW : StageC.nW (kL n i) (sL n i) = 2 * ((kL n i + sL n i) * (kL n i + sL n i)) := rfl
  have hoB : LevelC.oB (kL n i) (sL n i) (nZL n p) =
      nZL n p + (SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i))) := rfl
  have hv1 : x * (kL n i + sL n i) + y <
      StageC.nIn0 (kL n i) (sL n i) (nZL n p) + PhaseC.nPh (sL n i) (eK n p) := by
    rw [hnIn, hnW]; omega
  have hv2 : (kL n i + sL n i) * (kL n i + sL n i) + (x * (kL n i + sL n i) + y) <
      StageC.nIn0 (kL n i) (sL n i) (nZL n p) + PhaseC.nPh (sL n i) (eK n p) := by
    rw [hnIn, hnW]; omega
  constructor
  · rw [G_stage a hA hi hv1, lvVal_oB, StageC.stV_lt_nW (by rw [hnW]; omega), ChildC.inpC,
      ite_eq_left h1, (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2]
  · rw [G_stage a hA hi hv2, lvVal_oB, StageC.stV_lt_nW (by rw [hnW]; omega), ChildC.inpC,
      ite_eq_right (by omega), ite_eq_left (by omega),
      Nat.add_sub_cancel_left, (CholC.div_mod_block hy).1, (CholC.div_mod_block hy).2]

/-- **The bits of the phase exponents of level `i + 1`** in the stage block. -/
theorem G_bit (hA : AddrP.Adm n p Uin) {i j b : ℕ} (hi : i < Prm.J n) (hj : j < sL n i)
    (hb : b < eK n p) :
    AddrP.G n p Uin a (sB n p i + (StageC.nW (kL n i) (sL n i) +
        PhaseC.bI (nZL n p) (sL n i) (eK n p) j b)) =
      ((czL n p a i j / 2 ^ b % 2 : ℕ) : ℤ) := by
  have hnIn : StageC.nIn0 (kL n i) (sL n i) (nZL n p) = StageC.nW (kL n i) (sL n i) + nZL n p := rfl
  have hoB : LevelC.oB (kL n i) (sL n i) (nZL n p) =
      nZL n p + (SelC.oO (kL n i) (sL n i) + 2 * ((kL n i + sL n i) * (kL n i + sL n i))) := rfl
  have h1 := CholC.lt_block hj hb
  have hbI : PhaseC.bI (nZL n p) (sL n i) (eK n p) j b < nZL n p + PhaseC.nPh (sL n i) (eK n p) := by
    unfold PhaseC.bI PhaseC.nPh; omega
  rw [G_stage a hA hi (by rw [hnIn]; omega), lvVal_oB,
    Nat.add_comm (StageC.nW _ _), StageC.stV_ph hbI, PhaseC.phV_b hj hb, PhaseC.bV]
  have hc := StageC.cV_code (L := Prm.L n p) (PrmB.Kf n (sL n i)) (AddrP.zsv n p a (i + 1)) ⟨j, hj⟩
  have h0 : 0 ≤ PhaseC.cV (nZL n p) (eK n p) (PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (sL n i)))
      (PhaseC.gridWord (AddrP.zsv n p a (i + 1))) j :=
    Int.emod_nonneg _ (by positivity)
  have e : PhaseC.cV (nZL n p) (eK n p) (PhaseC.codeCoef (L := Prm.L n p) (PrmB.Kf n (sL n i)))
      (PhaseC.gridWord (AddrP.zsv n p a (i + 1))) j = ((czL n p a i j : ℕ) : ℤ) := by
    rw [← Int.toNat_of_nonneg h0]
    congr 1
    rw [czL, dite_eq_left hj]
    exact hc
  rw [e]
  push_cast
  rfl

end Frame

end AddrC

end Refined

end LinearQuerySynthesis
