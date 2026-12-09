import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.RangeA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9d.OracleARead
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW9j.ValA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW

/-! # The output of the column stage `WireCA` is the new oracle bit -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Refined


namespace WireCA

open SLC SLC.WExp XC Exec FbC Bin CholE Matrix ChainC WireC

section Output

variable {n p r : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
  (a : Fin (OW.width n p r) → ZMod 2)

/-- **The amplitudes of the column records read by the block of level `i + 1`**: the companion's
amplitudes of the selected matrix `W` or `W†` at the index of the column number and the grid point
of the level. -/
noncomputable abbrev amsC (i : ℕ) : (Fin (Prm.L n p + 1) × Fin (AddrC.kL n i)) ⊕ Unit → QC :=
  colAmpsQB (L := Prm.L n p) (Prm.bR n p) (PrmB.bZ n p) (AddrC.KcL n i) (VsC (Uin := Uin) a i)
    (xL a i) (OW.zAt a (i + 1))

/-- The companion's column amplitudes read by the oracle at a column site. -/
theorem stage_colInA {i : ℕ} (hx : Xv a < AddrC.kL n i + AddrC.sL n i + Prm.L n p)
    [NeZero (AddrC.kL n i)] :
    (qAmpB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p)
        (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (i + 1)
        (WireP.Mh n p r Uin a (i + 1))).1.colIn
        (OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx) (OW.zAt a (i + 1)) =
      colAmpsQB (L := Prm.L n p) (Prm.bR n p) (PrmB.bZ n p) (AddrC.KcL n i) (WpL n p r Uin a i)
        (xL a i) (OW.zAt a (i + 1)) := by
  rw [show xL a i = OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx from
    dite_eq_left hx]
  rfl

/-- The companion's column amplitudes of the adjoint read by the oracle at a column site. -/
theorem stage_colOutA {i : ℕ} (hx : Xv a < AddrC.kL n i + AddrC.sL n i + Prm.L n p)
    [NeZero (AddrC.kL n i)] :
    (qAmpB (L := Prm.L n p) Exec.RowSelector.onePass (Prm.bR n p) (PrmB.bZ n p) (Prm.Dτ n p)
        (PrmB.Kf n) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (i + 1)
        (WireP.Mh n p r Uin a (i + 1))).1.colOut
        (OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx) (OW.zAt a (i + 1)) =
      colAmpsQB (L := Prm.L n p) (Prm.bR n p) (PrmB.bZ n p) (AddrC.KcL n i) (WpL n p r Uin a i)ᴴ
        (xL a i) (OW.zAt a (i + 1)) := by
  rw [show xL a i = OW.idxOf (AddrC.kL n i) (AddrC.sL n i) (Prm.L n p) (Xv a) hx from
    dite_eq_left hx]
  rfl

variable (n p r) in
/--
 **The parity words of the column-word block of level `i + 1` are the mask parities of the two
column words of `oracleBitWireA`**: the records `recsC` of the evaluator (`qTreeB`) and the
amplitudes `amsC` of its companion (`qAmpB`) for the selected matrix, read by the words
`CoefA.cwA`.
-/
def ColAPar (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) (i : ℕ) : Prop :=
  haveI : NeZero (AddrC.kL n i) := ⟨(kL_pos (n := n) i).ne'⟩
  ((dot (wordA₁ (OWA.cwP n p r) (codeCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
      (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (amsC (Uin := Uin) a i)
      (lgC (0 : Fin (AddrC.kL n i))) (OW.offW a)) (OW.maskW a)).val : ℤ) =
    GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i)) % 2 ∧
  ((dot (wordA₂ (OWA.cwP n p r) (decCol (L := Prm.L n p) (K₁ := Prm.K₁ n p)
      (0 : Fin (AddrC.kL n i))) (recsC (Uin := Uin) a i) (amsC (Uin := Uin) a i) (OW.labW a))
      (OW.maskW a)).val : ℤ) =
    GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) + 1) % 2

/-- The output word at an address of depth `i + 1 ≤ J`. -/
theorem GCA_out_w (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1) :
    GCA n p r Uin a (outCA n p r) =
      (if Xv a ≤ AddrC.dL n i + Prm.L n p - 1 then 1 else 0) *
        (((if ((OW.kindW a : ℕ) : ℤ) = 0 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 4 then 1 else 0)) *
            GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i)) +
          ((if ((OW.kindW a : ℕ) : ℤ) = 1 then 1 else 0) +
            (if ((OW.kindW a : ℕ) : ℤ) = 5 then 1 else 0)) *
            GCA n p r Uin a
              (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p) (oCo n p r i) + 1)) := by
  rw [GCA_finv a, GCA_valid_w a hA, ite_eq_left (by omega), one_mul, Finset.sum_eq_single i]
  · rw [GCA_selv_w a hA hi, hd, ite_eq_left rfl, one_mul, GCA_vX_w a hA hi]
  · intro j hj' hne
    rw [GCA_selv_w a hA (Finset.mem_range.1 hj'), hd, ite_eq_right (by push_cast; omega), zero_mul,
      zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 hi) h

set_option maxHeartbeats 1000000 in
/-- **At the column sites the stage outputs the bit of the wire oracle**: at depth `i + 1 ≤ J`
and kind `0`, `1`, `4` or `5`, for every mask, the output word is `oracleBitWire` modulo `2`; at
the column numbers that are not indices of the level both are `0`. -/
theorem col_bitA_lvl (hA : AddrP.AdmW n p Uin) {i : ℕ} (hi : i < Prm.J n) (hd : OW.depthW a = i + 1)
    (hc : (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
      (OW.kindW a : ℕ) = 5)
    (hP : ColAPar n p r Uin a i) :
    OWA.oracleBitWireA n p r Uin a = ((GCA n p r Uin a (outCA n p r) : ℤ) : ZMod 2) := by
  have : NeZero (AddrC.kL n i) := ⟨(kL_pos (n := n) i).ne'⟩
  have hout := GCA_out_w a hA hi hd
  rw [OWA.oracleBitWireA_stage Uin a hi hd]
  by_cases hx : Xv a < AddrC.kL n i + AddrC.sL n i + Prm.L n p
  · rw [ite_eq_left (show Xv a ≤ AddrC.dL n i + Prm.L n p - 1 by unfold AddrC.dL; omega),
      one_mul] at hout
    rcases hc with hk | hk | hk | hk
    · have hk' : OW.kindW a = 0 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = WpL n p r Uin a i := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_left (by decide)
      have hout' : GCA n p r Uin a (outCA n p r) =
          GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p)
            (oCo n p r i)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OWA.stageWA_c0 _ _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colIn a hx, stage_colInA a hx, ← hV,
        ← WireT.cast_mod2, ← hP.1, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 1 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = WpL n p r Uin a i := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_left (by decide)
      have hout' : GCA n p r Uin a (outCA n p r) =
          GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p)
            (oCo n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OWA.stageWA_c1 _ _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colIn a hx, stage_colInA a hx, ← hV,
        ← WireT.cast_mod2, ← hP.2, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 4 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = (WpL n p r Uin a i)ᴴ := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_right (by decide)
      have hout' : GCA n p r Uin a (outCA n p r) =
          GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p)
            (oCo n p r i)) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OWA.stageWA_c4 _ _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colOut a hx, stage_colOutA a hx, ← hV,
        ← WireT.cast_mod2, ← hP.1, Int.cast_natCast, ZMod.natCast_zmod_val]
    · have hk' : OW.kindW a = 5 := Fin.ext hk
      have hV : VsC (Uin := Uin) a i = (WpL n p r Uin a i)ᴴ := by
        show (cP n p r (WW n p r) i).Vsel (OW.kindW a : ℕ) (WpL n p r Uin a i) = _
        rw [hk]; exact ite_eq_right (by decide)
      have hout' : GCA n p r Uin a (outCA n p r) =
          GCA n p r Uin a (ClA.oPW (cP n p r (WWA n p r) i) (Prm.qQ n p)
            (oCo n p r i) + 1) := by
        rw [hout, hk]; norm_num
      rw [hout', hk', OWA.stageWA_c5 _ _ _ _ _ _ _ _ _ _ _ _ _ hx, stage_colOut a hx, stage_colOutA a hx, ← hV,
        ← WireT.cast_mod2, ← hP.2, Int.cast_natCast, ZMod.natCast_zmod_val]
  · have hd' : 0 < AddrC.kL n i := kL_pos (n := n) i
    rw [ite_eq_right (show ¬ Xv a ≤ AddrC.dL n i + Prm.L n p - 1 by unfold AddrC.dL; omega),
      zero_mul] at hout
    have hc2 : OW.kindW a ≠ 2 ∧ OW.kindW a ≠ 3 :=
      ⟨fun h => by rw [h] at hc; simp at hc, fun h => by rw [h] at hc; simp at hc⟩
    rw [hout, OWA.stageWA_cX _ _ _ _ _ _ _ _ _ _ _ _ _ hc2 hx, dot_zero_left, Int.cast_zero]

/--
 **At the column sites the stage outputs the bit of the new oracle**: at depth `≥ 1` and kind `0`, `1`, `4` or `5`, given the parity
words `ColAPar` of the block of the depth; at depth above `J` both sides are `0`.
-/
theorem col_bitA_of (hA : AddrP.AdmW n p Uin) (h1 : 1 ≤ OW.depthW a)
    (hk : (OW.kindW a : ℕ) = 0 ∨ (OW.kindW a : ℕ) = 1 ∨ (OW.kindW a : ℕ) = 4 ∨
      (OW.kindW a : ℕ) = 5)
    (hP : ∀ i < Prm.J n, OW.depthW a = i + 1 → ColAPar n p r Uin a i) :
    OWA.oracleBitWireA n p r Uin a = ((GCA n p r Uin a (outCA n p r) : ℤ) : ZMod 2) := by
  by_cases hJ : OW.depthW a ≤ Prm.J n
  · obtain ⟨i, hi⟩ : ∃ i, OW.depthW a = i + 1 := ⟨OW.depthW a - 1, by omega⟩
    exact col_bitA_lvl a hA (by omega) hi hk (hP i (by omega) hi)
  · unfold OWA.oracleBitWireA
    rw [ite_eq_right hJ, GCA_finv a, GCA_valid_w a hA, ite_eq_right hJ, zero_mul, Int.cast_zero]

end Output

end WireCA

end Refined

end LinearQuerySynthesis
