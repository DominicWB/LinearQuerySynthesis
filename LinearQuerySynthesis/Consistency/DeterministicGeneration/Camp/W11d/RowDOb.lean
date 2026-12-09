import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.ObRBX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.LevDT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YRelOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowSX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.CoefX
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.Rel
import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.RelOb

set_option autoImplicit false

/-!
# The operation count of the row-stage template `progRDY`

* `relDD_obK` (`K = 3`), `relDD_vb`: the relocation `relDD` meets `RelOb.ObK` and `RelOb.VbView` for the view
 of the bounds `dEnvDB E` (`dEnvB`, and the size width at table `6`, the pivot-count widths at table
 `5`);
* `relDD_ob_le`: `ob (YP.rel relDD levDY) ≤ 6799 · ob levDY (dEnvDB E) + 6798` (`psz levDY = 2266`);
* **`progRDY_ob_le_dec`**: `ob progRDY E [] ≤ 15 K₁ + 1 + 2 J + J (blkBD E dec + 1)`, `dec` the decoder's
 count in the view, the rest the counts of the words, the row-word block and the selection word;
* **`progRDY_ob_le`**: the same with `dec ≤ obDY s L m A B R e X` for bounds of the decoder tables of `E`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace YGen

namespace RowDY

open SLC Gen RT XC RelT CoefT RelOb WRowBT DecY

/-- The bounds read by the relocated decoder: number `j < 10` is the bound of table `10 + j`, number `10` that
of table `6`; the round tables are tables `1`–`5`. -/
def dEnvDB (E : Env) : Env :=
  { en := fun j => if j < 10 then E.tnB (10 + j) else if j = 10 then E.tnB 6 else 0,
    tnB := fun t => if t = 0 then E.tnB 1 else if t = 1 then E.tnB 2 else if t = 2 then E.tnB 3
      else if t = 3 then E.tnB 4 else E.tnB 5 }

theorem relDD_obK : ObK relDD 3 where
  pn i := by
    show (if i < 10 then NE.tab (10 + i) (.lv 0) else if i = 10 then NE.tab 6 (.lv 0) else NE.lit 0).ob ≤ 3
    split_ifs <;> simp only [NE.ob] <;> omega
  pz _ := by show (ZE.ofN (NE.lit 0)).ob ≤ 3; simp only [ZE.ob, NE.ob]; omega
  tn t a := by
    show (if t = 0 then NE.tab 1 a else if t = 1 then NE.tab 2 (.add (.mul (.lv 0) l2N) a)
      else if t = 2 then NE.tab 3 (.add (.mul (.lv 0) l2N) a)
      else if t = 3 then NE.tab 4 (.add (.mul (.lv 0) l2N) a)
      else NE.tab 5 (.add (.mul (.lv 0) l2N) a)).ob ≤ a.ob + 3
    split_ifs <;> simp only [NE.ob] <;> omega
  tz t a := relD_obK.tz t a

theorem relDD_vb (E : Env) (v : ℕ) : VbView relDD E [v] (dEnvDB E) where
  len := rfl
  pn i b := by
    show (if i < 10 then NE.tab (10 + i) (.lv 0) else if i = 10 then NE.tab 6 (.lv 0) else NE.lit 0).vb E
        ([v] ++ b) ≤ (if i < 10 then E.tnB (10 + i) else if i = 10 then E.tnB 6 else 0)
    split_ifs <;> simp only [NE.vb, le_refl]
  tn t a b := by
    show (if t = 0 then NE.tab 1 a else if t = 1 then NE.tab 2 (.add (.mul (.lv 0) l2N) a)
      else if t = 2 then NE.tab 3 (.add (.mul (.lv 0) l2N) a)
      else if t = 3 then NE.tab 4 (.add (.mul (.lv 0) l2N) a)
      else NE.tab 5 (.add (.mul (.lv 0) l2N) a)).vb E ([v] ++ b) ≤
      (if t = 0 then E.tnB 1 else if t = 1 then E.tnB 2 else if t = 2 then E.tnB 3
        else if t = 3 then E.tnB 4 else E.tnB 5)
    split_ifs <;> simp only [NE.vb, le_refl]

/-- The relocated decoder: `3 · psz levDY = 6798`. -/
theorem relDD_ob_le (E : Env) (v : ℕ) :
    (YP.rel relDD levDY).ob E [v] ≤ 6799 * levDY.ob (dEnvDB E) [] + 6798 := by
  have h := YP.ob_rel_nil relDD_obK (relDD_vb E v) levDY (S := 2266) (le_of_eq levDY_ypsz)
  simpa using h

/-- The level part of the bound: the block of one level (decoder count `dec`). -/
def blkBD (E : Env) (dec : ℕ) : ℕ :=
  17 + (6799 * dec + 6798) +
    (RowT.rowST.ob (rEnvB E) [] + coefX.ob (cEnvB E 70) [] + coefX.ob (cEnvB E 80) [] +
      (112 + E.en 3 * 12 + E.en 8 * 72) + 18)

/-- **The block of one level.** -/
theorem blkRDY_ob_le (E : Env) (v : ℕ) : blkRDY.ob E [v] ≤ blkBD E (levDY.ob (dEnvDB E) []) := by
  have h1 := words_ob E v
  have h2 := relDD_ob_le E v
  have h3 := rowRBX_ob_le E v
  have h4 := selT_ob E v
  have e1 : (YP.ofXP preRX).ob E [v] = (XP.one (.e vrT)).ob E [v] + ((XP.one (.e mrT)).ob E [v] +
      ((XP.one (.e arT)).ob E [v] + (XP.one (.e qrT)).ob E [v])) := by
    rw [YP.ofXP_ob]; rfl
  have e2 : (YP.ofXP postRX).ob E [v] = rowRBX.ob E [v] + (XP.one (.e selT)).ob E [v] := by
    rw [YP.ofXP_ob]; rfl
  have e : blkRDY.ob E [v] =
      (YP.ofXP preRX).ob E [v] + ((YP.rel relDD levDY).ob E [v] + (YP.ofXP postRX).ob E [v]) := rfl
  unfold blkBD
  omega

/-- **The operations of the row-stage template** in any environment, the decoder count left as is. -/
theorem progRDY_ob_le_dec (E : Env) :
    progRDY.ob E [] ≤ 15 * E.en 3 + 1 + 2 * E.en 1 + E.en 1 * (blkBD E (levDY.ob (dEnvDB E) []) + 1) := by
  have h1 := preNT_ob E pLbN
  have h2 := preNT_ob E (.add pLbN k1N)
  have h3 := preNT_ob E (.add pLbN (.mul (.lit 2) k1N))
  have h4 := finRT_ob E
  have h5 := blkRDY_ob_le E (E.en 1)
  have o1 : pLbN.ob = 1 := rfl
  have o2 : (NE.add pLbN k1N).ob = 2 := rfl
  have o3 : (NE.add pLbN (.mul (.lit 2) k1N)).ob = 3 := rfl
  rw [o1] at h1
  rw [o2] at h2
  rw [o3] at h3
  have h6 : E.en 1 * (blkRDY.ob E [E.en 1] + 1) ≤ E.en 1 * (blkBD E (levDY.ob (dEnvDB E) []) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : progRDY.ob E [] = (preNT pLbN).ob E [] + ((preNT (.add pLbN k1N)).ob E [] +
      (preNT (.add pLbN (.mul (.lit 2) k1N))).ob E []) +
      (E.en 1 * (blkRDY.ob E [E.en 1] + 1) + finRT.ob E []) := by
    simp only [progRDY, YP.ob_app, YP.ofXP_ob, pre3X, XP.ob, XT.ob, YP.ob, YT.ob, jN, NE.ob,
      NE.vb, List.nil_append, Nat.zero_add]
  omega

/-- **The operations of the row-stage template** for bounds `s, L, m, A, B, R, e, X` of the decoder tables
of `E` (numbers of labels, rounds, field bits, `L m`, rows, size width, pivot-count widths, register widths,
`e_*`: tables `11`, `12`, `13`, `17`, `3`, `6`, `5`, `1`, `14`). -/
theorem progRDY_ob_le (E : Env) {s L m A B R e X : ℕ} (h1 : E.tnB 11 ≤ s) (h2 : E.tnB 12 ≤ L)
    (h3 : E.tnB 13 ≤ m) (h7 : E.tnB 17 ≤ L * m) (hA : E.tnB 3 ≤ A) (h10 : E.tnB 6 ≤ B) (hR : E.tnB 5 ≤ R)
    (he : E.tnB 1 ≤ e) (h4 : E.tnB 14 ≤ X) :
    progRDY.ob E [] ≤ 15 * E.en 3 + 1 + 2 * E.en 1 + E.en 1 * (blkBD E (obDY s L m A B R e X) + 1) := by
  have hd := levDY_ob_le (E := dEnvDB E) (s := s) (L := L) (m := m) (A := A) (B := B) (R := R) (e := e)
    (X := X) (by simpa [dEnvDB] using h1) (by simpa [dEnvDB] using h2) (by simpa [dEnvDB] using h3)
    (by simpa [dEnvDB] using h7) (by simpa [dEnvDB] using h10) (by simpa [dEnvDB] using h4)
    (by simpa [dEnvDB] using hA) (by simpa [dEnvDB] using hR) (by simpa [dEnvDB] using he)
  refine (progRDY_ob_le_dec E).trans ?_
  have : blkBD E (levDY.ob (dEnvDB E) []) ≤ blkBD E (obDY s L m A B R e X) := by unfold blkBD; omega
  have := Nat.mul_le_mul_left (E.en 1) (Nat.add_le_add_right this 1)
  omega

end RowDY

end YGen

end Refined

end LinearQuerySynthesis
