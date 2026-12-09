import LinearQuerySynthesis.Consistency.Generation.Camp.W1t.RelOb
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.RowBX

set_option autoImplicit false

/-!
# The operation count of the row-stage template `progRBX`, block by block

Here, never unfolding the template wholesale:

* the three relocations meet `RelOb.ObK` (`relD` with `K = 3`, `relR` and `relCo b` with `K = 0`) and
 `RelOb.VbView` for the view environments `dEnvB E`, `rEnvB E`, `cEnvB E b` (their parameters are the
 bounds `tnB` of the level tables of `E`);
* `psz levBX = 3927` (`decide +kernel`);
* the exact counts of the small blocks in any environment: `rowST_ob`, `coefX_ob`, `parW_ob`, the words;
* **`progRBX_ob_le`**: `ob progRBX E [] ≤ obB E s L m A` for any bounds `s, L, m, A` of the decoder's
 numbers of labels, rounds, field bits and rows (`levBX_ob_le4` for the decoder part), with
 `obB` an explicit polynomial in `E.en 1 = J`, `E.en 3 = K₁`, `E.en 8 = q_Q` and the bounds `tnB` of the
 row and coefficient tables.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open SLC SLC.WExp Gen RT XC RelT CoefT RelOb

/-! ### The view environments -/

/-- The bounds read by the relocated decoder: number `j` is the bound of table `10 + j`, the round tables are
those of tables `1`–`4`. -/
def dEnvB (E : Env) : Env :=
  { en := fun j => if j < 10 then E.tnB (10 + j) else 0,
    tnB := fun t => if t = 0 then E.tnB 1 else if t = 1 then E.tnB 2 else if t = 2 then E.tnB 3 else E.tnB 4 }

/-- The bounds read by the relocated row-word block: number `j` is the bound of table `20 + j`. -/
def rEnvB (E : Env) : Env :=
  { en := fun j => if j < 47 then E.tnB (20 + j) else 0, tnB := fun _ => E.tnB 0 }

/-- The bounds read by a relocated coefficient block, its numbers at `b + j`. -/
def cEnvB (E : Env) (b : ℕ) : Env :=
  { en := fun j => if j < 10 then E.tnB (b + j) else 0 }

/-! ### The three relocations -/

theorem relD_obK : ObK relD 3 where
  pn i := by
    show (if i < 10 then NE.tab (10 + i) (.lv 0) else NE.lit 0).ob ≤ 3
    split_ifs <;> simp only [NE.ob] <;> omega
  pz _ := by show (ZE.ofN (NE.lit 0)).ob ≤ 3; simp only [ZE.ob, NE.ob]; omega
  tn t a := by
    show (if t = 0 then NE.tab 1 a else if t = 1 then NE.tab 2 (.add (.mul (.lv 0) l2N) a)
      else if t = 2 then NE.tab 3 (.add (.mul (.lv 0) l2N) a)
      else NE.tab 4 (.add (.mul (.lv 0) l2N) a)).ob ≤ a.ob + 3
    split_ifs <;> simp only [NE.ob] <;> omega
  tz t a := by
    show (if t = 0 then ZE.tab 0 a else if t = 1 then ZE.tab 4 a
      else if t = 2 then ZE.tab 6 (.add (.mul (.lv 0) (.prm 10)) a) else if t = 3 then ZE.tab 5 a
      else if t = 4 then ZE.tab 7 (.add (.mul (.lv 0) (.prm 11)) a)
      else ZE.tab 8 (.add (.mul (.lv 0) (.prm 12)) a)).ob ≤ a.ob + 3
    split_ifs <;> simp only [ZE.ob, NE.ob] <;> omega

theorem relD_vb (E : Env) (v : ℕ) : VbView relD E [v] (dEnvB E) where
  len := rfl
  pn i b := by
    show (if i < 10 then NE.tab (10 + i) (.lv 0) else NE.lit 0).vb E ([v] ++ b) ≤
      (if i < 10 then E.tnB (10 + i) else 0)
    split_ifs <;> simp only [NE.vb, le_refl]
  tn t a b := by
    show (if t = 0 then NE.tab 1 a else if t = 1 then NE.tab 2 (.add (.mul (.lv 0) l2N) a)
      else if t = 2 then NE.tab 3 (.add (.mul (.lv 0) l2N) a)
      else NE.tab 4 (.add (.mul (.lv 0) l2N) a)).vb E ([v] ++ b) ≤
      (if t = 0 then E.tnB 1 else if t = 1 then E.tnB 2 else if t = 2 then E.tnB 3 else E.tnB 4)
    split_ifs <;> simp only [NE.vb, le_refl]

theorem relR_obK : ObK relR 0 where
  pn i := by
    show (if i < 47 then NE.tab (20 + i) (.lv 0) else NE.lit 0).ob ≤ 0
    split_ifs <;> simp only [NE.ob, le_refl]
  pz _ := by show (ZE.ofN (NE.lit 0)).ob ≤ 0; simp only [ZE.ob, NE.ob, le_refl]
  tn _ a := by show (NE.tab 0 a).ob ≤ a.ob + 0; simp only [NE.ob]; omega
  tz t a := by show (ZE.tab (1 + t) a).ob ≤ a.ob + 0; simp only [ZE.ob]; omega

theorem relR_vb (E : Env) (v : ℕ) : VbView relR E [v] (rEnvB E) where
  len := rfl
  pn i b := by
    show (if i < 47 then NE.tab (20 + i) (.lv 0) else NE.lit 0).vb E ([v] ++ b) ≤
      (if i < 47 then E.tnB (20 + i) else 0)
    split_ifs <;> simp only [NE.vb, le_refl]
  tn _ a b := by show (NE.tab 0 a).vb E ([v] ++ b) ≤ E.tnB 0; simp only [NE.vb, le_refl]

theorem relCo_obK (b : ℕ) : ObK (relCo b) 0 where
  pn i := by
    show (if i < 10 then NE.tab (b + i) (.lv 0) else NE.lit 0).ob ≤ 0
    split_ifs <;> simp only [NE.ob, le_refl]
  pz i := by
    show (if i < 2 then ZE.prm i else ZE.ofN (.lit 0)).ob ≤ 0
    split_ifs <;> simp only [ZE.ob, NE.ob, le_refl]
  tn _ a := by show (NE.lit 0).ob ≤ a.ob + 0; simp only [NE.ob]; omega
  tz _ a := by show (ZE.tab 0 a).ob ≤ a.ob + 0; simp only [ZE.ob]; omega

theorem relCo_vb (E : Env) (b v : ℕ) : VbView (relCo b) E [v] (cEnvB E b) where
  len := rfl
  pn i c := by
    show (if i < 10 then NE.tab (b + i) (.lv 0) else NE.lit 0).vb E ([v] ++ c) ≤
      (if i < 10 then E.tnB (b + i) else 0)
    split_ifs <;> simp only [NE.vb, le_refl]
  tn _ _ _ := by show (NE.lit 0).vb E _ ≤ _; simp only [NE.vb]; omega

/-- The size of the decoder template. -/
theorem levBX_psz : psz GenS.DecT.levBX = 3927 := by decide +kernel

/-! ### The exact counts of the blocks -/

set_option maxRecDepth 16384 in
/-- **The operations of the row template** `rowST` in any environment. -/
theorem rowST_ob (E : Env) : RowT.rowST.ob E [] =
    9042 + E.en 20 * 198 + E.en 20 * E.en 2 * 3 + E.en 20 * E.en 3 * 9 + E.en 20 * E.en 15 * 49 +
      E.en 4 * 284 + E.en 4 ^ 2 * 12 + E.en 9 * 3136 + E.en 9 ^ 2 * 96 + E.en 6 * 12 + E.en 7 * 32 +
      E.en 8 * 24 := by
  simp only [Gen.RowT.rowST, Gen.RowT.preSP, Gen.RowT.preEST, Gen.RowT.aEST, Gen.RowT.FgEST, Gen.RowT.bEST,
    Gen.RowT.gate1P, Gen.RowT.gate2P, Gen.RowT.parP, Gen.RowT.aET, Gen.RowT.cET, Gen.RowT.dET,
    Gen.RowT.parET, Gen.RowT.selET, Gen.RowT.FbET, Gen.RowT.dvT, Gen.RowT.pCcT,
    Gen.RowT.pFlT, Gen.RowT.pEsT, Gen.RowT.pDsT, Gen.RowT.eqWT, Gen.HelpT.gateT, Gen.HelpT.g1ET,
    Gen.HelpT.sqT, Gen.HelpT.sqET, Gen.HelpT.pwKT, Gen.HelpT.prevT, Gen.HelpT.angT, Gen.HelpT.angET,
    Gen.HelpT.o3T, Gen.HelpT.angStepT, Gen.TermT.bitDotT, Gen.TermT.bitET, Gen.SelT.divT,
    Gen.FPT.geZG, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob]
  ring

set_option maxRecDepth 16384 in
/-- **The operations of the coefficient block** `coefX` in any environment. -/
theorem coefX_ob (E : Env) : coefX.ob E [] =
    2468 + E.en 1 * 162 + E.en 1 ^ 2 * 6 + E.en 3 * 1064 + E.en 4 * 10 + E.en 2 * 104 := by
  simp only [CoefT.coefX, CoefT.flT, CoefT.lpT, CoefT.rdT, CoefT.sgT, CoefT.parT, CoefT.aReT, CoefT.aImT,
    CoefT.minT, CoefT.maxT, CoefT.vPosN, CoefT.geT, CoefT.bitT, CoefT.zk, CoefT.pw, CoefT.qN, CoefT.rN, CoefT.bN,
    CoefT.khN, CoefT.bpN, CoefT.pdN, CoefT.pkN, CoefT.pmN, CoefT.oN, CoefT.oq, CoefT.oLN, CoefT.peN,
    CoefT.osN, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-- The operations of the two parities of the row-word block. -/
theorem parW_ob (E : Env) (v : ℕ) :
    (XP.ofFn (.lit 2) (.e parRT)).ob E [v] = 112 + E.en 3 * 12 + E.en 8 * 72 := by
  simp only [parRT, bdotR, ppR, tb, k1N, qqN, bbN, CoefT.bitT, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob,
    List.nil_append, List.cons_append]
  ring

/-- The operations of the four words before the decoder. -/
theorem words_ob (E : Env) (v : ℕ) :
    (XP.one (.e vrT)).ob E [v] + ((XP.one (.e mrT)).ob E [v] + ((XP.one (.e arT)).ob E [v] +
      (XP.one (.e qrT)).ob E [v])) = 17 := by
  simp only [vrT, mrT, arT, qrT, geW, tb, w1N, lLN, kmN, ninN, XP.ob, XT.ob, RE.ob, NE.ob, ZE.ob]

/-- The operations of the selection word. -/
theorem selT_ob (E : Env) (v : ℕ) : (XP.one (.e selT)).ob E [v] = 18 := by
  simp only [selT, eqWT, tb, w1N, kmN, XP.ob, XT.ob, RE.ob, NE.ob, ZE.ob]

/-- The operations of a prefix word `WireP.fldE`. -/
theorem preNT_ob (E : Env) (o : NE) : (preNT o).ob E [] = E.en 3 * (o.ob + 3) := by
  simp only [preNT, k1N, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

/-- The operations of the output word. -/
theorem finRT_ob (E : Env) : finRT.ob E [] = 1 + 2 * E.en 1 := by
  simp only [finRT, jN, kmN, RE.ob, NE.ob, NE.vb]
  ring

/-! ### The blocks -/

/-- **The row-word block**: the relocated row template, the two relocated coefficient blocks, the parities. -/
theorem rowRBX_ob_le (E : Env) (v : ℕ) : rowRBX.ob E [v] ≤
    RowT.rowST.ob (rEnvB E) [] + coefX.ob (cEnvB E 70) [] + coefX.ob (cEnvB E 80) [] +
      (112 + E.en 3 * 12 + E.en 8 * 72) := by
  have h1 := XP.ob_rel_le0 relR_obK (relR_vb E v) (PE.toXP RowT.rowST)
  rw [RelT.PE.toXP_ob] at h1
  have h2 := XP.ob_rel_le0 (relCo_obK 70) (relCo_vb E 70 v) coefX
  have h3 := XP.ob_rel_le0 (relCo_obK 80) (relCo_vb E 80 v) coefX
  have h4 := parW_ob E v
  have h5 : (XP.one (.e (.cst (zk 0)))).ob E [v] = 0 := by simp only [XP.ob, XT.ob, RE.ob, ZE.ob, NE.ob]
  simp only [rowRBX, XP.ob_app]
  omega

/-- The constant of the relocated decoder: `3 · psz levBX = 11781`. -/
theorem relD_ob_le (E : Env) (v : ℕ) :
    (XP.rel relD GenS.DecT.levBX).ob E [v] ≤ 11782 * GenS.DecT.levBX.ob (dEnvB E) [] + 11781 := by
  have h := XP.ob_rel_nil relD_obK (relD_vb E v) GenS.DecT.levBX (S := 3927) (le_of_eq levBX_psz)
  simpa using h

/-- **The block of one level.** -/
theorem blkRBX_ob_le (E : Env) (v : ℕ) : blkRBX.ob E [v] ≤
    35 + (11782 * GenS.DecT.levBX.ob (dEnvB E) [] + 11781) +
      (RowT.rowST.ob (rEnvB E) [] + coefX.ob (cEnvB E 70) [] + coefX.ob (cEnvB E 80) [] +
        (112 + E.en 3 * 12 + E.en 8 * 72)) := by
  have h1 := words_ob E v
  have h2 := relD_ob_le E v
  have h3 := rowRBX_ob_le E v
  have h4 := selT_ob E v
  simp only [blkRBX, XP.ob_app]
  omega

/-- The level part of the bound: the block of one level (decoder count `dec`). -/
def blkB (E : Env) (dec : ℕ) : ℕ :=
  35 + (11782 * dec + 11781) +
    (RowT.rowST.ob (rEnvB E) [] + coefX.ob (cEnvB E 70) [] + coefX.ob (cEnvB E 80) [] +
      (112 + E.en 3 * 12 + E.en 8 * 72))

/-- **The operations of the row-stage template** in any environment, the decoder count left as is. -/
theorem progRBX_ob_le_dec (E : Env) :
    progRBX.ob E [] ≤ 15 * E.en 3 + 1 + 2 * E.en 1 + E.en 1 * (blkB E (GenS.DecT.levBX.ob (dEnvB E) []) + 1) := by
  have h1 := preNT_ob E pLbN
  have h2 := preNT_ob E (.add pLbN k1N)
  have h3 := preNT_ob E (.add pLbN (.mul (.lit 2) k1N))
  have h4 := finRT_ob E
  have h5 := blkRBX_ob_le E (E.en 1)
  have o1 : pLbN.ob = 1 := rfl
  have o2 : (NE.add pLbN k1N).ob = 2 := rfl
  have o3 : (NE.add pLbN (.mul (.lit 2) k1N)).ob = 3 := rfl
  rw [o1] at h1
  rw [o2] at h2
  rw [o3] at h3
  have h6 : E.en 1 * (blkRBX.ob E [E.en 1] + 1) ≤
      E.en 1 * (blkB E (GenS.DecT.levBX.ob (dEnvB E) []) + 1) :=
    Nat.mul_le_mul_left _ (by unfold blkB; omega)
  simp only [progRBX, XP.ob_app, XP.ob_one, XP.ob_loop, XT.ob, jN, NE.ob, NE.vb, List.nil_append]
  omega

/-- **The operations of the row-stage template** for any bounds `s, L, m, A` of the decoder's numbers of
labels, rounds, field bits (with `nW ≤ L m`) and rows (tables `11`, `12`, `13`, `17`, `3` of `E`). -/
theorem progRBX_ob_le (E : Env) {s L m A : ℕ} (h1 : E.tnB 11 ≤ s) (h2 : E.tnB 12 ≤ L) (h3 : E.tnB 13 ≤ m)
    (h7 : E.tnB 17 ≤ L * m) (hA : E.tnB 3 ≤ A) :
    progRBX.ob E [] ≤ 15 * E.en 3 + 1 + 2 * E.en 1 + E.en 1 * (blkB E ((L + 1) * (3000 * ((A + 1) ^ 3 *
      (m + 1) ^ 3) + 400 * ((A + 1) * (m + 1) ^ 4) + 1300 * (s * (A + 1) ^ 2 * (m + 1) ^ 2))) + 1) := by
  have hd := GenS.DecT.levBX_ob_le4 (E := dEnvB E) (s := s) (L := L) (m := m) (A := A)
    (by simpa [dEnvB] using h1) (by simpa [dEnvB] using h2) (by simpa [dEnvB] using h3)
    (by simpa [dEnvB] using h7) (by simpa [dEnvB] using hA)
  refine (progRBX_ob_le_dec E).trans ?_
  have : blkB E (GenS.DecT.levBX.ob (dEnvB E) []) ≤ blkB E ((L + 1) * (3000 * ((A + 1) ^ 3 *
      (m + 1) ^ 3) + 400 * ((A + 1) * (m + 1) ^ 4) + 1300 * (s * (A + 1) ^ 2 * (m + 1) ^ 2))) := by
    unfold blkB; omega
  have := Nat.mul_le_mul_left (E.en 1) (Nat.add_le_add_right this 1)
  omega

end WRowBT

end Refined

end LinearQuerySynthesis

