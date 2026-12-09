import LinearQuerySynthesis.Consistency.Generation.CampW9f.TermAX
import LinearQuerySynthesis.Consistency.Generation.CampW9f.ColAX
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces

set_option autoImplicit false

/-!
# The operation counts (`ob`) of the two templates

* **`progTAX_ob`** (exact, every environment): the terminal template's count is
 `828 + 14 e₁₁ + 211 e₃₄ + 123 e₃₄ e₂ + 4 e₃₄² + 60 e₆ + 20 e₁₃ + 176 e₆₅`
 (`e₂ = d₀`, `e₆ = q_Q`, `e₁₁ = K₁`, `e₁₃ = K_h`, `e₃₄ = n_pre = 25 + 8 d₀`, `e₆₅ = r` in `TOKA`).
* **`progTAX_ob_le`**: in every environment meeting `TOKA n p r`, `ob ≤ 30 · W_TA + 82902171` (`d₀ ≤ 256`):
 linear in the word length.
* **`progTAX_traffic_le`**: the per-step traffic of `stepsCost`,
 `ob + W_TA + 1 ≤ 82902202 · stH W_TA n_T progTA` (`stH` = the stage's size term `TStage.sz`).
* **`progCAX_ob`** (exact, every environment): the column template's count is
 `3 + 3 e₀ + J · P` with `P` a polynomial in the table bounds `tnB` of the level parameters
 (`s` = `tnB 9`, `k` = `tnB 5`, `L` = `tnB 13`, `n_Z` = `tnB 81`, `n_A` = `tnB 89`, `D` = `tnB 73`, …):
 `P = 1300 + 45 n_A + 118 s k + 150 s k L + 207 s n_Z + 48 s L + 292 s² + 158 s² L + 8 k L + 54 D + …`.
 Every term of `P` is at most a constant times the number of operations of the words of one level at the
 largest level parameters (the region loops of `PreS.preSplit`); the package's single-loop prefix
 (`ColCost.colOps`) has the products `416 k s² L`, `728 k² L²` instead.
-/

namespace LinearQuerySynthesis

namespace Refined

open Gen RT XC SLC SLC.WExp CfT CfAT

/-! ## The terminal template -/

section Term

open RelT WTA9

/-- **The operation count of the terminal template** (exact, in every environment). -/
theorem progTAX_ob (E : Env) :
    progTAX.ob E [] = 828 + 14 * E.en 11 + 211 * E.en 34 + 123 * (E.en 34 * E.en 2) +
      4 * (E.en 34 * E.en 34) + 60 * E.en 6 + 20 * E.en 13 + 176 * E.en 65 := by
  simp only [progTAX, preW0, preW1, preW2, preW3, blkTAX, preTX, relTA, coef1X, coef2X, bdT, eqWT, ppN, pW0, pW1,
    pW2, finWT, w1N, kmN, ntN, oT, k1N, qqN, pw0, coefAX, flX, phX, sgX, sgEv, sgOd, osA, parAT, flLo, opj, cM1,
    cR, pwR, geZR, bitR, oq, TermT.preP, TermT.preET, TermT.segAT, TermT.oP, TermT.eET, TermT.fNextT,
    TermT.codeNZ, TermT.segST, TermT.segLT, TermT.eqWT, TermT.fET, TermT.xsET, TermT.nET, TermT.shET,
    GenS.msR, SelT.divT, HelpT.l, FPT.geZG, PE.toXP, TE.toRE, XP.rel, XT.rel,
    RE.rel, NE.rel, ZE.rel, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob, List.nil_append,
    Nat.reduceLT, reduceIte, Bool.false_eq_true]
  have g : ∀ x : ℕ, [x].getD 0 0 = x := fun _ => rfl
  simp only [g]
  ring

variable {n p r : ℕ} {E : Env}

/-- **The terminal template's count is linear in the word length**: `ob ≤ 30 W_TA + 82902171`. -/
theorem progTAX_ob_le (hE : TOKA n p r E) : progTAX.ob E [] ≤ 30 * WireTA.WTA n p r + 82902171 := by
  have h2 : E.en 2 = Prm.d₀ n := hE.hT 2 (by norm_num)
  have h34 : E.en 34 = 25 + 8 * Prm.d₀ n := hE.hT 34 (by norm_num)
  have hd : Prm.d₀ n ≤ 256 := Elem.d₀_le n
  rw [progTAX_ob, h2, h34, e6 hE, e11 hE, e13 hE, e65 hE]
  have hW : Prm.K₁ n p + 4 * Prm.Kh n p + 4 * Prm.qQ n p + 6 * r ≤ WireTA.WTA n p r := by
    unfold WireTA.WTA; omega
  have hq : (25 + 8 * Prm.d₀ n) * Prm.d₀ n ≤ 2073 * 256 := Nat.mul_le_mul (by omega) hd
  have hq2 : (25 + 8 * Prm.d₀ n) * (25 + 8 * Prm.d₀ n) ≤ 2073 * 2073 := Nat.mul_le_mul (by omega) (by omega)
  omega

/-- The size term of a stage is at least its word length plus one. -/
theorem le_stH (W nIn : ℕ) (xs : List XE) : W + 1 ≤ IBC.stH W nIn xs := by
  unfold IBC.stH
  exact Nat.le_mul_of_pos_left _ (by omega)

/--  **The per-step traffic of `stepsCost` for the terminal stage is linear in its size term.** -/
theorem progTAX_traffic_le (hE : TOKA n p r E) :
    progTAX.ob E [] + WireTA.WTA n p r + 1 ≤
      82902202 * IBC.stH (WireTA.WTA n p r) (WireT.nT n p r) (WireTA.progTA n p r) := by
  have h := progTAX_ob_le hE
  have hs := le_stH (WireTA.WTA n p r) (WireT.nT n p r) (WireTA.progTA n p r)
  omega

end Term

/-! ## The column template -/

section Col

open TL WCA9 Gen.ColT Gen.PreS

/-- **The operation count of the column template** (exact, in every environment): `3 + 3 K₁` plus `J` times
a polynomial in the table bounds of the level parameters. -/
theorem progCAX_ob (E : Env) :
    progCAX.ob E [] = 3 + 3 * E.en 0 + E.en 7 * (1300 + 45 * E.tnB 89 + 118 * (E.tnB 9 * E.tnB 5) +
      150 * (E.tnB 9 * E.tnB 5 * E.tnB 13) + 207 * (E.tnB 9 * E.tnB 81) + 48 * (E.tnB 9 * E.tnB 13) +
      292 * (E.tnB 9 * E.tnB 9) + 158 * (E.tnB 9 * E.tnB 9 * E.tnB 13) + 8 * (E.tnB 5 * E.tnB 13) +
      54 * E.tnB 73 + 545 * E.tnB 185 + 858 * E.tnB 181 + 44 * E.tnB 19 + 20 * E.tnB 27 + 176 * E.tnB 23 +
      6 * E.tnB 79) := by
  simp only [progCAX, preNT, preQT, finAT, lvlAX, preLX, postLX, eqR, vxR, rhoR, bdR, q1, coef1X, coef2X, par0R,
    par1R, kdR, selR, ι1, ιX, preSplit, cSS, cSK, cSZ, cLS, cLK,
    coefAX, flX, phX, sgX, sgEv, sgOd, osA, parAT, flLo, opj, cM1, cR, pwR, geZR, bitR, oq,
    aET, dsET, csET, zET, xET, uET, gET, mET, pET, fET, eET, e2ET, sET, eqWT, wPT, bPT, dsPT, csPT, zbPT, vZT, sZT,
    xPT, uPT, gPT, mPT, pPT, fPT, ePT, e2PT, sPT, mixET, zStepT, shUT, shGT, shET, fRT, codeNT, wST,
    SelT.cmulT, HelpT.l, FPT.geZG, toXP, toRE, Inj.liftP, Inj.liftT, Inj.liftR, Inj.liftN, Inj.liftZ,
    XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob]
  ring

end Col

end Refined

end LinearQuerySynthesis

