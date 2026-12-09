import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObTools
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.ColB
import LinearQuerySynthesis.Gen.ColCost
import LinearQuerySynthesis.Refined.ParamX
import LinearQuerySynthesis.Refined.RowStageS

set_option autoImplicit false

/-!
The template `WCT.progCT` of the column stage, in the cut environment `WCT.envCb n p r`.

* `progCT_ob_le`: for ANY environment whose loop bounds are bounded by `X` (the lengths), `N` (the
 dimension `s`), `8 N² + 64 X N` (`nPre`), `X N` (`L k`) and `3 X N` (`D + 1`),
 `progCT.ob E [] ≤ 103954 (X² N³ + X³ N²)` (exact polynomial in the bounding environment, by `simp`);
* **`progCT_ob_envCb`**: at `envCb n p r`, `r ≤ T_b`, with `X = U = 16384 (n + p + 1)` and `N = 2^n`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace W1n

open Gen RT XC SLC SLC.WExp

/-! ### The count of the template in a bounding environment -/

/-- The bounding environment of the column stage. -/
def bEC (E : Env) (X N : ℕ) : Env :=
  bEnv E [(0, X), (7, X)]
    [(35, X), (39, X), (43, X), (47, X), (91, X), (9, N), (33, X), (37, X), (45, X), (49, X), (53, X), (57, X),
      (141, 8 * N ^ 2 + 64 * (X * N)), (181, X * N), (185, 3 * (X * N))]

/-- The count of the column-stage template in the bounding environment, as monomials `(c, i, l)`: `c X^i N^l`. -/
def polyC : List (ℕ × ℕ × ℕ) :=
  [(3, 0, 0), (17057, 1, 0), (5992, 1, 2), (1376, 1, 3), (7454, 2, 0), (47936, 2, 1), (11008, 2, 2), (1440, 2, 3),
    (168, 3, 0), (11520, 3, 2)]

open WCT CfT TL in
open Exec FbC ClC HelpT ColT in
theorem progCT_ob_bEC (E : Env) (X N : ℕ) : progCT.ob (bEC E X N) [] = evalP polyC X N := by
  simp only [progCT, lvlCT, preNT, preQT, finET, preLX, postLX, vxR, rhoR, k0R, k1R, coef1X, coef2X, par0R, par1R,
    selR, kdR, eqR, bdR, q1, geZR, bitR, cR, CfT.coefX, CfT.flT, CfT.lpT, CfT.rdT, CfT.sgT, CfT.parT, CfT.aReR,
    CfT.aImR, CfT.minR, CfT.maxR, CfT.vPosN, CfT.oq, CfT.oLN, CfT.peN, CfT.osN, CfT.lbN, CfT.pwR,
    TL.Inj.liftP_ob, TL.toXP_ob, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob,
    List.nil_append, TL.Inj.view_en, ι1, ιX,
    colT, preP, ang1P, ang2P, recP, gate1P, gate2P, outP, preET, aET, dsET, csET, zStepT, zET, xET,
    shUT, shGT, uET, gET, mET, pET, shET, fET, fRT, eET, e2ET, codeNT, wST, sET, recET, rET, tET, mixET, ColT.eqWT,
    wPT, bPT, dsPT, csPT, zbPT, vZT, sZT, xPT, uPT, gPT, mPT, pPT, fPT, ePT, e2PT, sPT,
    SelT.cmulT, TermT.bitDotT, TermT.bitET, gateT, g1ET, HelpT.sqT, sqET, pwKT, prevT, angT, angET, o3T, angStepT,
    FPT.geZG, PE.ob, TE.ob, bEC, bEnv, ovr, Nat.reduceMul, Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff]
  simp only [polyC, evalP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The count of the column-stage template**, for any environment with bounded loop bounds. -/
theorem progCT_ob_le (E : Env) {X N : ℕ} (hX : 1 ≤ X) (hN : 1 ≤ N)
    (h0 : E.en 0 ≤ X) (h7 : E.en 7 ≤ X) (t35 : E.tnB 35 ≤ X) (t39 : E.tnB 39 ≤ X) (t43 : E.tnB 43 ≤ X)
    (t47 : E.tnB 47 ≤ X) (t91 : E.tnB 91 ≤ X) (t9 : E.tnB 9 ≤ N) (t33 : E.tnB 33 ≤ X) (t37 : E.tnB 37 ≤ X)
    (t45 : E.tnB 45 ≤ X) (t49 : E.tnB 49 ≤ X) (t53 : E.tnB 53 ≤ X) (t57 : E.tnB 57 ≤ X)
    (t141 : E.tnB 141 ≤ 8 * N ^ 2 + 64 * (X * N)) (t181 : E.tnB 181 ≤ X * N)
    (t185 : E.tnB 185 ≤ 3 * (X * N)) :
    WCT.progCT.ob E [] ≤ 103954 * (X ^ 2 * N ^ 3 + X ^ 3 * N ^ 2) := by
  have hle : EnvLe E (bEC E X N) := by
    refine envLe_bEnv _ _ _ ?_ ?_ <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨h0, h7⟩
    · exact ⟨t35, t39, t43, t47, t91, t9, t33, t37, t45, t49, t53, t57, t141, t181, t185⟩
  have h1 := XP.ob_mono hle (bnd_refl []) WCT.progCT
  rw [progCT_ob_bEC] at h1
  have h2 := evalP_le hX hN 3 polyC (by simp [polyC, okM])
  rw [show evalP polyC 1 1 = 103954 by simp [polyC, evalP]] at h2
  exact h1.trans h2

/-! ### The bounds of the column-stage environment -/

section Env

variable (n p r : ℕ)

local notation "CC" => WireC.cP n p r (WireC.WW n p r)

theorem tnC_one {j x : ℕ} (hx : x < Prm.J n) : WCT.tnC n p r (4 * j + 1) x = (WCT.prmCB n p r x).getD j 0 := by
  have h1 : (4 * j + 1) % 2 = 1 := by omega
  have h2 : (4 * j + 1) % 4 = 1 := by omega
  have h3 : (4 * j + 1) / 4 = j := by omega
  simp only [WCT.tnC, h1, h2, h3, hx, ite_true, one_ne_zero, ite_false]


theorem tnB_envCb_le {t B : ℕ} (h : ∀ x < Prm.J n, WCT.tnC n p r t x ≤ B) : (WCT.envCb n p r).tnB t ≤ B := by
  refine lmax_le fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact h x (List.mem_range.1 hx)

theorem tnB1_le {j B : ℕ} (h : ∀ x < Prm.J n, (WCT.prmCB n p r x).getD j 0 ≤ B) :
    (WCT.envCb n p r).tnB (4 * j + 1) ≤ B :=
  tnB_envCb_le n p r fun x hx => (tnC_one n p r hx).trans_le (h x hx)

theorem tnB3_le {j B : ℕ} (h : ∀ x < Prm.J n, (WCT.prmX n p r x).getD j 0 ≤ B) :
    (WCT.envCb n p r).tnB (4 * j + 3) ≤ B :=
  tnB_envCb_le n p r fun x hx => (_root_.LinearQuerySynthesis.Refined.WCT.tnC_X n p r hx).trans_le (h x hx)

/-- `nPre` of a column-word block. -/
theorem nPre_le (C : ClC.CPar) {X N : ℕ} (hX : 1 ≤ X) (hN : 1 ≤ N) (hks : C.k + C.s ≤ N) (hL : C.L ≤ X)
    (hK : C.K ≤ X) : C.nPre ≤ 8 * N ^ 2 + 64 * (X * N) := by
  have e : C.nPre = 27 + 6 * C.k + 3 * C.s + 4 * (C.s * C.s) + 2 * (C.s * C.k) + 6 * (C.K * C.s) +
      2 * (C.L * C.s) + 7 * (C.L * C.k) := by
    simp only [ClC.CPar.nPre, ClC.CPar.oS, ClC.CPar.oE2, ClC.CPar.oE, ClC.CPar.oF, ClC.CPar.oP, ClC.CPar.oM,
      ClC.CPar.oG, ClC.CPar.oU, ClC.CPar.oX, ClC.CPar.oZ, ClC.CPar.oCs, ClC.CPar.oDs, ClC.CPar.nA, ClC.CPar.d,
      ClC.CPar.D, ClC.CPar.nZ]
    ring
  rw [e]
  have hk : C.k ≤ N := by omega
  have hs : C.s ≤ N := by omega
  have a1 : C.s * C.s + C.s * C.k ≤ N * N := by
    have : C.s * (C.s + C.k) ≤ N * N := Nat.mul_le_mul hs (by omega)
    nlinarith
  have a2 : C.K * C.s ≤ X * N := Nat.mul_le_mul hK hs
  have a3 : C.L * C.s ≤ X * N := Nat.mul_le_mul hL hs
  have a4 : C.L * C.k ≤ X * N := Nat.mul_le_mul hL hk
  have a5 : N ≤ X * N := Nat.le_mul_of_pos_left N hX
  have a6 : 1 ≤ X * N := Nat.mul_le_mul hX hN
  rw [sq]
  omega

theorem K2w_le (hr : r ≤ Prm.Tb n p) : WireC.K2w n p r ≤ GateX.U n p := by
  obtain ⟨-, -, -, -, -, -, hq, -, -, -, hb, -⟩ := GateX.env n p
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  have := GateX.qQ_le n p
  have := GateX.bB_le n p
  simp only [WireC.K2w, TmW.KR, CoefR.KF, CoefR.SW]
  omega

theorem r_le_U (hr : r ≤ Prm.Tb n p) : r ≤ GateX.U n p := by
  have hT : Prm.Tb n p = 2000 * (n + p + 1) := rfl
  have hU : GateX.U n p = 16384 * (n + p + 1) := rfl
  omega

/-- **The count of the column-stage template in its environment**: `X = U = 16384 (n + p + 1)`,
`N = 2^n`. -/
theorem progCT_ob_envCb (hr : r ≤ Prm.Tb n p) :
    WCT.progCT.ob (WCT.envCb n p r) [] ≤
      103954 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3 + GateX.U n p ^ 3 * (2 ^ n) ^ 2) := by
  obtain ⟨hL, -, -, hJ, -, hK₁, hq, -, hKh, -, hb, -, -, hes, -⟩ := GateX.env n p
  have hX : 1 ≤ GateX.U n p := GateX.one_le_U n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hrU := r_le_U n p r hr
  have hK2 := K2w_le n p r hr
  have hks : ∀ x < Prm.J n, (CC x).k + (CC x).s ≤ 2 ^ n := fun x hx => AddrR.kL_le n hx
  refine progCT_ob_le _ hX hN hK₁ hJ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact tnB3_le n p r (j := 8) fun x _ => hq
  · exact tnB3_le n p r (j := 9) fun x _ => hrU
  · exact tnB3_le n p r (j := 10) fun x _ => hb
  · exact tnB3_le n p r (j := 11) fun x _ => hKh
  · exact tnB3_le n p r (j := 22) fun x _ => hK₁
  · exact tnB1_le n p r (j := 2) fun x hx => by have := hks x hx; show (CC x).s ≤ _; omega
  · exact tnB1_le n p r (j := 8) fun x _ => hq
  · exact tnB1_le n p r (j := 9) fun x _ => hb
  · exact tnB1_le n p r (j := 11) fun x _ => hK₁
  · exact tnB1_le n p r (j := 12) fun x _ => hK2
  · exact tnB1_le n p r (j := 13) fun x _ => hKh
  · exact tnB1_le n p r (j := 14) fun x _ => hX
  · exact tnB1_le n p r (j := 35) fun x hx => nPre_le (CC x) hX hN (hks x hx) hL hes
  · exact tnB1_le n p r (j := 45) fun x hx => by
      show Prm.L n p * (CC x).k ≤ _
      exact Nat.mul_le_mul hL (by have := hks x hx; omega)
  · exact tnB1_le n p r (j := 46) fun x hx => by
      show (Prm.L n p + 1) * (CC x).k + 1 ≤ _
      have hk : (CC x).k ≤ 2 ^ n := by have := hks x hx; omega
      have a1 : (Prm.L n p + 1) * (CC x).k ≤ (GateX.U n p + 1) * 2 ^ n := Nat.mul_le_mul (by omega) hk
      have a2 : 1 ≤ GateX.U n p * 2 ^ n := Nat.mul_le_mul hX hN
      nlinarith

end Env

end W1n

end Refined

end LinearQuerySynthesis

