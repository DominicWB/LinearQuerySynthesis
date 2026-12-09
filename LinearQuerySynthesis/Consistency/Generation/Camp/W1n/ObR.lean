import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObC
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb
import LinearQuerySynthesis.Gen.ParamBnd

set_option autoImplicit false

/-!
The template `WRowT.progRX` of the row stage, in the cut environment `WRowT.envWRb n p r`.

* `progRX_ob_le`: for ANY environment whose loop bounds are bounded by `X` (lengths), `N` (the dimensions `s`),
 `X²` (`n_W = L m` of a decoder), `N + X` (`k + s + L`) and `31 X + 4 N` (`nPre`),
 `progRX.ob E [] ≤ 38968 (X² N³ + X⁸ N²)` (exact polynomial in the bounding environment: degree `≤ 2` in `N`);
* **`progRX_ob_envWRb`**: at `envWRb n p r`, `r ≤ T_b`, with `X = U = 16384 (n + p + 1)` and `N = 2^n`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace W1n

open Gen RT XC SLC SLC.WExp

/-! ### The count of the template in a bounding environment -/

/-- The bounding environment of the row stage. -/
def bER (E : Env) (X N : ℕ) : Env :=
  bEnv E [(1, X), (3, X), (8, X)]
    [(3, X), (11, N), (12, X), (13, X), (17, X ^ 2), (22, N), (23, X), (24, X), (26, X), (27, X), (28, X), (29, X),
      (35, N + X), (40, 31 * X + 4 * N), (71, X), (72, X), (73, X), (74, X), (81, X), (82, X), (83, X), (84, X)]

/-- The count of the row-stage template in the bounding environment (monomials `c X^i N^l`). -/
def polyR : List (ℕ × ℕ × ℕ) :=
  [(1, 0, 0), (14491, 1, 0), (873, 1, 1), (208, 1, 2), (12702, 2, 0), (2115, 2, 1), (2629, 3, 0), (519, 3, 1),
    (919, 4, 0), (566, 4, 1), (1361, 5, 0), (410, 5, 1), (1314, 6, 0), (136, 6, 1), (622, 7, 0), (102, 8, 0)]

theorem progRX_ob_bER (E : Env) (X N : ℕ) : WRowT.progRX.ob (bER E X N) [] = evalP polyR X N := by
  simp only [bER,
    Refined.GenS.DecT.levX, Refined.GenS.DecT.wvX, Refined.GenS.DecT.d0X, Refined.GenS.DecT.rdsX,
    Refined.GenS.DecT.roundX, Refined.GenS.DecT.bodyX, Refined.GenS.DecT.sX, Refined.GenS.DecT.zeroX,
    Refined.GenS.DecT.colsX, Refined.GenS.DecT.colX, Refined.GenS.DecT.colBX, Refined.GenS.DecT.isrX,
    Refined.GenS.DecT.geX, Refined.GenS.DecT.candX, Refined.GenS.DecT.npX, Refined.GenS.DecT.fsX,
    Refined.GenS.DecT.fdX, Refined.GenS.DecT.prX, Refined.GenS.DecT.rrX, Refined.GenS.DecT.ivX,
    Refined.GenS.DecT.nrX, Refined.GenS.DecT.srX, Refined.GenS.DecT.elX, Refined.GenS.DecT.nwX,
    Refined.GenS.DecT.lastX, Refined.GenS.DecT.apX, Refined.GenS.DecT.fnX, Refined.GenS.DecT.e2X,
    Refined.GenS.DecT.zX, Refined.GenS.DecT.hX, Refined.GenS.DecT.dX, Refined.GenS.DecT.finX,
    Refined.GenS.DecT.pdL, Refined.GenS.DecT.eqT, Refined.GenS.DecT.bitT, Refined.GenS.DecT.selT,
    Refined.GenS.DecT.dvT, Refined.GenS.DecT.mulT, Refined.GenS.DecT.addMulT, Refined.GenS.DecT.rtI,
    Refined.GenS.DecT.nMT, Refined.GenS.DecT.nXT, Refined.GenS.DecT.oPRAt, Refined.GenS.DecT.oRRAt,
    Refined.GenS.DecT.oIvAt, Refined.GenS.DecT.oNRAt, Refined.GenS.DecT.oSrAt, Refined.GenS.DecT.oElAt,
    Refined.GenS.DecT.oNwAt, Refined.GenS.DecT.oRoAt, Refined.GenS.DecT.oFdAt, Refined.GenS.DecT.pMT,
    Refined.GenS.DecT.ivA, Refined.GenS.DecT.nST, Refined.GenS.DecT.nColT, Refined.GenS.DecT.oClT,
    Refined.GenS.DecT.oTT, Refined.GenS.DecT.oFnT, Refined.GenS.DecT.oE2T, Refined.GenS.DecT.oZT,
    Refined.GenS.DecT.oHT, Refined.GenS.DecT.bnI, Refined.GenS.DecT.caI, Refined.GenS.DecT.cmI,
    Refined.GenS.DecT.sA, Gen.RowT.rowT, Gen.RowT.preP, Gen.RowT.gate1P, Gen.RowT.gate2P, Gen.RowT.parP,
    Gen.RowT.preET, Gen.RowT.aET, Gen.RowT.bET, Gen.RowT.cET, Gen.RowT.dET, Gen.RowT.parET, Gen.RowT.selET,
    Gen.RowT.FgET, Gen.RowT.FbET, Gen.RowT.dvT, Gen.RowT.pCcT, Gen.RowT.pFlT, Gen.RowT.pEsT, Gen.RowT.pDsT,
    Gen.RowT.eqWT, Refined.CoefT.coefX, Refined.CoefT.flT, Refined.CoefT.aReT, Refined.CoefT.aImT,
    Refined.CoefT.lpT, Refined.CoefT.minT, Refined.CoefT.maxT, Refined.CoefT.rdT, Refined.CoefT.vPosN,
    Refined.CoefT.sgT, Refined.CoefT.parT, Refined.CoefT.geT, Refined.CoefT.bitT, Refined.WRowT.progRX,
    Refined.WRowT.blkRX, Refined.WRowT.rowRX, Refined.WRowT.finRT, Refined.WRowT.preNT, Refined.WRowT.vrT,
    Refined.WRowT.mrT, Refined.WRowT.arT, Refined.WRowT.qrT, Refined.WRowT.selT, Refined.WRowT.geW,
    Refined.WRowT.eqWT, Refined.WRowT.parRT, Refined.WRowT.bdotR, Refined.WRowT.ppR, Refined.WRowT.l2N,
    Refined.WRowT.relD, Refined.WRowT.relR, Refined.WRowT.relCo, Refined.WRowT.tb, Refined.WRowT.pLbN,
    Gen.TermT.bitDotT, Gen.TermT.bitET, Gen.HelpT.gateT, Gen.HelpT.g1ET, Gen.HelpT.sqT, Gen.HelpT.sqET,
    Gen.HelpT.pwKT, Gen.HelpT.prevT, Gen.HelpT.angT, Gen.HelpT.angET, Gen.HelpT.o3T, Gen.HelpT.angStepT,
    Gen.SelT.divT, Gen.FPT.geZG, RelT.XP.rel, RelT.XT.rel, RelT.RE.rel, RelT.NE.rel, RelT.ZE.rel,
    RelT.PE.toXP, RelT.TE.toRE, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob, List.getD_cons_zero,
    List.getD_cons_succ, List.nil_append, List.cons_append, bEnv, ovr, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT,
    ↓reduceIte, Nat.reduceEqDiff]
  simp only [polyR, evalP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The count of the row-stage template**, for any environment with bounded loop bounds. -/
theorem progRX_ob_le (E : Env) {X N : ℕ} (hX : 1 ≤ X) (hN : 1 ≤ N)
    (h1 : E.en 1 ≤ X) (h3 : E.en 3 ≤ X) (h8 : E.en 8 ≤ X) (t3 : E.tnB 3 ≤ X) (t11 : E.tnB 11 ≤ N)
    (t12 : E.tnB 12 ≤ X) (t13 : E.tnB 13 ≤ X) (t17 : E.tnB 17 ≤ X ^ 2) (t22 : E.tnB 22 ≤ N) (t23 : E.tnB 23 ≤ X)
    (t24 : E.tnB 24 ≤ X) (t26 : E.tnB 26 ≤ X) (t27 : E.tnB 27 ≤ X) (t28 : E.tnB 28 ≤ X) (t29 : E.tnB 29 ≤ X)
    (t35 : E.tnB 35 ≤ N + X) (t40 : E.tnB 40 ≤ 31 * X + 4 * N) (t71 : E.tnB 71 ≤ X) (t72 : E.tnB 72 ≤ X)
    (t73 : E.tnB 73 ≤ X) (t74 : E.tnB 74 ≤ X) (t81 : E.tnB 81 ≤ X) (t82 : E.tnB 82 ≤ X) (t83 : E.tnB 83 ≤ X)
    (t84 : E.tnB 84 ≤ X) :
    WRowT.progRX.ob E [] ≤ 38968 * (X ^ 2 * N ^ 3 + X ^ 8 * N ^ 2) := by
  have hle : EnvLe E (bER E X N) := by
    refine envLe_bEnv _ _ _ ?_ ?_ <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨h1, h3, h8⟩
    · exact ⟨t3, t11, t12, t13, t17, t22, t23, t24, t26, t27, t28, t29, t35, t40, t71, t72, t73, t74, t81, t82,
        t83, t84⟩
  have h1 := XP.ob_mono hle (bnd_refl []) WRowT.progRX
  rw [progRX_ob_bER] at h1
  have h2 := evalP_le hX hN 8 polyR (by simp [polyR, okM])
  rw [show evalP polyR 1 1 = 38968 by simp [polyR, evalP]] at h2
  exact h1.trans h2

/-! ### The bounds of the row-stage environment -/

section Env

variable (n p r : ℕ)

theorem tnB_envWRb_le {t B : ℕ} (h : ∀ y < WRowT.tnRng n p r t, WRowT.tnR n p r t y ≤ B) :
    (WRowT.envWRb n p r).tnB t ≤ B := by
  refine lmax_le fun z hz => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  have hy' := List.mem_range.1 hy
  simp only [WRowT.tnRb, hy', ite_true]
  exact h y hy'

theorem tnB_lv_le {t B : ℕ} (h10 : 10 ≤ t) (h98 : t < 98) (h : ∀ y < Prm.J n, WRowT.tnN n p r t y ≤ B) :
    (WRowT.envWRb n p r).tnB t ≤ B := by
  refine tnB_envWRb_le n p r fun y hy => ?_
  rw [WRowT.tnRng_lv n p r h10 h98] at hy
  have e : WRowT.tnR n p r t y = WRowT.tnN n p r t y := by
    unfold WRowT.tnR
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
  rw [e]
  exact h y hy

/-- **The count of the row-stage template in its environment**: `X = U = 16384 (n + p + 1)`, `N = 2^n`. -/
theorem progRX_ob_envWRb (hr : r ≤ Prm.Tb n p) :
    WRowT.progRX.ob (WRowT.envWRb n p r) [] ≤
      38968 * (GateX.U n p ^ 2 * (2 ^ n) ^ 3 + GateX.U n p ^ 8 * (2 ^ n) ^ 2) := by
  obtain ⟨hL, -, -, hJ, hm, hK₁, hq, -, hKh, -, hb, -⟩ := GateX.env n p
  have hX : 1 ≤ GateX.U n p := GateX.one_le_U n p
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hrU := r_le_U n p r hr
  have hK2 := K2w_le n p r hr
  have hks : ∀ y < Prm.J n, AddrC.kL n y + AddrC.sL n y ≤ 2 ^ n := fun y hy => AddrR.kL_le n hy
  have hs : ∀ y, AddrC.sL n y ≤ 2 ^ n := fun y => Gen.AsmT.s_le_top n (y + 1)
  have tn : ∀ {t : ℕ} {B : ℕ}, 10 ≤ t → t < 98 → (∀ y < Prm.J n, WRowT.tnN n p r t y ≤ B) →
      (WRowT.envWRb n p r).tnB t ≤ B := fun h1 h2 h => tnB_lv_le n p r h1 h2 h
  refine progRX_ob_le _ hX hN hJ hK₁ hq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine tnB_envWRb_le n p r fun y _ => ?_
    show min (AddrR.sL n (y / (Prm.L n p + 2))) (Prm.L n p / 2 ^ (y % (Prm.L n p + 2))) ≤ _
    exact (min_le_right _ _).trans ((Nat.div_le_self _ _).trans hL)
  · exact tn (by norm_num) (by norm_num) fun y _ => hs y
  · exact tn (by norm_num) (by norm_num) fun y _ => hL
  · exact tn (by norm_num) (by norm_num) fun y _ => hm
  · exact tn (by norm_num) (by norm_num) fun y _ => by
      show Prm.L n p * fieldDeg n ≤ _
      rw [sq]; exact Nat.mul_le_mul hL hm
  · exact tn (by norm_num) (by norm_num) fun y _ => hs y
  · exact tn (by norm_num) (by norm_num) fun y _ => hL
  · exact tn (by norm_num) (by norm_num) fun y _ => hq
  · exact tn (by norm_num) (by norm_num) fun y _ => hK₁
  · exact tn (by norm_num) (by norm_num) fun y _ => hK2
  · exact tn (by norm_num) (by norm_num) fun y _ => hKh
  · exact tn (by norm_num) (by norm_num) fun y _ => hX
  · exact tn (by norm_num) (by norm_num) fun y hy => by
      show AddrC.kL n y + AddrC.sL n y + Prm.L n p ≤ _
      have := hks y hy; omega
  · exact tn (by norm_num) (by norm_num) fun y hy => by
      show 15 + Prm.L n p + 2 * (AddrC.kL n y + AddrC.sL n y + Prm.L n p + 1) +
        2 * (AddrC.kL n y + AddrC.sL n y + Prm.L n p) + 9 ≤ _
      have := hks y hy; omega
  · exact tn (by norm_num) (by norm_num) fun y _ => hq
  · exact tn (by norm_num) (by norm_num) fun y _ => hrU
  · exact tn (by norm_num) (by norm_num) fun y _ => hb
  · exact tn (by norm_num) (by norm_num) fun y _ => hKh
  · exact tn (by norm_num) (by norm_num) fun y _ => hq
  · exact tn (by norm_num) (by norm_num) fun y _ => hrU
  · exact tn (by norm_num) (by norm_num) fun y _ => hb
  · exact tn (by norm_num) (by norm_num) fun y _ => hKh

end Env

end W1n

end Refined

end LinearQuerySynthesis

