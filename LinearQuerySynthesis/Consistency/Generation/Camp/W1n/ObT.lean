import LinearQuerySynthesis.Consistency.Generation.Camp.W1n.ObC
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.WT

set_option autoImplicit false

/-!
The template `WTermT.progTX` of the terminal stage, in the cut environment `WTermT.envWTb n p r`.

* `progTX_ob_le`: for ANY environment whose nine loop-bound numbers are at most `X ≥ 1`,
 `progTX.ob E [] ≤ 28860 X²` (exactly `19724 + 8831 X + 305 X²` in the bounding environment);
* **`progTX_ob_envWTb`**: at `envWTb n p r`, `r ≤ T_b`, with `X = U = 16384 (n + p + 1)`: independent of `N`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace W1n

open Gen RT XC SLC SLC.WExp

/-- The bounding environment of the terminal stage. -/
def bET (E : Env) (X : ℕ) : Env :=
  bEnv E [(2, X), (6, X), (10, X), (11, X), (12, X), (13, X), (14, X), (34, X), (65, X)] []

theorem progTX_ob_bET (E : Env) (X : ℕ) : WTermT.progTX.ob (bET E X) [] = 19724 + 8831 * X + 305 * X ^ 2 := by
  simp only [bET,
    Gen.TermT.termT, Gen.TermT.preP, Gen.TermT.ang1P, Gen.TermT.ang2P, Gen.TermT.recP, Gen.TermT.gate1P,
    Gen.TermT.gate2P, Gen.TermT.outP, Gen.TermT.preET, Gen.TermT.segAT, Gen.TermT.oP, Gen.TermT.eET,
    Gen.TermT.fNextT, Gen.TermT.codeNZ, Gen.TermT.segST, Gen.TermT.segLT, Gen.TermT.eqWT, Gen.TermT.fET,
    Gen.TermT.xsET, Gen.TermT.nET, Gen.TermT.shET, Gen.TermT.recET, Gen.TermT.rET, Gen.TermT.bitET,
    Gen.TermT.bitDotT, Gen.TermT.tET, Gen.HelpT.gateT, Gen.HelpT.g1ET, Gen.HelpT.sqT, Gen.HelpT.sqET,
    Gen.HelpT.pwKT, Gen.HelpT.prevT, Gen.HelpT.angT, Gen.HelpT.angET, Gen.HelpT.o3T, Gen.HelpT.angStepT,
    Refined.GenS.msR, Gen.SelT.divT, Gen.FPT.geZG, Refined.CoefT.coefX, Refined.CoefT.flT,
    Refined.CoefT.aReT, Refined.CoefT.aImT, Refined.CoefT.lpT, Refined.CoefT.minT, Refined.CoefT.maxT,
    Refined.CoefT.rdT, Refined.CoefT.vPosN, Refined.CoefT.sgT, Refined.CoefT.parT, Refined.CoefT.geT,
    Refined.CoefT.bitT, Refined.WTermT.progTX, Refined.WTermT.blkTX, Refined.WTermT.termX,
    Refined.WTermT.relT, Refined.WTermT.coef1X, Refined.WTermT.coef2X, Refined.WTermT.relC,
    Refined.WTermT.psC, Refined.WTermT.preWT, Refined.WTermT.kWT, Refined.WTermT.pWT, Refined.WTermT.finWT,
    Refined.WTermT.geW, Refined.WTermT.eqWT, Refined.WTermT.bitDotT, Refined.WTermT.ppN, Refined.WTermT.oc1N,
    Refined.WTermT.oc2N, Refined.WTermT.opwN, RelT.XP.rel, RelT.XT.rel, RelT.RE.rel, RelT.NE.rel,
    RelT.ZE.rel, RelT.PE.toXP, RelT.TE.toRE, RelT.lN, RelT.lZ, XP.ob, XT.ob, RE.ob, NE.ob, NE.vb, ZE.ob,
    List.getD_cons_zero, List.getD_cons_succ, List.nil_append,
    bEnv, ovr, Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, Nat.reduceEqDiff,
    Bool.false_eq_true]
  ring

/-- **The count of the terminal-stage template**, for any environment with bounded loop bounds. -/
theorem progTX_ob_le (E : Env) {X : ℕ} (hX : 1 ≤ X) (h2 : E.en 2 ≤ X) (h6 : E.en 6 ≤ X) (h10 : E.en 10 ≤ X)
    (h11 : E.en 11 ≤ X) (h12 : E.en 12 ≤ X) (h13 : E.en 13 ≤ X) (h14 : E.en 14 ≤ X) (h34 : E.en 34 ≤ X)
    (h65 : E.en 65 ≤ X) : WTermT.progTX.ob E [] ≤ 28860 * X ^ 2 := by
  have hle : EnvLe E (bET E X) := by
    refine envLe_bEnv _ _ _ ?_ ?_ <;>
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, false_imp_iff,
        implies_true]
    exact ⟨h2, h6, h10, h11, h12, h13, h14, h34, h65⟩
  have h1 := XP.ob_mono hle (bnd_refl []) WTermT.progTX
  rw [progTX_ob_bET] at h1
  have hX2 : X ≤ X ^ 2 := by nlinarith
  have h1' : 1 ≤ X ^ 2 := by nlinarith
  omega

/-- **The count of the terminal-stage template in its environment**: `X = U = 16384 (n + p + 1)`. -/
theorem progTX_ob_envWTb (n p r : ℕ) (hr : r ≤ Prm.Tb n p) :
    WTermT.progTX.ob (WTermT.envWTb n p r) [] ≤ 28860 * GateX.U n p ^ 2 := by
  obtain ⟨-, -, -, -, -, hK₁, hq, -, hKh, -, hb, -⟩ := GateX.env n p
  have hX : 1 ≤ GateX.U n p := GateX.one_le_U n p
  have hbig := GateX.U_big n p
  have hd : Prm.d₀ n < 256 := (Prm.ok n 0).hd0'
  have hT := (WTermT.tOK_envWTb n p r).hT
  refine progTX_ob_le _ hX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hT 2 (by norm_num)]; show Prm.d₀ n ≤ _; omega
  · rw [hT 6 (by norm_num)]; exact hq
  · rw [hT 10 (by norm_num)]; exact hb
  · rw [hT 11 (by norm_num)]; exact hK₁
  · rw [hT 12 (by norm_num)]; exact K2w_le n p r hr
  · rw [hT 13 (by norm_num)]; exact hKh
  · rw [hT 14 (by norm_num)]; exact hX
  · rw [hT 34 (by norm_num)]; show 25 + 8 * Prm.d₀ n ≤ _; omega
  · rw [(WTermT.tOK_envWTb n p r).hr]; exact r_le_U n p r hr

end W1n

end Refined

end LinearQuerySynthesis

