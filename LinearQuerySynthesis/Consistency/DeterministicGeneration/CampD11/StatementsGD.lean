import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.GenV2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.RowDX
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

/-!
# The generation side of `oracleCircD` (Theorem A.2, `O(S v²)`), interface statements

Manuscript `oracle_synthesis_10-12-26.tex:880` (Theorem A.2): "generating the list takes $\mathcal{O}(Sv^2)$";
l.2678 ("Evaluation and generation"); the public constants of l.2661 (odd powers of the labels).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-! ## A later stage of let-programs with Boolean blocks -/

/-- **A later stage with Boolean blocks** (as `W1k.TStage`, the program a list of `YC.YE`). -/
structure TStageY where
  prog : (n p : ℕ) → UM n p → List YC.YE
  src : (n p : ℕ) → UM n p → ℕ → ℕ
  W : (n p : ℕ) → UM n p → ℕ
  nIn : (n p : ℕ) → UM n p → ℕ
  uo : (n p : ℕ) → UM n p → ℕ

namespace TStageY

variable (S : TStageY) (n p : ℕ) (Uin : UM n p)

/-- The circuit of the stage (`YC.ywcirc`, the sharing cache). -/
def circ : List Gt := YC.ywcirc (S.W n p Uin) (S.nIn n p Uin) (YC.yletsProg (S.nIn n p Uin) (S.prog n p Uin))

/-- The output word of the stage. -/
def outW : List ℕ :=
  YC.ywout (S.W n p Uin) (S.nIn n p Uin) (YC.yletsProg (S.nIn n p Uin) (S.prog n p Uin))
    (YC.yletsReg (S.nIn n p Uin) (S.prog n p Uin) (S.uo n p Uin))

/-- The renumbering of the stage appended at the wire `B` (as `W1k.TStage.rel`). -/
noncomputable def rel (B : ℕ) : ℕ → ℕ :=
  WireM.relAt n p (RS.rCh n p) Uin (S.src n p Uin) (S.W n p Uin) (S.nIn n p Uin) B

/-- The stage appended at the wire `B`. -/
noncomputable def gS (B : ℕ) : List Gt := (S.circ n p Uin).map (Gt.reloc (S.rel n p Uin B))

/-- The output wire of the stage appended at the wire `B`. -/
noncomputable def oS (B : ℕ) : ℕ := S.rel n p Uin B ((S.outW n p Uin).headD 0)

/--  The size term of the stage (as `W1k.TStage.sz`, `stH`, on the instructions of `ycomp`). -/
noncomputable def sz : ℕ :=
  (S.nIn n p Uin + (YC.yletsProg (S.nIn n p Uin) (S.prog n p Uin)).length + (S.prog n p Uin).length + 1) *
    (S.W n p Uin + 1)

end TStageY

/--  **The generic circuit with a Boolean-block third stage** (`GwG`, the layout of `oracleCircG`). -/
noncomputable def GwGD (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage) (n p : ℕ) (Uin : UM n p) : List Gt :=
  let b₁ := WireM.base2 n p (RS.rCh n p) Uin
  let b₂ := b₁ + (S₁.gS n p Uin b₁).length
  let b₃ := b₂ + (S₂.gS n p Uin b₂).length
  let b₄ := b₃ + (S₃.gS n p Uin b₃).length
  let bX := b₄ + (S₄.gS n p Uin b₄).length
  WireM.gates1 n p (RS.rCh n p) Uin ++ (S₁.gS n p Uin b₁ ++ (S₂.gS n p Uin b₂ ++ (S₃.gS n p Uin b₃ ++
    (S₄.gS n p Uin b₄ ++ [Gt.xor (S₁.oS n p Uin b₁) (S₂.oS n p Uin b₂), Gt.xor bX (S₃.oS n p Uin b₃),
      Gt.xor (bX + 1) (S₄.oS n p Uin b₄)]))))

/--  **The generic non-gate size** (`HwG` with the third stage a `TStageY`). -/
noncomputable def HwGD (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage) (n p : ℕ) (Uin : UM n p) : ℕ :=
  (2 ^ n) ^ 2 + Aw n p +
    stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
    S₁.sz n p Uin + S₂.sz n p Uin + S₃.sz n p Uin + S₄.sz n p Uin

/-! ## The compile step of a template with Boolean blocks, and F1b for it -/

/-- **A template cost model** for `YGen.YP` (the counted layer's choice, fixed once): the template size
`szY`, the traffic `obY E q` of its evaluation in the environment `E`, the two-width bound `LtY E Zs Zb q`
(numbers below `2^Zs`, integer constants below `2^Zb`) and the number `bgY E Zs q` of wide constants. -/
structure YCM where
  szY : YGen.YP → ℕ
  obY : Env → YGen.YP → ℕ
  LtY : Env → ℕ → ℕ → YGen.YP → Prop
  bgY : Env → ℕ → YGen.YP → ℕ

/-- **One compile step of a `YE` template**: the let-compile of the entries and the gate compile `ycomp`
(cache empty at the start; one step per stage). -/
noncomputable def stepVY (E : Env) (q : YGen.YP) (W z0 z1 k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (List Gt × (ℕ → List ℕ)) × (List YC.YIns × (ℕ → ℕ)) :=
  let r := YC.yletsComp (q.eval E []) vm t nv
  (YC.ycomp W z0 z1 k R nv none r.1, r)


/--
 The traffic of the single step of a `TStageY` (`stepsCostV` on one step, gates and instructions in
the size term).
-/
def stepCostVY (M : YCM) (E : Env) (q : YGen.YP) (W Zs Zb : ℕ) : ℕ :=
  (M.szY q * (M.obY E q + 1) + W + 1) * cB Zs + M.szY q * M.bgY E Zs q * cB Zb


/--  **The generic generation with a Boolean-block third stage** (`GenStmtV` for `GwGD`, `HwGD`). -/
def GenStmtVD (Bd Zw : ℕ → ℕ → ℕ) (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage) : Prop :=
  ∃ (P : Prog) (K c : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    (P.run (St.init (inU n p Uin))).val.out =
      serial (EvaluateBit.width (Aw n p) (GwGD S₁ S₂ S₃ S₄ n p Uin).length) (GwGD S₁ S₂ S₃ S₄ n p Uin) ∧
    (P.run (St.init (inU n p Uin))).cost ≤
      K * ((GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin) * cB (c * Zw n p) + K * Bd n p


/--  **The A.2 reduction** (`genA2_of_genStmtV`, the same proof). -/
theorem genA2_of_genStmtVD (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt)
    (hS : GenStmtVD BdA2 vA2 S₁ S₂ S₃ S₄)
    (hG : ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.AdmW n p Uin → GwGD S₁ S₂ S₃ S₄ n p Uin = G n p Uin)
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.AdmW n p Uin →
      (GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin ≤ C * SA2 n p) :
    GenTimeA2W Aw G := by
  obtain ⟨P, K, c, hP⟩ := hS
  obtain ⟨C, hC⟩ := hlen
  refine ⟨P, 36 * K * C * (c + 1) ^ 2 + K, fun n p Uin hn hA => ?_⟩
  obtain ⟨h1, h2⟩ := hP n p Uin hA
  have hL := hC n p Uin hn hA
  rw [hG n p Uin hn hA] at h1 h2 hL
  refine ⟨h1, h2.trans ?_⟩
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hcB := cB_mul_le c (vA2 n p) hv
  have e1 : K * ((G n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin) * cB (c * vA2 n p) ≤
      K * (C * SA2 n p) * (36 * (c + 1) ^ 2 * vA2 n p ^ 2) := by gcongr
  have e2 : K * (C * SA2 n p) * (36 * (c + 1) ^ 2 * vA2 n p ^ 2) =
      36 * K * C * (c + 1) ^ 2 * (SA2 n p * vA2 n p ^ 2) := by ring
  unfold BdA2
  nlinarith [e1, e2]


/-! ## The row stage with the Boolean-block decoder as a `TStageY` -/

/--  **The row slot `WireD.rowSlotD` as a stage** (`SRB` with `WireRD.progRD`). -/
noncomputable def SRD : TStageY :=
  ⟨fun n p _ => WireRD.progRD n p (RS.rCh n p), fun n p _ => WireR.srcR n p (RS.rCh n p),
    fun n p _ => WireRS.WWrS n p (RS.rCh n p), fun n p _ => WireR.nIn n p (RS.rCh n p),
    fun n p _ => WireR.outR n p (RS.rCh n p)⟩

/--  **The generic circuit is `oracleCircD`'s gate list** (proved, `rfl`; `GwB_eq` for D11). -/
theorem GwD_eq (n p : ℕ) (Uin : UM n p) :
    GwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin =
      (Refined.WireD.oracleCircD n p (RS.rCh n p) Uin (Refined.WireBA.termSlotA n p (RS.rCh n p))
        (Refined.WireBA.colSlotA n p (RS.rCh n p))).gates :=
  rfl


/-!  ### The SRD stage facts (`TStageInV` fields) -/


/--  The template of the row stage evaluates to its program (`progRDY_eval_envWRD`, proved). -/
theorem srd_tmpl_eval (n p : ℕ) (Uin : UM n p) :
    YGen.RowDY.progRDY.eval (YGen.RowDY.envWRD n p (RS.rCh n p)) [] = SRD.prog n p Uin :=
  YGen.RowDY.progRDY_eval_envWRD n p (RS.rCh n p)


end D11G

end IBC

end LinearQuerySynthesis
