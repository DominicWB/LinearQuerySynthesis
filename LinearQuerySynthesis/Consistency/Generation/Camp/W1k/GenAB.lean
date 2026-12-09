import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.LvLoadB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.ChainW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Stmt
import LinearQuerySynthesis.Refined.GenCostG

set_option autoImplicit false

/-!
Defines the generic circuit `GwG`, size `HwG`, stage record `TStage`, and `F1aNETmpl`. `Gw = GwG ST SC SR SQ` and `Hw = HwG …` hold by `rfl`
(`A1Skel.lean`). Statements only; no proof in this file.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ### Generic stage definitions -/

/-- the corrected `F1a_NE_tmpl`. -/
def F1aNETmpl : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog), ∀ t : NE, ∃ K : ℕ,
    ∀ (g T L : ℕ) (c b a : ℕ), c + L ≤ b → g + 2 + 2 * T ≤ a → 2 ≤ g →
    ∀ (Z : ℕ) (E : Env) (ctx : List ℕ), ctx.length = L → b + a < 2 ^ Z → t.Lt E ctx Z →
      Sim (fun s => EnvAt s g T E ∧ CtxAt s c ctx) (P g T L t c b a) (t.evalC E ctx)
        (fun x s s' => s'.reg b = x ∧ Keeps b a 0 0 s s') (fun _ => K * (t.ob + 1) * cB Z)

/--
 **A later stage**: the program `prog` on `nIn` input words of `W` bits, input word `k` read from the
first-stage word `src k`, output word that of variable `uo` (the data of `WireB.Slot`).
-/
structure TStage where
  prog : (n p : ℕ) → UM n p → List XE
  src : (n p : ℕ) → UM n p → ℕ → ℕ
  W : (n p : ℕ) → UM n p → ℕ
  nIn : (n p : ℕ) → UM n p → ℕ
  uo : (n p : ℕ) → UM n p → ℕ

namespace TStage

variable (S : TStage) (n p : ℕ) (Uin : UM n p)

/-- The word circuit of the stage. -/
def circ : List Gt := xwcirc (S.W n p Uin) (S.nIn n p Uin) (xletsProg (S.nIn n p Uin) (S.prog n p Uin))

/-- The output word of the stage. -/
def outW : List ℕ :=
  xwout (S.W n p Uin) (S.nIn n p Uin) (xletsProg (S.nIn n p Uin) (S.prog n p Uin))
    (xletsReg (S.nIn n p Uin) (S.prog n p Uin) (S.uo n p Uin))

/-- The renumbering of the stage appended at the wire `B`. -/
noncomputable def rel (B : ℕ) : ℕ → ℕ :=
  WireM.relAt n p (RS.rCh n p) Uin (S.src n p Uin) (S.W n p Uin) (S.nIn n p Uin) B

/-- The stage appended at the wire `B`. -/
noncomputable def gS (B : ℕ) : List Gt := (S.circ n p Uin).map (Gt.reloc (S.rel n p Uin B))

/-- The output wire of the stage appended at the wire `B`. -/
noncomputable def oS (B : ℕ) : ℕ := S.rel n p Uin B ((S.outW n p Uin).headD 0)

/-- The size term of the stage. -/
noncomputable def sz : ℕ := stH (S.W n p Uin) (S.nIn n p Uin) (S.prog n p Uin)

end TStage

/-- **The generic circuit**: the first stage, the four later stages appended in order, and the three
exclusive-or gates of their output wires (the layout of `WireM.oracleCircW` and `WireB.oracleCircB`). -/
noncomputable def GwG (S₁ S₂ S₃ S₄ : TStage) (n p : ℕ) (Uin : UM n p) : List Gt :=
  let b₁ := WireM.base2 n p (RS.rCh n p) Uin
  let b₂ := b₁ + (S₁.gS n p Uin b₁).length
  let b₃ := b₂ + (S₂.gS n p Uin b₂).length
  let b₄ := b₃ + (S₃.gS n p Uin b₃).length
  let bX := b₄ + (S₄.gS n p Uin b₄).length
  WireM.gates1 n p (RS.rCh n p) Uin ++ (S₁.gS n p Uin b₁ ++ (S₂.gS n p Uin b₂ ++ (S₃.gS n p Uin b₃ ++
    (S₄.gS n p Uin b₄ ++ [Gt.xor (S₁.oS n p Uin b₁) (S₂.oS n p Uin b₂), Gt.xor bX (S₃.oS n p Uin b₃),
      Gt.xor (bX + 1) (S₄.oS n p Uin b₄)]))))

/-- **The generic non-gate size**: `Hw` with the four later stage terms generic. -/
noncomputable def HwG (S₁ S₂ S₃ S₄ : TStage) (n p : ℕ) (Uin : UM n p) : ℕ :=
  (2 ^ n) ^ 2 + Aw n p +
    stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)) +
    S₁.sz n p Uin + S₂.sz n p Uin + S₃.sz n p Uin + S₄.sz n p Uin

/-! ### The steps the machine runs and their cost -/

/-- The chain's environments with the phase environment cut to its table `0` (as in `lvEnv`). -/
def chCut (n p : ℕ) : LvT.ChEnvs :=
  { PrmC.chEnvsOf (PrmC.lvDs n p) with
    lv := fun i => { (PrmC.chEnvsOf (PrmC.lvDs n p)).lv i with
      st := { ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st with
        Eph := cut1 ((PrmC.chEnvsOf (PrmC.lvDs n p)).lv i).st.Eph } } }

/-- The environments of the first stage with the cut chain. -/
noncomputable def pWCut (n p : ℕ) (Uin : UM n p) : FirstWT.PWEnvs :=
  { FirstWT.pWEnvs n p (RS.rCh n p) Uin with ch := chCut n p }

/-- **The steps of the first stage as the machine runs them**: decoder, inputs, the `J` levels. -/
noncomputable def firstSteps (n p : ℕ) (Uin : UM n p) : List Step := pwSteps (pWCut n p Uin)

/-- **The counted cost and the traffic of a list of compile steps** from a compile state: per step the
package's counted cost of `stepC` and `(ob + W + 1) cB Zt`. -/
def stepsCost (W z0 z1 Zt : ℕ) : List Step → CSt → ℕ
  | [], _ => 0
  | st :: l, σ =>
    (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
      (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Zt + stepsCost W z0 z1 Zt l (foldS W z0 z1 [st] σ).2

/-- The initial compile state of a stage on `nIn` words of `W` bits. -/
def initS (W nIn : ℕ) : CSt := (nIn * W + 2, inWords W, id, nIn, nIn)

/-! ### The inputs -/

/-- **The inputs of the first stage** (shared by A1 and C2), at budget `Bd`. -/
structure CoreInB (Bd : ℕ → ℕ → ℕ) (T : ℕ) : Prop where
  hT : 1 ≤ T
  f1b : F1bW1l.F1bStmtT'
  f1a : F1aNETmpl
  dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
    W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T
  ad : (∀ g, 4 ≤ g →
      W1jB.EnvGenZAB Bd (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
    W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T
  lv : ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
    ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * Bd n p
  chFit : ∀ n p, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
    (WireP.oA n p (RS.rCh n p))
  nums : W1jB.NumsInB Bd 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
    WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T
  cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCost (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (Prm.Tb n p) + Bd n p)

/-- **The inputs of a later stage**, at budget `Bd`: one constant template whose value, in an environment
generated at the input promise and meeting `EnvOKA`, is the stage program, with the counted cost and traffic
of its compile step at most `C ((gates + size term) cB Tb + Bd)`; the source map and the numbers `W`, `nIn`,
`uo` from templates; `XLetsOK`; the sources below the first stage's variables; the output variable below the
stage's variables; `1 ≤ W ≤ c (n + p + 1)`. -/
structure TStageInB (Bd : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop where
  tmpl : ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    ∃ C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      stepsCost (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (Prm.Tb n p)
          [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)
  src : W1jB.SrcInGB Bd S.src S.nIn T
  nums : W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T
  ok : ∀ n p Uin, AddrP.Adm n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.Adm n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.Adm n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)

/-! ### The statement -/

/-- **The generic `A1_gen` at budget `Bd`**: one fixed program writes the serialised generic circuit at the
evaluator's width within `K (|GwG| + HwG) cB(c Tb) + K Bd`. -/
def GenStmtB (Bd : ℕ → ℕ → ℕ) (S₁ S₂ S₃ S₄ : TStage) : Prop :=
  ∃ (P : Prog) (K c : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    (P.run (St.init (inU n p Uin))).val.out =
      serial (EvaluateBit.width (Aw n p) (GwG S₁ S₂ S₃ S₄ n p Uin).length) (GwG S₁ S₂ S₃ S₄ n p Uin) ∧
    (P.run (St.init (inU n p Uin))).cost ≤
      K * ((GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin) * cB (c * Prm.Tb n p) + K * Bd n p

/-- **Generic four-stage composition at budget `Bd` (`GenOfB`)**. -/
def GenOfB : Prop :=
  ∀ (Bd : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInB Bd T → TStageInB Bd S₁ T →
    TStageInB Bd S₂ T → TStageInB Bd S₃ T → TStageInB Bd S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin < 2 ^ (c * Prm.Tb n p)) →
    GenStmtB Bd S₁ S₂ S₃ S₄

end W1k

end IBC

end LinearQuerySynthesis
