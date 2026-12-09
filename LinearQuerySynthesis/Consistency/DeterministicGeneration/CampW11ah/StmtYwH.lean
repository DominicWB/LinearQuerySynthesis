import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenV2L
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.FirstW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.LvLoadB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.C2Inter

/-!
# Width-hinted two-width step interface `F1bVYwH` and assembly `GenOfVD4H`

Defines the width-hinted Boolean-block template compile-step interface `F1bVYwH` (whose precondition
places the step widths `Zs, Zb` in registers `4, 5`, alongside `BcW W`, `ycm.LtY E Zs Zb q`,
`E.TabOK`, and `YC.YLetsOK`) and its four-stage composition into the deterministic Theorem A.2
generator `genA2_time_oracleCircD`:

* `F1bVYwH`: width-hinted Boolean-block template compile-step interface (`s.reg 4 = Zs ∧ s.reg 5 = Zb`).
  Consumed as a hypothesis by `NewDH/Stage.lean` and `NewDH/InputsFinal.lean`, and constructed
  concretely in `Consistency/OptionRA1Endpoint.lean` via `GY.Block.step_of_three`.
* `CoreInV2LHD`, `ZwProgD`: standalone copies of `W12l.CoreInV2LH` and `W12l.ZwProg` avoiding an
  import cycle with `W1vB.Main`.
* `GenOfVD4H`: four-stage composition combining `F1bVYwH`, `CoreInV2LHD`, stage inputs (with a
  Boolean-block third stage `TStageInVY4`), an aggregate-width bound `< 2^(c * Zw n p)`, `ChOffWD Zw`,
  and `ZwProgD Zw` to yield `GenStmtVD Bd Zw S₁ S₂ S₃ S₄`.
* `genA2_of_genOfVD4H`: further takes gate-list identity (`GwGD = G`) and length bound
  (`|GwGD| + HwGD ≤ C * SA2`) to derive `GenTimeA2W Aw G`; `genA2_time_oracleCircD_of4H` instantiates
  this at `SRD` to prove `genA2_time_oracleCircD`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W12l

/-- **Width-hinted Boolean-block compile step (`F1bVYwH`)**: two-width template compilation with `s.reg 4 = Zs ∧ s.reg 5 = Zb`, `BcW W`, `ycm.LtY E Zs Zb q`, `E.TabOK`, and `YC.YLetsOK` in the precondition. -/
def F1bVYwH : Prop :=
  ∃ (P : ℕ → ℕ → YGen.YP → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T : ℕ) (q : YGen.YP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Zs Zb v W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → BcW W (q.eval E []) → Zs ≤ Zb → b + a + 8 * (ycm.szY q + 1) < 2 ^ Zs → ycm.LtY E Zs Zb q →
      E.TabOK → YC.YLetsOK (q.eval E []) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Zs →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepVY E q W z0 z1 k R vm t nv).1.1.length +
        (nv + (stepVY E q W z0 z1 k R vm t nv).2.1.length + 2) * (W + 1)) < 2 ^ Zs →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Zs s v kr B tab e ∧ s.reg 4 = Zs ∧ s.reg 5 = Zb ∧ EnvAt s g T E ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ Rows s W nv R ∧ ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (pure (stepVY E q W z0 z1 k R vm t nv))
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1)
          (fun _ => K * (ycm.szY q * (ycm.obY E q + 1) +
            (stepVY E q W z0 z1 k R vm t nv).1.1.length +
            ((stepVY E q W z0 z1 k R vm t nv).2.1.length + 1) * (W + 1)) * (v + cB Zs) +
            K * ycm.szY q * ycm.bgY E Zs q * cB Zb)


/-- **`CoreInV2LH`, restated**. -/
structure CoreInV2LHD (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) : Prop where
  hT : 1 ≤ T
  f1b : F1bVH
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
  nums : NumsInL Bd Zw 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
    WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T
  ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (c * Zw n p) (c * Prm.Tb n p) [] st.1
  cost : ∃ c C : ℕ, 1 ≤ c ∧ ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * Zw n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (Zw n p) + Bd n p)


/-- **`ZwProgD`**: the index width `Zw` is computable by a fixed `IBC.Prog` within `K * (n + p + 1) * cB Z`. -/
def ZwProgD (Zw : ℕ → ℕ → ℕ) : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ (n p Z : ℕ), 64 ≤ Z → 4 * (n + p + 64) < 2 ^ Z → Zw n p < 2 ^ Z →
    Triple (fun s => s.reg Lay.rn = n ∧ s.reg Lay.rp = p) P
      (fun s s' => s'.reg Lay.rV = (Zw n p : ℤ) ∧
        (∀ j, (j = 0 ∨ j = 3 ∨ (16 ≤ j ∧ j < 40)) → s'.reg j = s.reg j) ∧ (∀ A, s'.arr A = s.arr A) ∧
        s'.out = s.out)
      (K * (n + p + 1) * cB Z)

/-- **Width-hinted four-stage composition (`GenOfVD4H`)**: combines `F1bVYwH`, `CoreInV2LHD`,
stage inputs (with a Boolean-block third stage `TStageInVY4`), an aggregate-width premise
`< 2^(c * Zw n p)`, `ChOffWD Zw`, and `ZwProgD Zw` to yield `GenStmtVD Bd Zw S₁ S₂ S₃ S₄`
(from which `genA2_of_genOfVD4H` derives `GenTimeA2W Aw G` given gate-list identity and length bounds). -/
def GenOfVD4H : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ : W1k.TStage) (S₃ : TStageY) (S₄ : W1k.TStage), F1bVYwH →
    CoreInV2LHD Bd Zw T → W1k.TStageInV2W Bd Zw S₁ T → W1k.TStageInV2W Bd Zw S₂ T →
    TStageInVY4 Bd Zw S₃ T → W1k.TStageInV2W Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      (GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    ChOffWD Zw → ZwProgD Zw → GenStmtVD Bd Zw S₁ S₂ S₃ S₄

/-- **Theorem A.2's generation time from the width-hinted composition `GenOfVD4H`**. -/
theorem genA2_of_genOfVD4H (hV : GenOfVD4H) (hF : F1bVYwH) {T : ℕ} (S₁ S₂ : W1k.TStage) (S₃ : TStageY)
    (S₄ : W1k.TStage) (hcore : CoreInV2LHD BdA2 vA2 T) (h₁ : W1k.TStageInV2W BdA2 vA2 S₁ T)
    (h₂ : W1k.TStageInV2W BdA2 vA2 S₂ T) (h₃ : TStageInVY4 BdA2 vA2 S₃ T) (h₄ : W1k.TStageInV2W BdA2 vA2 S₄ T)
    (hw : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      (GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * vA2 n p))
    (hch : ChOffWD vA2) (hzw : ZwProgD vA2)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt)
    (hG : ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.AdmW n p Uin → GwGD S₁ S₂ S₃ S₄ n p Uin = G n p Uin)
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.AdmW n p Uin →
      (GwGD S₁ S₂ S₃ S₄ n p Uin).length + HwGD S₁ S₂ S₃ S₄ n p Uin ≤ C * SA2 n p) :
    GenTimeA2W Aw G :=
  genA2_of_genStmtVD S₁ S₂ S₃ S₄ G (hV BdA2 vA2 T S₁ S₂ S₃ S₄ hF hcore h₁ h₂ h₃ h₄ hw hch hzw) hG hlen

/-- **Theorem A.2 generator bound `genA2_time_oracleCircD` from the width-hinted inputs** (`GenOfVD4H` and `F1bVYwH`). -/
theorem genA2_time_oracleCircD_of4H (hG : GenOfVD4H) (hF : F1bVYwH) {T : ℕ}
    (hcore : CoreInV2LHD BdA2 vA2 T)
    (hT : W1k.TStageInV2W BdA2 vA2 W1m.STA T) (hC : W1k.TStageInV2W BdA2 vA2 W1m.SCA T)
    (hR : TStageInVY4 BdA2 vA2 SRD T) (hQ : W1k.TStageInV2W BdA2 vA2 W1m.SQ T)
    (hw : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      (GwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin).length + HwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin + n + p <
        2 ^ (c * vA2 n p))
    (hch : ChOffWD vA2) (hzw : ZwProgD vA2)
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.AdmW n p Uin →
      (GwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin).length + HwGD W1m.STA W1m.SCA SRD W1m.SQ n p Uin ≤
        C * SA2 n p) :
    GenTimeA2W (fun n p => Refined.Bin.OW.width n p (Refined.RS.rCh n p))
      (fun n p Uin => (Refined.WireD.oracleCircD n p (Refined.RS.rCh n p) Uin
        (Refined.WireBA.termSlotA n p (Refined.RS.rCh n p))
        (Refined.WireBA.colSlotA n p (Refined.RS.rCh n p))).gates) :=
  genA2_of_genOfVD4H hG hF W1m.STA W1m.SCA SRD W1m.SQ hcore hT hC hR hQ hw hch hzw _
    (fun n p Uin _ _ => GwD_eq n p Uin) hlen


end D11G

end IBC

end LinearQuerySynthesis
