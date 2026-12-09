import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV

set_option autoImplicit false

/-!
**Change.** In `CoreInV2.cost` and `TStageInV2.tmpl` the stage cost is `stepsCostV … (c * Zw n p) …` for some
`c` chosen by the stage (`∃ c C`), as the stage's `xpLtV` bound already is. `GenOfV2` takes these inputs;
**`genA2_of_genOfV2`** (proved) gives Theorem A.2's generation time from `GenOfV2` and the inputs at
`Bd = SA2 · v_{A.2}²`, `Zw = v_{A.2}` through the proved `genA2_of_genStmtV` (`GenStmtV` unchanged:
`cB (c · v) ≤ 36 (c + 1)² v²`).

The constant `c` is left to each stage: a fixed small `c` (any `c ≥ 6` meets `F1bV`'s frame `Zs ≥ 18` at
`v_{A.2} ≥ 3`) makes every stage prove its narrow constants narrow at that width with tight constants, while the
composition can take the maximum of the stages' `c` and pass down with `xpBg_anti'` (`W12b/EVC2.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/--
 **The inputs of the first stage at index width `Zw`, stage cost at `c · Zw`**: `CoreInB` with `F1bV` in place of
`F1bStmtT'`, the two-width bound of every first-stage step, and the cost input in `stepsCostV`.
-/
structure CoreInV2 (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) : Prop where
  hT : 1 ≤ T
  f1b : F1bV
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
  ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (c * Zw n p) (c * Prm.Tb n p) [] st.1
  cost : ∃ c C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * Zw n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (Zw n p) + Bd n p)

/--
 **The inputs of a later stage at index width `Zw`, stage cost at `c · Zw`**: `TStageInB` with the two-width bound of the
template and the cost input in `stepsCostV`.
-/
structure TStageInV2 (Bd Zw : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop where
  tmpl : ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.Adm n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → xpLtV (E n p Uin) (c * Zw n p) (c * Prm.Tb n p) [] q) ∧
    ∃ c C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (c * Zw n p)
          (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)
  src : W1jB.SrcInGB Bd S.src S.nIn T
  nums : W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T
  ok : ∀ n p Uin, AddrP.Adm n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.Adm n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.Adm n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)

/--  **The generic composition at index width `Zw`, stage costs at `c · Zw`**. -/
def GenOfV2 : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInV2 Bd Zw T → TStageInV2 Bd Zw S₁ T →
    TStageInV2 Bd Zw S₂ T → TStageInV2 Bd Zw S₃ T → TStageInV2 Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    GenStmtV Bd Zw S₁ S₂ S₃ S₄


/-- Auxiliary specification `genA2_of_genOfV2`. -/
theorem genA2_of_genOfV2 (hV : GenOfV2) {T : ℕ} (S₁ S₂ S₃ S₄ : TStage)
    (hcore : CoreInV2 BdA2 vA2 T) (h₁ : TStageInV2 BdA2 vA2 S₁ T) (h₂ : TStageInV2 BdA2 vA2 S₂ T)
    (h₃ : TStageInV2 BdA2 vA2 S₃ T) (h₄ : TStageInV2 BdA2 vA2 S₄ T)
    (hw : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * vA2 n p))
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt)
    (hG : ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin → GwG S₁ S₂ S₃ S₄ n p Uin = G n p Uin)
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin ≤ C * SA2 n p) :
    GenTimeA2 Aw G :=
  genA2_of_genStmtV S₁ S₂ S₃ S₄ G (hV BdA2 vA2 T S₁ S₂ S₃ S₄ hcore h₁ h₂ h₃ h₄ hw) hG hlen

end D12

end IBC

end LinearQuerySynthesis

