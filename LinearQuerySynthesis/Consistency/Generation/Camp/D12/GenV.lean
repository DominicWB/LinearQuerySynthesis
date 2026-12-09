import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

set_option autoImplicit false

/-!
# The generic composition at a small index width (`GenOfB`, additive two-width form)

* an **index width parameter `Zw n p`** in place of `Tb` (A.1: `Tb`; A.2: `vA2`), with the hypothesis that the
 generic circuit, its size term, `n` and `p` are below `2^(c · Zw)`;
* the compiler `F1bV` (two widths) in place of `F1bStmtT'`, and the per-step cost `stepsCostV`: the counted
 cost of `stepV` (template evaluation, let-compile; no gate compile) plus `F1bV`'s traffic at `Zs = Zw`, the
 wide constants at `Zb = Tb`;
* the two-width bound `xpLtV` of every step's template at `(c · Zw, c · Tb)`.

Generators, level loading, numbers and sources are the shared budget forms (`EnvGenZAB Bd`, `EnvGenLvB BdL`
with `J · BdL ≤ C · Bd`, `NumsInB Bd`, `SrcInGB Bd`), unchanged: the A.2 forms are their instances at
`Bd = SA2 · vA2²`, no new statements.

`genA2_of_genStmtV` (proved) reduces the target `GenTimeA2 Aw G` to `GenStmtV (SA2 · vA2²) vA2` for any family
`G` equal to the generic circuit, given `|GwG| + HwG ≤ C · SA2`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/-- **The counted cost and the traffic of a list of compile steps at two widths**: per step the counted cost of
`stepV` (template evaluation and let-compile), `F1bV`'s traffic `(szXP q (ob + 1) + W + 1) cB Zs`, and the wide
constants `szXP q · xpBg · cB Zb`. (The gates and `instrs · (W + 1)` are charged through the size term.) -/
noncomputable def stepsCostV (W z0 z1 Zs Zb : ℕ) : List Step → CSt → ℕ
  | [], _ => 0
  | st :: l, σ =>
    (stepV st.2.1 st.2.2 st.1 W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
      (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * cB Zs +
      szXP st.1 * xpBg st.2.1 Zs [] st.1 * cB Zb + stepsCostV W z0 z1 Zs Zb l (foldS W z0 z1 [st] σ).2

/--
 **The inputs of the first stage at index width `Zw`**: `CoreInB` with `F1bV` in place of
`F1bStmtT'`, the two-width bound of every first-stage step, and the cost input in `stepsCostV`.
-/
structure CoreInV (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) : Prop where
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
  cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Zw n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
        stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
          cB (Zw n p) + Bd n p)

/--
 **The inputs of a later stage at index width `Zw`**: `TStageInB` with the two-width bound of the
template and the cost input in `stepsCostV`.
-/
structure TStageInV (Bd Zw : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop where
  tmpl : ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → xpLtV (E n p Uin) (c * Zw n p) (c * Prm.Tb n p) [] q) ∧
    ∃ C : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (Zw n p)
          (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)
  src : W1jB.SrcInGB Bd S.src S.nIn T
  nums : W1jB.NumsInB Bd 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T
  ok : ∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)

/-- **The generic generation at index width `Zw` and budget `Bd`**: one fixed program writes the serialised
generic circuit at the evaluator's width within `K (|GwG| + HwG) cB(c Zw) + K Bd`. -/
def GenStmtV (Bd Zw : ℕ → ℕ → ℕ) (S₁ S₂ S₃ S₄ : TStage) : Prop :=
  ∃ (P : Prog) (K c : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    (P.run (St.init (inU n p Uin))).val.out =
      serial (EvaluateBit.width (Aw n p) (GwG S₁ S₂ S₃ S₄ n p Uin).length) (GwG S₁ S₂ S₃ S₄ n p Uin) ∧
    (P.run (St.init (inU n p Uin))).cost ≤
      K * ((GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin) * cB (c * Zw n p) + K * Bd n p

/--  **The generic composition at index width `Zw`**. -/
def GenOfV : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInV Bd Zw T → TStageInV Bd Zw S₁ T →
    TStageInV Bd Zw S₂ T → TStageInV Bd Zw S₃ T → TStageInV Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    GenStmtV Bd Zw S₁ S₂ S₃ S₄


/-- **The budget of Theorem A.2's generation**: `SA2 · vA2²` (`oracle_synthesis_10-12-26.tex:880`). -/
def BdA2 (n p : ℕ) : ℕ := SA2 n p * vA2 n p ^ 2

/-- `cB (c · v) ≤ 36 (c + 1)² v²` for `v ≥ 1`. -/
theorem cB_mul_le (c v : ℕ) (hv : 1 ≤ v) : cB (c * v) ≤ 36 * (c + 1) ^ 2 * v ^ 2 := by
  unfold cB
  have h1 : 2 * (c * v) + 1 ≤ 3 * (c + 1) * v := by nlinarith
  calc 4 * (2 * (c * v) + 1) ^ 2 ≤ 4 * (3 * (c + 1) * v) ^ 2 := by gcongr
    _ = 36 * (c + 1) ^ 2 * v ^ 2 := by ring

/-- **The A.2 reduction** (proved): the generic generation at index width `vA2` and budget `SA2 · vA2²`, for a
family `G` equal to the generic circuit with `|GwG| + HwG ≤ C · SA2`, is Theorem A.2's generation time
`GenTimeA2 Aw G`. `W1m.GwB` instantiates `G` with `WireB.oracleCircB … (termSlotA …) (colSlotA …)`. -/
theorem genA2_of_genStmtV (S₁ S₂ S₃ S₄ : TStage)
    (G : (n p : ℕ) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)) → List Gt)
    (hS : GenStmtV BdA2 vA2 S₁ S₂ S₃ S₄)
    (hG : ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin → GwG S₁ S₂ S₃ S₄ n p Uin = G n p Uin)
    (hlen : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), 1 ≤ n → AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin ≤ C * SA2 n p) :
    GenTimeA2 Aw G := by
  obtain ⟨P, K, c, hP⟩ := hS
  obtain ⟨C, hC⟩ := hlen
  refine ⟨P, 36 * K * C * (c + 1) ^ 2 + K, fun n p Uin hn hA => ?_⟩
  obtain ⟨h1, h2⟩ := hP n p Uin hA
  have hL := hC n p Uin hn hA
  rw [hG n p Uin hn hA] at h1 h2 hL
  refine ⟨h1, h2.trans ?_⟩
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hcB := cB_mul_le c (vA2 n p) hv
  have e1 : K * ((G n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin) * cB (c * vA2 n p) ≤
      K * (C * SA2 n p) * (36 * (c + 1) ^ 2 * vA2 n p ^ 2) := by gcongr
  have e2 : K * (C * SA2 n p) * (36 * (c + 1) ^ 2 * vA2 n p ^ 2) =
      36 * K * C * (c + 1) ^ 2 * (SA2 n p * vA2 n p ^ 2) := by ring
  unfold BdA2
  nlinarith [e1, e2]

end D12

end IBC

end LinearQuerySynthesis

