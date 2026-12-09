import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.GenV2

set_option autoImplicit false

/-!
1. **Number templates at the index width** (`CoreInV2.nums`, `TStageInV2.nums`): `NumsInB` becomes `NumsInL`,
 which adds `∃ c, ∀ n p Uin, Adm → ∀ j < m, (t j).Lt (E n p Uin) [] (c * Zw n p)`.
2. **The source template at the index width** (`TStageInV2.src`): `SrcInGB` becomes `SrcInL`, which adds
 `∃ c, ∀ n p Uin, Adm → ∀ q < nIn₂ n p Uin, t.Lt (E n p Uin) [q] (c * Zw n p)`.
3. **Stage-cost multiplier at least `1`**: `∃ c C, …` becomes
 `∃ c C, 1 ≤ c ∧ …`.

The changes only strengthen hypotheses: `genOfV2L_of_genOfV2: GenOfV2 → GenOfV2L`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/--
 **Numbers from templates at the index width**: `NumsInB` with the number templates below
`2^{c · Zw}` along their evaluation.
-/
def NumsInL (Bd Zw : ℕ → ℕ → ℕ) (m : ℕ) (f : (n p : ℕ) → UM n p → ℕ → ℕ) (T : ℕ) : Prop :=
  ∃ (t : ℕ → NE) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < m, (t j).eval (E n p Uin) [] = f n p Uin j) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < m, (t j).Lt (E n p Uin) [] (c * Zw n p)

/--
 **A source map from a template at the index width**: `SrcInGB` with the source template below
`2^{c · Zw}` along its evaluation at every input word.
-/
def SrcInL (Bd Zw : ℕ → ℕ → ℕ) (src : (n p : ℕ) → UM n p → ℕ → ℕ) (nIn₂ : (n p : ℕ) → UM n p → ℕ)
    (T : ℕ) : Prop :=
  ∃ (t : NE) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < nIn₂ n p Uin, t.eval (E n p Uin) [q] = src n p Uin q) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < nIn₂ n p Uin, t.Lt (E n p Uin) [q] (c * Zw n p)

theorem NumsInL.toB {Bd Zw : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ}
    (h : NumsInL Bd Zw m f T) : W1jB.NumsInB Bd m f T := by
  obtain ⟨t, E, h1, h2, h3, -⟩ := h
  exact ⟨t, E, h1, h2, h3⟩

theorem SrcInL.toB {Bd Zw : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ}
    {T : ℕ} (h : SrcInL Bd Zw src nIn₂ T) : W1jB.SrcInGB Bd src nIn₂ T := by
  obtain ⟨t, E, h1, h2, h3, -⟩ := h
  exact ⟨t, E, h1, h2, h3⟩

/--
 **The inputs of the first stage at index width `Zw`, stage cost at `c · Zw`** (`CoreInV2` with `NumsInL` and `1 ≤ c`): `CoreInB` with `F1bV` in place of
`F1bStmtT'`, the two-width bound of every first-stage step, and the cost input in `stepsCostV`.
-/
structure CoreInV2L (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) : Prop where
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

/--
 **The inputs of a later stage at index width `Zw`, stage cost at `c · Zw`** (`TStageInV2` with `SrcInL`, `NumsInL` and `1 ≤ c`): `TStageInB` with the two-width bound of the
template and the cost input in `stepsCostV`.
-/
structure TStageInV2L (Bd Zw : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) : Prop where
  tmpl : ∃ (q : RT.XP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → xpLtV (E n p Uin) (c * Zw n p) (c * Prm.Tb n p) [] q) ∧
    ∃ c C : ℕ, 1 ≤ c ∧ ∀ n p Uin, AddrP.AdmW n p Uin →
      stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (c * Zw n p)
          (Prm.Tb n p) [(q, E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)
  src : SrcInL Bd Zw S.src S.nIn T
  nums : NumsInL Bd Zw 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T
  ok : ∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)

/--  **The generic composition at index width `Zw`, stage costs at `c · Zw`**. -/
def GenOfV2L : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInV2L Bd Zw T → TStageInV2L Bd Zw S₁ T →
    TStageInV2L Bd Zw S₂ T → TStageInV2L Bd Zw S₃ T → TStageInV2L Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    GenStmtV Bd Zw S₁ S₂ S₃ S₄


private theorem atEntry {Q : (n p : ℕ) → UM n p → Prop}
    (h : ∀ n p Uin, AddrP.AdmW n p Uin → Q n p Uin) : ∀ n p Uin, AddrP.Adm n p Uin → Q n p Uin :=
  fun n p Uin hA => h n p Uin hA.admW

private theorem boundAtEntry {Q : ℕ → (n p : ℕ) → UM n p → Prop}
    (h : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → Q c n p Uin) :
    ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → Q c n p Uin := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,atEntry hc⟩

theorem CoreInV2L.toV2 {Bd Zw : ℕ → ℕ → ℕ} {T : ℕ} (h : CoreInV2L Bd Zw T) : CoreInV2 Bd Zw T := by
  obtain ⟨hT, f1b, f1a, dec, ad, lv, chFit, nums, ltv, ⟨c, C, -, hc⟩⟩ := h
  exact ⟨hT, f1b, f1a, dec, ad, lv, chFit, nums.toB, boundAtEntry ltv, ⟨c, C, atEntry hc⟩⟩

theorem TStageInV2L.toV2 {Bd Zw : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (h : TStageInV2L Bd Zw S T) :
    TStageInV2 Bd Zw S T := by
  obtain ⟨⟨q, E, h1, h2, h3, h4, c, C, -, h5⟩, src, nums, ok, srcLt, uoLt, W⟩ := h
  exact ⟨⟨q, E, atEntry h1, h2, h3, boundAtEntry h4, c, C, atEntry h5⟩, src.toB, nums.toB, atEntry ok, atEntry srcLt, atEntry uoLt, boundAtEntry W⟩

/-- The corrected statement only strengthens the hypotheses of the target one. -/
theorem genOfV2L_of_genOfV2 (h : GenOfV2) : GenOfV2L :=
  fun Bd Zw T S₁ S₂ S₃ S₄ hC h₁ h₂ h₃ h₄ hw =>
    h Bd Zw T S₁ S₂ S₃ S₄ hC.toV2 h₁.toV2 h₂.toV2 h₃.toV2 h₄.toV2 hw

end W12l

end IBC

end LinearQuerySynthesis

