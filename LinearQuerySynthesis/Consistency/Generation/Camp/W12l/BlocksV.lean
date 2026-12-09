import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1V

set_option autoImplicit false

/-!
* the data hypotheses `SOKV`/`COKV` are `SOK`/`COK` **without the cost input**, with `F1bV` in place
 of `F1bStmtT'`; the index-width inputs (template bounds `xpLtV`, number and source bounds `Lt`, stage
 costs `stepsCostV` at `c · Zw`, `1 ≤ c`) are `SWV`/`CWV`, used only by the top composition;
* every block runs at **any machine width `Z ≥ c₀`** (no `c₀ · Tb ≤ Z`): what the B forms took from `Z ≥ c₀ Tb`
 is a hypothesis at `Z` (template bounds `xpLtV … Z Zb`, `Lt … Z`, the sizes `< 2^Z`, `n + p < 2^Z`); the wide
 constants are charged at a second width `Zb ≥ Z`;
* the compile state is `EncV` (no register `2^W`); stage costs are `stepsCostMV` at multipliers.

`WidthStmt` and `XorStmt` (B5) match the base definitions, unchanged.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-! ## The data -/

/--  **`SOK` without the cost input**, the word width only `1 ≤ W` (no upper bound is used). -/
structure SOKV (Bd : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) (D : SData) : Prop where
  eval : ∀ n p Uin, AddrP.AdmW n p Uin → D.q.eval (D.E n p Uin) [] = S.prog n p Uin
  gen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.E g T
  okE : W1jB.EnvOKA D.E T
  srcEval : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin, D.tS.eval (D.ES n p Uin) [k] = S.src n p Uin k
  genS : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.ES g T
  okS : W1jB.EnvOKA D.ES T
  numEval : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < 3,
    (D.tN j).eval (D.EN n p Uin) [] = [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0
  genN : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.EN g T
  okN : W1jB.EnvOKA D.EN T
  ok : ∀ n p Uin, AddrP.AdmW n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin

/-- **The index-width inputs of a later stage's data.** -/
structure SWV (Bd Zw : ℕ → ℕ → ℕ) (S : TStage) (D : SData) : Prop where
  ltv : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → xpLtV (D.E n p Uin) (c * Zw n p) (c * Prm.Tb n p) [] D.q
  cost : ∃ c C : ℕ, 1 ≤ c ∧ ∀ n p Uin, AddrP.AdmW n p Uin →
    stepsCostV (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (c * Zw n p)
        (Prm.Tb n p) [(D.q, D.E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
      C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)
  srcL : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < S.nIn n p Uin, D.tS.Lt (D.ES n p Uin) [q] (c * Zw n p)
  numL : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < 3, (D.tN j).Lt (D.EN n p Uin) [] (c * Zw n p)

theorem SOKV.of_in {Bd Zw : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (h : TStageInV2W Bd Zw S T) :
    ∃ D, SOKV Bd S T D ∧ SWV Bd Zw S D := by
  obtain ⟨⟨q, E, he, hg, hok, hlt, hc⟩, ⟨tS, ES, hse, hsg, hso, hsl⟩, ⟨tN, EN, hne, hng, hno, hnl⟩, hok', hsrc,
    huo, hW⟩ := h
  exact ⟨⟨q, E, tS, ES, tN, EN⟩, ⟨he, hg, hok, hse, hsg, hso, hne, hng, hno, hok', hsrc, huo, hW⟩,
    ⟨hlt, hc, hsl, hnl⟩⟩

/--  **`COK` without the cost input, with `F1bV`.** -/
structure COKV (Bd : ℕ → ℕ → ℕ) (T : ℕ) (D : CData) : Prop where
  hT : 1 ≤ T
  f1b : F1bV
  f1a : F1aNETmpl
  dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd decEnv g T) ∧ W1jB.EnvOKA decEnv T
  ad : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd adEnv g T) ∧ W1jB.EnvOKA adEnv T
  lv : ∀ g, 4 ≤ g → EnvGenLvB D.BdL g T
  lvB : ∃ C : ℕ, ∀ n p, Prm.J n * D.BdL n p ≤ C * Bd n p
  chFit : ∀ n p, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
    (WireP.oA n p (RS.rCh n p))
  numEval : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < 5, (D.tC j).eval (D.EC n p Uin) [] = coreNum n p Uin j
  genN : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.EC g T
  okN : W1jB.EnvOKA D.EC T

/-- **The index-width inputs of the first stage's data.** -/
structure CWV (Bd Zw : ℕ → ℕ → ℕ) (D : CData) : Prop where
  ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (c * Zw n p) (c * Prm.Tb n p) [] st.1
  cost : ∃ c C : ℕ, 1 ≤ c ∧ ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (c * Zw n p) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length + stH₁ n p Uin) * cB (Zw n p) + Bd n p)
  numL : ∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < 5, (D.tC j).Lt (D.EC n p Uin) [] (c * Zw n p)

theorem COKV.of_in {Bd Zw : ℕ → ℕ → ℕ} {T : ℕ} (h : CoreInV2L Bd Zw T) : ∃ D, COKV Bd T D ∧ CWV Bd Zw D := by
  obtain ⟨hT, f1b, f1a, dec, ad, ⟨BdL, hl, hlB⟩, chFit, ⟨tC, EC, hne, hng, hno, hnl⟩, ltv, cost⟩ := h
  exact ⟨⟨tC, EC, BdL⟩, ⟨hT, f1b, f1a, dec, ad, hl, hlB, chFit, hne, hng, hno⟩, ⟨ltv, cost, hnl⟩⟩

/-- The hypotheses common to all V blocks. -/
def HypsV (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) : Prop :=
  COKV Bd T Dc ∧ ∀ j < 4, SOKV Bd (SS j) T (Ds j)

/-! ## The chain's offsets at a width (B2V's extra input) -/

/-- The numeric part of the package's `LvT.LvFit` at width `Z`. -/
def LvOff (V : LvT.LvEnvs) (c Z : ℕ) : Prop :=
  c + V.nZ < 2 ^ Z ∧ c + V.oB < 2 ^ Z ∧ c + V.oB + V.st.nW < 2 ^ Z ∧ c + V.oB + V.st.oA + V.st.oG < 2 ^ Z

/-- **The chain's offsets below `2^Z`**: the numeric part of the package's `LvT.ChFit` at width `Z` (the
offsets the level glue moves and the shifts of the eight level steps). -/
def ChOff (C : LvT.ChEnvs) (Z : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | i + 1, c => LvOff (C.lv i) (c + C.sh i) Z ∧ c + C.sh i < 2 ^ Z ∧ c + C.inC (i + 1) + C.len i < 2 ^ Z ∧
      ChOff C Z i (c + C.inC (i + 1) + C.len i)

theorem chOff_mono {C : LvT.ChEnvs} {Z Z' : ℕ} (h : Z ≤ Z') : ∀ i c, ChOff C Z i c → ChOff C Z' i c
  | 0, _, _ => trivial
  | i + 1, _, ⟨⟨a1, a2, a3, a4⟩, b, d, r⟩ =>
    ⟨⟨lt_of_lt_of_le a1 (pow_mono' h), lt_of_lt_of_le a2 (pow_mono' h), lt_of_lt_of_le a3 (pow_mono' h),
      lt_of_lt_of_le a4 (pow_mono' h)⟩, lt_of_lt_of_le b (pow_mono' h), lt_of_lt_of_le d (pow_mono' h),
      chOff_mono h i _ r⟩

/-- The offsets of a fit chain. -/
theorem chOff_of_fit {C : LvT.ChEnvs} {M Z : ℕ} : ∀ i c, LvT.ChFit C M Z i c → ChOff C Z i c
  | 0, _, _ => trivial
  | i + 1, c, h => by
    obtain ⟨hl, -, -, hsh, hc3, hr⟩ := h
    exact ⟨⟨hl.hnZ, hl.hoB, hl.st.hnW, hl.st.hoG⟩, hsh, hc3, chOff_of_fit i _ hr⟩

/-- A chain fit at one width with its offsets at another is fit at the other. -/
theorem chFit_of_off {C : LvT.ChEnvs} {M Z Z' : ℕ} :
    ∀ i c, LvT.ChFit C M Z' i c → ChOff C Z i c → LvT.ChFit C M Z i c
  | 0, _, _, _ => trivial
  | i + 1, c, h, ho => by
    obtain ⟨hl, hb, ht, -, -, hr⟩ := h
    obtain ⟨⟨a1, a2, a3, a4⟩, b, d, r⟩ := ho
    exact ⟨⟨hl.bsel, hl.bad, hl.tsel, hl.tad, a1, a2, ⟨hl.st.bph, hl.st.bad, hl.st.bch, hl.st.bcl, hl.st.tph,
      hl.st.tad, hl.st.tch, hl.st.tcl, a3, a4⟩⟩, hb, ht, b, d, chFit_of_off i _ hr r⟩

/-! ## B1V: the setup -/

/-- **B1 at any width `Z ≥ c₀`** with `n + p < 2^Z` and the 5 + 12 number templates bounded at `Z`. -/
def SetupStmtV (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ Z, c₀ ≤ Z → n + p < 2 ^ Z →
    (∀ j < 5, (Dc.tC j).Lt (Dc.EC n p Uin) [] Z) →
    (∀ j < 4, ∀ r < 3, ((Ds j).tN r).Lt ((Ds j).EN n p Uin) [] Z) →
    Triple (fun s => s = St.init (inU n p Uin)) P
      (fun _ s' => Base T SS Ds n p Uin s' ∧ (∀ i, s'.arr 2 i = 0) ∧
        (∀ A, Lay.gB T Lay.kL0 ≤ A → A < Lay.aL T → ∀ i, s'.arr A i = 0) ∧ s'.out = [])
      (K * Bd n p * cB (Lay.Zlay T) + K * cB Z)

/-! ## B2V: the first stage -/

/-- **B2 at any width `Z ≥ c₀`**, wide width `Zb ≥ Z`, with every first-stage step bounded at `(Z, Zb)` and
`Aw` among the sizes below `2^Z`, and the chain's offsets below `2^Z` (`ChOff`). Compile state in `EncV`; cost the first stage's two-width steps at
multipliers `K (v + cB Z)`, `K cB Zb`, the loader, and `K (|wordCirc| + stH₁ + 1)(v + cB Z)`. -/
def FirstStmtV (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (e : Bool) (gL : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin → ∀ (Z Zb v : ℕ), c₀ ≤ Z → Z ≤ Zb →
    v < 2 ^ Z →
    4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Aw n p + Lay.aL T + 64) < 2 ^ Z →
    (∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1) →
    ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) →
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        (∀ i, s.arr 2 i = 0) ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0)
      P
      (fun s s' => EncV Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s' ∧
        s'.out = s.out ++ tapeOf e v (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
          (tab1 (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) (WireM.wordCirc n p (RS.rCh n p) Uin) ∧
        s'.reg Lay.rB = WireM.base2 n p (RS.rCh n p) Uin ∧
        Keep T (fun j => j = Lay.rB) (fun A => A = 0 ∨ A = 1 ∨ A = 2 ∨ (gL ≤ A ∧ A < gL + 7 * (2 + 2 * T))) s s')
      (stepsCostMV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (K * (v + cB Z)) Z (K * cB Zb) (firstSteps n p Uin)
          (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) +
        K * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
        K * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z))

/-! ## B3V: a later stage's relocation table -/

/-- **B3 at any width `Z ≥ c₀`** with the source template bounded at `Z` on the stage's input words. -/
def TableStmtV (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (j : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ Z, c₀ ≤ Z →
    4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + (SS j).sz n p Uin + Lay.aL T + 64) <
      2 ^ Z →
    (∀ q < (SS j).nIn n p Uin, (Ds j).tS.Lt ((Ds j).ES n p Uin) [q] Z) →
    Triple (fun s => EncV Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s ∧
        Base T SS Ds n p Uin s)
      P
      (fun s s' => (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin,
          s'.arr (Lay.aX j) t = (tabW (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
            (WireP.nIn n p (RS.rCh n p)) ((SS j).W n p Uin) (fin1 n p (RS.rCh n p) Uin).2.1
            (fin1 n p (RS.rCh n p) Uin).2.2.1 ((SS j).src n p Uin) t : ℤ)) ∧
        EncV Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s' ∧
        s'.out = s.out ∧ Keep T (fun _ => False) (fun A => A = Lay.aX j) s s')
      (K * ((SS j).nIn n p Uin * (SS j).W n p Uin + 1) * cB Z)

/-! ## B4V: a later stage -/

/-- **B4 at any width `Z ≥ c₀`**, wide width `Zb ≥ Z`, with the stage template bounded at `(Z, Zb)`; cost the
stage's two-width step at multipliers `K (v + cB Z)`, `K cB Zb` and `K (tp + |circ| + sz + 1)(v + cB Z)`. -/
def StageStmtV (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (e : Bool) (j : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    ∀ (Z Zb v B tp : ℕ) (tab : ℕ → ℕ), c₀ ≤ Z → Z ≤ Zb → v < 2 ^ Z →
    4 * (((SS j).circ n p Uin).length + (SS j).sz n p Uin + B + tp + Lay.aL T + 64) < 2 ^ Z →
    (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, tab t < 2 ^ Z) →
    xpLtV ((Ds j).E n p Uin) Z Zb [] (Ds j).q →
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, s.arr (Lay.aX j) t = tab t)
      P
      (fun s s' => s'.out = s.out ++ tapeOf e v ((SS j).nIn n p Uin * (SS j).W n p Uin) B tab
          ((SS j).circ n p Uin) ∧
        s'.reg Lay.rB = (B + ((SS j).circ n p Uin).length : ℕ) ∧
        s'.reg (Lay.rO j) = (relocS tab ((SS j).nIn n p Uin * (SS j).W n p Uin) B
          (((SS j).outW n p Uin).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = ((SS j).nIn n p Uin + ((SS j).prog n p Uin).length : ℕ) ∧
        (∀ i, (SS j).nIn n p Uin + ((SS j).prog n p Uin).length ≤ i → s'.arr 2 i = 0) ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      (stepsCostMV ((SS j).W n p Uin) ((SS j).nIn n p Uin * (SS j).W n p Uin)
          ((SS j).nIn n p Uin * (SS j).W n p Uin + 1) (K * (v + cB Z)) Z (K * cB Zb)
          [((Ds j).q, (Ds j).E n p Uin, 0)] (initS ((SS j).W n p Uin) ((SS j).nIn n p Uin)) +
        K * (tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z))

/-! ## The blocks hold -/

/--
 **The V blocks** (B1V, B2V for both passes, B3V, B4V for both modes; B5w, B5x from the base blocks), for all data
meeting `HypsV`.
-/
def BlocksHoldV : Prop :=
  (∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → SetupStmtV Bd T SS Ds Dc) ∧
  (∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → ∀ e, FirstStmtV T SS Ds Dc e
    (Lay.gB T (if e then Lay.kL1 else Lay.kL0))) ∧
  (∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → ∀ j < 4, TableStmtV T SS Ds j) ∧
  (∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → ∀ e, ∀ j < 4, StageStmtV T SS Ds e j) ∧
  WidthStmt ∧ XorStmt

/-- **The chain's offsets at the index width `Zw`**: below `2^{c · Zw}` for one `c`. -/
def ChOffW (Zw : ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n p, ChOff (chCut n p) (c * Zw n p) (Prm.J n) (WireP.oA n p (RS.rCh n p))

/-- **`GenOfV2W` (`A1V.lean`) with the chain offsets bounded at the index width `Zw`** (`ChOffW`,
since the package's `chFit` holds at `Zg = Θ(Tb)` only). -/
def GenOfV2WC : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInV2L Bd Zw T → TStageInV2W Bd Zw S₁ T →
    TStageInV2W Bd Zw S₂ T → TStageInV2W Bd Zw S₃ T → TStageInV2W Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    ChOffW Zw → GenStmtV Bd Zw S₁ S₂ S₃ S₄

/--  `GenOfV2WC` with the offsets input discharged gives `GenOfV2W`. -/
theorem genOfV2W_of_C (h : GenOfV2WC) (ho : ∀ Zw : ℕ → ℕ → ℕ, ChOffW Zw) : GenOfV2W :=
  fun Bd Zw T S₁ S₂ S₃ S₄ hC h₁ h₂ h₃ h₄ hw => h Bd Zw T S₁ S₂ S₃ S₄ hC h₁ h₂ h₃ h₄ hw (ho Zw)

end W12l

end IBC

end LinearQuerySynthesis

