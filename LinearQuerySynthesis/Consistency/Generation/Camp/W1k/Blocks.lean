import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Kit

set_option autoImplicit false

/-!
**The program** (one fixed program, the two passes the same code with mode and level blocks changed):

`Setup (B1); [v:= 0, mode:= 0]; Pass(false, gL0); Width (B5w); [v:= reg rV, mode:= 1, clear array 2];
Pass(true, gL1); Xor (B5x)`, with `Pass(e, gL) = First(e, gL) (B2); Table j (B3), j < 4; Stage(e, j) (B4), j < 4`.

1. *Fresh level blocks per pass.* The level loader `EnvGenLvB` needs its seven blocks zero or holding level
 `i + 1`. After the count pass they hold level `0`, and an unbounded array cannot be cleared. Each pass
 therefore uses its own blocks: `gL0 = gB T kL0` (count) and `gL1 = gB T kL1` (emit). The step programs
 `P g T q b a` of `F1bStmtT'` take the block `g` as a parameter.
2. *All generators run in the setup.* Every `EnvGenZAB` needs array `0` to hold the input cells, so all
 generators (and the number evaluations) run in B1 before any table is written to array `0`.
3. *Array `2` between stages.* `xletsComp_env_out` (Kit): a stage changes the variable map only on its new
 variables. So after a stage from the identity map, array `2` is zero from the stage's final `t`
 (register `bF + 5`) on. The next stage clears it on `[0, t)`, again because an unbounded array cannot be
 cleared.

**Layout.**

* Registers `0, 1, 2, 3` hold `v, kr, B, mode` (`ECtx`).
* Registers `16 … 43` persist:
 * `n`, `p` in `rn`, `rp`;
 * the five first-stage numbers in `rC j`;
 * stage `j`'s `W`, `n_in`, `uo` in `rW j`, `rN j`, `rU j`, and its output wire in `rO j`;
 * the wire base in `rB` and the width in `rV`.
* Registers `4 … 15`, `44 … 63` and from `bF + 8` on are scratch.
* The F1b state is in `bF … bF + 7`, with `bF = 64`. Sub-programs with a register base (generators, F1a,
 loader) take bases `≥ 80`.
* Arrays:
 * `0` holds the input and later the relocation table; `1`, `2` hold the compile state;
 * `aX j = 3 + j` holds stage `j`'s relocation table;
 * environment blocks of `2 + 2T` arrays from `8`, block `κ` at `gB T κ`:
 * `kDec`, `kAd`: the decoder and input environments;
 * `kC`: the first-stage numbers;
 * `kT j`, `kS j`, `kN j`: stage `j`'s template, source and number environments;
 * `kL0`, `kL1`: the level blocks of the two passes.
 * The arrays end at `aL T = gB T 29`.

`Keep T wr ar s s'`: registers `0`, `3` and the persistent ones not in `wr` are kept, as are the arrays below
`aL T` not in `ar`.

Statements only; no proof in this file except the unpacking lemmas `SOK.of_in`, `COK.of_in` and
`stepsCost_eq`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ## The layout -/

namespace Lay

def rn : ℕ := 16
def rp : ℕ := 17
/-- The first-stage numbers `Wh, n_in, J, oA, Aw` (`j < 5`). -/
def rC (j : ℕ) : ℕ := 18 + j
def rW (j : ℕ) : ℕ := 24 + 4 * j
def rN (j : ℕ) : ℕ := 25 + 4 * j
def rU (j : ℕ) : ℕ := 26 + 4 * j
def rO (j : ℕ) : ℕ := 27 + 4 * j
/-- The wire base. -/
def rB : ℕ := 40
/-- The width `v`. -/
def rV : ℕ := 41
/-- The base of the F1b state. -/
def bF : ℕ := 64
/-- The relocation table of stage `j`. -/
def aX (j : ℕ) : ℕ := 3 + j
/-- Environment block `κ`. -/
def gB (T κ : ℕ) : ℕ := 8 + κ * (2 + 2 * T)
def kDec : ℕ := 0
def kAd : ℕ := 1
def kC : ℕ := 2
def kT (j : ℕ) : ℕ := 3 + 3 * j
def kS (j : ℕ) : ℕ := 4 + 3 * j
def kN (j : ℕ) : ℕ := 5 + 3 * j
def kL0 : ℕ := 15
def kL1 : ℕ := 22
/-- The arrays in use. -/
def aL (T : ℕ) : ℕ := gB T 29
/-- **The layout index width**: `b + aL T < 2 ^ Zlay T` for every base `b ≤ 127`. -/
def Zlay (T : ℕ) : ℕ := (128 + aL T).size

end Lay

/-- **The frame of a block**: registers `0`, `3` and the persistent registers `16 … 43` not in `wr`, and the
arrays below `aL T` not in `ar`, are kept. -/
def Keep (T : ℕ) (wr ar : ℕ → Prop) (s s' : St) : Prop :=
  (∀ j, (j = 0 ∨ j = 3 ∨ (16 ≤ j ∧ j < 44)) → ¬ wr j → s'.reg j = s.reg j) ∧
    ∀ A < Lay.aL T, ¬ ar A → s'.arr A = s.arr A

/-! ## The data (the witnesses of `CoreInB` and `TStageInB`, explicit) -/

/-- The decoder and input environments of the first stage. -/
def decEnv (n p : ℕ) (_ : UM n p) : Env := FirstWT.envDecW n p (RS.rCh n p)
noncomputable def adEnv (n p : ℕ) (Uin : UM n p) : Env :=
  FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)

/-- The five first-stage numbers. -/
noncomputable def coreNum (n p : ℕ) (_ : UM n p) (j : ℕ) : ℕ :=
  [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n, WireP.oA n p (RS.rCh n p), Aw n p].getD j 0

/-- The first stage's size term. -/
noncomputable def stH₁ (n p : ℕ) (Uin : UM n p) : ℕ :=
  stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))

/-- **The counted cost and traffic of compile steps at multiplier `m`**: per step the counted cost of `stepC`
and `(ob + W + 1) m`. -/
def stepsCostM (W z0 z1 m : ℕ) : List Step → CSt → ℕ
  | [], _ => 0
  | st :: l, σ =>
    (stepC st.2.1 st.2.2 st.1 W z0 z1 (2 ^ W) σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
      (RT.XP.ob st.2.1 [] st.1 + W + 1) * m + stepsCostM W z0 z1 m l (foldS W z0 z1 [st] σ).2

theorem stepsCost_eq (W z0 z1 Zt : ℕ) : ∀ (l : List Step) (σ : CSt),
    stepsCost W z0 z1 Zt l σ = stepsCostM W z0 z1 (cB Zt) l σ
  | [], _ => rfl
  | st :: l, σ => by
    simp only [stepsCost, stepsCostM]
    rw [stepsCost_eq W z0 z1 Zt l]

/-- The explicit witnesses of a later stage's inputs. -/
structure SData where
  q : RT.XP
  E : (n p : ℕ) → UM n p → Env
  tS : NE
  ES : (n p : ℕ) → UM n p → Env
  tN : ℕ → NE
  EN : (n p : ℕ) → UM n p → Env

/-- **`TStageInB` with its witnesses explicit.** -/
structure SOK (Bd : ℕ → ℕ → ℕ) (S : TStage) (T : ℕ) (D : SData) : Prop where
  eval : ∀ n p Uin, AddrP.Adm n p Uin → D.q.eval (D.E n p Uin) [] = S.prog n p Uin
  gen : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.E g T
  okE : W1jB.EnvOKA D.E T
  cost : ∃ C : ℕ, ∀ n p Uin, AddrP.Adm n p Uin →
    stepsCost (S.W n p Uin) (S.nIn n p Uin * S.W n p Uin) (S.nIn n p Uin * S.W n p Uin + 1) (Prm.Tb n p)
        [(D.q, D.E n p Uin, 0)] (initS (S.W n p Uin) (S.nIn n p Uin)) ≤
      C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Prm.Tb n p) + Bd n p)
  srcEval : ∀ n p Uin, AddrP.Adm n p Uin → ∀ k < S.nIn n p Uin, D.tS.eval (D.ES n p Uin) [k] = S.src n p Uin k
  genS : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.ES g T
  okS : W1jB.EnvOKA D.ES T
  numEval : ∀ n p Uin, AddrP.Adm n p Uin → ∀ j < 3,
    (D.tN j).eval (D.EN n p Uin) [] = [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0
  genN : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.EN g T
  okN : W1jB.EnvOKA D.EN T
  ok : ∀ n p Uin, AddrP.Adm n p Uin → XLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.Adm n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.Adm n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∃ c : ℕ, ∀ n p Uin, AddrP.Adm n p Uin → 1 ≤ S.W n p Uin ∧ S.W n p Uin ≤ c * (n + p + 1)

theorem SOK.of_in {Bd : ℕ → ℕ → ℕ} {S : TStage} {T : ℕ} (h : TStageInB Bd S T) : ∃ D, SOK Bd S T D := by
  obtain ⟨⟨q, E, he, hg, hok, hc⟩, ⟨tS, ES, hse, hsg, hso⟩, ⟨tN, EN, hne, hng, hno⟩, hok', hsrc, huo, hW⟩ := h
  exact ⟨⟨q, E, tS, ES, tN, EN⟩, ⟨he, hg, hok, hc, fun n p Uin hA => hse n p Uin hA.admW, hsg, hso,
    fun n p Uin hA => hne n p Uin hA.admW, hng, hno, hok', hsrc, huo, hW⟩⟩

/-- The explicit witnesses of the first stage's inputs. -/
structure CData where
  tC : ℕ → NE
  EC : (n p : ℕ) → UM n p → Env
  BdL : ℕ → ℕ → ℕ

/-- **`CoreInB` with its witnesses explicit.** -/
structure COK (Bd : ℕ → ℕ → ℕ) (T : ℕ) (D : CData) : Prop where
  hT : 1 ≤ T
  f1b : F1bW1l.F1bStmtT'
  f1a : F1aNETmpl
  dec : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd decEnv g T) ∧ W1jB.EnvOKA decEnv T
  ad : (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd adEnv g T) ∧ W1jB.EnvOKA adEnv T
  lv : ∀ g, 4 ≤ g → EnvGenLvB D.BdL g T
  lvB : ∃ C : ℕ, ∀ n p, Prm.J n * D.BdL n p ≤ C * Bd n p
  chFit : ∀ n p, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
    (WireP.oA n p (RS.rCh n p))
  numEval : ∀ n p Uin, AddrP.Adm n p Uin → ∀ j < 5, (D.tC j).eval (D.EC n p Uin) [] = coreNum n p Uin j
  genN : ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd D.EC g T
  okN : W1jB.EnvOKA D.EC T
  cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    stepsCost (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
        (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Prm.Tb n p) (firstSteps n p Uin)
        (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
      C * (((WireM.gates1 n p (RS.rCh n p) Uin).length + stH₁ n p Uin) * cB (Prm.Tb n p) + Bd n p)

theorem COK.of_in {Bd : ℕ → ℕ → ℕ} {T : ℕ} (h : CoreInB Bd T) : ∃ D, COK Bd T D := by
  obtain ⟨hT, f1b, f1a, dec, ad, ⟨BdL, hl, hlB⟩, chFit, ⟨tC, EC, hne, hng, hno⟩, cost⟩ := h
  exact ⟨⟨tC, EC, BdL⟩, ⟨hT, f1b, f1a, dec, ad, hl, hlB, chFit, fun n p Uin hA => hne n p Uin hA.admW, hng, hno, cost⟩⟩

/-! ## The persistent state -/

/-- **The persistent state after the setup**: `n`, `p`, the first-stage numbers, each stage's `W`, `n_in`,
`uo`, and the decoder, input, stage template and stage source environments at their blocks. -/
def Base (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (n p : ℕ) (Uin : UM n p) (s : St) : Prop :=
  s.reg Lay.rn = n ∧ s.reg Lay.rp = p ∧ (∀ j < 5, s.reg (Lay.rC j) = (coreNum n p Uin j : ℤ)) ∧
    (∀ j < 4, s.reg (Lay.rW j) = ((SS j).W n p Uin : ℤ) ∧ s.reg (Lay.rN j) = ((SS j).nIn n p Uin : ℤ) ∧
      s.reg (Lay.rU j) = ((SS j).uo n p Uin : ℤ)) ∧
    EnvAt s (Lay.gB T Lay.kDec) T (decEnv n p Uin) ∧ EnvAt s (Lay.gB T Lay.kAd) T (adEnv n p Uin) ∧
    ∀ j < 4, EnvAt s (Lay.gB T (Lay.kT j)) T ((Ds j).E n p Uin) ∧
      EnvAt s (Lay.gB T (Lay.kS j)) T ((Ds j).ES n p Uin)

/-- The hypotheses common to all blocks. -/
def Hyps (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) : Prop :=
  COK Bd T Dc ∧ ∀ j < 4, SOK Bd (SS j) T (Ds j)

/-!  ## The setup -/

/-- **B1, the setup.** From the initial state on the input, at the input promise, one program writes the
persistent state (`Base`), leaves array `2` and the level blocks of both passes zero and the tape empty,
within `K · Bd · cB (Zlay T) + K · cB Z` for every `Z ≥ c₀ Tb`.

Hint: the generators `W1jB.EnvGenZAB` for `decEnv`, `adEnv`, `Dc.EC` and each stage's `E`, `ES`, `EN` at
`gB T κ` (base in `[80, 127]`, `a = aL T`, `Zi = Zlay T`); `F1aNETmpl` (at `Z`) for the 5 + 12 numbers (their `Lt` from `EnvOKA`); `n`, `p`
copied from registers `0`, `1` (`St.init (inU …)`, `Input.ofLists`); `Triple.seqP` (Kit). -/
def SetupStmt (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin → ∀ Z, c₀ * Prm.Tb n p ≤ Z →
    Triple (fun s => s = St.init (inU n p Uin)) P
      (fun _ s' => Base T SS Ds n p Uin s' ∧ (∀ i, s'.arr 2 i = 0) ∧
        (∀ A, Lay.gB T Lay.kL0 ≤ A → A < Lay.aL T → ∀ i, s'.arr A i = 0) ∧ s'.out = [])
      (K * Bd n p * cB (Lay.Zlay T) + K * cB Z)

/-!  ## The first stage -/

/-- **B2, the first stage of one pass** (mode `e`, level blocks from `gL`). From the persistent state, array
`2` zero, the level blocks zero, `v` and the mode in registers `0`, `3`, one program:

* leaves the first stage's final compile state `fin1` (`Enc` at `bF`);
* writes the first stage's tape;
* sets the wire base to `base2`;
* keeps the frame (arrays `0`, `1`, `2` and the level blocks excepted);

within the counted cost and traffic of the steps `firstSteps` at multiplier `K (v + cB Z)` plus
`K · J · BdL · cB (Zlay T)` (the loader, at `Zi = Zlay T`) plus `K (|wordCirc| + stH₁ + 1)(v + cB Z)`.

Hint: initialise the compile state (`fillP` for array `1`, a computed fill for array `0 := tab1` on
`[0, n_in Wh)`; registers `kr = n_in Wh`, `B = n_in`, the F1b registers); the two constant gates
(`ite` on register `3`, three `emit` each, `ProductSerial.fields`); `step_triple` (Kit) for `decWX`, `adWX`
at `kDec`, `kAd` and the 8 steps per level. The levels are a `rep_sum` loop (Kit) over the `J` levels with
`EnvGenLvB` at `gL`; its glue saves registers `0 … 3`, puts `n`, `p` in registers `0`, `1`, and copies the
eight offsets below `bF`. Side conditions come from `firstSteps_fold` (PhCut), `pw_side`, `pw_rows`
(F1bSide) and `pw_hypB` (F1bZSide); `Lt` comes from `chFit` (`LvT.ChFit`). -/
def FirstStmt (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (e : Bool)
    (gL : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin → ∀ (Z v : ℕ), c₀ * Prm.Tb n p ≤ Z →
    v < 2 ^ Z →
    4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Lay.aL T + 64) < 2 ^ Z →
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ Base T SS Ds n p Uin s ∧
        (∀ i, s.arr 2 i = 0) ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0)
      P
      (fun s s' => Enc Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s' ∧
        s'.out = s.out ++ tapeOf e v (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))
          (tab1 (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) (WireM.wordCirc n p (RS.rCh n p) Uin) ∧
        s'.reg Lay.rB = WireM.base2 n p (RS.rCh n p) Uin ∧
        Keep T (fun j => j = Lay.rB) (fun A => A = 0 ∨ A = 1 ∨ A = 2 ∨ (gL ≤ A ∧ A < gL + 7 * (2 + 2 * T))) s s')
      (stepsCostM (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (K * (v + cB Z)) (firstSteps n p Uin)
          (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) +
        K * (Prm.J n * Dc.BdL n p) * cB (Lay.Zlay T) +
        K * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + 1) * (v + cB Z))

/-!  ## A later stage relocation table -/

/-- **B3, the relocation table of stage `j`.** From the first stage's final compile state and the persistent
state, one program writes the stage's table `tabW … (src)` into array `aX j` on `[0, n_in W)`. It keeps the
compile state, the tape and the frame (array `aX j` excepted), within `K (n_in W + 1) cB Z`.

Hint: per entry `t`, `F1aNETmpl` on `(Ds j).tS` with context `[t / W]` (environment at `kS j`), then
`tabW_read` (Reloc), which reads arrays `2`, `1` and does the `relocW` arithmetic; a counter loop as in
`fillP` (Fill) or `rep_sum` (Kit); bound `fin1_vm_lt` (Reloc) with `srcLt`. -/
def TableStmt (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (j : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin → ∀ Z, c₀ * Prm.Tb n p ≤ Z →
    4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + (SS j).sz n p Uin + Lay.aL T + 64) <
      2 ^ Z →
    Triple (fun s => Enc Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s ∧
        Base T SS Ds n p Uin s)
      P
      (fun s s' => (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin,
          s'.arr (Lay.aX j) t = (tabW (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
            (WireP.nIn n p (RS.rCh n p)) ((SS j).W n p Uin) (fin1 n p (RS.rCh n p) Uin).2.1
            (fin1 n p (RS.rCh n p) Uin).2.2.1 ((SS j).src n p Uin) t : ℤ)) ∧
        Enc Lay.bF (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (fin1 n p (RS.rCh n p) Uin) s' ∧
        s'.out = s.out ∧ Keep T (fun _ => False) (fun A => A = Lay.aX j) s s')
      (K * ((SS j).nIn n p Uin * (SS j).W n p Uin + 1) * cB Z)

/-!  ## A later stage -/

/--
**B4, later stage `j` of one pass**. From the persistent state, the previous stage's final
`t` in register `bF + 5` with array `2` zero from it on, the stage's table in `aX j` and the wire base `B` in
`rB`, one program writes the tape of the stage's circuit relocated at `B`, advances the base by its length,
puts its output wire in `rO j`, leaves its final `t` in `bF + 5` with array `2` zero from it on, and keeps the
frame (arrays `0`, `1`, `2` excepted).
-/
def StageStmt (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (e : Bool) (j : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    ∀ (Z v B tp : ℕ) (tab : ℕ → ℕ), c₀ * Prm.Tb n p ≤ Z → v < 2 ^ Z →
    4 * (((SS j).circ n p Uin).length + (SS j).sz n p Uin + B + tp + Lay.aL T + 64) < 2 ^ Z →
    (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, tab t < 2 ^ Z) →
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
      (stepsCostM ((SS j).W n p Uin) ((SS j).nIn n p Uin * (SS j).W n p Uin)
          ((SS j).nIn n p Uin * (SS j).W n p Uin + 1) (K * (v + cB Z)) [((Ds j).q, (Ds j).E n p Uin, 0)]
          (initS ((SS j).W n p Uin) ((SS j).nIn n p Uin)) +
        K * (tp + ((SS j).circ n p Uin).length + (SS j).sz n p Uin + 1) * (v + cB Z))

/-!  ## The width and the three exclusive-or gates -/

/-- **B5w, the width**: from `x` in `rB`, `v = 3 + ⌈log₂ (x + 4)⌉` in `rV` (with `x = bX`, this is
`EvaluateBit.width (Aw) |GwG|`), tape and arrays kept, within `K (x + 1) cB Z`.

Hint: `Nat.clog 2 (x + 4) = (x + 3).size`; a halving loop (`rep_sum`, Kit). -/
def WidthStmt : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ (Z x : ℕ), 4 * (x + 64) < 2 ^ Z →
    Triple (fun s => s.reg Lay.rB = x) P
      (fun s s' => s'.reg Lay.rV = ((3 + Nat.clog 2 (x + 4) : ℕ) : ℤ) ∧ s'.out = s.out ∧
        (∀ j, (j = 0 ∨ j = 3 ∨ (16 ≤ j ∧ j < 44)) → j ≠ Lay.rV → s'.reg j = s.reg j) ∧ ∀ A, s'.arr A = s.arr A)
      (K * (x + 1) * cB Z)

/-- **B5x, the three exclusive-or gates**: from `v` in register `0`, `x` in `rB` and the output wires `o j`
in `rO j`, the tape of `[xor (o 0) (o 1), xor x (o 2), xor (x + 1) (o 3)]` at width `v`, within
`K (v + 1) cB Z`.

Hint: nine `emit`s (`gateBits`, `ProductSerial.fields`: tag `4`), `serial = flatMap (gateBits v)`
(`Kill.emit_val`). -/
def XorStmt : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ (Z v x : ℕ) (o : ℕ → ℕ), 4 * (v + x + o 0 + o 1 + o 2 + o 3 + 64) < 2 ^ Z →
    Triple (fun s => s.reg 0 = v ∧ s.reg Lay.rB = x ∧ ∀ j < 4, s.reg (Lay.rO j) = o j) P
      (fun s s' => s'.out = s.out ++ serial v [Gt.xor (o 0) (o 1), Gt.xor x (o 2), Gt.xor (x + 1) (o 3)])
      (K * (v + 1) * cB Z)

/-!  ## The blocks hold ( proves `BlocksHold → GenOfB`) -/

/-- **The five blocks** (B1, B2 for both passes, B3, B4 for both modes, B5w, B5x), for all data meeting the
hypotheses. -/
def BlocksHold : Prop :=
  (∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → SetupStmt Bd T SS Ds) ∧
  (∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → ∀ e, FirstStmt T SS Ds Dc e
    (Lay.gB T (if e then Lay.kL1 else Lay.kL0))) ∧
  (∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → ∀ j < 4, TableStmt T SS Ds j) ∧
  (∀ Bd T SS Ds Dc, Hyps Bd T SS Ds Dc → ∀ e, ∀ j < 4, StageStmt T SS Ds e j) ∧
  WidthStmt ∧ XorStmt

end W1k

end IBC

end LinearQuerySynthesis

