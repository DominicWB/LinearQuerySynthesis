import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.B2Prelim
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.StmtH

set_option autoImplicit false

/-!
* `EncH Zs Zb`: `EncV` and registers `4, 5` holding `Zs, Zb`; `EncH_setReg`, `EncH_of`; `F1bVHFor`, `F1bVH_iff`;
 **`step_tripleVH`** (`step_tripleV` from `F1bVH`; registers `4, 5 < b` are kept by the step's frame);
* `loadH`: registers `4, 5:= 42, 43` (the persistent width hints), `loadH_spec`;
* `CoreInV2LH` (`CoreInV2L` with `F1bVH` in place of `F1bV`, additive), `COKVH`, `HypsVH`;
* `FirstStmtVH`, `StageStmtVH`: B2V, B4V with registers `4, 5 = Z, Zb` in the precondition (B4VH keeps them);
 `BlocksHoldVH` (B1V, B3V, B5 unchanged);
* `ZwProg Zw`: the index width is computable (a fixed program puts `Zw n p` into register `41` from `n, p` in
 `16, 17`, within `K (n + p + 1) cB Z`); `GenOfV2WCH`: `GenOfV2W` on `CoreInV2LH` with `ChOffW Zw` and
 `ZwProg Zw` (the machine needs the widths as numbers to hand them to `F1bVH`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W1v

/-! ### The compile state with the width hints -/

/--  **`EncV` and the width hints**: registers `4, 5` hold `Zs, Zb` (`F1bVH`). -/
def EncH (Zs Zb b W z0 z1 : ℕ) (σ : CSt) (s : St) : Prop :=
  EncV b W z0 z1 σ s ∧ s.reg 4 = Zs ∧ s.reg 5 = Zb

theorem EncH_setReg {Zs Zb b W z0 z1 : ℕ} {σ : CSt} {s : St} {d : ℕ}
    (hd : (d < b ∨ b + 7 ≤ d) ∧ d ≠ 4 ∧ d ≠ 5) (x : ℤ) (h : EncH Zs Zb b W z0 z1 σ s) :
    EncH Zs Zb b W z0 z1 σ (s.setReg d x) :=
  ⟨EncV_setReg hd.1 x h.1, by rw [W1v.setReg_ne _ _ (Ne.symm hd.2.1)]; exact h.2.1,
    by rw [W1v.setReg_ne _ _ (Ne.symm hd.2.2)]; exact h.2.2⟩

theorem EncH_of {Zs Zb b W z0 z1 : ℕ} {σ : CSt} {s s' : St}
    (hr : ∀ j, (b ≤ j ∧ j < b + 7) ∨ j = 4 ∨ j = 5 → s'.reg j = s.reg j)
    (h1 : s'.arr 1 = s.arr 1) (h2 : s'.arr 2 = s.arr 2) (h : EncH Zs Zb b W z0 z1 σ s) :
    EncH Zs Zb b W z0 z1 σ s' :=
  ⟨EncV_of (fun j a c => hr j (Or.inl ⟨a, c⟩)) h1 h2 h.1, by rw [hr 4 (Or.inr (Or.inl rfl))]; exact h.2.1,
    by rw [hr 5 (Or.inr (Or.inr rfl))]; exact h.2.2⟩

/-! ### Loading the width hints -/

/-- Registers `4, 5 := 42, 43`. -/
def loadH : Prog := .seq (.ins (.mov (.reg 4) (.reg 42))) (.ins (.mov (.reg 5) (.reg 43)))

theorem loadH_spec {Z Zs Zb : ℕ} (hs : Zs < 2 ^ Z) (hb : Zb < 2 ^ Z) (h64 : 64 < 2 ^ Z) (s : St)
    (h42 : s.reg 42 = Zs) (h43 : s.reg 43 = Zb) :
    (loadH.run s).val = (s.setReg 4 Zs).setReg 5 Zb ∧ (loadH.run s).cost ≤ 4 * cB Z := by
  have r1 : (Prog.ins (.mov (.reg 4) (.reg 42))).run s = ⟨s.setReg 4 Zs, acc 42 Zs + acc 4 Zs⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, h42]
  have h43' : (s.setReg 4 Zs).reg 43 = Zb := by rw [W1v.setReg_ne _ _ (by omega)]; exact h43
  have r2 : (Prog.ins (.mov (.reg 5) (.reg 43))).run (s.setReg 4 Zs) =
      ⟨(s.setReg 4 Zs).setReg 5 Zb, acc 43 Zb + acc 5 Zb⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, h43']
  rw [show loadH.run s = _ from run_seq_eq r1 r2]
  have hB := cB_ge Z
  have a1 : acc 42 (Zs : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  have a2 : acc 4 (Zs : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  have a3 : acc 43 (Zb : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  have a4 : acc 5 (Zb : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  exact ⟨rfl, by dsimp only; omega⟩

/-! ### One step from `F1bVH` -/

/--  The body of the target `F1bVH`. -/
def F1bVHFor (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
    ∀ (g T : ℕ) (q : RT.XP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Zs Zb v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → Zs ≤ Zb → b + a + 8 * (szXP q + 1) < 2 ^ Zs → sh < 2 ^ Zs → xpLtV E Zs Zb [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Zs →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
        (nv + (stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Zs →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Zs s v kr B tab e ∧ s.reg 4 = Zs ∧ s.reg 5 = Zb ∧ EnvAt s g T E ∧
            s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepV E sh q W z0 z1 k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 7) = sh)
          (fun _ => K * (szXP q * (RT.XP.ob E [] q + 1) +
            (stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
            ((stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Zs) +
            K * szXP q * xpBg E Zs [] q * cB Zb)

theorem F1bVH_iff : F1bVH ↔ ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ), F1bVHFor P K := Iff.rfl

/-- **One step of `foldS` in the machine from `F1bVH`** (`step_tripleV` with the width hints in `EncH`): the state of
`foldS [(q, E, sh)]` in `EncV`, its gates on the tape, registers below `b`, register `b + 7` and the arrays
below `a` other than `1`, `2` kept; cost the counted `stepV` plus `F1bV`'s traffic and wide charge. -/
theorem step_tripleVH {P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {K : ℕ} (hP : F1bVHFor P K) {q : RT.XP}
    {g T b a Z Zb v sh W z0 z1 : ℕ} {E : Env} {σ : CSt} (hb : 64 ≤ b) (ha : g + 2 + 2 * T ≤ a) (hg : 3 ≤ g)
    (hW : 1 ≤ W) (hZb : Z ≤ Zb) (hbaZ : b + a + 8 * (szXP q + 1) < 2 ^ Z) (hsh : sh < 2 ^ Z)
    (hLt : xpLtV E Z Zb [] q) (hTab : E.TabOK) (hok : XLetsOK ((q.eval E []).map (XE.shift sh)) σ.2.2.2.1)
    (hvm : ∀ u < σ.2.2.2.1, σ.2.2.1 u < σ.2.2.2.2) (ht : σ.2.2.2.1 + (q.eval E []).length < 2 ^ Z)
    (hz0 : z0 < σ.1) (hz1 : z1 < σ.1) (hR : ∀ l < σ.2.2.2.2, ∀ x ∈ σ.2.1 l, x < σ.1)
    (hk : σ.1 + ((stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
        (σ.2.2.2.2 + (stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 2) *
          (W + 1)) < 2 ^ Z)
    (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ) :
    Triple (fun s => ECtx Z s v kr B tab e ∧ EnvAt s g T E ∧ EncH Z Zb b W z0 z1 σ s ∧ s.reg (b + 7) = sh)
      (P g T q b a)
      (fun s s' => EncH Z Zb b W z0 z1 (foldS W z0 z1 [(q, E, sh)] σ).2 s' ∧
        s'.out = s.out ++ tapeOf e v kr B tab (foldS W z0 z1 [(q, E, sh)] σ).1 ∧
        (∀ j < b, s'.reg j = s.reg j) ∧ (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
        s'.reg (b + 7) = sh)
      ((stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).cost +
        K * (szXP q * (RT.XP.ob E [] q + 1) +
          (stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.1.1.length +
          ((stepV E sh q W z0 z1 σ.1 σ.2.1 σ.2.2.1 σ.2.2.2.1 σ.2.2.2.2).val.2.1.length + 1) * (W + 1)) *
          (v + cB Z) + K * szXP q * xpBg E Z [] q * cB Zb) := by
  obtain ⟨k, R, vm, t, nv⟩ := σ
  have hS := hP g T q b a hb ha hg Z Zb v sh W z0 z1 k t nv E R vm hW hZb hbaZ hsh hLt hTab hok hvm ht hz0 hz1
    hR hk e kr B tab
  refine Triple.weaken (Triple.ofSim hS (fun _ _ => le_rfl)) ?_ ?_ (le_of_eq (by ring))
  · rintro s ⟨hE, hEnv, ⟨⟨h0, h1, h2, h3, h5, h6, hRows, harr⟩, h4z, h5z⟩, h7⟩
    exact ⟨hE, h4z, h5z, hEnv, h0, h1, h2, h3, h5, h6, h7, hRows, harr⟩
  · rintro s s' ⟨-, -, ⟨-, h4z, h5z⟩, -⟩ ⟨hout, r0, r5, r6, rows, arr2, rlt, alt, -, r1, r2, r3, r7⟩
    have hv := stepV_val' E sh q W z0 z1 k R vm t nv
    have hxs : (Step.xs (q, E, sh)).length = (q.eval E []).length := by
      simp only [Step.xs, List.length_map]
    rw [foldS_one]
    simp only [hv] at hout r0 r6 rows arr2
    refine ⟨⟨⟨?_, r1, r2, r3, ?_, ?_, rows, arr2⟩, by rw [rlt 4 (by omega)]; exact h4z,
      by rw [rlt 5 (by omega)]; exact h5z⟩, hout, rlt, alt, r7⟩
    · rw [r0]; push_cast; rfl
    · rw [r5, hxs]; push_cast; rfl
    · rw [r6]; push_cast; rfl


/-! ### The inputs and the H blocks -/

/--  **`CoreInV2L` with `F1bVH` in place of `F1bV`** (additive). -/
structure CoreInV2LH (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) : Prop where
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

/--  `CoreInV2L` gives `CoreInV2LH` (`F1bV → F1bVH`, `f1bVH_of_f1bV`). -/
theorem CoreInV2L.toH {Bd Zw : ℕ → ℕ → ℕ} {T : ℕ} (h : CoreInV2L Bd Zw T) : CoreInV2LH Bd Zw T :=
  ⟨h.hT, f1bVH_of_f1bV h.f1b, h.f1a, h.dec, h.ad, h.lv, h.chFit, h.nums, h.ltv, h.cost⟩

/-- **`COKV` with `F1bVH`.** -/
structure COKVH (Bd : ℕ → ℕ → ℕ) (T : ℕ) (D : CData) : Prop where
  hT : 1 ≤ T
  f1b : F1bVH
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

theorem COKVH.of_in {Bd Zw : ℕ → ℕ → ℕ} {T : ℕ} (h : CoreInV2LH Bd Zw T) :
    ∃ D, COKVH Bd T D ∧ CWV Bd Zw D := by
  obtain ⟨hT, f1b, f1a, dec, ad, ⟨BdL, hl, hlB⟩, chFit, ⟨tC, EC, hne, hng, hno, hnl⟩, ltv, cost⟩ := h
  exact ⟨⟨tC, EC, BdL⟩, ⟨hT, f1b, f1a, dec, ad, hl, hlB, chFit, hne, hng, hno⟩, ⟨ltv, cost, hnl⟩⟩

/-- The hypotheses of the H blocks. -/
def HypsVH (Bd : ℕ → ℕ → ℕ) (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) : Prop :=
  COKVH Bd T Dc ∧ ∀ j < 4, SOKV Bd (SS j) T (Ds j)

/-- **B2 with the width hints** (`FirstStmtV`, registers `4, 5 = Z, Zb` in the precondition): B2, wide width `Zb ≥ Z`, with every first-stage step bounded at `(Z, Zb)` and
`Aw` among the sizes below `2^Z`, and the chain's offsets below `2^Z` (`ChOff`). Compile state in `EncV`; cost the first stage's two-width steps at
multipliers `K (v + cB Z)`, `K cB Zb`, the loader, and `K (|wordCirc| + stH₁ + 1)(v + cB Z)`. -/
def FirstStmtVH (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (Dc : CData) (e : Bool) (gL : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin → ∀ (Z Zb v : ℕ), c₀ ≤ Z → Z ≤ Zb →
    v < 2 ^ Z →
    4 * ((WireM.wordCirc n p (RS.rCh n p) Uin).length + stH₁ n p Uin + Aw n p + Lay.aL T + 64) < 2 ^ Z →
    (∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 Z Zb [] st.1) →
    ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) →
    Triple (fun s => s.reg 4 = Z ∧ s.reg 5 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧
        Base T SS Ds n p Uin s ∧ (∀ i, s.arr 2 i = 0) ∧ ∀ A, gL ≤ A → A < gL + 7 * (2 + 2 * T) → ∀ i, s.arr A i = 0)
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

/-- **B4 with the width hints** (`StageStmtV`, registers `4, 5 = Z, Zb` in the precondition, kept): B4, wide width `Zb ≥ Z`, with the stage template bounded at `(Z, Zb)`; cost the
stage's two-width step at multipliers `K (v + cB Z)`, `K cB Zb` and `K (tp + |circ| + sz + 1)(v + cB Z)`. -/
def StageStmtVH (T : ℕ) (SS : ℕ → TStage) (Ds : ℕ → SData) (e : Bool) (j : ℕ) : Prop :=
  ∃ (P : Prog) (K c₀ : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    ∀ (Z Zb v B tp : ℕ) (tab : ℕ → ℕ), c₀ ≤ Z → Z ≤ Zb → v < 2 ^ Z →
    4 * (((SS j).circ n p Uin).length + (SS j).sz n p Uin + B + tp + Lay.aL T + 64) < 2 ^ Z →
    (∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, tab t < 2 ^ Z) →
    xpLtV ((Ds j).E n p Uin) Z Zb [] (Ds j).q →
    Triple (fun s => s.reg 4 = Z ∧ s.reg 5 = Zb ∧ s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧
        Base T SS Ds n p Uin s ∧ s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < (SS j).nIn n p Uin * (SS j).W n p Uin, s.arr (Lay.aX j) t = tab t)
      P
      (fun s s' => s'.reg 4 = s.reg 4 ∧ s'.reg 5 = s.reg 5 ∧
        s'.out = s.out ++ tapeOf e v ((SS j).nIn n p Uin * (SS j).W n p Uin) B tab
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

/-- **The H blocks** (B1V, B3V and B5 as in `BlocksHoldV`, B2 and B4 with the width hints). -/
def BlocksHoldVH : Prop :=
  (∀ Bd T SS Ds Dc, HypsVH Bd T SS Ds Dc → SetupStmtV Bd T SS Ds Dc) ∧
  (∀ Bd T SS Ds Dc, HypsVH Bd T SS Ds Dc → ∀ e, FirstStmtVH T SS Ds Dc e
    (Lay.gB T (if e then Lay.kL1 else Lay.kL0))) ∧
  (∀ Bd T SS Ds Dc, HypsVH Bd T SS Ds Dc → ∀ j < 4, TableStmtV T SS Ds j) ∧
  (∀ Bd T SS Ds Dc, HypsVH Bd T SS Ds Dc → ∀ e, ∀ j < 4, StageStmtVH T SS Ds e j) ∧
  WidthStmt ∧ XorStmt

/-- **The index width is computable**: one program puts `Zw n p` into register `41` from `n, p` in registers
`16, 17`, keeping registers `0, 3, 16 … 39`, the arrays and the tape, within `K (n + p + 1) cB Z` at every
`Z ≥ 64` with `4 (n + p + 64), Zw n p < 2^Z`. -/
def ZwProg (Zw : ℕ → ℕ → ℕ) : Prop :=
  ∃ (P : Prog) (K : ℕ), ∀ (n p Z : ℕ), 64 ≤ Z → 4 * (n + p + 64) < 2 ^ Z → Zw n p < 2 ^ Z →
    Triple (fun s => s.reg Lay.rn = n ∧ s.reg Lay.rp = p) P
      (fun s s' => s'.reg Lay.rV = (Zw n p : ℤ) ∧
        (∀ j, (j = 0 ∨ j = 3 ∨ (16 ≤ j ∧ j < 40)) → s'.reg j = s.reg j) ∧ (∀ A, s'.arr A = s.arr A) ∧
        s'.out = s.out)
      (K * (n + p + 1) * cB Z)

/--
 **The composition through `F1bVH`**: `GenOfV2W` on `CoreInV2LH`, with the chain offsets at the index
width (`ChOffW Zw`) and the index width computable (`ZwProg Zw`: the machine hands the widths to `F1bVH`).
-/
def GenOfV2WCH : Prop :=
  ∀ (Bd Zw : ℕ → ℕ → ℕ) (T : ℕ) (S₁ S₂ S₃ S₄ : TStage), CoreInV2LH Bd Zw T → TStageInV2W Bd Zw S₁ T →
    TStageInV2W Bd Zw S₂ T → TStageInV2W Bd Zw S₃ T → TStageInV2W Bd Zw S₄ T →
    (∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      (GwG S₁ S₂ S₃ S₄ n p Uin).length + HwG S₁ S₂ S₃ S₄ n p Uin + n + p < 2 ^ (c * Zw n p)) →
    ChOffW Zw → ZwProg Zw → GenStmtV Bd Zw S₁ S₂ S₃ S₄

end W12l

end IBC

end LinearQuerySynthesis

