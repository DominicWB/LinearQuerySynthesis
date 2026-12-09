import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.GenStmts
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvOKCopy

set_option autoImplicit false

/-!
* `bdG_le_bdA2`, `jbdG_le_bdA2`: from `BdG_fit`, `BdG ≤ C · BdA2` and `J · BdG ≤ C · BdA2`;
* `envGen_A2`, `numsInB_monoC`, `srcInGB_monoC`, `numsInB_A2`, `srcInGB_A2`: a generator, a number
 template or a source template at `BdG` (or at any budget below a constant multiple of `BdA2`) is one at
 `BdA2`;
* the instances at `BdA2`, each at every table count from the generator's own: `genDecW_A2` (`T ≥ 1`),
 `genAdW_A2` (`T ≥ 2`), `genQ_A2` (`T ≥ 2`), `genSrcQ_A2` (`T ≥ 3`), `genCb_A2` (`T ≥ 290`), `genWTb_A2`
 (`T ≥ 6`), `genWRb_A2` (`T ≥ 98`); the level loader `genLv_A2` in the exact form of `CoreInV.lv`
 (`BdL = BdG`, `J · BdL ≤ C · BdA2`); the first-stage numbers `numsFirst_A2` in the exact form of
 `CoreInV.nums`; `genAll_A2`: all of them at one table count `T ≥ 290`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12b

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k

/-! ### The fit -/

/-- From the fit, `BdG ≤ C · BdA2`. -/
theorem bdG_le_bdA2 (hfit : W1jB.BdG_fit) : ∃ C : ℕ, ∀ n p, W1jB.BdG n p ≤ C * BdA2 n p := by
  obtain ⟨C, hC⟩ := hfit
  refine ⟨C, fun n p => ?_⟩
  have h1 : W1jB.BdG n p ≤ (Prm.J n + 1) * W1jB.BdG n p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact h1.trans (hC n p)

/-- From the fit, `J · BdG ≤ C · BdA2` (the level loader runs `J` times). -/
theorem jbdG_le_bdA2 (hfit : W1jB.BdG_fit) : ∃ C : ℕ, ∀ n p, Prm.J n * W1jB.BdG n p ≤ C * BdA2 n p := by
  obtain ⟨C, hC⟩ := hfit
  refine ⟨C, fun n p => ?_⟩
  have h1 : Prm.J n * W1jB.BdG n p ≤ (Prm.J n + 1) * W1jB.BdG n p :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact h1.trans (hC n p)

/-! ### Transfer to `BdA2` -/

/-- A number template within a budget is one within every budget above a constant multiple of it. -/
theorem numsInB_monoC {Bd Bd' : ℕ → ℕ → ℕ} {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ} (C : ℕ)
    (hB : ∀ n p, Bd n p ≤ C * Bd' n p) (h : W1jB.NumsInB Bd m f T) : W1jB.NumsInB Bd' m f T := by
  obtain ⟨t, E, h1, h2, h3⟩ := h
  exact ⟨t, E, h1, fun g hg => W1jB.EnvGenZAB.monoC C hB (h2 g hg), h3⟩

/-- A source template within a budget is one within every budget above a constant multiple of it. -/
theorem srcInGB_monoC {Bd Bd' : ℕ → ℕ → ℕ} {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ}
    {T : ℕ} (C : ℕ) (hB : ∀ n p, Bd n p ≤ C * Bd' n p) (h : W1jB.SrcInGB Bd src nIn₂ T) :
    W1jB.SrcInGB Bd' src nIn₂ T := by
  obtain ⟨t, E, h1, h2, h3⟩ := h
  exact ⟨t, E, h1, fun g hg => W1jB.EnvGenZAB.monoC C hB (h2 g hg), h3⟩

/-- A generator at `BdG` is one at `BdA2`. -/
theorem envGen_A2 (hfit : W1jB.BdG_fit) {E : (n p : ℕ) → UM n p → Env} {g T : ℕ}
    (h : W1jB.EnvGenZAB W1jB.BdG E g T) : W1jB.EnvGenZAB BdA2 E g T := by
  obtain ⟨C, hC⟩ := bdG_le_bdA2 hfit
  exact W1jB.EnvGenZAB.monoC C hC h

/-- Number templates at `BdG` are number templates at `BdA2`. -/
theorem numsInB_A2 (hfit : W1jB.BdG_fit) {m : ℕ} {f : (n p : ℕ) → UM n p → ℕ → ℕ} {T : ℕ}
    (h : W1jB.NumsInB W1jB.BdG m f T) : W1jB.NumsInB BdA2 m f T := by
  obtain ⟨C, hC⟩ := bdG_le_bdA2 hfit
  exact numsInB_monoC C hC h

/-- A source template at `BdG` is a source template at `BdA2`. -/
theorem srcInGB_A2 (hfit : W1jB.BdG_fit) {src : (n p : ℕ) → UM n p → ℕ → ℕ} {nIn₂ : (n p : ℕ) → UM n p → ℕ}
    {T : ℕ} (h : W1jB.SrcInGB W1jB.BdG src nIn₂ T) : W1jB.SrcInGB BdA2 src nIn₂ T := by
  obtain ⟨C, hC⟩ := bdG_le_bdA2 hfit
  exact srcInGB_monoC C hC h

/-! ### The instances at `BdA2` -/

/-- **`envDecW`** at `BdA2` (`CoreInV.dec`, generator part). -/
theorem genDecW_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenDecW) : ∀ T, 1 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **`envAdW`** at `BdA2` (`CoreInV.ad`, generator part). -/
theorem genAdW_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenAdW) : ∀ T, 2 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **`envQ`** at `BdA2`. -/
theorem genQ_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenQ) : ∀ T, 2 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envQ n p) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **`envSrcQ`** at `BdA2`. -/
theorem genSrcQ_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenSrcQ) : ∀ T, 3 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **`envCb`** at `BdA2`. -/
theorem genCb_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenCb) : ∀ T, 290 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p _ => WCT.envCb n p (RS.rCh n p)) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **`envWTb`** at `BdA2`. -/
theorem genWTb_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenWTb) : ∀ T, 6 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **`envWRb`** at `BdA2`. -/
theorem genWRb_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenWRb) : ∀ T, 98 ≤ T → ∀ g, 4 ≤ g →
    W1jB.EnvGenZAB BdA2 (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) g T :=
  fun T hT g hg => envGen_A2 hfit (hgen T hT g hg)

/-- **The level loader** in the exact form of `CoreInV.lv` at `Bd = BdA2` (`BdL = BdG`). -/
theorem genLv_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenLv) : ∀ T, 1 ≤ T →
    ∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧ ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA2 n p :=
  fun T hT => ⟨W1jB.BdG, fun g hg => hgen T hT g hg, jbdG_le_bdA2 hfit⟩

/-- **The first-stage numbers** in the exact form of `CoreInV.nums` at `Bd = BdA2`. -/
theorem numsFirst_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.NumsFirst) : ∀ T,
    W1jB.NumsInB BdA2 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T :=
  fun T => numsInB_A2 hfit (hgen T)

/-- **All environment generators of Theorem A.2 at `BdA2`, at one table count `T ≥ 290`.** -/
theorem genAll_A2 (hfit : W1jB.BdG_fit) (hD : W1jB.GenDecW) (hA : W1jB.GenAdW) (hQ : W1jB.GenQ)
    (hS : W1jB.GenSrcQ) (hC : W1jB.GenCb) (hT : W1jB.GenWTb) (hR : W1jB.GenWRb) (hL : W1jB.GenLv)
    (hN : W1jB.NumsFirst) (T : ℕ) (h290 : 290 ≤ T) :
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
    (∀ g, 4 ≤ g →
      W1jB.EnvGenZAB BdA2 (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envQ n p) g T) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WCT.envCb n p (RS.rCh n p)) g T) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) g T) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) g T) ∧
    (∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA2 n p) ∧
    W1jB.NumsInB BdA2 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T :=
  ⟨genDecW_A2 hfit hD T (by omega), genAdW_A2 hfit hA T (by omega), genQ_A2 hfit hQ T (by omega),
    genSrcQ_A2 hfit hS T (by omega), genCb_A2 hfit hC T h290, genWTb_A2 hfit hT T (by omega),
    genWRb_A2 hfit hR T (by omega), genLv_A2 hfit hL T (by omega), numsFirst_A2 hfit hN T⟩

/-!  ### The full fields of `CoreInV` and the source of the permutation stage (with `EnvOKA`) -/

/-- **`CoreInV.dec` at `BdA2`**, both parts. -/
theorem dec_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenDecW) (T : ℕ) (hT : 1 ≤ T) :
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T :=
  ⟨genDecW_A2 hfit hgen T hT, W12bOK.envOKA_envDecW' T hT⟩

/-- **`CoreInV.ad` at `BdA2`**, both parts. -/
theorem ad_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenAdW) (T : ℕ) (hT : 2 ≤ T) :
    (∀ g, 4 ≤ g →
      W1jB.EnvGenZAB BdA2 (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T :=
  ⟨genAdW_A2 hfit hgen T hT, W12bOK.envOKA_envAdW' T hT⟩

/-- **`envQ` at `BdA2`**, generator and bounds (the environment parts of the permutation stage's template). -/
theorem envQ_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenQ) (T : ℕ) (hT : 2 ≤ T) :
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => PermQT.envQ n p) g T) ∧
      W1jB.EnvOKA (fun n p _ => PermQT.envQ n p) T :=
  ⟨genQ_A2 hfit hgen T hT, W12bOK.envOKA_envQ' T hT⟩

/--
 **The source map of the permutation stage at `BdA2`** (`TStageInV.src` of `SQ`: source
`WireQ.srcQ n p (rCh n p)`, `WireQ.nInq n p` input words), from the template `srcQN` in `envSrcQ`.
-/
theorem srcQ_A2 (hfit : W1jB.BdG_fit) (hgen : W1jB.GenSrcQ) (T : ℕ) (hT : 3 ≤ T) :
    W1jB.SrcInGB BdA2 (fun n p _ => WireQ.srcQ n p (RS.rCh n p)) (fun n p _ => WireQ.nInq n p) T :=
  ⟨PermQT.srcQN, fun n p _ => PermQT.envSrcQ n p (RS.rCh n p),
    fun n p _ _ _ hq => PermQT.srcQN_eval (PermQT.srcOK_envSrcQ n p (RS.rCh n p)) hq,
    fun g hg => genSrcQ_A2 hfit hgen T hT g hg, W12bOK.envOKA_envSrcQ' T hT⟩

/-- **The environment fields of `CoreInV BdA2 Zw T`** (`dec`, `ad`, `lv`, `nums`), at every `T ≥ 2`. -/
theorem coreEnv_A2 (hfit : W1jB.BdG_fit) (hD : W1jB.GenDecW) (hA : W1jB.GenAdW) (hL : W1jB.GenLv)
    (hN : W1jB.NumsFirst) (T : ℕ) (hT : 2 ≤ T) :
    ((∀ g, 4 ≤ g → W1jB.EnvGenZAB BdA2 (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T) ∧
      W1jB.EnvOKA (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) T) ∧
    ((∀ g, 4 ≤ g →
      W1jB.EnvGenZAB BdA2 (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T) ∧
      W1jB.EnvOKA (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) T) ∧
    (∃ BdL : ℕ → ℕ → ℕ, (∀ g, 4 ≤ g → EnvGenLvB BdL g T) ∧
      ∃ C : ℕ, ∀ n p, Prm.J n * BdL n p ≤ C * BdA2 n p) ∧
    W1jB.NumsInB BdA2 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
      WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T :=
  ⟨dec_A2 hfit hD T (by omega), ad_A2 hfit hA T hT, genLv_A2 hfit hL T (by omega), numsFirst_A2 hfit hN T⟩

/--
 **Shape check**: the four environment fields above, with the other fields of `CoreInV`, build
`CoreInV BdA2 Zw T`.
-/
theorem coreInV_A2_of (hfit : W1jB.BdG_fit) (hD : W1jB.GenDecW) (hA : W1jB.GenAdW) (hL : W1jB.GenLv)
    (hN : W1jB.NumsFirst) {Zw : ℕ → ℕ → ℕ} {T : ℕ} (hT : 2 ≤ T) (f1b : F1bV) (f1a : F1aNETmpl)
    (chFit : ∀ n p, LvT.ChFit (PrmC.chEnvsOf (PrmC.lvDs n p)) (PrmC.Mg n p) (PrmC.Zg n p) (Prm.J n)
      (WireP.oA n p (RS.rCh n p)))
    (ltv : ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      ∀ st ∈ firstSteps n p Uin, xpLtV st.2.1 (c * Zw n p) (c * Prm.Tb n p) [] st.1)
    (cost : ∃ C : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
      stepsCostV (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p)
          (WireP.nIn n p (RS.rCh n p) * PrmB.Wh n p + 1) (Zw n p) (Prm.Tb n p) (firstSteps n p Uin)
          (initS (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p))) ≤
        C * (((WireM.gates1 n p (RS.rCh n p) Uin).length +
          stH (PrmB.Wh n p) (WireP.nIn n p (RS.rCh n p)) (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin))) *
            cB (Zw n p) + BdA2 n p)) :
    CoreInV BdA2 Zw T := by
  obtain ⟨hdec, had, hlv, hnums⟩ := coreEnv_A2 hfit hD hA hL hN T hT
  exact ⟨by omega, f1b, f1a, hdec, had, hlv, chFit, hnums, ltv, cost⟩

end W12b

end D12

end IBC

end LinearQuerySynthesis

