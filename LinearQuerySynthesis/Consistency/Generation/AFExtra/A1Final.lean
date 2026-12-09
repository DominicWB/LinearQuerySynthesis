import LinearQuerySynthesis.Consistency.Generation.AFExtra.WTB
import LinearQuerySynthesis.Consistency.Generation.AFExtra.EnvRbB
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenVWH
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1VStages
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gh.CoreA1V
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.F1aK
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.F1bVHHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.B2VHHolds
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenDecW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.GenSrcQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.NumsFirst
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.AdW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootTab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Poly
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Rt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Fin
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Final
import LinearQuerySynthesis.Consistency.Generation.Camp.W12j.NumsJ
import LinearQuerySynthesis.Consistency.Generation.Camp.W12o.GenSrcO
import LinearQuerySynthesis.Consistency.Generation.Camp.W12p.RowE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EnvOKCopy

set_option autoImplicit false

/-!
# Theorem A.1 classical generation-time assembly (`A1Stmt` / `A1_gen`)

Assembles the unconditional Theorem A.1 generation-time bound (`W1k.A1Stmt`, matching `A1_gen`) via
`W12l.A1OfVH_holds 12 290` (`Generation.Camp.W12l.GenVWH`):

* **Core (`CoreInV2LH (BdA1 12) ZwA1 290`)**: combines the width-hinted instruction compiler
  (`f1bVH_of_B2VH_exists` applied to `b2VH_exists`), `F1a_NE_tmpl`, the decoder/address/level
  environment generators (`genDecW`, `genAdW`, `genLv`) with `envOKA_decW` / `envOKA_adW`, the
  first-stage numbers `numsFirst`, and `coreInV2LH_A1`.
* **Stages (`tStageInV2W_ST`, `_SC`, `_SR`, `_SQ` in `W1k/A1VStages.lean`)**: supplies stage
  environment generators (`genWTb`, `genCb`, `genWRb_of_field` from `decTabW`, `rtTab`, `rootTabW`,
  and `genQ`), `EnvOKA` bounds, source maps (`src1_A1_closed`, `srcR_A1_closed`, `srcC_of` with
  `genSrcC_A1`, `genSrcQ`), and stage numbers (`numsT_of`/`numsC_of`/`numsR_of`/`numsQ1_of` with
  `genNums3_ST_A1`/`_SC_A1`/`_SR_A1`/`_SQ1_A1`).
* **Budget inequalities (`sA2v_le_bdA1`, `jbdG_le_A1`, `bdG_le_A1`)**: lifts `BdG` and
  `(J + 1) · BdG` into `BdA1 12` via `bdG_fit` and `SA2 · vA2² ≤ 16 · BdA1 12`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace AFIN

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 W12l

/-! ### Budget glue -/

/-- `SA2 · vA2² ≤ 16 · BdA1 12` (`N + p ≤ N (p + 1)`, `n + p + 1 ≤ (n + 1)(p + 1)`, `vA2 ≤ 4 (n + 1)(p + 1)`). -/
theorem sA2v_le_bdA1 (n p : ℕ) : SA2 n p * vA2 n p ^ 2 ≤ 16 * W1k.BdA1 12 n p := by
  have hc := W1k.clog_le_self (n + p + 3)
  have hv : vA2 n p ≤ 4 * ((n + 1) * (p + 1)) := by
    have e : vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) := rfl
    nlinarith
  have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h1 : 2 ^ n + p ≤ 2 ^ n * (p + 1) := by nlinarith
  have h2 : n + p + 1 ≤ (n + 1) * (p + 1) := by nlinarith
  have hb : (p + 1) ^ 5 ≤ (p + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have e1 : SA2 n p = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := rfl
  calc SA2 n p * vA2 n p ^ 2
      ≤ (2 ^ n) ^ 2 * (2 ^ n * (p + 1)) * ((n + 1) * (p + 1)) ^ 2 * (4 * ((n + 1) * (p + 1))) ^ 2 := by
        rw [e1]; gcongr
    _ = 16 * ((p + 1) ^ 5 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) := by ring
    _ ≤ 16 * ((p + 1) ^ 12 * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) := by gcongr
    _ = 16 * W1k.BdA1 12 n p := rfl

/--  `(J + 1) · BdG ≤ C · BdA1 12` (`bdG_fit` and `sA2v_le_bdA1`). -/
theorem jbdG_le_A1 : ∃ C : ℕ, ∀ n p, (Prm.J n + 1) * W1jB.BdG n p ≤ C * W1k.BdA1 12 n p := by
  obtain ⟨C, hC⟩ := W1y.bdG_fit
  refine ⟨C * 16, fun n p => (hC n p).trans ?_⟩
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (sA2v_le_bdA1 n p)

theorem bdG_le_A1 : ∃ C : ℕ, ∀ n p, W1jB.BdG n p ≤ C * W1k.BdA1 12 n p := by
  obtain ⟨C, hC⟩ := jbdG_le_A1
  exact ⟨C, fun n p => le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) (hC n p)⟩

/-- A generator at `BdG` is one at `BdA1 12`. -/
theorem genA1 {E : (n p : ℕ) → UM n p → Env} {g T : ℕ} (h : W1jB.EnvGenZAB W1jB.BdG E g T) :
    W1jB.EnvGenZAB (W1k.BdA1 12) E g T := by
  obtain ⟨C, hC⟩ := bdG_le_A1
  exact W1jB.EnvGenZAB.monoC C hC h

/-- `EnvOKA` is monotone in the table count. -/
theorem envOKA_mono {E : (n p : ℕ) → UM n p → Env} {T T' : ℕ} (h : W1jB.EnvOKA E T) (hT : T ≤ T') :
    W1jB.EnvOKA E T' := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n p Uin hA => ⟨(hc n p Uin hA).1, (hc n p Uin hA).2.1,
    fun t ht i => (hc n p Uin hA).2.2 t (le_trans hT ht) i⟩⟩

theorem toA {E : (n p : ℕ) → UM n p → Env} {T : ℕ} (h : EnvOK E T) : W1jB.EnvOKA E T := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun n p Uin _ => hc n p Uin⟩

/-! ### Linked closed pieces -/

/--  `F1bVH` outright: `f1bVH_of_B2VH_exists` applied to `b2VH_exists`. -/
theorem f1bVH : F1bVH := F1bW1l.TwoW.f1bVH_of_B2VH_exists D12.b2VH_exists

/-- `WRbFieldTab`. -/
theorem wrbFieldTab : W1gd.WRbFieldTab := W1y.rtTab (fun n p => Refined.RS.rCh n p)

/--  `GenWRb` outright (`genWRb_of_field` with `decTabW`, `wrbFieldTab`, `rootTabW`). -/
theorem genWRb : W1jB.GenWRb := W1ge.genWRb_of_field W1y.decTabW W1x.rootTabW wrbFieldTab

/-! ### The first stage -/

/--
 **`CoreInV2LH (BdA1 12) ZwA1 T`** (glue: `coreInV2L_A1_of` on `CoreInV2LH`, whose fields are
`CoreInV2L`'s with `F1bVH` in place of `F1bV`).
-/
theorem coreInV2LH_A1 {T : ℕ} (hT : 2 ≤ T) : CoreInV2LH (W1k.BdA1 12) ZwA1 T := by
  obtain ⟨C, hC⟩ := jbdG_le_A1
  refine ⟨by omega, f1bVH, W1uF.F1a_NE_tmpl,
    ⟨fun g hg => genA1 (W1ga.genDecW T (by omega) g hg), W1gh.envOKA_decW T (by omega)⟩,
    ⟨fun g hg => genA1 (W1gb.genAdW T hT g hg), W1gh.envOKA_adW T hT⟩,
    ⟨W1jB.BdG, fun g hg => W1gf.genLv T (by omega) g hg, C, fun n p =>
      le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (hC n p)⟩,
    fun n p => W12fE.chFit_wire_rCh n p, ?_, ⟨6009, W1gh.first_ltv_Tb⟩,
    ⟨1, W1gh.CfT 1, le_rfl, fun n p Uin hA => W1gh.first_cost_Tb 1 12 (by norm_num) n p Uin hA⟩⟩
  obtain ⟨C', hC'⟩ := bdG_le_A1
  exact W1gh.numsInL_A1_of_B (W12b.numsInB_monoC C' hC' (W1ga.numsFirst T))

/-! ### The four later stages -/

theorem restT {T : ℕ} (hT : 6 ≤ T) :
    StageRestV (W1k.BdA1 12) ST (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) T :=
  ⟨fun g hg => genA1 (W1gc.genWTb T hT g hg), envOKA_mono (toA W1j.envOK_envWTb) hT,
    W12o.src1_A1_closed 12 (by norm_num) T, W12j.numsT_of (W12p.genNums3_ST_A1 12 (by norm_num)) T⟩

theorem restC {T : ℕ} (hT : 290 ≤ T) :
    StageRestV (W1k.BdA1 12) SC (fun n p _ => WCT.envCb n p (RS.rCh n p)) T :=
  ⟨fun g hg => genA1 (W1gc.genCb T hT g hg), envOKA_mono (toA W1j.envOK_envCb) hT,
    W12j.srcC_of (W12p.genSrcC_A1 12 (by norm_num)) T (by omega),
    W12j.numsC_of (W12p.genNums3_SC_A1 12 (by norm_num)) T⟩

theorem restR {T : ℕ} (hT : 98 ≤ T) :
    StageRestV (W1k.BdA1 12) SR (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) T :=
  ⟨fun g hg => genA1 (genWRb T hT g hg), envOKA_mono (toA W1j.envOK_envWRb) hT,
    W12o.srcR_A1_closed 12 (by norm_num) T, W12j.numsR_of (W12p.genNums3_SR_A1 12 (by norm_num)) T⟩

theorem restQ {T : ℕ} (hT : 3 ≤ T) :
    StageRestV (W1k.BdA1 12) SQ (fun n p _ => PermQT.envQ n p) T :=
  ⟨fun g hg => genA1 (W1ga.genQ T (by omega) g hg), W12bOK.envOKA_envQ' T (by omega),
    ⟨PermQT.srcQN, fun n p _ => PermQT.envSrcQ n p (RS.rCh n p),
      fun n p _ _ _ hq => PermQT.srcQN_eval (PermQT.srcOK_envSrcQ n p (RS.rCh n p)) hq,
      fun g hg => genA1 (W1ga.genSrcQ T hT g hg), W12bOK.envOKA_envSrcQ' T hT⟩,
    W12j.numsQ1_of (W12p.genNums3_SQ1_A1 12 (by norm_num)) T⟩

/-! ### Theorem A.1 -/

/-- **A.1's V-path inputs through `F1bVH`** at `k = 12`, `T = 290`, from the linked pieces. -/
theorem a1InputsVH_290 : A1InputsVH 12 290 :=
  ⟨coreInV2LH_A1 (by norm_num), tStageInV2W_ST (restT (by norm_num)), tStageInV2W_SC (restC le_rfl),
    tStageInV2W_SR (restR (by norm_num)), tStageInV2W_SQ (restQ (by norm_num))⟩

/--  **`A1_gen`, proved from the linked pieces, no hypothesis.** -/
theorem A1_gen_final : A1Stmt :=
  A1OfVH_holds 12 290 a1InputsVH_290


end AFIN

end IBC

end LinearQuerySynthesis
