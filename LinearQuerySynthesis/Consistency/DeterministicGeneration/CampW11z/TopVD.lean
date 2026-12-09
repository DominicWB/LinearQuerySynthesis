import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.TopV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.PassVD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.YMono
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.ShadowY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Pass
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Reloc
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Top

set_option autoImplicit false

/-!
# Four-stage generator composition helpers with a Boolean-block third stage (`pass_holdsVDH` in `NewDH/Pass.lean`)

* the third stage `S₃: TStageY` (`TStageInVY4`) enters the blocks of `BlocksHoldV` through its
 word-stage shadow (`ShadowY.lean`: same numbers, source map and environments, `SOKV` by `shadow_sokv`), and
 runs its own block `StageStmtVY` (`StageYW.lean`; the width-hinted composition `GenOfVD4H` over `F1bVYwH`
 is assembled in `CampW11ah/StmtYwH.lean` and `NewDH/InputsFinal.lean`); the passes are proved as
 `pass_holdsVDH` in `NewDH/Pass.lean`;
* its template bound is `ycm.LtY` (multiplier `l₃` in `cL`), moved to `(Z, Zb)` by the proved
 `ycm_mono` (`CampW11ag/YMono.lean`), its step cost converted by **`stepsY_conv`** (`steps_conv` for
 `yCostV`: `bg_zero` when `cL · Tb ≤ Z`, else `bg_anti`) into `a` times `TStageInVY4`'s cost input
 `stepCostVY ycm … (c · Zw) Tb`;
* the pass size `NszD` counts the shadow's size too (`shadow_sz_le`: at most twice the stage's), so the sizes are
 bounded by `X = 3 (|GwGD| + HwGD)` (one more factor `4` in the width bound, `+ 2` in `cz`), and the final
 constant is `3 (cY + cD)`;
* the circuit identities `GwGD_length`, `serial_GwGD`, `width_GwGD` (`GwG_*` for `GwGD`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 D11G W12l

export _root_.LinearQuerySynthesis.IBC.W12l (steps_conv)

export _root_.LinearQuerySynthesis.IBC.W12l (a_facts)

/-- **The Boolean-block stage's two-width step cost within `a` times its cost input** (`steps_conv` for
`yCostV`, with the model's width monotonicity `YMonoY ycm`). -/
theorem stepsY_conv {q : YGen.YP} {E : Env} {W K' w Z Zb cz cL cf Zw Tb a : ℕ} (hM : YMonoY ycm)
    (hcf : 1 ≤ cf) (hcfz : cf ≤ cz) (hZ : Z = cz * Zw) (hZb : Zb = max Z (cL * Tb))
    (hw : w ≤ cB Z) (ha2 : 2 * (K' * cz ^ 2) ≤ a) (haL : K' * cL ^ 2 ≤ a)
    (hlt : ycm.LtY E (cL * Zw) (cL * Tb) q) :
    yCostV q E (K' * (w + cB Z)) Z (K' * cB Zb) ≤ a * stepCostVY ycm E q W (cf * Zw) Tb := by
  unfold yCostV stepCostVY
  have hcz : 1 ≤ cz := le_trans hcf hcfz
  have hm : K' * (w + cB Z) ≤ a * cB (cf * Zw) := by
    have h1 : cB Z ≤ cz ^ 2 * cB Zw := by rw [hZ]; exact W1k.cB_mul_le hcz
    have h2 : cB Zw ≤ cB (cf * Zw) := cB_mono (Nat.le_mul_of_pos_left _ hcf)
    have h3 : cz ^ 2 * cB Zw ≤ cz ^ 2 * cB (cf * Zw) := Nat.mul_le_mul_left _ h2
    calc K' * (w + cB Z) ≤ K' * (2 * (cz ^ 2 * cB (cf * Zw))) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (K' * cz ^ 2) * cB (cf * Zw) := by ring
      _ ≤ a * cB (cf * Zw) := Nat.mul_le_mul_right _ ha2
  have hcfZ : cf * Zw ≤ Z := by rw [hZ]; exact Nat.mul_le_mul_right _ hcfz
  have t1 : ycm.szY q * (ycm.obY E q + 1) * (K' * (w + cB Z)) ≤
      a * ((ycm.szY q * (ycm.obY E q + 1) + W + 1) * cB (cf * Zw)) :=
    calc ycm.szY q * (ycm.obY E q + 1) * (K' * (w + cB Z))
        ≤ ycm.szY q * (ycm.obY E q + 1) * (a * cB (cf * Zw)) := Nat.mul_le_mul_left _ hm
      _ = a * (ycm.szY q * (ycm.obY E q + 1) * cB (cf * Zw)) := by ring
      _ ≤ a * ((ycm.szY q * (ycm.obY E q + 1) + W + 1) * cB (cf * Zw)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have t2 : ycm.szY q * ycm.bgY E Z q * (K' * cB Zb) ≤ a * (ycm.szY q * ycm.bgY E (cf * Zw) q * cB Tb) := by
    by_cases hc : cL * Tb ≤ Z
    · rw [hM.bg_zero E q hlt hc]; simp
    · have hZbT : Zb = cL * Tb := by rw [hZb]; exact max_eq_right (by omega)
      have hcL1 : 1 ≤ cL := by
        rcases Nat.eq_zero_or_pos cL with h | h
        · rw [h, Nat.zero_mul] at hc; omega
        · exact h
      have hB : cB Zb ≤ cL ^ 2 * cB Tb := by rw [hZbT]; exact W1k.cB_mul_le hcL1
      have hx : ycm.bgY E Z q ≤ ycm.bgY E (cf * Zw) q := hM.bg_anti E q hcfZ
      calc ycm.szY q * ycm.bgY E Z q * (K' * cB Zb)
          ≤ ycm.szY q * ycm.bgY E (cf * Zw) q * (K' * (cL ^ 2 * cB Tb)) := by gcongr
        _ = (K' * cL ^ 2) * (ycm.szY q * ycm.bgY E (cf * Zw) q * cB Tb) := by ring
        _ ≤ a * (ycm.szY q * ycm.bgY E (cf * Zw) q * cB Tb) := Nat.mul_le_mul_right _ haL
  calc _ ≤ a * ((ycm.szY q * (ycm.obY E q + 1) + W + 1) * cB (cf * Zw)) +
        a * (ycm.szY q * ycm.bgY E (cf * Zw) q * cB Tb) := Nat.add_le_add t1 t2
    _ = _ := by ring

/-! ### The circuit and the width -/

theorem GwGD_length (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage) (n p : ℕ) (Uin : UM n p) :
    (GwGD S₁ S₂ S₃ S₄ n p Uin).length = (WireM.gates1 n p (RS.rCh n p) Uin).length + (S₁.circ n p Uin).length +
      (S₂.circ n p Uin).length + (S₃.circ n p Uin).length + (S₄.circ n p Uin).length + 3 := by
  simp only [GwGD, TStage.gS, TStageY.gS, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem bseD_four (SS : ℕ → TStage) (Y : TStageY) (n p : ℕ) (Uin : UM n p) :
    bseD SS Y n p Uin 4 = WireM.base2 n p (RS.rCh n p) Uin + ((SS 0).circ n p Uin).length +
      ((SS 1).circ n p Uin).length + (Y.circ n p Uin).length + ((SS 3).circ n p Uin).length := rfl

/-- **The serialised circuit** is the first stage's tape, the four stage tapes and the three gates. -/
theorem serial_GwGD (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage) (q : YGen.YP)
    (E : (n p : ℕ) → UM n p → Env) (n p : ℕ) (Uin : UM n p) (v : ℕ) :
    serial v (GwGD S₁ S₂ S₃ S₄ n p Uin) = tape1 true v n p Uin ++
      (tapeJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ true v n p Uin 0 ++
      (tapeJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ true v n p Uin 1 ++
      (tapeJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ true v n p Uin 2 ++
      (tapeJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ true v n p Uin 3 ++
        serial v [Gt.xor (oJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 0)
            (oJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 1),
          Gt.xor (bseD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 4)
            (oJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 2),
          Gt.xor (bseD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 4 + 1)
            (oJD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 3)])))) := by
  simp only [GwGD, serial_append, tape1, tapeJD, tapeOf_true, TStage.gS, TStage.oS, TStage.rel, TStageY.gS,
    TStageY.oS, TStageY.rel, List.length_map, WireM.relAt]
  rw [gates1_tab]
  rfl

theorem width_GwGD (S₁ S₂ : TStage) (S₃ : TStageY) (S₄ : TStage) (q : YGen.YP)
    (E : (n p : ℕ) → UM n p → Env) (n p : ℕ) (Uin : UM n p) :
    EvaluateBit.width (Aw n p) (GwGD S₁ S₂ S₃ S₄ n p Uin).length =
      3 + Nat.clog 2 (bseD (sel4 S₁ S₂ (shadowS S₃ q E) S₄) S₃ n p Uin 4 + 4) := by
  unfold EvaluateBit.width
  rw [GwGD_length, bseD_four]
  congr 2
  show _ = OW.width n p (RS.rCh n p) + (WireM.gates1 n p (RS.rCh n p) Uin).length + _ + _ + _ + _ + 4
  simp only [sel4, Aw]
  omega

end W11z

end IBC

end LinearQuerySynthesis
