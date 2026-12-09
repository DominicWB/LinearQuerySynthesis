import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB4
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.YLemQ
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fill
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB

set_option autoImplicit false

/-!
# Register setup and stage-cost helpers for a Boolean-block stage (`regPV_spec`, `stage_cost_arithY`)

Supplies the register-initialization routine `regPV` / `regPV_spec` (omitting the `2^W` doubling loop,
with width condition `W < 2^Z` alongside `7 ≤ Z`, bounds on `kr + 2`, `nIn`, and `B`, register indices
in `[16, 44)`, and specified initial register values, at cost `16 cB Z`), stage-size helper `szYS`,
cost bound `stage_cost_arithY`,
and `gB_kT_le` consumed by the stage-emission theorem `stage_coreVS2H` in `NewDH/Core.lean` and
`stageVYH_holds` in `NewDH/Stage.lean`.

Summary of the stage helpers:

* `regPV_spec`: initializes the register frame without computing `2^W`;
* `stage_cost_arithY`, `gB_kT_le`: arithmetic bounds combining the model traffic and gate-emission cost.

The full stage-emission specification is proved by `stage_coreVS2H` (`NewDH/Core.lean:55-62`):
it emits `tapeOf e v (nI * W) B tab (ywcirc W nI (yletsProg nI prog))`, advances `Lay.rB` from `B` by
that circuit's length, places the relocated output wire in `rO j`, leaves `t = nI + |prog|` in
`bF + 5` with array `2` zero from `t` onward, and preserves the frame within cost
`(Kf + 60)(tp + |circ| + sz + 1)(v + cB Z) + Kf szY (obY + 1)(v + cB Z) + Kf szY bgY cB Zb`.
The output wire bound uses `yrows_below` with the row-length invariant `hlenR` extracted from the `Rows` postcondition of `stage_coreVS2H` / `F1bVYwH` (`NewDH/Core.lean:163-168`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11q

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Refined.YC W1k D11G

/-! ### The compile registers without `2^W` -/

/--  **The compile registers of a stage, without `2^W`**: `regP` without the doubling loop. -/
def regPV (rW rN rB : ℕ) : Prog := .seq (regA rW rB) (regC rN)

theorem regPV_spec {Z W nIn B kr rW rN rB : ℕ} (hZ : 7 ≤ Z) (hW : W < 2 ^ Z) (hk : kr + 2 < 2 ^ Z)
    (hN : nIn < 2 ^ Z) (hB : B < 2 ^ Z) (hrW : 16 ≤ rW ∧ rW < 44) (hrN : 16 ≤ rN ∧ rN < 44)
    (hrB : 16 ≤ rB ∧ rB < 44) (s₁ : St) (hsW : s₁.reg rW = W) (hsN : s₁.reg rN = nIn) (hsB : s₁.reg rB = B)
    (hs1 : s₁.reg 1 = kr) :
    Triple (fun s => s = s₁) (regPV rW rN rB)
      (fun _ s' => s'.reg 2 = B ∧ s'.reg 64 = ((kr + 2 : ℕ) : ℤ) ∧ s'.reg 65 = W ∧ s'.reg 66 = kr ∧
        s'.reg 67 = ((kr + 1 : ℕ) : ℤ) ∧ s'.reg 69 = nIn ∧ s'.reg 70 = nIn ∧
        (∀ r, r ≠ 2 → (r < 64 ∨ 72 ≤ r) → s'.reg r = s₁.reg r) ∧ s'.arr = s₁.arr ∧ s'.out = s₁.out)
      (16 * cB Z) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
  have hWlt : W < 2 ^ Z := hW
  have i1 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have i2 : (2 : ℤ).natAbs.size + 1 = 3 := by decide
  have i0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  -- the six register moves
  set t₁ := s.setReg 2 (B : ℤ) with ht₁
  set t₂ := t₁.setReg 64 ((kr : ℤ) + 2) with ht₂
  set t₃ := t₂.setReg 65 (W : ℤ) with ht₃
  set t₄ := t₃.setReg 66 (kr : ℤ) with ht₄
  set t₅ := t₄.setReg 67 ((kr : ℤ) + 1) with ht₅
  set t₆ := t₅.setReg 68 1 with ht₆
  have q1 : t₁.reg 1 = kr := by rw [ht₁, setReg_reg_of_ne _ _ (by decide), hs1]
  have q2 : t₂.reg 1 = kr := by rw [ht₂, setReg_reg_of_ne _ _ (by decide), q1]
  have q3 : t₃.reg 1 = kr := by rw [ht₃, setReg_reg_of_ne _ _ (by decide), q2]
  have q4 : t₄.reg 1 = kr := by rw [ht₄, setReg_reg_of_ne _ _ (by decide), q3]
  have w2 : t₂.reg rW = W := by
    rw [ht₂, setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ (by omega), hsW]
  have r1 : (Prog.ins (.mov (.reg 2) (.reg rB))).run s = ⟨t₁, acc rB B + acc 2 B⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hsB, ht₁]
  have r2 : (Prog.ins (.op .add (.reg 64) (.reg 1) (.imm 2))).run t₁ =
      ⟨t₂, acc 1 kr + ((2 : ℤ).natAbs.size + 1) + cI kr 2 + acc 64 ((kr : ℤ) + 2)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, q1, ht₂]
  have r3 : (Prog.ins (.mov (.reg 65) (.reg rW))).run t₂ = ⟨t₃, acc rW W + acc 65 W⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, w2, ht₃]
  have r4 : (Prog.ins (.mov (.reg 66) (.reg 1))).run t₃ = ⟨t₄, acc 1 kr + acc 66 kr⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, q3, ht₄]
  have r5 : (Prog.ins (.op .add (.reg 67) (.reg 1) (.imm 1))).run t₄ =
      ⟨t₅, acc 1 kr + ((1 : ℤ).natAbs.size + 1) + cI kr 1 + acc 67 ((kr : ℤ) + 1)⟩ := by
    rw [run_opR]; simp only [Arg.val, Arg.cost, Op.app, q4, ht₅]
  have r6 : (Prog.ins (.mov (.reg 68) (.imm 1))).run t₅ = ⟨t₆, ((1 : ℤ).natAbs.size + 1) + acc 68 1⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, ht₆]
  have eA : (regA rW rB).run s = ⟨t₆, _⟩ := run_seq_eq r1 (run_seq_eq r2 (run_seq_eq r3 (run_seq_eq r4 (run_seq_eq r5 r6))))
  -- the last three moves
  have hN7 : t₆.reg rN = nIn := by
    rw [ht₆, setReg_reg_of_ne _ _ (by omega), ht₅, setReg_reg_of_ne _ _ (by omega), ht₄,
      setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega), ht₂, setReg_reg_of_ne _ _ (by omega),
      ht₁, setReg_reg_of_ne _ _ (by omega), hsN]
  set t₈ := t₆.setReg 69 (nIn : ℤ) with ht₈
  set t₉ := t₈.setReg 70 (nIn : ℤ) with ht₉
  set t₁₀ := t₉.setReg 71 0 with ht₁₀
  have hN8 : t₈.reg rN = nIn := by rw [ht₈, setReg_reg_of_ne _ _ (by omega), hN7]
  have u1 : (Prog.ins (.mov (.reg 69) (.reg rN))).run t₆ = ⟨t₈, acc rN nIn + acc 69 nIn⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hN7, ht₈]
  have u2 : (Prog.ins (.mov (.reg 70) (.reg rN))).run t₈ = ⟨t₉, acc rN nIn + acc 70 nIn⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, hN8, ht₉]
  have u3 : (Prog.ins (.mov (.reg 71) (.imm 0))).run t₉ = ⟨t₁₀, ((0 : ℤ).natAbs.size + 1) + acc 71 0⟩ := by
    rw [run_movR]; simp only [Arg.val, Arg.cost, ht₁₀]
  have eC : (regC rN).run t₆ = ⟨t₁₀, _⟩ := run_seq_eq u1 (run_seq_eq u2 u3)
  have eAll : (regPV rW rN rB).run s = ⟨t₁₀, _⟩ := run_seq_eq eA eC
  rw [eAll]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r h2 h64 => ?_, ?_, ?_⟩, ?_⟩
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, setReg_reg_self]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, setReg_reg_self]; push_cast; rfl
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, setReg_reg_self]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, setReg_reg_self]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₅, setReg_reg_self]; push_cast; rfl
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈, setReg_reg_self]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_self]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by omega), ht₉, setReg_reg_of_ne _ _ (by omega), ht₈,
      setReg_reg_of_ne _ _ (by omega), ht₆, setReg_reg_of_ne _ _ (by omega), ht₅,
      setReg_reg_of_ne _ _ (by omega), ht₄, setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega),
      ht₂, setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ h2]
  · rw [ht₁₀, setReg_arr, ht₉, setReg_arr, ht₈, setReg_arr]; rfl
  · rw [ht₁₀, setReg_out, ht₉, setReg_out, ht₈, setReg_out]; rfl
  · -- the cost
    have b1 : acc rB (B : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b2 : acc 2 (B : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b3 : acc 1 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b4 : cI (kr : ℤ) 2 ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b5 : acc 64 ((kr : ℤ) + 2) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    have b6 : acc rW (W : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b7 : acc 65 (W : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b8 : acc 66 (kr : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b9 : cI (kr : ℤ) 1 ≤ cB Z := cI_le_cB (by simp; omega) (by simp; omega)
    have b10 : acc 67 ((kr : ℤ) + 1) ≤ 2 * Z + 1 := acc_le' (by omega) (by omega)
    have b11 : acc 68 (1 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b12 : acc rN (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b13 : acc 69 (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b14 : acc 70 (nIn : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
    have b15 : acc 71 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
    omega

/-! ### The stage -/

/-- The size term of a stage with blocks over plain variables (`TStageY.sz`). -/
noncomputable def szYS (W nI : ℕ) (prog : List YE) : ℕ :=
  (nI + (yletsProg nI prog).length + prog.length + 1) * (W + 1)


/-- The arithmetic of the stage's cost. -/
theorem stage_cost_arithY {k1 k2 k3 k4 k5 k6 Kf v cb tp kr W G L S C A Bg : ℕ}
    (h1 : k1 ≤ 3 * cb + tp * (6 * cb)) (h2 : k2 ≤ 6 * cb + kr * (12 * cb)) (h3 : k3 ≤ 16 * cb)
    (h4 : k4 ≤ 4 * v + 2 * cb) (h5 : k5 ≤ Kf * (A + G + (L + 1) * (W + 1)) * (v + cb) + Bg)
    (h6 : k6 ≤ 30 * cb) (hC : G + 2 = C) (hkr : kr ≤ S) (hL : (L + 1) * (W + 1) ≤ S) :
    k1 + (k2 + (k3 + (k4 + (k5 + k6)))) ≤
      (Kf + 60) * (tp + C + S + 1) * (v + cb) + Kf * A * (v + cb) + Bg := by
  have p1 : Kf * ((L + 1) * (W + 1)) * (v + cb) ≤ Kf * S * (v + cb) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL)
  have p2 : Kf * G * (v + cb) ≤ Kf * C * (v + cb) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have p4 : kr * cb ≤ S * (v + cb) :=
    le_trans (Nat.mul_le_mul_right cb hkr) (Nat.mul_le_mul_left S (by omega))
  have p3 : tp * cb ≤ tp * (v + cb) := Nat.mul_le_mul_left tp (by omega)
  have e5 : Kf * (A + G + (L + 1) * (W + 1)) * (v + cb) =
      Kf * A * (v + cb) + Kf * G * (v + cb) + Kf * ((L + 1) * (W + 1)) * (v + cb) := by ring
  have eT : (Kf + 60) * (tp + C + S + 1) * (v + cb) = Kf * tp * (v + cb) + Kf * C * (v + cb) +
      Kf * S * (v + cb) + Kf * (v + cb) + 60 * (tp * (v + cb)) + 60 * C * (v + cb) + 60 * (S * (v + cb)) +
      60 * (v + cb) := by ring
  have e1 : tp * (6 * cb) = 6 * (tp * cb) := by ring
  have e2 : kr * (12 * cb) = 12 * (kr * cb) := by ring
  rw [e5] at h5
  rw [eT]
  rw [e1] at h1
  rw [e2] at h2
  have q1 : 0 ≤ Kf * tp * (v + cb) := Nat.zero_le _
  have q2 : 0 ≤ 60 * C * (v + cb) := Nat.zero_le _
  have q3 : 0 ≤ Kf * (v + cb) := Nat.zero_le _
  omega

/-- `Lay.gB T (Lay.kT j)` leaves room for its template block below `aL T`. -/
theorem gB_kT_le {T j : ℕ} (hj : j < 4) : Lay.gB T (Lay.kT j) + 2 + 2 * T ≤ Lay.aL T := by
  unfold Lay.gB Lay.kT Lay.aL Lay.gB
  have : (3 + 3 * j) * (2 + 2 * T) ≤ 12 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
  omega


end W11q

end IBC

end LinearQuerySynthesis
