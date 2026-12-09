import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.W1vB.Prelim
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV

set_option autoImplicit false

/-!
`stage_holdsV` proves the V block B4 (`StageStmtV`) for every later stage in either mode. The program
`stagePV` is `stageP` with `regPV = regA; regC` in place of `regP = regA; powP; regC` (no register
`2^W`, so no `W < Z`), and `F1bV` step (`step_tripleV`) in place of `F1bStmtT'` step. The proofs
`regPV_spec`, `stage_coreV`, `stage_holdsV` are `regP_spec`, `stage_core`, `stage_holds` with these
changes (the template bound `xpLtV … Z Zb` is a hypothesis of the block; the frame of `F1bV`,
`64 + aL T + 8 (szXP q + 1) < 2^Z`, comes from `c₀ ≤ Z`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12l

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/--  `regP` without the power loop. -/
def regPV (rW rN rB : ℕ) : Prog := .seq (regA rW rB) (regC rN)

/--  **B4V's program**: `stageP` with `regPV`. -/
def stagePV (Pf : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (T j : ℕ) (q : RT.XP) : Prog :=
  .seq clrP (.seq (arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)) (.seq (regPV (Lay.rW j) (Lay.rN j) Lay.rB)
    (.seq constP (.seq (Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)) (outP (Lay.rU j) (Lay.rO j) Lay.rB)))))

theorem regPV_spec {Z W nIn B kr rW rN rB : ℕ} (hZ : 7 ≤ Z) (hWlt : W < 2 ^ Z) (hk : kr + 2 < 2 ^ Z)
    (hN : nIn < 2 ^ Z) (hB : B < 2 ^ Z) (hrW : 16 ≤ rW ∧ rW < 44) (hrN : 16 ≤ rN ∧ rN < 44)
    (hrB : 16 ≤ rB ∧ rB < 44) (s₁ : St) (hsW : s₁.reg rW = W) (hsN : s₁.reg rN = nIn) (hsB : s₁.reg rB = B)
    (hs1 : s₁.reg 1 = kr) :
    Triple (fun s => s = s₁) (regPV rW rN rB)
      (fun _ s' => s'.reg 2 = B ∧ s'.reg 64 = ((kr + 2 : ℕ) : ℤ) ∧ s'.reg 65 = W ∧ s'.reg 66 = kr ∧
        s'.reg 67 = ((kr + 1 : ℕ) : ℤ) ∧ s'.reg 69 = nIn ∧ s'.reg 70 = nIn ∧
        s'.reg 71 = 0 ∧ (∀ r, r ≠ 2 → (r < 64 ∨ 72 ≤ r) → s'.reg r = s₁.reg r) ∧ s'.arr = s₁.arr ∧
        s'.out = s₁.out)
      (16 * cB Z) := by
  rintro s rfl
  have h128 := two_pow_ge_128 hZ
  have hB1 := cB_ge Z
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
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r h2 h64 => ?_, ?_, ?_⟩, ?_⟩
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast; rfl
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₁, ht₂, ht₃, ht₄, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈,
      setReg_reg_of_ne _ _ (by decide), ht₆]
    simp (disch := decide) only [setReg_reg_of_ne, ht₅, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast; rfl
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, setReg_reg_of_ne _ _ (by decide), ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by decide), ht₉, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [ht₁₀, setReg_reg_of_ne _ _ (by omega), ht₉, setReg_reg_of_ne _ _ (by omega), ht₈,
      setReg_reg_of_ne _ _ (by omega), ht₆, setReg_reg_of_ne _ _ (by omega), ht₅,
      setReg_reg_of_ne _ _ (by omega), ht₄, setReg_reg_of_ne _ _ (by omega), ht₃, setReg_reg_of_ne _ _ (by omega),
      ht₂, setReg_reg_of_ne _ _ (by omega), ht₁, setReg_reg_of_ne _ _ h2]
  · rw [ht₁₀, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht₉, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rfl
  · rw [ht₁₀, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht₉, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, ht₈, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rfl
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

/-- **B4V over plain variables.** -/
theorem stage_coreV {Pf : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog} {q : RT.XP} {Kf : ℕ} (hKf : F1bVFor Pf Kf)
    {T j : ℕ} (hj : j < 4) {e : Bool} {Z Zb v B tp W nI uo : ℕ} {prog : List XE} {E : Env} {tab : ℕ → ℕ}
    (hZ7 : 7 ≤ Z) (hW1 : 1 ≤ W) (hZb : Z ≤ Zb) (hfr : 64 + Lay.aL T + 8 * (szXP q + 1) < 2 ^ Z)
    (hLt : xpLtV E Z Zb [] q) (hTab : E.TabOK)
    (heval : q.eval E [] = prog) (hok : XLetsOK prog nI) (huo : uo < nI + prog.length) (hv : v < 2 ^ Z)
    (hbig : 4 * ((xwcirc W nI (xletsProg nI prog)).length + stH W nI prog + B + tp + Lay.aL T + 64) < 2 ^ Z)
    (htab : ∀ t < nI * W, tab t < 2 ^ Z) :
    Triple (fun s => s.reg 0 = v ∧ s.reg 3 = (if e then 1 else 0) ∧ s.reg (Lay.rW j) = W ∧
        s.reg (Lay.rN j) = nI ∧ s.reg (Lay.rU j) = uo ∧ EnvAt s (Lay.gB T (Lay.kT j)) T E ∧
        s.reg Lay.rB = B ∧ s.reg (Lay.bF + 5) = tp ∧ (∀ i, tp ≤ i → s.arr 2 i = 0) ∧
        ∀ t < nI * W, s.arr (Lay.aX j) t = tab t)
      (stagePV Pf T j q)
      (fun s s' => s'.out = s.out ++ tapeOf e v (nI * W) B tab (xwcirc W nI (xletsProg nI prog)) ∧
        s'.reg Lay.rB = (B + (xwcirc W nI (xletsProg nI prog)).length : ℕ) ∧
        s'.reg (Lay.rO j) = (relocS tab (nI * W) B
          ((xwout W nI (xletsProg nI prog) (xletsReg nI prog uo)).headD 0) : ℕ) ∧
        s'.reg (Lay.bF + 5) = (nI + prog.length : ℕ) ∧
        (∀ i, nI + prog.length ≤ i → s'.arr 2 i = 0) ∧
        Keep T (fun r => r = Lay.rB ∨ r = Lay.rO j) (fun A => A = 0 ∨ A = 1 ∨ A = 2) s s')
      (stepsCostMV W (nI * W) (nI * W + 1) ((Kf + 60) * (v + cB Z)) Z ((Kf + 60) * cB Zb) [(q, E, 0)]
          (initS W nI) +
        (Kf + 60) * (tp + (xwcirc W nI (xletsProg nI prog)).length + stH W nI prog + 1) * (v + cB Z)) := by
  intro s ⟨h0, h3, hrW, hrN, hrU, hEnv, hrB, htp, h2z, hX⟩
  have h128 := two_pow_ge_128 hZ7
  -- the stage's compilation from the initial state
  obtain ⟨c, hc⟩ : ∃ c, c = cmpX W (nI * W) (nI * W + 1) prog (nI * W + 2) (inWords W) id nI nI := ⟨_, rfl⟩
  have hcirc : xwcirc W nI (xletsProg nI prog) = Gt.const 0 :: Gt.const 1 :: c.1.1 := by
    rw [xwcirc_cmpX, hc]
  have hsz : stH W nI prog = (nI + c.2.1.length + prog.length + 1) * (W + 1) := by rw [hc]; rfl
  have hge : nI + prog.length ≤ stH W nI prog := by
    rw [hsz]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hS1 : nI * W ≤ stH W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS2 : (nI + c.2.1.length + 1) * (W + 1) ≤ stH W nI prog := by
    rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS3 : (nI + c.2.1.length) * W ≤ stH W nI prog := by rw [hsz]; exact Nat.mul_le_mul (by omega) (by omega)
  have hS4 : W + 1 ≤ stH W nI prog := by rw [hsz]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hS5 : c.2.1.length * (W + 1) ≤ stH W nI prog := by rw [hsz]; exact Nat.mul_le_mul_right _ (by omega)
  have hS6 : nI + c.2.1.length + 1 ≤ stH W nI prog :=
    le_trans (Nat.le_mul_of_pos_right _ (by omega)) hS2
  rw [hcirc] at hbig ⊢
  simp only [List.length_cons] at hbig
  have hstepv : (stepV E 0 q W (nI * W) (nI * W + 1) (initS W nI).1 (initS W nI).2.1
      (initS W nI).2.2.1 (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).val = c := by
    rw [stepV_val', map_xshift_zero, heval, hc]; rfl
  have hxs : Step.xs (q, E, 0) = prog := by simp only [Step.xs, map_xshift_zero, heval]
  have hfold : foldS W (nI * W) (nI * W + 1) [(q, E, 0)] (initS W nI) =
      (c.1.1, (nI * W + 2 + c.1.1.length, c.1.2, c.2.2, nI + prog.length, nI + c.2.1.length)) := by
    rw [foldS_one, hxs, hc]; rfl
  have hWlt : W < 2 ^ Z := by omega
  have hrWr : 16 ≤ Lay.rW j ∧ Lay.rW j < 44 := by unfold Lay.rW; omega
  have hrNr : 16 ≤ Lay.rN j ∧ Lay.rN j < 44 := by unfold Lay.rN; omega
  have hrUr : 16 ≤ Lay.rU j ∧ Lay.rU j < 44 := by unfold Lay.rU; omega
  have hrOr : 16 ≤ Lay.rO j ∧ Lay.rO j < 44 := by unfold Lay.rO; omega
  have hrBr : 16 ≤ Lay.rB ∧ Lay.rB < 44 := by unfold Lay.rB; omega
  have hOB : Lay.rO j ≠ Lay.rB := by unfold Lay.rO Lay.rB; omega
  have hgT : 8 ≤ Lay.gB T (Lay.kT j) := by unfold Lay.gB; omega
  have hga : Lay.gB T (Lay.kT j) + 2 + 2 * T ≤ Lay.aL T := by
    unfold Lay.gB Lay.kT Lay.aL Lay.gB
    have : (3 + 3 * j) * (2 + 2 * T) ≤ 12 * (2 + 2 * T) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- 1. clear array 2
  obtain ⟨⟨a1z, a1A, a1r, a1o⟩, k1⟩ := clrP_spec (Z := Z) (tp := tp) hZ7 (by omega) s htp h2z s rfl
  set s1 := (clrP.run s).val with hs1
  -- 2. the input rows and the table
  obtain ⟨⟨a2r1, a2a1, a2a0, a2A, a2r, a2o⟩, k2⟩ := arrP_spec (Z := Z) (W := W) (nIn := nI) (X := Lay.aX j)
    (rW := Lay.rW j) (rN := Lay.rN j) (tab := tab) hZ7 (by unfold Lay.aX; omega) (by unfold Lay.aX; omega)
    (by unfold Lay.aX; omega) (by omega) (by omega) (by omega) hWlt (by omega) htab s1
    (by rw [a1r _ (by omega) (by omega)]; exact hrW) (by rw [a1r _ (by omega) (by omega)]; exact hrN)
    (fun t ht => by rw [a1A _ (by unfold Lay.aX; omega)]; exact hX t ht) s1 rfl
  set s2 := ((arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)).run s1).val with hs2
  -- 3. the compile registers
  have e2 : ∀ r, r ≠ 1 → r ≠ 8 → r ≠ 9 → s2.reg r = s.reg r := fun r h1 h8 h9 => by
    rw [a2r r h1 h8, a1r r h8 h9]
  obtain ⟨⟨b2, b64, b65, b66, b67, b69, b70, b71, br, ba, bo⟩, k3⟩ := regPV_spec (Z := Z) (W := W)
    (nIn := nI) (B := B) (kr := nI * W) (rW := Lay.rW j) (rN := Lay.rN j) (rB := Lay.rB) hZ7 hWlt (by omega)
    (by omega) (by omega) hrWr hrNr hrBr s2 (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrW)
    (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrN)
    (by rw [e2 _ (by omega) (by omega) (by omega)]; exact hrB) a2r1 s2 rfl
  set s3 := ((regPV (Lay.rW j) (Lay.rN j) Lay.rB).run s2).val with hs3
  have e3 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s3.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [br r h2 (Or.inl h64), e2 r h1 h8 h9]
  -- 4. the two constants
  obtain ⟨⟨c4o, c4r, c4a⟩, k4⟩ := constP_spec (Z := Z) (v := v) (kr := nI * W) (B := B) (tab := tab) e hZ7 hv s3
    (by rw [e3 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0)
    (by rw [e3 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3) s3 rfl
  set s4 := (constP.run s3).val with hs4
  have e4 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s4.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [c4r, e3 r h1 h2 h8 h9 h64]
  have e4A : ∀ A, A ≠ 0 → A ≠ 1 → A ≠ 2 → s4.arr A = s.arr A := fun A h0' h1 h2 => by
    rw [c4a, ba, a2A A h0' h1, a1A A h2]
  -- 5. the step
  have hECtx : ECtx Z s4 v (nI * W) B tab e := by
    refine ⟨by rw [e4 0 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h0,
      by rw [c4r, br 1 (by decide) (Or.inl (by decide))]; exact a2r1, by rw [c4r]; exact b2,
      by rw [e4 3 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h3,
      fun t ht => ⟨by rw [c4a, ba]; exact a2a0 t ht, htab t ht⟩, hv, by omega, by omega⟩
  have hEnv4 : EnvAt s4 (Lay.gB T (Lay.kT j)) T E :=
    EnvAt_congr (fun A hA => e4A A (by omega) (by omega) (by omega)) hEnv
  have hEnc4 : EncV 64 W (nI * W) (nI * W + 1) (initS W nI) s4 := by
    refine ⟨by rw [c4r]; exact b64, by rw [c4r]; exact b65, by rw [c4r]; exact b66, by rw [c4r]; exact b67,
      by rw [c4r]; exact b69, by rw [c4r]; exact b70, ?_, ?_⟩
    · intro i hi
      refine ⟨by simp [initS, inWords], fun jj hjj => ?_⟩
      have hjW : jj < W := by simpa [initS, inWords] using hjj
      have hlt : i * W + jj < nI * W := by
        have : (i + 1) * W ≤ nI * W := Nat.mul_le_mul_right _ (by simpa [initS] using hi)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      rw [c4a, ba, a2a1 _ hlt]
      simp only [initS, inWords]
      rw [List.getD_eq_getElem _ _ (by simpa using hjW), List.getElem_range']
      simp
    · intro i
      rw [c4a, ba, a2A 2 (by decide) (by decide), a1z i]
      simp [initS]
  have h71 : s4.reg (64 + 7) = (0 : ℕ) := by rw [c4r]; exact b71
  have hk : (initS W nI).1 + ((stepV E 0 q W (nI * W) (nI * W + 1) (initS W nI).1 (initS W nI).2.1
      (initS W nI).2.2.1 (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).val.1.1.length +
      ((initS W nI).2.2.2.2 + (stepV E 0 q W (nI * W) (nI * W + 1) (initS W nI).1 (initS W nI).2.1
        (initS W nI).2.2.1 (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).val.2.1.length + 2) * (W + 1)) < 2 ^ Z := by
    rw [hstepv]
    show nI * W + 2 + (c.1.1.length + (nI + c.2.1.length + 2) * (W + 1)) < 2 ^ Z
    have : (nI + c.2.1.length + 2) * (W + 1) = (nI + c.2.1.length + 1) * (W + 1) + (W + 1) := by ring
    omega
  have hok' : XLetsOK ((q.eval E []).map (XE.shift 0)) nI := by rw [map_xshift_zero, heval]; exact hok
  have ht' : nI + (q.eval E []).length < 2 ^ Z := by rw [heval]; omega
  obtain ⟨⟨d5enc, d5out, d5r, d5A, -⟩, k5⟩ := step_tripleV hKf (q := q) (g := Lay.gB T (Lay.kT j)) (T := T)
    (b := 64) (a := Lay.aL T) (Z := Z) (Zb := Zb) (v := v) (sh := 0) (W := W) (z0 := nI * W) (z1 := nI * W + 1)
    (E := E) (σ := initS W nI) le_rfl hga (by omega) hW1 hZb hfr (Nat.two_pow_pos Z) hLt hTab hok' id_lt ht'
    (by show nI * W < nI * W + 2; omega) (by show nI * W + 1 < nI * W + 2; omega) inWords_lt hk e (nI * W) B tab
    s4 ⟨hECtx, hEnv4, hEnc4, h71⟩
  rw [hfold] at d5enc d5out
  dsimp only [EncV] at d5enc d5out
  rw [hstepv] at k5
  set s5 := ((Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)).run s4).val with hs5
  obtain ⟨e64, e65, -, -, e69, -, eRows, eArr2⟩ := d5enc
  have e5 : ∀ r, r ≠ 1 → r ≠ 2 → r ≠ 8 → r ≠ 9 → r < 64 → s5.reg r = s.reg r := fun r h1 h2 h8 h9 h64 => by
    rw [d5r r h64, e4 r h1 h2 h8 h9 h64]
  -- 6. the output wire and the base
  have hvu : c.2.2 uo < nI + c.2.1.length := by rw [hc]; exact vm_lt_of_prefix hok uo huo
  have hrows := cmpX_rows_below hW1 hok
  rw [← hc] at hrows
  obtain ⟨hlen, hword⟩ := eRows (c.2.2 uo) hvu
  have hne : c.1.2 (c.2.2 uo) ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  have hmem := getD_zero_mem hne
  have hxk : (c.1.2 (c.2.2 uo)).getD 0 0 < nI * W + 2 + c.1.1.length := hrows _ hvu _ hmem
  have hvW : c.2.2 uo * W ≤ stH W nI prog := le_trans (Nat.mul_le_mul_right W (by omega)) hS3
  have h1a : s5.arr 1 (c.2.2 uo * W) = ((c.1.2 (c.2.2 uo)).getD 0 0 : ℤ) := by
    have := hword 0 (by omega); rwa [Nat.add_zero] at this
  obtain ⟨⟨f6O, f6B, f6r, f6a, f6o⟩, k6⟩ := outP_spec (Z := Z) (uo := uo) (vu := c.2.2 uo) (W := W)
    (x := (c.1.2 (c.2.2 uo)).getD 0 0) (kr := nI * W) (B := B) (kf := nI * W + 2 + c.1.1.length) (tab := tab)
    (rU := Lay.rU j) (rO := Lay.rO j) (rB := Lay.rB) hZ7 (by omega) (by omega) (by omega) hWlt hxk (by omega)
    (by omega) (htab _) hrUr hrOr hrBr hOB s5
    (by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrU) (eArr2 uo) e65 h1a
    (by rw [d5r 1 (by decide)]; exact hECtx.2.1) (by rw [d5r 2 (by decide)]; exact hECtx.2.2.1)
    (fun hx => by rw [d5A 0 (by unfold Lay.aL Lay.gB; omega) (by decide) (by decide), c4a, ba]; exact a2a0 _ hx)
    e64 (by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hrB) s5 rfl
  set s6 := ((outP (Lay.rU j) (Lay.rO j) Lay.rB).run s5).val with hs6
  -- the run of the whole program
  have hrun : (stagePV Pf T j q).run s = ⟨s6, (clrP.run s).cost +
      (((arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)).run s1).cost + (((regPV (Lay.rW j) (Lay.rN j) Lay.rB).run s2).cost +
        ((constP.run s3).cost + (((Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)).run s4).cost +
          ((outP (Lay.rU j) (Lay.rO j) Lay.rB).run s5).cost))))⟩ := rfl
  rw [hrun]
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun r hr hnot => ?_, fun A hA hnot => ?_⟩, ?_⟩
  · rw [f6o, d5out, c4o, bo, a2o, a1o, List.append_assoc, ← _root_.LinearQuerySynthesis.IBC.W1v.tapeOf_append]
    rfl
  · rw [f6B]; congr 1; simp only [List.length_cons]; omega
  · rw [f6O, xwout_cmpX, ← hc, getD_zero_headD]
  · show s6.reg 69 = _
    rw [f6r 69 (by unfold Lay.rO; omega) (by unfold Lay.rB; omega) (Or.inr (by decide))]
    exact e69
  · rw [f6a, eArr2 i]
    have : c.2.2 i = i := by rw [hc]; exact xletsComp_env_out prog id nI nI i (Or.inr hi)
    rw [this]; simp
  · simp only [Lay.rB, Lay.rO] at hnot
    have hr' : r < 10 ∨ (16 ≤ r ∧ r < 44) := by omega
    rw [f6r r (by unfold Lay.rO; omega) (by unfold Lay.rB; omega) (by omega)]
    exact e5 r (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [f6a, d5A A hA (by omega) (by omega)]
    exact e4A A (by omega) (by omega) (by omega)
  · simp only [stepsCostMV, List.length_cons, add_zero]
    have k3' : ((regPV (Lay.rW j) (Lay.rN j) Lay.rB).run s2).cost ≤ (16 + 3 * W) * cB Z :=
      le_trans k3 (Nat.mul_le_mul_right _ (by omega))
    have e2 : Kf * (szXP q * xpBg E Z [] q * cB Zb) ≤ (Kf + 60) * (szXP q * xpBg E Z [] q * cB Zb) :=
      Nat.mul_le_mul_right _ (by omega)
    have k5' : ((Pf (Lay.gB T (Lay.kT j)) T q 64 (Lay.aL T)).run s4).cost ≤
        ((stepV E 0 q W (nI * W) (nI * W + 1) (initS W nI).1 (initS W nI).2.1 (initS W nI).2.2.1
          (initS W nI).2.2.2.1 (initS W nI).2.2.2.2).cost + Kf * (szXP q * xpBg E Z [] q * cB Zb)) +
          Kf * (szXP q * (RT.XP.ob E [] q + 1) + c.1.1.length + (c.2.1.length + 1) * (W + 1)) * (v + cB Z) := by
      have e3 : Kf * szXP q * xpBg E Z [] q * cB Zb = Kf * (szXP q * xpBg E Z [] q * cB Zb) := by ring
      rw [e3] at k5; omega
    refine le_trans (stage_cost_arith k1 k2 k3' k4 k5' k6 (C := c.1.1.length + 2) rfl hS1 (by omega) hS5) ?_
    linarith [e2]

/-- **B4V**: every later stage, in either mode. -/
theorem stage_holdsV : ∀ Bd T SS Ds Dc, HypsV Bd T SS Ds Dc → ∀ e, ∀ j < 4, StageStmtV T SS Ds e j := by
  intro Bd T SS Ds Dc ⟨hc, hs⟩ e j hj
  obtain ⟨Pf, Kf, hKf⟩ := F1bV_iff.1 hc.f1b
  have hS := hs j hj
  obtain ⟨cE, hcE⟩ := hS.okE
  refine ⟨stagePV Pf T j (Ds j).q, Kf + 60, 64 + Lay.aL T + 8 * (szXP (Ds j).q + 1) + 7, ?_⟩
  intro n p Uin hA Z Zb v B tp tab hZ hZb hv hbig htab hLt
  have hW1 := hS.W n p Uin hA.admW
  obtain ⟨-, hTab, -⟩ := hcE n p Uin hA.admW
  have hZ7 : 7 ≤ Z := by omega
  have hfr : 64 + Lay.aL T + 8 * (szXP (Ds j).q + 1) < 2 ^ Z :=
    lt_of_lt_of_le (by omega) (le_of_lt Nat.lt_two_pow_self)
  have hcore := stage_coreV hKf hj (e := e) (B := B) (tp := tp) (uo := (SS j).uo n p Uin) (tab := tab) hZ7 hW1
    hZb hfr hLt hTab (hS.eval n p Uin hA.admW) (hS.ok n p Uin hA.admW) (hS.uoLt n p Uin hA.admW) hv hbig htab
  refine Triple.weaken hcore ?_ (fun _ _ _ h => h) le_rfl
  rintro s ⟨h0, h3, hB, hrB, htp, h2, hX⟩
  obtain ⟨-, -, -, hst, -, -, henv⟩ := hB
  exact ⟨h0, h3, (hst j hj).1, (hst j hj).2.1, (hst j hj).2.2, (henv j hj).1, hrB, htp, h2, hX⟩

end W12l

end IBC

end LinearQuerySynthesis

