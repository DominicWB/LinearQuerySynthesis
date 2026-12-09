import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Reloc
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

set_option autoImplicit false

/-!
**The program** (both passes run the same body; register `3` is the mode, `0` count, `1` emit):

1. generate the environments that read `U_in` (`envAdW`) and the fixed environments into their array
 blocks (`EnvGenZB`/`EnvGenZAB`), while array `0` still holds the input cells;
2. *count pass*: the five stages in count mode (`tapeOf false … = []`); the gate counter of each stage ends
 at `n_in W + |stage|` (`gates1_length`, `stage_length`), so `G = |Gw|` (`Gw_length`) and the field width
 `v = EvaluateBit.width (Aw n p) G = 3 + clog₂ (Aw + G + 1)` follow, and the bases
 `base2 = Aw + |gates1|`, `bC`, `bR`, `bQ`, `bX` (`bases`);
3. *emit pass*: the five stages in emit mode with the tables of `Reloc.lean` (`tab1`; `tabW` of the final
 state of the first stage for the four later stages, `srcW_fold`), then the three exclusive-or gates;
 the tape is `serial v (Gw n p U_in)` (`serial_Gw`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin

/-! ### The count pass: lengths and bases from the final gate counters -/

/-- **The first stage's gate count from its final gate counter.** -/
theorem gates1_length (n p r : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (WireM.gates1 n p r Uin).length + WireP.nIn n p r * PrmB.Wh n p = (fin1 n p r Uin).1 := by
  have h := congrArg List.length (wordCirc_steps n p r Uin)
  have e : WireM.gates1 n p r Uin = (WireM.wordCirc n p r Uin).map
      (Gt.reloc (relocW (PrmB.Wh n p) (WireP.nIn n p r * PrmB.Wh n p) (WireP.nIn n p r))) := rfl
  unfold fin1
  rw [foldS_eq] at h ⊢
  rw [e, List.length_map, h]
  simp only [List.length_cons]
  omega

/-- **A one-step stage's gate count from its final gate counter.** -/
theorem stage_length (W nIn : ℕ) (q : RT.XP) (E : Env) :
    (xwcirc W nIn (xletsProg nIn (q.eval E []))).length + nIn * W =
      (foldS W (nIn * W) (nIn * W + 1) [(q, E, 0)] (nIn * W + 2, inWords W, id, nIn, nIn)).2.1 := by
  rw [stage_steps, foldS_eq]
  simp only [List.length_cons]
  omega

/-- **The gate count of the wire oracle**: the five stages and the three exclusive-or gates. -/
theorem Gw_length (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    (Gw n p Uin).length = (WireM.gates1 n p (RS.rCh n p) Uin).length + (WireT.circT n p (RS.rCh n p)).length +
      (WireC.circC n p (RS.rCh n p)).length + (WireR.circR n p (RS.rCh n p)).length +
      (WireQ.circQ n p).length + 3 := by
  simp only [Gw, WireM.oracleCircW, WireM.gT, WireM.gC, WireM.gR, WireM.gQ, WireM.gX, List.length_append,
    List.length_map, List.length_cons, List.length_nil]
  omega

/-- **The bases of the emit pass** from the stage lengths (count pass). -/
theorem bases (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    WireM.base2 n p (RS.rCh n p) Uin = Aw n p + (WireM.gates1 n p (RS.rCh n p) Uin).length ∧
    WireM.bC n p (RS.rCh n p) Uin = WireM.base2 n p (RS.rCh n p) Uin + (WireT.circT n p (RS.rCh n p)).length ∧
    WireM.bR n p (RS.rCh n p) Uin = WireM.bC n p (RS.rCh n p) Uin + (WireC.circC n p (RS.rCh n p)).length ∧
    WireM.bQ n p (RS.rCh n p) Uin = WireM.bR n p (RS.rCh n p) Uin + (WireR.circR n p (RS.rCh n p)).length ∧
    WireM.bX n p (RS.rCh n p) Uin = WireM.bQ n p (RS.rCh n p) Uin + (WireQ.circQ n p).length := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [WireM.bC, WireM.gT, List.length_map]
  · simp only [WireM.bR, WireM.gC, List.length_map]
  · simp only [WireM.bQ, WireM.gR, List.length_map]
  · simp only [WireM.bX, WireM.gQ, List.length_map]

/-- The field width of the emit pass. -/
theorem width_eq (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) :
    EvaluateBit.width (Aw n p) (Gw n p Uin).length = 3 + Nat.clog 2 (Aw n p + (Gw n p Uin).length + 1) := rfl

/-! ### The initial compile state of a stage: the side conditions of `F1bStmtT'` -/

/-- The input rows hold wires below the first compiled gate. -/
theorem inWords_lt {W nIn : ℕ} : ∀ l < nIn, ∀ x ∈ inWords W l, x < nIn * W + 2 := by
  intro l hl x hx
  simp only [inWords, List.mem_range'] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  have : (l + 1) * W ≤ nIn * W := Nat.mul_le_mul_right W hl
  rw [Nat.add_mul, one_mul] at this
  omega

/-- The identity map sends every input variable to an input row. -/
theorem id_lt {nIn : ℕ} : ∀ u < nIn, (id u : ℕ) < nIn := fun _ h => h


/-! ### A1 as an instance of the generic composition (`GenAB.lean`) -/

/-- The terminal stage of `WireM.oracleCircW`. -/
def ST : TStage :=
  ⟨fun n p _ => WireT.progT n p (RS.rCh n p), fun n p _ => WireT.src1 n p (RS.rCh n p),
    fun n p _ => WireT.WT n p (RS.rCh n p), fun n p _ => WireT.nT n p (RS.rCh n p),
    fun n p _ => WireT.outT n p (RS.rCh n p)⟩

/-- The column stage of `WireM.oracleCircW`. -/
def SC : TStage :=
  ⟨fun n p _ => WireC.progC n p (RS.rCh n p), fun n p _ => WireC.srcC n p (RS.rCh n p),
    fun n p _ => WireC.WW n p (RS.rCh n p), fun n p _ => WireC.nC n p (RS.rCh n p),
    fun n p _ => WireC.outC n p (RS.rCh n p)⟩

/-- The row stage of `WireM.oracleCircW`. -/
def SR : TStage :=
  ⟨fun n p _ => WireR.progR n p (RS.rCh n p), fun n p _ => WireR.srcR n p (RS.rCh n p),
    fun n p _ => WireR.WWr n p (RS.rCh n p), fun n p _ => WireR.nIn n p (RS.rCh n p),
    fun n p _ => WireR.outR n p (RS.rCh n p)⟩

/-- The permutation stage of `WireM.oracleCircW`. -/
def SQ : TStage :=
  ⟨fun n p _ => WireQ.progQ n p, fun n p _ => WireQ.srcQ n p (RS.rCh n p), fun n p _ => WireQ.Wq n p,
    fun n p _ => WireQ.nInq n p, fun n p _ => WireQ.outq n p⟩

/-- **`Gw` is the generic circuit of the four stages of `WireM.oracleCircW`.** -/
theorem Gw_eq (n p : ℕ) (Uin : UM n p) : Gw n p Uin = GwG ST SC SR SQ n p Uin := rfl

/-- **`Hw` is the generic size of the four stages.** -/
theorem Hw_eq (n p : ℕ) (Uin : UM n p) : Hw n p Uin = HwG ST SC SR SQ n p Uin := rfl

/-- A1's budget: the second term of the target `A1_gen`. -/
def BdA1 (k : ℕ) (n p : ℕ) : ℕ := (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4)

/-- **The inputs of A1**: those of the generic composition (`GenAB.lean`) at budget `BdA1 k` for the four
stages of `WireM.oracleCircW`. -/
structure A1Inputs (k T : ℕ) : Prop where
  core : CoreInB (BdA1 k) T
  stT : TStageInB (BdA1 k) ST T
  stC : TStageInB (BdA1 k) SC T
  stR : TStageInB (BdA1 k) SR T
  stQ : TStageInB (BdA1 k) SQ T

/-- **The target `A1_gen`, as a proposition.** -/
def A1Stmt : Prop :=
  ∃ (P : Prog) (K c k : ℕ), ∀ (n p : ℕ) (Uin : UM n p), AddrP.Adm n p Uin →
    (P.run (St.init (inU n p Uin))).val.out =
      serial (EvaluateBit.width (Aw n p) (Gw n p Uin).length) (Gw n p Uin) ∧
    (P.run (St.init (inU n p Uin))).cost ≤
      K * ((Gw n p Uin).length + Hw n p Uin) * cB (c * Prm.Tb n p) +
        K * (p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4)

/-- **Conditional form of `IBC.A1_gen` against `A1Inputs`** (discharged unconditionally as `IBC.A1_gen` in `Generation/AFExtra/Frozen.lean`). -/
def A1Of : Prop := ∀ k T, A1Inputs k T → A1Stmt

end W1k

end IBC

end LinearQuerySynthesis

