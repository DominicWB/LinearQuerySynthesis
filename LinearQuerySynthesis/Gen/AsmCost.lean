/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Asm

/-!
# Counted generation: the cost of the assembly of the oracle program

When every parameter of every block (the numbers and the tables of its environment, the bounds of the chain) is at
most `M` (`AsmT.Bnds`) and `64 M³ < 2^Z`:

* **`AsmT.oprog4C_cost_le`**: the counted assembly `oprog4C` costs at most `asmOps · cB Z`, `asmOps` the sum of the
  operations of the decoder, the chain, the output block, the terminal block, the frequency decoders, row-word and
  column-word blocks of every level and the selection and final words.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT

attribute [local irreducible] Exec.cN

namespace AsmT

/-! ### The one-word templates -/

theorem getD_le_of {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) (i : ℕ) : l.getD i 0 ≤ M :=
  (getD_le_lmax l i).trans (lmax_le h)

/-- The parameters of a one-word template at most `M`. -/
theorem wEnvB {ps tb : List ℕ} {M : ℕ} (h1 : ∀ x ∈ ps, x ≤ M) (h2 : ∀ x ∈ tb, x ≤ M) : EnvB (wEnv ps tb) M :=
  ⟨⟨fun i => getD_le_of h1 i, fun _ i => getD_le_of h2 i⟩, fun _ => by simp [wEnv], fun _ _ => by simp [wEnv]⟩

theorem wT_cost_le (t : PE) {ps tb : List ℕ} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (wEnv ps tb) M) (hZ : 1 ≤ Z)
    (h : bd M (t.cdA []) < 2 ^ Z) : (t.evalC (wEnv ps tb) 0 []).cost ≤ t.ob (wEnv ps tb) [] * cB Z :=
  PE.cost_le_of_cdA t hM hE (wEnv_tabOK ps tb) hZ (by positivity) h

theorem fin2T_cdA : fin2T.cdA [] = (2, 1) := by decide
theorem selT_cdA : selT.cdA [] = (3, 1) := by decide
theorem selCT_cdA : selCT.cdA [] = (5, 1) := by decide
theorem fin3T_cdA : fin3T.cdA [] = (2, 1) := by decide

theorem fin2T_ob (E : Env) : fin2T.ob E [] = 6 := rfl
theorem selT_ob (E : Env) : selT.ob E [] = 17 := rfl
theorem selCT_ob (E : Env) : selCT.ob E [] = 25 := rfl

theorem fin3T_ob (o m : ℕ) (tb : List ℕ) : fin3T.ob (wEnv [o, m] tb) [] = 2 + 4 * m := by
  simp only [fin3T, x3T, PE.ob, TE.ob, NE.ob, NE.vb, ZE.ob, wEnv, List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem small_le {M Z : ℕ} (hM : 1 ≤ M) (h : 64 * M ^ 3 < 2 ^ Z) {c d : ℕ} (hc : c ≤ 64) (hd3 : d ≤ 3) :
    c * M ^ d < 2 ^ Z := by
  have h1 : M ^ d ≤ M ^ 3 := Nat.pow_le_pow_right hM hd3
  have h2 : c * M ^ d ≤ 64 * M ^ 3 := Nat.mul_le_mul hc h1
  omega

theorem fin2C_cost_le {ps : List ℕ} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (wEnv ps []) M) (hZ : 1 ≤ Z)
    (h : 64 * M ^ 3 < 2 ^ Z) : (fin2T.evalC (wEnv ps []) 0 []).cost ≤ 6 * cB Z := by
  have := wT_cost_le fin2T hM hE hZ (by rw [fin2T_cdA]; exact small_le hM h (by norm_num) (by norm_num))
  rwa [fin2T_ob] at this

theorem selC_cost_le {ps : List ℕ} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (wEnv ps []) M) (hZ : 1 ≤ Z)
    (h : 64 * M ^ 3 < 2 ^ Z) : (selT.evalC (wEnv ps []) 0 []).cost ≤ 17 * cB Z := by
  have := wT_cost_le selT hM hE hZ (by rw [selT_cdA]; exact small_le hM h (by norm_num) (by norm_num))
  rwa [selT_ob] at this

theorem selCC_cost_le {ps : List ℕ} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (wEnv ps []) M) (hZ : 1 ≤ Z)
    (h : 64 * M ^ 3 < 2 ^ Z) : (selCT.evalC (wEnv ps []) 0 []).cost ≤ 25 * cB Z := by
  have := wT_cost_le selCT hM hE hZ (by rw [selCT_cdA]; exact small_le hM h (by norm_num) (by norm_num))
  rwa [selCT_ob] at this

theorem fin3C_cost_le {o m : ℕ} {tb : List ℕ} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB (wEnv [o, m] tb) M)
    (hZ : 1 ≤ Z) (h : 64 * M ^ 3 < 2 ^ Z) :
    (fin3T.evalC (wEnv [o, m] tb) 0 []).cost ≤ (2 + 4 * m) * cB Z := by
  have := wT_cost_le fin3T hM hE hZ (by rw [fin3T_cdA]; exact small_le hM h (by norm_num) (by norm_num))
  rwa [fin3T_ob] at this

/-! ### The bounds and the operations -/

section Prog

variable (n p : ℕ)

/-- **Every parameter of every block at most `M`**: the numbers and tables of the environments of the decoder, the
output block, the terminal block, the frequency decoders, row-word and column-word blocks and the one-word templates,
and the bounds of the chain of transition blocks; `D` bounds the dimensions of the levels. -/
structure Bnds (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) (M D : ℕ) : Prop where
  dec : EnvB (DecT.env n p W) M
  wid : widthX n p + 7 ≤ M
  lw : LW n p ≤ M
  top : ∀ u, (topV n p Uin u).natAbs ≤ M
  jm : J n ≤ M
  fpar : ∀ i < J n, FPT.Bounded (trF n p W E1 i) M
  pos : ∀ i < J n, bAt n p W E1 (J n) (bStart n p) i + (trF n p W E1 i).o2 + (trF n p W E1 i).nIn0 ≤ M
  out : EnvB (OutT.env n p W E1 (oOf n p W E1) (bposF n p W E1)) M
  dim : ∀ c < J n, dimL n (c + 1) ≤ D
  term : EnvB (TermT.env (tP n p W) (dR n p) (dT1 n p) (dT2 n p) (oT2 n p W E1) (J n)
    (2 * (dimL n 0 * dimL n 0)) (bposF n p W E1 0 + (trF n p W E1 0).oF) (tTabs n p W Uin)) M
  fin2 : EnvB (wEnv [outPos n p W E1, dV n p, tPos n p W E1] []) M
  fq : ∀ i < J n, EnvB (FqT.env (qP n p W i) (dL n p i 6) (oR3 n p W E1 + oLv n p i) (fqTabs (qP n p W i))) M
  row : ∀ i < J n, EnvB (RowT.env (rP n p W i) (dL n p i 2) (oR3 n p W E1 + oLv n p i)
    (oR3 n p W E1 + oLv n p i + (qP n p W i).oFin) (oR3 n p W E1 + oLv n p i + (qP n p W i).oFin + s n (i + 1))
    (oR3 n p W E1 + oLv n p i + oRw n p i) (rowTabs (rP n p W i))) M
  sel : ∀ i < J n, EnvB (wEnv [W, dT1 n p, i + 1, dT2 n p, (rP n p W i).oP (oR3 n p W E1 + oLv n p i + oRw n p i),
    outPos2 n p W E1] []) M
  fin3 : EnvB (wEnv [outPos2 n p W E1, J n] ((List.range (J n)).map (selP n p W E1))) M
  col : ∀ c < J n, EnvB (ColT.env (cP n p W c) (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c) (pBc n p W E1 c)
    (oR4 n p W E1 + oCl n p c) (colTabs (cP n p W c))) M
  selc : ∀ c < J n, EnvB (wEnv [W, dT1 n p, c + 1, dT2 n p, (cP n p W c).oT (oR4 n p W E1 + oCl n p c),
    outPos3 n p W E1] []) M
  fin4 : EnvB (wEnv [outPos3 n p W E1, J n] ((List.range (J n)).map (selP4 n p W E1))) M

/-- The operations of the level block of transition `i`. -/
def lvOps (W i : ℕ) : ℕ := FqT.fqOps (qP n p W i) + RowT.rowOps (rP n p W i) + 17

/-- The operations of the level blocks. -/
def rowsOps (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => rowsOps W i + lvOps n p W i

/-- The operations of the column block of transition `c`. -/
def clOps (W c : ℕ) : ℕ := ColT.colOps (cP n p W c) + 25

/-- The operations of the column blocks. -/
def colsOps (W : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => colsOps W c + clOps n p W c

/-- **The operations of the assembly.** -/
def asmOps (W E1 D : ℕ) : ℕ :=
  DecT.decOps n p + ChainT.blocksOps n p W E1 (J n) + OutT.outOps n p D + TermT.termOps (tP n p W) + 6 +
    rowsOps n p W (J n) + (2 + 4 * J n) + colsOps n p W (J n) + (2 + 4 * J n)

variable {n p}

theorem rowsPC_cost_le {W E1 M Z D : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))}
    (hM : 1 ≤ M) (hZ : 1 ≤ Z) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p W E1 Uin M D) :
    ∀ i ≤ J n, (rowsPC n p W E1 (oR3 n p W E1) i).cost ≤ rowsOps n p W i * cB Z
  | 0, _ => by simp [rowsPC, rowsOps]
  | i + 1, hi => by
    have ih := rowsPC_cost_le hM hZ h hB i (by omega)
    have h1 := FqT.decC_cost_le _ _ _ _ hM (hB.fq i (by omega)) hZ (small_le hM h (by norm_num) le_rfl)
    have h2 := RowT.rowC_cost_le _ _ _ _ _ _ _ hM (hB.row i (by omega)) hZ
      (by simpa using small_le (d := 1) hM h (by norm_num) (by norm_num))
    have h3 := selC_cost_le hM (hB.sel i (by omega)) hZ h
    simp only [rowsPC, lvBC, cost_bind, cost_pure, rowsOps, lvOps]
    nlinarith

theorem colsPC_cost_le {W E1 M Z D : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))}
    (hM : 1 ≤ M) (hZ : 1 ≤ Z) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p W E1 Uin M D) :
    ∀ c ≤ J n, (colsPC n p W E1 (oR4 n p W E1) c).cost ≤ colsOps n p W c * cB Z
  | 0, _ => by simp [colsPC, colsOps]
  | c + 1, hc => by
    have ih := colsPC_cost_le hM hZ h hB c (by omega)
    have h1 := ColT.colC_cost_le _ _ _ _ _ _ _ _ hM (hB.col c (by omega)) hZ
      (small_le hM h (by norm_num) (by norm_num))
    have h2 := selCC_cost_le hM (hB.selc c (by omega)) hZ h
    simp only [colsPC, colBC, cost_bind, cost_pure, colsOps, clOps]
    nlinarith

/-- **The cost of the counted assembly of the oracle program**: at most `asmOps · cB Z` when every parameter is at
most `M` and `64 M³ < 2^Z`. -/
theorem oprog4C_cost_le {W E1 M Z D : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))}
    (hM : 1 ≤ M) (hZ : 1 ≤ Z) (h : 64 * M ^ 3 < 2 ^ Z) (hB : Bnds n p W E1 Uin M D) :
    (oprog4C n p W E1 Uin).cost ≤ asmOps n p W E1 D * cB Z := by
  have h1 := DecT.decC_cost_le n p W hM hB.dec hZ (small_le hM h (by norm_num) (by norm_num))
  have h2 := ChainT.blocksC_cost_le n p W E1 Uin hM hZ (by omega) hB.wid hB.lw hB.top (J n) (bStart n p) none
    hB.jm (by simp) hB.fpar hB.pos
  have h3 := OutT.outC_cost_le n p W E1 (oOf n p W E1) (bposF n p W E1) hM hB.out hZ
    (small_le hM h (by norm_num) (by norm_num)) hB.dim
  have h4 := TermT.termC_cost_le _ _ _ _ _ _ _ _ _ hM hB.term hZ
    (small_le hM h (by norm_num) (by norm_num))
  have h5 := fin2C_cost_le hM hB.fin2 hZ h
  have h6 := rowsPC_cost_le hM hZ h hB (J n) le_rfl
  have h7 := fin3C_cost_le hM hB.fin3 hZ h
  have h8 := colsPC_cost_le hM hZ h hB (J n) le_rfl
  have h9 := fin3C_cost_le hM hB.fin4 hZ h
  simp only [oprog4C, oprog3C, oprog2C, oprogC, cost_bind, cost_pure, asmOps]
  nlinarith

end Prog

end AsmT

end Gen

end LinearQuerySynthesis
