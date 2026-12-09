/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.DecOutCost
import LinearQuerySynthesis.Gen.Chain
import LinearQuerySynthesis.Gen.TermCost
import LinearQuerySynthesis.Gen.FqCost
import LinearQuerySynthesis.Gen.RowCost
import LinearQuerySynthesis.Gen.ColCost
import LinearQuerySynthesis.FbCirc.ColOracle

/-!
# Counted generation: the assembly of the oracle program

The program `Prm.oprog4` of one oracle bit, assembled from the counted blocks: the decoder, the chain of transition
blocks and the output block (`oprog`), the terminal block and its final word (`oprog2`), at every level the frequency
decoder, the row-word block and the selection word, and the final word (`oprog3`), at every level the column-word
block and the selection word, and the final word (`oprog4`). The selection and final words are one-word templates
of their positions.

The tables of the blocks are lists: the powers of two, the numerators of the roots of the angle searches, the labels'
points, frequency coordinates and inverses modulo `P` of the frequency decoders, the positions of the selection words;
the supplied matrix is read as the array `topV`.

* **`AsmT.oprog4C_val`**: the counted assembly is `Prm.oprog4 W E₁ U_in`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT

namespace AsmT

/-! ### The tables -/

/-- The powers `2^i`, `i < m`. -/
def powL (m : ℕ) : List ℤ := (List.range m).map fun i => (2 : ℤ) ^ i

/-- The numerators of the real parts of the roots of an angle search at precision `prec` with `b` steps. -/
def rreL (prec b : ℕ) : List ℤ := (List.range (AngC.nS b)).map fun s => AngC.rre prec (s + 3)

/-- The numerators of the imaginary parts. -/
def rimL (prec b : ℕ) : List ℤ := (List.range (AngC.nS b)).map fun s => AngC.rim prec (s + 3)

theorem powL_get {m i : ℕ} (hi : i < m) : (powL m).getD i 0 = 2 ^ i := getD_map_range _ _ hi

theorem rreL_get {prec b s : ℕ} (hs : s < AngC.nS b) : (rreL prec b).getD s 0 = AngC.rre prec (s + 3) :=
  getD_map_range _ _ hs

theorem rimL_get {prec b s : ℕ} (hs : s < AngC.nS b) : (rimL prec b).getD s 0 = AngC.rim prec (s + 3) :=
  getD_map_range _ _ hs

/-- The tables of a frequency decoder. -/
def fqTabs (R : FqC.QPar) : ℕ → ℕ → ℤ
  | 0, i => ((List.range R.s).map fun a => (R.xa a : ℤ)).getD i 0
  | 1, i => ((List.range (R.s * R.L)).map fun i => (R.ca (i / R.L) (i % R.L) : ℤ)).getD i 0
  | _, i => ((List.range (R.L + 1)).map fun j => (R.invP j : ℤ)).getD i 0

theorem fqTabs_ok (R : FqC.QPar) : FqT.Tabs R (fqTabs R) where
  xa a ha := by simp only [fqTabs]; rw [getD_map_range _ _ ha]
  ca a ha l hl := by
    have hL : 0 < R.L := by omega
    have h1 : a * R.L + l < R.s * R.L := by nlinarith
    simp only [fqTabs]
    rw [getD_map_range _ _ h1, Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hl, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
  inv j hj := by simp only [fqTabs]; rw [getD_map_range _ _ (by omega)]

/-- The tables of a row-word block. -/
def rowTabs (R : RwC.RPar) : ℕ → ℕ → ℤ
  | 0, i => (powL (GtC.Ks R.qQ R.bF)).getD i 0
  | 1, i => (rreL (GtC.pF R.bF) R.bF).getD i 0
  | _, i => (rimL (GtC.pF R.bF) R.bF).getD i 0

theorem rowTabs_ok (R : RwC.RPar) : RowT.Tabs R (rowTabs R) where
  pw i hi := by simp only [rowTabs]; exact powL_get hi
  re s hs := by simp only [rowTabs]; exact rreL_get hs
  im s hs := by simp only [rowTabs]; exact rimL_get hs

/-- The tables of a column-word block. -/
def colTabs (C : ClC.CPar) : ℕ → ℕ → ℤ
  | 0, i => (powL (max (GtC.Ks C.qQ C.bF) (AngC.nS C.bB))).getD i 0
  | 1, i => (rreL C.prec C.bB).getD i 0
  | 2, i => (rimL C.prec C.bB).getD i 0
  | 3, i => (rreL (GtC.pF C.bF) C.bF).getD i 0
  | _, i => (rimL (GtC.pF C.bF) C.bF).getD i 0

theorem colTabs_ok (C : ClC.CPar) : ColT.Tabs C (colTabs C) where
  pw i hi := by simp only [colTabs]; exact powL_get (lt_max_of_lt_left hi)
  pwa i hi := by simp only [colTabs]; exact powL_get (lt_max_of_lt_right hi)
  are s hs := by simp only [colTabs]; exact rreL_get hs
  aim s hs := by simp only [colTabs]; exact rimL_get hs
  gre s hs := by simp only [colTabs]; exact rreL_get hs
  gim s hs := by simp only [colTabs]; exact rimL_get hs

/-- The tables of the terminal block, the supplied matrix `top` at table `5`. -/
def termTabs (T : TmC.TPar) (top : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => (powL (max (GtC.Ks T.qQ T.bF) (AngC.nS T.bB))).getD i 0
  | 1, i => (rreL T.prec T.bB).getD i 0
  | 2, i => (rimL T.prec T.bB).getD i 0
  | 3, i => (rreL (GtC.pF T.bF) T.bF).getD i 0
  | 4, i => (rimL (GtC.pF T.bF) T.bF).getD i 0
  | _, i => top i

theorem termTabs_ok (T : TmC.TPar) (top : ℕ → ℤ) : TermT.Tabs T (termTabs T top) where
  ang _ _ _ _ _ _ _ := ⟨fun s hs => by simp only [TermT.tz_eq, termTabs]; exact rreL_get hs,
    fun s hs => by simp only [TermT.tz_eq, termTabs]; exact rimL_get hs,
    fun i hi => by simp only [TermT.tz_eq, termTabs]; exact powL_get (lt_max_of_lt_right hi)⟩
  gate _ _ _ _ _ _ _ := ⟨fun i hi => by simp only [TermT.tz_eq, termTabs]; exact powL_get (lt_max_of_lt_left hi),
    ⟨fun s hs => by simp only [TermT.tz_eq, termTabs]; exact rreL_get hs,
      fun s hs => by simp only [TermT.tz_eq, termTabs]; exact rimL_get hs,
      fun i hi => by
        simp only [TermT.tz_eq, termTabs]
        exact powL_get (lt_max_of_lt_left (by gomega))⟩⟩

/-! ### The one-word templates -/

/-- The environment of a one-word template: its numbers and a natural-number table (`tb`, with its bound). -/
def wEnv (ps : List ℕ) (tb : List ℕ := []) : Env :=
  { en := fun i => ps.getD i 0, tn := fun _ i => tb.getD i 0, tnB := fun _ => lmax tb }

theorem wEnv_tabOK (ps tb : List ℕ) : (wEnv ps tb).TabOK := fun _ i => getD_le_lmax tb i

/-- `eqW W x y`, the word size at the parameter `0`. -/
def eqWT (x y : TE) : TE := .mul (FPT.geZG (.prm 0) (.sub x y)) (FPT.geZG (.prm 0) (.sub y x))

theorem eqWT_eval (ps tb : List ℕ) (ctx : List ℕ) (x y : TE) :
    (eqWT x y).eval (wEnv ps tb) ctx = Prm.eqW (ps.getD 0 0) (x.eval (wEnv ps tb) ctx) (y.eval (wEnv ps tb) ctx) := by
  simp [eqWT, TE.eval, NE.eval, Prm.eqW, wEnv]

/-- `out + d T` reduced modulo `2` (the positions at the parameters `0, 1, 2`). -/
def x2T : TE := .add (.var (.prm 0)) (.mul (.var (.prm 1)) (.var (.prm 2)))

/-- The final word of `oprog2`. -/
def fin2T : PE := .one (.sub x2T (.mul (.cst (zl 2)) (.sar x2T (l 1))))

/-- The selection word of a row level (the parameters: `W`, `τ₁`, `i + 1`, `τ₂`, the parity words, `out₂`). -/
def selT : PE :=
  .one (.mul (eqWT (.var (.prm 1)) (.cst (.ofN (.prm 2))))
    (.add (.mul (eqWT (.var (.prm 3)) (.cst (zl 2))) (.sub (.var (.prm 4)) (.var (.prm 5))))
      (.mul (eqWT (.var (.prm 3)) (.cst (zl 3))) (.sub (.var (.add (.prm 4) (l 1))) (.var (.prm 5))))))

/-- `[τ₂ = a] + [τ₂ = b]` -/
def kdT (a b : ℕ) : TE := .add (eqWT (.var (.prm 3)) (.cst (zl a))) (eqWT (.var (.prm 3)) (.cst (zl b)))

/-- The selection word of a column level (the parameters: `W`, `τ₁`, `c + 1`, `τ₂`, the parity words, `out₃`). -/
def selCT : PE :=
  .one (.mul (eqWT (.var (.prm 1)) (.cst (.ofN (.prm 2))))
    (.add (.mul (kdT 0 4) (.sub (.var (.prm 4)) (.var (.prm 5))))
      (.mul (kdT 1 5) (.sub (.var (.add (.prm 4) (l 1))) (.var (.prm 5))))))

/-- `out + Σ_i sel_i` (the output word at the parameter `0`, the number of levels at `1`, the positions of the
selection words in the table). -/
def x3T : TE := .add (.var (.prm 0)) (.sum (.prm 1) (.var (.tab 0 (.lv 0))))

/-- The final word of `oprog3` and of `oprog4`. -/
def fin3T : PE := .one (.sub x3T (.mul (.cst (zl 2)) (.sar x3T (l 1))))

section Words

variable (n p : ℕ)

theorem fin2T_eval (W E1 : ℕ) :
    fin2T.eval (wEnv [outPos n p W E1, dV n p, tPos n p W E1]) [] = [Prm.finE n p W E1] := by
  simp [fin2T, x2T, PE.eval, TE.eval, NE.eval, ZE.eval, wEnv, Prm.finE]

theorem selT_eval (W E1 i o' : ℕ) :
    selT.eval (wEnv [W, dT1 n p, i + 1, dT2 n p, (rP n p W i).oP o', outPos2 n p W E1]) [] =
      [Prm.selE n p W E1 i o'] := by
  simp [selT, eqWT, PE.eval, TE.eval, NE.eval, ZE.eval, wEnv, Prm.selE, Prm.eqW]

theorem selCT_eval (W E1 c o : ℕ) :
    selCT.eval (wEnv [W, dT1 n p, c + 1, dT2 n p, (cP n p W c).oT o, outPos3 n p W E1]) [] =
      [Prm.selC n p W E1 c o] := by
  simp [selCT, kdT, eqWT, PE.eval, TE.eval, NE.eval, ZE.eval, wEnv, Prm.selC, Prm.kd1, Prm.kd2, Prm.eqW]

theorem fin3T_eval (o m : ℕ) (f : ℕ → ℕ) :
    fin3T.eval (wEnv [o, m] ((List.range m).map f)) [] =
      [sub (add (var o) (sumE ((List.range m).map fun i => var (f i))))
        (mul (cst 2) (sar (add (var o) (sumE ((List.range m).map fun i => var (f i)))) 1))] := by
  have h : ∀ i ∈ List.range m, var (((List.range m).map f).getD i 0) = var (f i) :=
    fun i hi => by rw [getD_map_range _ _ (List.mem_range.1 hi)]
  simp only [fin3T, x3T, PE.eval, TE.eval, NE.eval, ZE.eval, wEnv, List.getD_cons_zero, List.getD_cons_succ,
    List.nil_append, List.map_congr_left h]
  simp

theorem fin3T_eval3 (W E1 : ℕ) :
    fin3T.eval (wEnv [outPos2 n p W E1, J n] ((List.range (J n)).map (selP n p W E1))) [] =
      [fin3E n p W E1] := by
  rw [fin3T_eval]; rfl

theorem fin3T_eval4 (W E1 : ℕ) :
    fin3T.eval (wEnv [outPos3 n p W E1, J n] ((List.range (J n)).map (selP4 n p W E1))) [] =
      [fin4E n p W E1] := by
  rw [fin3T_eval]; rfl

end Words

/-! ### The counted programs -/

section Prog

variable (n p : ℕ)

/-- **The counted program `oprog`**: the decoder, the chain of transition blocks and the output block. -/
def oprogC (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Cnt (List WExp) := do
  let a ← DecT.decC n p W
  let b ← ChainT.blocksC n p W E1 Uin (J n) (bStart n p) none
  let c ← OutT.outC n p W E1 (oOf n p W E1) (bposF n p W E1)
  pure (a ++ b ++ c)

theorem oprogC_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprogC n p W E1 Uin).val = oprog n p W E1 Uin := by
  simp only [oprogC, val_bind, val_pure, DecT.decC_val, ChainT.blocksC_val, OutT.outC_val, oprog,
    ChainT.vsrcOf]

/-- The tables of the terminal block of `oprog2`. -/
abbrev tTabs (W : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : ℕ → ℕ → ℤ :=
  termTabs (tP n p W) (topV n p Uin)

/-- **The counted program `oprog2`**: `oprog`, the terminal block and its final word. -/
def oprog2C (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Cnt (List WExp) := do
  let a ← oprogC n p W E1 Uin
  let b ← TermT.termC (tP n p W) (dR n p) (dT1 n p) (dT2 n p) (oT2 n p W E1) (J n)
    (2 * (dimL n 0 * dimL n 0)) (bposF n p W E1 0 + (trF n p W E1 0).oF) (tTabs n p W Uin)
  let c ← fin2T.evalC (wEnv [outPos n p W E1, dV n p, tPos n p W E1]) 0 []
  pure (a ++ b ++ c)

theorem msF_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    TermT.msF (J n) (2 * (dimL n 0 * dimL n 0)) (bposF n p W E1 0 + (trF n p W E1 0).oF) (tTabs n p W Uin) =
      msrc0 n p W E1 Uin := by
  funext u
  simp only [TermT.msF, msrc0, tTabs, termTabs, vtop]

theorem oprog2C_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog2C n p W E1 Uin).val = oprog2 n p W E1 Uin := by
  simp only [oprog2C, val_bind, val_pure, oprogC_val, TermT.termC_val _ _ _ _ _ _ _ _ _ (termTabs_ok _ _),
    PE.evalC_val_zero, fin2T_eval, msF_eq, oprog2]

/-- **The counted level block of transition `i`** at `o`: the frequency decoder, the row-word block and the
selection word. -/
def lvBC (W E1 i o : ℕ) : Cnt (List WExp) := do
  let a ← FqT.decC (qP n p W i) (dL n p i 6) o (fqTabs (qP n p W i))
  let b ← RowT.rowC (rP n p W i) (dL n p i 2) o (o + (qP n p W i).oFin) (o + (qP n p W i).oFin + s n (i + 1))
    (o + oRw n p i) (rowTabs (rP n p W i))
  let c ← selT.evalC (wEnv [W, dT1 n p, i + 1, dT2 n p, (rP n p W i).oP (o + oRw n p i), outPos2 n p W E1]) 0 []
  pure (a ++ b ++ c)

theorem lvBC_val (W E1 i o : ℕ) : (lvBC n p W E1 i o).val = lvB n p W E1 i o := by
  simp only [lvBC, val_bind, val_pure, FqT.decC_val _ _ _ _ (fqTabs_ok _),
    RowT.rowC_val _ _ _ _ _ _ _ (rowTabs_ok _), PE.evalC_val_zero, selT_eval, lvB]

/-- The counted level blocks of the transitions below `i`. -/
def rowsPC (W E1 o : ℕ) : ℕ → Cnt (List WExp)
  | 0 => pure []
  | i + 1 => do
    let a ← rowsPC W E1 o i
    let b ← lvBC n p W E1 i (o + oLv n p i)
    pure (a ++ b)

theorem rowsPC_val (W E1 o : ℕ) : ∀ i, (rowsPC n p W E1 o i).val = rowsP n p W E1 o i
  | 0 => rfl
  | i + 1 => by simp only [rowsPC, val_bind, val_pure, rowsPC_val W E1 o i, lvBC_val, rowsP]

/-- **The counted program `oprog3`**: `oprog2`, the level blocks and the final word. -/
def oprog3C (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Cnt (List WExp) := do
  let a ← oprog2C n p W E1 Uin
  let b ← rowsPC n p W E1 (oR3 n p W E1) (J n)
  let c ← fin3T.evalC (wEnv [outPos2 n p W E1, J n] ((List.range (J n)).map (selP n p W E1))) 0 []
  pure (a ++ b ++ c)

theorem oprog3C_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog3C n p W E1 Uin).val = oprog3 n p W E1 Uin := by
  simp only [oprog3C, val_bind, val_pure, oprog2C_val, rowsPC_val, PE.evalC_val_zero, fin3T_eval3, oprog3]

/-- **The counted column block of transition `c`** at `o`: the column-word block and the selection word. -/
def colBC (W E1 c o : ℕ) : Cnt (List WExp) := do
  let a ← ColT.colC (cP n p W c) (dL n p c 2) (dL n p c 4) (dT2 n p) (pWc n p W E1 c) (pBc n p W E1 c) o
    (colTabs (cP n p W c))
  let b ← selCT.evalC (wEnv [W, dT1 n p, c + 1, dT2 n p, (cP n p W c).oT o, outPos3 n p W E1]) 0 []
  pure (a ++ b)

theorem colBC_val (W E1 c o : ℕ) : (colBC n p W E1 c o).val = colB n p W E1 c o := by
  simp only [colBC, val_bind, val_pure, ColT.colC_val _ _ _ _ _ _ _ _ (colTabs_ok _), PE.evalC_val_zero,
    selCT_eval, colB]

/-- The counted column blocks of the transitions below `c`. -/
def colsPC (W E1 o : ℕ) : ℕ → Cnt (List WExp)
  | 0 => pure []
  | c + 1 => do
    let a ← colsPC W E1 o c
    let b ← colBC n p W E1 c (o + oCl n p c)
    pure (a ++ b)

theorem colsPC_val (W E1 o : ℕ) : ∀ c, (colsPC n p W E1 o c).val = colsP n p W E1 o c
  | 0 => rfl
  | c + 1 => by simp only [colsPC, val_bind, val_pure, colsPC_val W E1 o c, colBC_val, colsP]

/-- **The counted program `oprog4`**: `oprog3`, the column blocks and the final word. -/
def oprog4C (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Cnt (List WExp) := do
  let a ← oprog3C n p W E1 Uin
  let b ← colsPC n p W E1 (oR4 n p W E1) (J n)
  let c ← fin3T.evalC (wEnv [outPos3 n p W E1, J n] ((List.range (J n)).map (selP4 n p W E1))) 0 []
  pure (a ++ b ++ c)

/-- **The counted assembly is the program of one oracle bit.** -/
theorem oprog4C_val (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (oprog4C n p W E1 Uin).val = oprog4 n p W E1 Uin := by
  simp only [oprog4C, val_bind, val_pure, oprog3C_val, colsPC_val, PE.evalC_val_zero, fin3T_eval4, oprog4]

end Prog


end AsmT

end Gen

end LinearQuerySynthesis
