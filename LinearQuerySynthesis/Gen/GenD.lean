/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.BitCircC

/-!
# Counted generation: the generator from finite data

The counted assembly `AsmT.oprog4C` evaluates the templates of the blocks in environments that are functions of
`n`, `p` and the word sizes. Here the same templates are evaluated in environments built from **finite data**: lists
of numbers, of integers and tables. A level record `LvD` holds the data of one level (its frequency decoder, row-word
block, selection words, column-word block, the sources of its transition, the transition and its first selection
stage); a record `PD` holds the data of the whole program (the decoder, the output and terminal blocks, the final
words, the levels).

* `genD d top`: the generator from the data `d` and the supplied matrix, read as the array `top`. It reads nothing
  else: every number of every block comes from `d`.
* `pd n p`: the data of the program of one oracle bit, `lvd n p W E₁ i` the data of level `i`.
* **`genD_eq`**: `genD (pd n p) (topV n p U_in) = oprog4C n p W₄ E₁ U_in` as counted values: the same program at the
  same cost.

The only fields of the environments that `genD` does not read from the data are the bounds `tnB` of the
natural-number tables; they are used by the cost analysis only, never by the evaluation.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm HelpT

namespace GenD

/-! ### Environments from lists -/

/-- Tables from lists: table `t` is the `t`-th list, the last one beyond. -/
def tzL (ts : List (List ℤ)) (t i : ℕ) : ℤ := (ts.getD t (ts.getLastD [])).getD i 0

/-- The environment of the decoder. -/
def decEnvD (ps : List ℕ) (pw : List ℤ) (tn : List (List ℕ)) : Env :=
  { en := fun i => ps.getD i 0, tz := fun _ i => pw.getD i 0, tn := fun t i => (tn.getD t []).getD i 0,
    tnB := fun t => lmax (tn.getD t []) }

/-- The environment of the output block. -/
def outEnvD (ps : List ℕ) (tn : List (List ℕ)) : Env :=
  { en := fun i => ps.getD i 0, tn := fun t i => (tn.getD t []).getD i 0, tnB := fun t => lmax (tn.getD t []) }

/-- The tables of the terminal block: five lists, then the supplied matrix. -/
def termTz (ts : List (List ℤ)) (top : ℕ → ℤ) (t i : ℕ) : ℤ := if t < 5 then (ts.getD t []).getD i 0 else top i

/-- The environment of the terminal block. -/
def termEnvD (ps : List ℕ) (ts : List (List ℤ)) (top : ℕ → ℤ) : Env :=
  { en := fun i => ps.getD i 0, tz := termTz ts top }

/-- The environment of a frequency decoder. -/
def fqEnvD (ps : List ℕ) (ts : List (List ℤ)) : Env := { en := fun i => ps.getD i 0, tz := tzL ts }

/-- The environment of a row-word block (the bound of its table from its shift, the number `13`). -/
def rowEnvD (ps : List ℕ) (ts : List (List ℤ)) (mg : List ℕ) : Env :=
  { en := fun i => ps.getD i 0, tz := tzL ts, tn := fun _ j => mg.getD j 0, tnB := fun _ => 2 ^ ps.getD 13 0 }

/-- The environment of a column-word block. -/
def colEnvD (ps : List ℕ) (zs : List ℤ) (ts : List (List ℤ)) : Env :=
  { en := fun i => ps.getD i 0, ez := fun i => zs.getD i 0, tz := tzL ts }

/-- The environment of a transition. -/
def fpEnvD (ps : List ℕ) (zs : List ℤ) (cs : List ℤ) : Env :=
  { en := fun i => ps.getD i 0, ez := fun i => zs.getD i 0, tz := fun _ i => cs.getD i 0 }

/-- The environment of a selection stage. -/
def slEnvD (ps : List ℕ) : Env := { en := fun i => ps.getD i 0 }

/-- The environment of the sources of a transition: four numbers, the start `B` of the outputs of the block above,
one more number; the supplied matrix. -/
def chEnvD (ch : List ℕ) (B : ℕ) (top : ℕ → ℤ) : Env :=
  { en := fun i => [ch.getD 0 0, ch.getD 1 0, ch.getD 2 0, ch.getD 3 0, B, ch.getD 4 0].getD i 0,
    tz := fun _ u => top u }

/-! ### The data -/

/-- **The data of one level.** -/
structure LvD where
  fq : List ℕ := []
  fqT : List (List ℤ) := []
  row : List ℕ := []
  rowT : List (List ℤ) := []
  rowM : List ℕ := []
  sel : List ℕ := []
  col : List ℕ := []
  colZ : List ℤ := []
  colT : List (List ℤ) := []
  selC : List ℕ := []
  ch : List ℕ := []
  fp : List ℕ := []
  fpZ : List ℤ := []
  fpC : List ℤ := []
  sl : List ℕ := []

instance : Inhabited LvD := ⟨{}⟩

/-- **The data of the program.** -/
structure PD where
  nX : ℕ
  W : ℕ
  J : ℕ
  dec : List ℕ
  decP : List ℤ
  decT : List (List ℕ)
  bS : ℕ
  out : List ℕ
  outT : List (List ℕ)
  term : List ℕ
  termT : List (List ℤ)
  fin2 : List ℕ
  lv : List LvD
  fin3 : List ℕ
  fin3T : List ℕ
  fin4 : List ℕ
  fin4T : List ℕ
  o4 : ℕ

/-! ### The generator -/

/-- The program of a transition without its second stage, shifted by `b`. -/
def tprogD (L : LvD) (b : ℕ) : Cnt (List WExp) := do
  let x ← FPT.s1aT.evalC (fpEnvD L.fp L.fpZ L.fpC) b []
  let b1 ← addN (L.fp.getD 14 0) b
  let y ← SelT.progT.evalC (slEnvD L.sl) b1 []
  let z ← FPT.midT.evalC (fpEnvD L.fp L.fpZ L.fpC) b []
  pure (x ++ y ++ z)

/-- The chain of transition blocks: transitions `c - 1, …, 0` from `b` down. -/
def chainD (lv : List LvD) (top : ℕ → ℤ) : ℕ → ℕ → Option ℕ → Cnt (List WExp)
  | 0, _, _ => pure []
  | c + 1, b, src => do
    let s ← (ChainT.srcT src.isNone).evalC (chEnvD (lv.getD c default).ch (src.getD 0) top) 0 []
    let t ← tprogD (lv.getD c default) b
    let b' ← addN b ((lv.getD c default).fp.getD 23 0)
    let B ← addN b ((lv.getD c default).fp.getD 22 0)
    let rest ← chainD lv top c b' (some B)
    pure (s ++ t ++ rest)

/-- The level block of a level: the frequency decoder, the row-word block and the selection word. -/
def lvBD (L : LvD) : Cnt (List WExp) := do
  let a ← FqT.decT.evalC (fqEnvD L.fq L.fqT) 0 []
  let b ← RowT.rowT.evalC (rowEnvD L.row L.rowT L.rowM) 0 []
  let c ← AsmT.selT.evalC (AsmT.wEnv L.sel) 0 []
  pure (a ++ b ++ c)

/-- The level blocks of the levels below `i`. -/
def rowsD (lv : List LvD) : ℕ → Cnt (List WExp)
  | 0 => pure []
  | i + 1 => do
    let a ← rowsD lv i
    let b ← lvBD (lv.getD i default)
    pure (a ++ b)

/-- The column block of a level: the column-word block and the selection word. -/
def colBD (L : LvD) : Cnt (List WExp) := do
  let a ← ColT.colT.evalC (colEnvD L.col L.colZ L.colT) 0 []
  let b ← AsmT.selCT.evalC (AsmT.wEnv L.selC) 0 []
  pure (a ++ b)

/-- The column blocks of the levels below `c`. -/
def colsD (lv : List LvD) : ℕ → Cnt (List WExp)
  | 0 => pure []
  | c + 1 => do
    let a ← colsD lv c
    let b ← colBD (lv.getD c default)
    pure (a ++ b)

/-- The decoder, the chain and the output block. -/
def gen1D (d : PD) (top : ℕ → ℤ) : Cnt (List WExp) := do
  let a ← DecT.decT.evalC (decEnvD d.dec d.decP d.decT) 0 []
  let b ← chainD d.lv top d.J d.bS none
  let c ← OutT.outT.evalC (outEnvD d.out d.outT) 0 []
  pure (a ++ b ++ c)

/-- With the terminal block and its final word. -/
def gen2D (d : PD) (top : ℕ → ℤ) : Cnt (List WExp) := do
  let a ← gen1D d top
  let b ← (TermT.termT TermT.msT).evalC (termEnvD d.term d.termT top) 0 []
  let c ← AsmT.fin2T.evalC (AsmT.wEnv d.fin2) 0 []
  pure (a ++ b ++ c)

/-- With the level blocks and the final word. -/
def gen3D (d : PD) (top : ℕ → ℤ) : Cnt (List WExp) := do
  let a ← gen2D d top
  let b ← rowsD d.lv d.J
  let c ← AsmT.fin3T.evalC (AsmT.wEnv d.fin3 d.fin3T) 0 []
  pure (a ++ b ++ c)

/-- **The generator from the data**: with the column blocks and the final word. -/
def genD (d : PD) (top : ℕ → ℤ) : Cnt (List WExp) := do
  let a ← gen3D d top
  let b ← colsD d.lv d.J
  let c ← AsmT.fin3T.evalC (AsmT.wEnv d.fin4 d.fin4T) 0 []
  pure (a ++ b ++ c)

/-! ### The data of the program of one oracle bit -/

section Data

variable (n p : ℕ)

/-- The tables of a frequency decoder. -/
def fqTL (R : FqC.QPar) : List (List ℤ) :=
  [(List.range R.s).map fun a => (R.xa a : ℤ), (List.range (R.s * R.L)).map fun i => (R.ca (i / R.L) (i % R.L) : ℤ),
    (List.range (R.L + 1)).map fun j => (R.invP j : ℤ)]

/-- The tables of a row-word block. -/
def rowTL (R : RwC.RPar) : List (List ℤ) :=
  [AsmT.powL (GtC.Ks R.qQ R.bF), AsmT.rreL (GtC.pF R.bF) R.bF, AsmT.rimL (GtC.pF R.bF) R.bF]

/-- The tables of a column-word block. -/
def colTL (C : ClC.CPar) : List (List ℤ) :=
  [AsmT.powL (max (GtC.Ks C.qQ C.bF) (AngC.nS C.bB)), AsmT.rreL C.prec C.bB, AsmT.rimL C.prec C.bB,
    AsmT.rreL (GtC.pF C.bF) C.bF, AsmT.rimL (GtC.pF C.bF) C.bF]

/-- The tables of the terminal block. -/
def termTL (T : TmC.TPar) : List (List ℤ) :=
  [AsmT.powL (max (GtC.Ks T.qQ T.bF) (AngC.nS T.bB)), AsmT.rreL T.prec T.bB, AsmT.rimL T.prec T.bB,
    AsmT.rreL (GtC.pF T.bF) T.bF, AsmT.rimL (GtC.pF T.bF) T.bF]

/-- **The data of level `i`**, with the word sizes `W`, `E₁`. -/
def lvd (W E1 i : ℕ) : LvD where
  fq := FqT.prms (qP n p W i) (dL n p i 6) (oR3 n p W E1 + oLv n p i)
  fqT := fqTL (qP n p W i)
  row := RowT.prms (rP n p W i) (dL n p i 2) (oR3 n p W E1 + oLv n p i)
    (oR3 n p W E1 + oLv n p i + (qP n p W i).oFin) (oR3 n p W E1 + oLv n p i + (qP n p W i).oFin + s n (i + 1))
    (oR3 n p W E1 + oLv n p i + oRw n p i)
  rowT := rowTL (rP n p W i)
  rowM := RowT.mgL (rP n p W i)
  sel := [W, dT1 n p, i + 1, dT2 n p, (rP n p W i).oP (oR3 n p W E1 + oLv n p i + oRw n p i), outPos2 n p W E1]
  col := ColT.prms (cP n p W i) (dL n p i 2) (dL n p i 4) (dT2 n p) (pWc n p W E1 i) (pBc n p W E1 i)
    (oR4 n p W E1 + oCl n p i)
  colZ := ColT.zprms (cP n p W i)
  colT := colTL (cP n p W i)
  selC := [W, dT1 n p, i + 1, dT2 n p, (cP n p W i).oT (oR4 n p W E1 + oCl n p i), outPos3 n p W E1]
  ch := [2 * ((trF n p W E1 i).d * (trF n p W E1 i).d), widthX n p + 7, i, LW n p, (trF n p W E1 i).nIn0]
  fp := FPT.prms (trF n p W E1 i)
  fpZ := FPT.zprms (trF n p W E1 i)
  fpC := FPT.coefL (trF n p W E1 i)
  sl := SelT.prms (trF n p W E1 i).P1

/-- **The data of the program**, with the word sizes `W`, `E₁`. -/
def pdW (W E1 : ℕ) : PD where
  nX := widthX n p
  W := W
  J := J n
  dec := DecT.prms n p W
  decP := DecT.pows n p
  decT := [DecT.tabs n p 0, DecT.tabs n p 1, DecT.tabs n p 2, DecT.tabs n p 3]
  bS := bStart n p
  out := OutT.prms n p W (oOf n p W E1)
  outT := [OutT.tabs n p W E1 (bposF n p W E1) 0, OutT.tabs n p W E1 (bposF n p W E1) 1,
    OutT.tabs n p W E1 (bposF n p W E1) 2, OutT.tabs n p W E1 (bposF n p W E1) 3]
  term := TermT.prms (tP n p W) (dR n p) (dT1 n p) (dT2 n p) (oT2 n p W E1) (J n) (2 * (dimL n 0 * dimL n 0))
    (bposF n p W E1 0 + (trF n p W E1 0).oF)
  termT := termTL (tP n p W)
  fin2 := [outPos n p W E1, dV n p, tPos n p W E1]
  lv := (List.range (J n)).map (lvd n p W E1)
  fin3 := [outPos2 n p W E1, J n]
  fin3T := (List.range (J n)).map (selP n p W E1)
  fin4 := [outPos3 n p W E1, J n]
  fin4T := (List.range (J n)).map (selP4 n p W E1)
  o4 := outPos4 n p W E1

/-- **The data of the program of one oracle bit**: the word sizes `W₄`, `E₁ = eJ4`. -/
def pd : PD := pdW n p (wJ4 n p) (eJ4 n p)

end Data

/-! ### The environments of the data are the environments of the blocks -/

section Eq

variable (n p : ℕ)

theorem tzL_fq (R : FqC.QPar) : tzL (fqTL R) = AsmT.fqTabs R := by
  funext t i; rcases t with _ | _ | _ | t <;> rfl

theorem tzL_row (R : RwC.RPar) : tzL (rowTL R) = AsmT.rowTabs R := by
  funext t i; rcases t with _ | _ | _ | t <;> rfl

theorem tzL_col (C : ClC.CPar) : tzL (colTL C) = AsmT.colTabs C := by
  funext t i; rcases t with _ | _ | _ | _ | _ | t <;> rfl

theorem termTz_eq (T : TmC.TPar) (top : ℕ → ℤ) : termTz (termTL T) top = AsmT.termTabs T top := by
  funext t i; rcases t with _ | _ | _ | _ | _ | t <;> simp [termTz, termTL, AsmT.termTabs]

theorem decEnvD_eq (W : ℕ) :
    decEnvD (DecT.prms n p W) (DecT.pows n p) [DecT.tabs n p 0, DecT.tabs n p 1, DecT.tabs n p 2, DecT.tabs n p 3] =
      DecT.env n p W := by
  have h : ∀ t, [DecT.tabs n p 0, DecT.tabs n p 1, DecT.tabs n p 2, DecT.tabs n p 3].getD t [] =
      DecT.tabs n p t := by
    intro t; rcases t with _ | _ | _ | _ | t <;> rfl
  simp only [decEnvD, DecT.env, h]

theorem outEnvD_eq (W E1 oO : ℕ) (bpos : ℕ → ℕ) :
    outEnvD (OutT.prms n p W oO) [OutT.tabs n p W E1 bpos 0, OutT.tabs n p W E1 bpos 1, OutT.tabs n p W E1 bpos 2,
      OutT.tabs n p W E1 bpos 3] = OutT.env n p W E1 oO bpos := by
  have h : ∀ t, [OutT.tabs n p W E1 bpos 0, OutT.tabs n p W E1 bpos 1, OutT.tabs n p W E1 bpos 2,
      OutT.tabs n p W E1 bpos 3].getD t [] = OutT.tabs n p W E1 bpos t := by
    intro t; rcases t with _ | _ | _ | _ | t <;> rfl
  simp only [outEnvD, OutT.env, h]

theorem termEnvD_eq (T : TmC.TPar) (pr p1 p2 o jz dd2 mb : ℕ) (top : ℕ → ℤ) :
    termEnvD (TermT.prms T pr p1 p2 o jz dd2 mb) (termTL T) top =
      TermT.env T pr p1 p2 o jz dd2 mb (AsmT.termTabs T top) := by
  simp only [termEnvD, TermT.env, termTz_eq]

theorem fqEnvD_eq (R : FqC.QPar) (pz o : ℕ) : fqEnvD (FqT.prms R pz o) (fqTL R) = FqT.env R pz o (AsmT.fqTabs R) := by
  simp only [fqEnvD, FqT.env, tzL_fq]

theorem rowEnvD_eq (R : RwC.RPar) (pq pm pu pok o : ℕ) :
    rowEnvD (RowT.prms R pq pm pu pok o) (rowTL R) (RowT.mgL R) = RowT.env R pq pm pu pok o (AsmT.rowTabs R) := by
  simp only [rowEnvD, RowT.env, tzL_row]; rfl

theorem colEnvD_eq (C : ClC.CPar) (pq pρ pκ pW pB o : ℕ) :
    colEnvD (ColT.prms C pq pρ pκ pW pB o) (ColT.zprms C) (colTL C) = ColT.env C pq pρ pκ pW pB o (AsmT.colTabs C) := by
  simp only [colEnvD, ColT.env, tzL_col]

theorem fpEnvD_eq (F : FPar) : fpEnvD (FPT.prms F) (FPT.zprms F) (FPT.coefL F) = FPT.env F := rfl

theorem slEnvD_eq (P : SelC.Par) : slEnvD (SelT.prms P) = SelT.env P := rfl

theorem chEnvD_eq (W E1 c B : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    chEnvD (lvd n p W E1 c).ch B (topV n p Uin) = ChainT.env n p W E1 c B Uin := rfl

theorem tprogD_eq (W E1 c b : ℕ) : tprogD (lvd n p W E1 c) b = FPT.tprogC (trF n p W E1 c) b := by
  simp only [tprogD, FPT.tprogC, lvd, fpEnvD_eq, slEnvD_eq]; rfl

theorem lv_get (W E1 : ℕ) {c : ℕ} (hc : c < J n) :
    ((List.range (J n)).map (lvd n p W E1)).getD c default = lvd n p W E1 c := getD_map_range _ _ hc

theorem chainD_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    ∀ (c : ℕ), c ≤ J n → ∀ (b : ℕ) (src : Option ℕ),
      chainD ((List.range (J n)).map (lvd n p W E1)) (topV n p Uin) c b src = ChainT.blocksC n p W E1 Uin c b src
  | 0, _, _, _ => rfl
  | c + 1, hc, b, src => by
    simp only [chainD, ChainT.blocksC, lv_get n p W E1 (show c < J n by omega), chEnvD_eq, tprogD_eq]
    have ih := fun b src => chainD_eq W E1 Uin c (by omega) b src
    simp only [ih]
    rfl

theorem lvBD_eq (W E1 i : ℕ) : lvBD (lvd n p W E1 i) = AsmT.lvBC n p W E1 i (oR3 n p W E1 + oLv n p i) := by
  simp only [lvBD, AsmT.lvBC, FqT.decC, RowT.rowC, lvd, fqEnvD_eq, rowEnvD_eq]

theorem rowsD_eq (W E1 : ℕ) : ∀ i, i ≤ J n →
    rowsD ((List.range (J n)).map (lvd n p W E1)) i = AsmT.rowsPC n p W E1 (oR3 n p W E1) i
  | 0, _ => rfl
  | i + 1, hi => by
    simp only [rowsD, AsmT.rowsPC, rowsD_eq W E1 i (by omega), lv_get n p W E1 (show i < J n by omega), lvBD_eq]

theorem colBD_eq (W E1 c : ℕ) : colBD (lvd n p W E1 c) = AsmT.colBC n p W E1 c (oR4 n p W E1 + oCl n p c) := by
  simp only [colBD, AsmT.colBC, ColT.colC, lvd, colEnvD_eq]

theorem colsD_eq (W E1 : ℕ) : ∀ c, c ≤ J n →
    colsD ((List.range (J n)).map (lvd n p W E1)) c = AsmT.colsPC n p W E1 (oR4 n p W E1) c
  | 0, _ => rfl
  | c + 1, hc => by
    simp only [colsD, AsmT.colsPC, colsD_eq W E1 c (by omega), lv_get n p W E1 (show c < J n by omega), colBD_eq]

theorem gen1D_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    gen1D (pdW n p W E1) (topV n p Uin) = AsmT.oprogC n p W E1 Uin := by
  simp only [gen1D, AsmT.oprogC, pdW, decEnvD_eq, outEnvD_eq, DecT.decC, OutT.outC,
    chainD_eq n p W E1 Uin (J n) le_rfl]

theorem gen2D_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    gen2D (pdW n p W E1) (topV n p Uin) = AsmT.oprog2C n p W E1 Uin := by
  simp only [gen2D, AsmT.oprog2C, gen1D_eq, TermT.termC]
  simp only [pdW, termEnvD_eq, AsmT.tTabs]

theorem gen3D_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    gen3D (pdW n p W E1) (topV n p Uin) = AsmT.oprog3C n p W E1 Uin := by
  simp only [gen3D, AsmT.oprog3C, gen2D_eq]
  simp only [pdW, rowsD_eq n p W E1 (J n) le_rfl]

/-- **The generator from the data is the counted assembly**: the same program at the same cost. -/
theorem genW_eq (W E1 : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    genD (pdW n p W E1) (topV n p Uin) = AsmT.oprog4C n p W E1 Uin := by
  simp only [genD, AsmT.oprog4C, gen3D_eq]
  simp only [pdW, colsD_eq n p W E1 (J n) le_rfl]

theorem genD_eq (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    genD (pd n p) (topV n p Uin) = AsmT.oprog4C n p (wJ4 n p) (eJ4 n p) Uin :=
  genW_eq n p _ _ Uin

end Eq

end GenD

end Gen

end LinearQuerySynthesis
