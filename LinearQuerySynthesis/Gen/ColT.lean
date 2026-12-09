/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.RowT
import LinearQuerySynthesis.FbCirc.ColCirc

/-!
# Counted generation: the template of the column-word block

`ColT.colT`: the template of the column-word block `ClC.CPar.Col pq pρ pκ pW pB o` (the register fields, the blocks
of the scanned matrix, the phases by rounded powering, the path rows and outputs, the mass numerators, their prefix
sums and floors, the indicators and selections, two angle searches, the record words, two gate-field blocks and the
two parities). Its environment has the seventeen fields of the block, the derived offsets and shifts, the positions,
and ten integer constants (powers of two, the numerators of the root `rootQ b_Z K` and of `1`); the integer tables
hold the powers of two and the numerators of the roots of the angle searches.

* **`ColT.colT_eval`**: the template interprets to the block.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC ClC HelpT

namespace ColT

/-- The numbers of the block. -/
def prms (C : CPar) (pq pρ pκ pW pB o : ℕ) : List ℕ := [C.W, C.k, C.s, C.L, C.K, C.eV, C.bZ, C.bR, C.qQ, C.bB, C.prec, C.K₁, C.K₂, C.Kh, C.bF, C.eSc, C.Ps, C.d, C.D, C.Q, C.nZ, C.eM, C.nA, C.oDs, C.oCs, C.oZ, C.oX, C.oU, C.oG, C.oM, C.oP, C.oF, C.oE, C.oE2, C.oS, C.nPre, C.eSc + 1, C.qQ + C.K₂ + C.K₁, 2 * C.bZ, 2 * C.bZ + C.eV - C.bR, C.bZ + C.eV, C.bZ + C.eV - C.bR, C.eM - C.qQ, C.Q + 1, 2 ^ C.bB, C.L * C.k, C.D + 1, pq, pρ, pκ, pW, pB, o, C.oA1 o, C.oA2 o, C.oR o, C.oG1 o, C.oG2 o, C.pIdx (C.oA1 o), C.pIdx (C.oA2 o), GtC.pH C.qQ (C.oG1 o), GtC.pR C.qQ C.bF (C.oG1 o), GtC.pH C.qQ (C.oG2 o), GtC.pR C.qQ C.bF (C.oG2 o), C.K₁ + C.K₂, C.K₁ + C.K₂ + C.Kh, 2 ^ C.prec, 2 ^ (C.bB - 1), 2 ^ GtC.sF C.bF, 4 ^ GtC.sF C.bF, 2 ^ GtC.pF C.bF, 2 ^ (C.bF - 1), 2 ^ C.bF]

/-- The integer constants of the block. -/
def zprms (C : CPar) : List ℤ := [2 ^ C.eSc, 2 ^ C.qQ, (C.k : ℤ) - 1, (C.d : ℤ) - 1, 2 * (C.D : ℤ) - 1, C.one, C.wre - C.one, C.wim, 2 ^ (2 * C.bR), 2 ^ (C.qQ - C.eM)]

/-- The tables of the block: the powers of two (table `0`), the numerators of the roots of the angle searches of the
block (tables `1`, `2`) and of the gate-field blocks (tables `3`, `4`). -/
structure Tabs (C : CPar) (tabs : ℕ → ℕ → ℤ) : Prop where
  pw : ∀ i < GtC.Ks C.qQ C.bF, tabs 0 i = 2 ^ i
  pwa : ∀ i < AngC.nS C.bB, tabs 0 i = 2 ^ i
  are : ∀ s < AngC.nS C.bB, tabs 1 s = AngC.rre C.prec (s + 3)
  aim : ∀ s < AngC.nS C.bB, tabs 2 s = AngC.rim C.prec (s + 3)
  gre : ∀ s < AngC.nS C.bF, tabs 3 s = AngC.rre (GtC.pF C.bF) (s + 3)
  gim : ∀ s < AngC.nS C.bF, tabs 4 s = AngC.rim (GtC.pF C.bF) (s + 3)

/-- The environment of the block. -/
def env (C : CPar) (pq pρ pκ pW pB o : ℕ) (tabs : ℕ → ℕ → ℤ) : Env :=
  { en := fun i => (prms C pq pρ pκ pW pB o).getD i 0, ez := fun i => (zprms C).getD i 0, tz := tabs }

section Prm

variable (C : CPar) (pq pρ pκ pW pB o : ℕ) (tabs : ℕ → ℕ → ℤ)

@[simp] theorem en0 : (env C pq pρ pκ pW pB o tabs).en 0 = C.W := rfl
@[simp] theorem en1 : (env C pq pρ pκ pW pB o tabs).en 1 = C.k := rfl
@[simp] theorem en2 : (env C pq pρ pκ pW pB o tabs).en 2 = C.s := rfl
@[simp] theorem en3 : (env C pq pρ pκ pW pB o tabs).en 3 = C.L := rfl
@[simp] theorem en4 : (env C pq pρ pκ pW pB o tabs).en 4 = C.K := rfl
@[simp] theorem en5 : (env C pq pρ pκ pW pB o tabs).en 5 = C.eV := rfl
@[simp] theorem en6 : (env C pq pρ pκ pW pB o tabs).en 6 = C.bZ := rfl
@[simp] theorem en7 : (env C pq pρ pκ pW pB o tabs).en 7 = C.bR := rfl
@[simp] theorem en8 : (env C pq pρ pκ pW pB o tabs).en 8 = C.qQ := rfl
@[simp] theorem en9 : (env C pq pρ pκ pW pB o tabs).en 9 = C.bB := rfl
@[simp] theorem en10 : (env C pq pρ pκ pW pB o tabs).en 10 = C.prec := rfl
@[simp] theorem en11 : (env C pq pρ pκ pW pB o tabs).en 11 = C.K₁ := rfl
@[simp] theorem en12 : (env C pq pρ pκ pW pB o tabs).en 12 = C.K₂ := rfl
@[simp] theorem en13 : (env C pq pρ pκ pW pB o tabs).en 13 = C.Kh := rfl
@[simp] theorem en14 : (env C pq pρ pκ pW pB o tabs).en 14 = C.bF := rfl
@[simp] theorem en15 : (env C pq pρ pκ pW pB o tabs).en 15 = C.eSc := rfl
@[simp] theorem en16 : (env C pq pρ pκ pW pB o tabs).en 16 = C.Ps := rfl
@[simp] theorem en17 : (env C pq pρ pκ pW pB o tabs).en 17 = C.d := rfl
@[simp] theorem en18 : (env C pq pρ pκ pW pB o tabs).en 18 = C.D := rfl
@[simp] theorem en19 : (env C pq pρ pκ pW pB o tabs).en 19 = C.Q := rfl
@[simp] theorem en20 : (env C pq pρ pκ pW pB o tabs).en 20 = C.nZ := rfl
@[simp] theorem en21 : (env C pq pρ pκ pW pB o tabs).en 21 = C.eM := rfl
@[simp] theorem en22 : (env C pq pρ pκ pW pB o tabs).en 22 = C.nA := rfl
@[simp] theorem en23 : (env C pq pρ pκ pW pB o tabs).en 23 = C.oDs := rfl
@[simp] theorem en24 : (env C pq pρ pκ pW pB o tabs).en 24 = C.oCs := rfl
@[simp] theorem en25 : (env C pq pρ pκ pW pB o tabs).en 25 = C.oZ := rfl
@[simp] theorem en26 : (env C pq pρ pκ pW pB o tabs).en 26 = C.oX := rfl
@[simp] theorem en27 : (env C pq pρ pκ pW pB o tabs).en 27 = C.oU := rfl
@[simp] theorem en28 : (env C pq pρ pκ pW pB o tabs).en 28 = C.oG := rfl
@[simp] theorem en29 : (env C pq pρ pκ pW pB o tabs).en 29 = C.oM := rfl
@[simp] theorem en30 : (env C pq pρ pκ pW pB o tabs).en 30 = C.oP := rfl
@[simp] theorem en31 : (env C pq pρ pκ pW pB o tabs).en 31 = C.oF := rfl
@[simp] theorem en32 : (env C pq pρ pκ pW pB o tabs).en 32 = C.oE := rfl
@[simp] theorem en33 : (env C pq pρ pκ pW pB o tabs).en 33 = C.oE2 := rfl
@[simp] theorem en34 : (env C pq pρ pκ pW pB o tabs).en 34 = C.oS := rfl
@[simp] theorem en35 : (env C pq pρ pκ pW pB o tabs).en 35 = C.nPre := rfl
@[simp] theorem en36 : (env C pq pρ pκ pW pB o tabs).en 36 = C.eSc + 1 := rfl
@[simp] theorem en37 : (env C pq pρ pκ pW pB o tabs).en 37 = C.qQ + C.K₂ + C.K₁ := rfl
@[simp] theorem en38 : (env C pq pρ pκ pW pB o tabs).en 38 = 2 * C.bZ := rfl
@[simp] theorem en39 : (env C pq pρ pκ pW pB o tabs).en 39 = 2 * C.bZ + C.eV - C.bR := rfl
@[simp] theorem en40 : (env C pq pρ pκ pW pB o tabs).en 40 = C.bZ + C.eV := rfl
@[simp] theorem en41 : (env C pq pρ pκ pW pB o tabs).en 41 = C.bZ + C.eV - C.bR := rfl
@[simp] theorem en42 : (env C pq pρ pκ pW pB o tabs).en 42 = C.eM - C.qQ := rfl
@[simp] theorem en43 : (env C pq pρ pκ pW pB o tabs).en 43 = C.Q + 1 := rfl
@[simp] theorem en44 : (env C pq pρ pκ pW pB o tabs).en 44 = 2 ^ C.bB := rfl
@[simp] theorem en45 : (env C pq pρ pκ pW pB o tabs).en 45 = C.L * C.k := rfl
@[simp] theorem en46 : (env C pq pρ pκ pW pB o tabs).en 46 = C.D + 1 := rfl
@[simp] theorem en47 : (env C pq pρ pκ pW pB o tabs).en 47 = pq := rfl
@[simp] theorem en48 : (env C pq pρ pκ pW pB o tabs).en 48 = pρ := rfl
@[simp] theorem en49 : (env C pq pρ pκ pW pB o tabs).en 49 = pκ := rfl
@[simp] theorem en50 : (env C pq pρ pκ pW pB o tabs).en 50 = pW := rfl
@[simp] theorem en51 : (env C pq pρ pκ pW pB o tabs).en 51 = pB := rfl
@[simp] theorem en52 : (env C pq pρ pκ pW pB o tabs).en 52 = o := rfl
@[simp] theorem en53 : (env C pq pρ pκ pW pB o tabs).en 53 = C.oA1 o := rfl
@[simp] theorem en54 : (env C pq pρ pκ pW pB o tabs).en 54 = C.oA2 o := rfl
@[simp] theorem en55 : (env C pq pρ pκ pW pB o tabs).en 55 = C.oR o := rfl
@[simp] theorem en56 : (env C pq pρ pκ pW pB o tabs).en 56 = C.oG1 o := rfl
@[simp] theorem en57 : (env C pq pρ pκ pW pB o tabs).en 57 = C.oG2 o := rfl
@[simp] theorem en58 : (env C pq pρ pκ pW pB o tabs).en 58 = C.pIdx (C.oA1 o) := rfl
@[simp] theorem en59 : (env C pq pρ pκ pW pB o tabs).en 59 = C.pIdx (C.oA2 o) := rfl
@[simp] theorem en60 : (env C pq pρ pκ pW pB o tabs).en 60 = GtC.pH C.qQ (C.oG1 o) := rfl
@[simp] theorem en61 : (env C pq pρ pκ pW pB o tabs).en 61 = GtC.pR C.qQ C.bF (C.oG1 o) := rfl
@[simp] theorem en62 : (env C pq pρ pκ pW pB o tabs).en 62 = GtC.pH C.qQ (C.oG2 o) := rfl
@[simp] theorem en63 : (env C pq pρ pκ pW pB o tabs).en 63 = GtC.pR C.qQ C.bF (C.oG2 o) := rfl
@[simp] theorem en64 : (env C pq pρ pκ pW pB o tabs).en 64 = C.K₁ + C.K₂ := rfl
@[simp] theorem en65 : (env C pq pρ pκ pW pB o tabs).en 65 = C.K₁ + C.K₂ + C.Kh := rfl
@[simp] theorem en66 : (env C pq pρ pκ pW pB o tabs).en 66 = 2 ^ C.prec := rfl
@[simp] theorem en67 : (env C pq pρ pκ pW pB o tabs).en 67 = 2 ^ (C.bB - 1) := rfl
@[simp] theorem en68 : (env C pq pρ pκ pW pB o tabs).en 68 = 2 ^ GtC.sF C.bF := rfl
@[simp] theorem en69 : (env C pq pρ pκ pW pB o tabs).en 69 = 4 ^ GtC.sF C.bF := rfl
@[simp] theorem en70 : (env C pq pρ pκ pW pB o tabs).en 70 = 2 ^ GtC.pF C.bF := rfl
@[simp] theorem en71 : (env C pq pρ pκ pW pB o tabs).en 71 = 2 ^ (C.bF - 1) := rfl
@[simp] theorem en72 : (env C pq pρ pκ pW pB o tabs).en 72 = 2 ^ C.bF := rfl

@[simp] theorem ez0 : (env C pq pρ pκ pW pB o tabs).ez 0 = 2 ^ C.eSc := rfl
@[simp] theorem ez1 : (env C pq pρ pκ pW pB o tabs).ez 1 = 2 ^ C.qQ := rfl
@[simp] theorem ez2 : (env C pq pρ pκ pW pB o tabs).ez 2 = (C.k : ℤ) - 1 := rfl
@[simp] theorem ez3 : (env C pq pρ pκ pW pB o tabs).ez 3 = (C.d : ℤ) - 1 := rfl
@[simp] theorem ez4 : (env C pq pρ pκ pW pB o tabs).ez 4 = 2 * (C.D : ℤ) - 1 := rfl
@[simp] theorem ez5 : (env C pq pρ pκ pW pB o tabs).ez 5 = C.one := rfl
@[simp] theorem ez6 : (env C pq pρ pκ pW pB o tabs).ez 6 = C.wre - C.one := rfl
@[simp] theorem ez7 : (env C pq pρ pκ pW pB o tabs).ez 7 = C.wim := rfl
@[simp] theorem ez8 : (env C pq pρ pκ pW pB o tabs).ez 8 = 2 ^ (2 * C.bR) := rfl
@[simp] theorem ez9 : (env C pq pρ pκ pW pB o tabs).ez 9 = 2 ^ (C.qQ - C.eM) := rfl

@[simp] theorem tz_eq : (env C pq pρ pκ pW pB o tabs).tz = tabs := rfl

theorem tabOK : (env C pq pρ pκ pW pB o tabs).TabOK := fun _ _ => le_rfl

end Prm

/-- `eqW W x y` -/
def eqWT (x y : TE) : TE := .mul (FPT.geZG (.prm 0) (.sub x y)) (FPT.geZG (.prm 0) (.sub y x))

/-! ### Positions -/

def wPT (p c q : NE) : NE := .add (.prm 50) (.add (.mul (l 2) (.add (.mul p (.prm 17)) c)) q)
def bPT (j i : NE) : NE := .add (.prm 51) (.add (.mul j (.prm 16)) i)
def dsPT (j l' q : NE) : NE := .add (.add (.prm 52) (.prm 23)) (.add (.mul (l 2) (.add (.mul j (.prm 2)) l')) q)
def csPT (j a q : NE) : NE := .add (.add (.prm 52) (.prm 24)) (.add (.mul (l 2) (.add (.mul j (.prm 1)) a)) q)
def zbPT (j : NE) : NE := .add (.add (.prm 52) (.prm 25)) (.mul j (.prm 20))
def vZT (j m q : NE) : NE := .add (zbPT j) (.add (.mul (l 6) m) q)
def sZT (j m f : NE) : NE := .add (zbPT j) (.add (.add (l 2) (.mul (l 6) m)) f)
def xPT (j l' q : NE) : NE := .add (.add (.prm 52) (.prm 26)) (.add (.mul (l 2) (.add (.mul j (.prm 2)) l')) q)
def uPT (h j q : NE) : NE := .add (.add (.prm 52) (.prm 27)) (.add (.mul (l 2) (.add (.mul h (.prm 2)) j)) q)
def gPT (h a q : NE) : NE := .add (.add (.prm 52) (.prm 28)) (.add (.mul (l 2) (.add (.mul h (.prm 1)) a)) q)
def mPT (x : NE) : NE := .add (.add (.prm 52) (.prm 29)) x
def pPT (x : NE) : NE := .add (.add (.prm 52) (.prm 30)) x
def fPT (x : NE) : NE := .add (.add (.prm 52) (.prm 31)) x
def ePT (x : NE) : NE := .add (.add (.prm 52) (.prm 32)) x
def e2PT (x : NE) : NE := .add (.add (.prm 52) (.prm 33)) x
def sPT (j : NE) : NE := .add (.add (.prm 52) (.prm 34)) j

/-! ### The words -/

/-- `mixE o q x y` -/
def mixET (q : NE) (x y : TE) : TE :=
  .ite .eq q (l 0) (.add (.mul (.var (.add (.prm 52) (l 6))) x) (.mul (.sub (.cst (zl 1)) (.var (.add (.prm 52) (l 6)))) y))
    (.sub (.mul (.var (.add (.prm 52) (l 6))) x) (.mul (.sub (.cst (zl 1)) (.var (.add (.prm 52) (l 6)))) y))

/-- `aE pq pρ pκ o u` -/
def aET (u : NE) : TE :=
  .ite .eq u (l 0) (.sar (.var (.prm 47)) (.prm 36)) <|
  .ite .eq u (l 1) (.sub (.var (.prm 52)) (.mul (.cst (.prm 0)) (.sar (.var (.prm 52)) (.prm 15)))) <|
  .ite .eq u (l 2) (.sub (.var (.add (.prm 52) (l 1))) (.mul (.cst (.prm 1)) (.sar (.var (.add (.prm 52) (l 1))) (.prm 8)))) <|
  .ite .eq u (l 3) (.sar (.var (.add (.prm 52) (l 1))) (.prm 37)) <|
  .ite .eq u (l 4) (FPT.geZG (.prm 0) (.sub (.cst (.prm 2)) (.var (.prm 48)))) <|
  .ite .eq u (l 5) (.mul (FPT.geZG (.prm 0) (.sub (.var (.prm 48)) (.cst (.ofN (.prm 1))))) (FPT.geZG (.prm 0) (.sub (.cst (.prm 3)) (.var (.prm 48))))) <|
  .ite .eq u (l 6) (FPT.geZG (.prm 0) (.sub (.cst (zl 3)) (.var (.prm 49)))) <|
  .ite .eq u (l 7) (.sar (.var (.add (.prm 52) (l 3))) (l 1)) <|
  .ite .eq u (l 8) (.sub (.var (.add (.prm 52) (l 3))) (.mul (.cst (zl 2)) (.var (.add (.prm 52) (l 7))))) <|
  .ite .eq u (l 9) (.mul (FPT.geZG (.prm 0) (.sub (.cst (.prm 4)) (.var (.add (.prm 52) (l 3))))) (.sub (.cst (zl 1)) (.var (.add (.prm 52) (l 8))))) <|
  eqWT (.var (.prm 48)) (.cst (.ofN (.sub u (l 10))))

/-- `dsE pW o v` -/
def dsET (v : NE) : TE :=
  mixET (.mod v (l 2)) (.var (wPT (.add (.prm 1) (.div (.div v (l 2)) (.prm 2))) (.add (.prm 1) (.mod (.div v (l 2)) (.prm 2))) (.mod v (l 2))))
    (.var (wPT (.add (.prm 1) (.mod (.div v (l 2)) (.prm 2))) (.add (.prm 1) (.div (.div v (l 2)) (.prm 2))) (.mod v (l 2))))

/-- `csE pW o v` -/
def csET (v : NE) : TE :=
  mixET (.mod v (l 2)) (.var (wPT (.add (.prm 1) (.div (.div v (l 2)) (.prm 1))) (.mod (.div v (l 2)) (.prm 1)) (.mod v (l 2))))
    (.var (wPT (.mod (.div v (l 2)) (.prm 1)) (.add (.prm 1) (.div (.div v (l 2)) (.prm 1))) (.mod v (l 2))))

/-- `zStep pB o j m f` -/
def zStepT (j m f : NE) : TE :=
  .ite .eq f (l 0) (.add (.cst (.prm 5)) (.mul (.var (bPT j (.sub (.sub (.prm 4) (l 1)) m))) (.cst (.prm 6)))) <|
  .ite .eq f (l 1) (.mul (.var (bPT j (.sub (.sub (.prm 4) (l 1)) m))) (.cst (.prm 7))) <|
  .ite .eq f (l 2) (.sub (.mul (.var (vZT j m (l 0))) (.var (vZT j m (l 0)))) (.mul (.var (vZT j m (l 1))) (.var (vZT j m (l 1))))) <|
  .ite .eq f (l 3) (.mul (.cst (zl 2)) (.mul (.var (vZT j m (l 0))) (.var (vZT j m (l 1))))) <|
  .ite .eq f (l 4) (.sar (.sub (.mul (.var (sZT j m (l 2))) (.var (sZT j m (l 0)))) (.mul (.var (sZT j m (l 3))) (.var (sZT j m (l 1))))) (.prm 38)) <|
  .sar (.add (.mul (.var (sZT j m (l 2))) (.var (sZT j m (l 1)))) (.mul (.var (sZT j m (l 3))) (.var (sZT j m (l 0))))) (.prm 38)

/-- `zE pB o v` -/
def zET (v : NE) : TE :=
  .ite .eq (.mod v (.prm 20)) (l 0) (.cst (.prm 5)) <|
  .ite .eq (.mod v (.prm 20)) (l 1) (.cst (zl 0)) <|
  zStepT (.div v (.prm 20)) (.div (.sub (.mod v (.prm 20)) (l 2)) (l 6)) (.mod (.sub (.mod v (.prm 20)) (l 2)) (l 6))

/-- `xE o v` -/
def xET (v : NE) : TE :=
  SelT.cmulT (.mod v (l 2)) (.var (dsPT (.div (.div v (l 2)) (.prm 2)) (.mod (.div v (l 2)) (.prm 2)) (l 0)))
    (.var (dsPT (.div (.div v (l 2)) (.prm 2)) (.mod (.div v (l 2)) (.prm 2)) (l 1)))
    (.var (vZT (.mod (.div v (l 2)) (.prm 2)) (.prm 4) (l 0))) (.var (vZT (.mod (.div v (l 2)) (.prm 2)) (.prm 4) (l 1)))

/-- `shU h` -/
def shUT (h : NE) : NE := .ite .eq h (l 0) (.prm 39) (.prm 40)

/-- `shG h` -/
def shGT (h : NE) : NE := .ite .eq h (l 0) (.prm 41) (.prm 5)

/-- `uE o v`, the loop variable at depth `kk`. -/
def uET (kk : ℕ) (v : NE) : TE :=
  .ite .eq (.div (.div v (l 2)) (.prm 2)) (l 0)
    (.mul (.var (.add (.prm 52) (.add (.add (l 10) (.prm 1)) (.mod (.div v (l 2)) (.prm 2))))) (.var (vZT (.mod (.div v (l 2)) (.prm 2)) (.prm 4) (.mod v (l 2)))))
    (.sar (.sum (.prm 2) (SelT.cmulT (.mod v (l 2))
        (.var (uPT (.sub (.div (.div v (l 2)) (.prm 2)) (l 1)) (.lv kk) (l 0)))
        (.var (uPT (.sub (.div (.div v (l 2)) (.prm 2)) (l 1)) (.lv kk) (l 1)))
        (.var (xPT (.lv kk) (.mod (.div v (l 2)) (.prm 2)) (l 0)))
        (.var (xPT (.lv kk) (.mod (.div v (l 2)) (.prm 2)) (l 1)))))
      (shUT (.sub (.div (.div v (l 2)) (.prm 2)) (l 1))))

/-- `gE o v`, the loop variable at depth `kk`. -/
def gET (kk : ℕ) (v : NE) : TE :=
  .sar (.sum (.prm 2) (SelT.cmulT (.mod v (l 2))
      (.var (uPT (.div (.div v (l 2)) (.prm 1)) (.lv kk) (l 0)))
      (.var (uPT (.div (.div v (l 2)) (.prm 1)) (.lv kk) (l 1)))
      (.var (csPT (.lv kk) (.mod (.div v (l 2)) (.prm 1)) (l 0)))
      (.var (csPT (.lv kk) (.mod (.div v (l 2)) (.prm 1)) (l 1)))))
    (shGT (.div (.div v (l 2)) (.prm 1)))

/-- `mE o x` -/
def mET (x : NE) : TE :=
  .ite .lt x (.prm 1) (.mul (.var (.add (.prm 52) (.add (l 10) x))) (.cst (.prm 8))) <|
  .mul (.var (.add (.prm 52) (l 5))) (.mul (.cst (.ofN (.add (.div (.sub x (.prm 1)) (.prm 1)) (l 1))))
    (.add (.mul (.var (gPT (.div (.sub x (.prm 1)) (.prm 1)) (.mod (.sub x (.prm 1)) (.prm 1)) (l 0))) (.var (gPT (.div (.sub x (.prm 1)) (.prm 1)) (.mod (.sub x (.prm 1)) (.prm 1)) (l 0))))
      (.mul (.var (gPT (.div (.sub x (.prm 1)) (.prm 1)) (.mod (.sub x (.prm 1)) (.prm 1)) (l 1))) (.var (gPT (.div (.sub x (.prm 1)) (.prm 1)) (.mod (.sub x (.prm 1)) (.prm 1)) (l 1))))))

/-- `pE o x` -/
def pET (x : NE) : TE := .ite .eq x (l 0) (.cst (zl 0)) (.add (.var (pPT (.sub x (l 1)))) (.var (mPT (.sub x (l 1)))))

/-- `shE e` -/
def shET (e : TE) : TE := .ite .le (.prm 21) (.prm 8) (.mul e (.cst (.prm 9))) (.sar e (.prm 42))

/-- `fE o x` -/
def fET (x : NE) : TE := shET (.var (pPT x))

/-- `fR o x` -/
def fRT (x : NE) : TE := .ite .lt x (.prm 18) (.var (fPT (.add x (l 1)))) (.cst (.ofN (.prm 19)))

/-- `eE o x` -/
def eET (x : NE) : TE :=
  .ite .lt x (.prm 18)
    (.mul (FPT.geZG (.prm 0) (.sub (.var (.add (.prm 52) (l 2))) (.var (fPT x))))
      (FPT.geZG (.prm 0) (.sub (.sub (.var (fPT (.add x (l 1)))) (.cst (zl 1))) (.var (.add (.prm 52) (l 2))))))
    (FPT.geZG (.prm 0) (.sub (.var (.add (.prm 52) (l 2))) (.var (fPT (.prm 18)))))

/-- `e2E o x` -/
def e2ET (x : NE) : TE :=
  .ite .lt x (.prm 18) (.mul (.var (.add (.prm 52) (l 9))) (eqWT (.var (.add (.prm 52) (l 7))) (.cst (.ofN x))))
    (.sub (.cst (zl 1)) (.var (.add (.prm 52) (l 9))))

/-- `codeN x` -/
def codeNT (x : NE) : NE := .ite .lt x (.prm 18) (.mul (l 2) x) (l 1)

/-- `wS pe o b j`, the loop variable at depth `kk`. -/
def wST (kk : ℕ) (pe : NE → NE) (b j : NE) : TE :=
  .ite .eq j (l 0) (.sum (.prm 46) (.mul (.var (pe (.lv kk))) (.var (fPT (.lv kk))))) <|
  .ite .eq j (l 1) (.sum (.prm 46) (.mul (.var (pe (.lv kk))) (fRT (.lv kk)))) <|
  .ite .eq j (l 2) (.sub (.var (sPT (.add b (l 1)))) (.var (sPT b))) <|
  .ite .eq j (l 3) (.sum (.prm 45) (.mul (.var (pe (.add (.prm 1) (.lv kk)))) (.var (gPT (.div (.lv kk) (.prm 1)) (.mod (.lv kk) (.prm 1)) (l 0))))) <|
  .ite .eq j (l 4) (.sub (.cst (zl 0)) (.sum (.prm 45) (.mul (.var (pe (.add (.prm 1) (.lv kk)))) (.var (gPT (.div (.lv kk) (.prm 1)) (.mod (.lv kk) (.prm 1)) (l 1)))))) <|
  .mul (.var (.add (.prm 52) (l 5))) (.sum (.prm 45) (.var (pe (.add (.prm 1) (.lv kk)))))

/-- `sE o j`, the loop variable at depth `kk`. -/
def sET (kk : ℕ) (j : NE) : TE :=
  .ite .eq j (l 0) (.sum (.prm 46) (.mul (.var (ePT (.lv kk))) (.cst (.ofN (codeNT (.lv kk)))))) <|
  .ite .lt j (l 7) (wST kk ePT (l 1) (.sub j (l 1))) <|
  wST kk e2PT (l 7) (.sub j (l 7))

/-- `preE pq pρ pκ pW pB o u`, the loop variable at depth `kk`. -/
def preET (kk : ℕ) (u : NE) : TE :=
  .ite .lt u (.prm 22) (aET u) <|
  .ite .lt u (.prm 24) (dsET (.sub u (.prm 23))) <|
  .ite .lt u (.prm 25) (csET (.sub u (.prm 24))) <|
  .ite .lt u (.prm 26) (zET (.sub u (.prm 25))) <|
  .ite .lt u (.prm 27) (xET (.sub u (.prm 26))) <|
  .ite .lt u (.prm 28) (uET kk (.sub u (.prm 27))) <|
  .ite .lt u (.prm 29) (gET kk (.sub u (.prm 28))) <|
  .ite .lt u (.prm 30) (mET (.sub u (.prm 29))) <|
  .ite .lt u (.prm 31) (pET (.sub u (.prm 30))) <|
  .ite .lt u (.prm 32) (fET (.sub u (.prm 31))) <|
  .ite .lt u (.prm 33) (eET (.sub u (.prm 32))) <|
  .ite .lt u (.prm 34) (e2ET (.sub u (.prm 33))) <|
  sET kk (.sub u (.prm 34))

/-- `recE pfl pidx plen pleft` -/
def recET (pfl pidx plen pleft : NE) : TE :=
  .add (.mul (.var pfl) (.var pidx)) (.mul (.cst (.ofN (.prm 44))) (.add (.var plen) (.mul (.cst (.ofN (.prm 43))) (.var pleft))))

/-- `rE o u` -/
def rET (u : NE) : TE :=
  .ite .eq u (l 0) (recET (sPT (l 6)) (.prm 58) (sPT (l 3)) (sPT (l 1))) (recET (sPT (l 12)) (.prm 59) (sPT (l 9)) (sPT (l 7)))

/-- `tE o u`, the loop variable at depth `kk`. -/
def tET (kk : ℕ) (u : NE) : TE :=
  .ite .eq u (l 0)
    (.add (.add (.add (TermT.bitDotT kk (sPT (l 0)) (l 0) (.prm 11)) (TermT.bitDotT kk (.prm 55) (.prm 11) (.prm 12)))
      (TermT.bitDotT kk (.prm 60) (.prm 64) (.prm 13))) (TermT.bitDotT kk (.prm 61) (.prm 65) (.prm 14)))
    (.add (.add (TermT.bitDotT kk (.add (.prm 55) (l 1)) (.prm 11) (.prm 12)) (TermT.bitDotT kk (.prm 62) (.prm 64) (.prm 13)))
      (TermT.bitDotT kk (.prm 63) (.prm 65) (.prm 14)))

/-! ### The parts -/

/-- The words before the angle blocks. -/
def preP : PE := .ofFn (.prm 35) (preET 1 (.lv 0))

/-- The first angle search. -/
def ang1P : PE := angT 0 (.prm 0) (.prm 9) (sPT (l 4)) (sPT (l 5)) (.prm 53) (.prm 66) (.prm 67) (.prm 44) 1 2 0

/-- The second angle search. -/
def ang2P : PE := angT 0 (.prm 0) (.prm 9) (sPT (l 10)) (sPT (l 11)) (.prm 54) (.prm 66) (.prm 67) (.prm 44) 1 2 0

/-- The two record words. -/
def recP : PE := .ofFn (l 2) (rET (.lv 0))

/-- The first gate-field block. -/
def gate1P : PE := gateT 0 (.prm 0) (.prm 8) (.prm 14) (sPT (l 3)) (.prm 56) (.prm 68) (.prm 69) (.prm 70) (.prm 71) (.prm 72) 3 4 0

/-- The second gate-field block. -/
def gate2P : PE := gateT 0 (.prm 0) (.prm 8) (.prm 14) (sPT (l 9)) (.prm 57) (.prm 68) (.prm 69) (.prm 70) (.prm 71) (.prm 72) 3 4 0

/-- The two parity words. -/
def outP : PE := .ofFn (l 2) (tET 1 (.lv 0))

/-- **The template of the column-word block.** -/
def colT : PE := .app (.app (.app (.app (.app (.app preP ang1P) ang2P) recP) gate1P) gate2P) outP

/-! ### The template interprets to the block -/

section Val

variable (C : CPar) (pq pρ pκ pW pB o : ℕ) (tabs : ℕ → ℕ → ℤ)

local notation "𝔼" => env C pq pρ pκ pW pB o tabs

theorem eqWT_eval (ctx : List ℕ) (x y : TE) :
    (eqWT x y).eval 𝔼 ctx = Prm.eqW C.W (x.eval 𝔼 ctx) (y.eval 𝔼 ctx) := by
  simp [eqWT, TE.eval, NE.eval, Prm.eqW]

theorem wPT_eval (ctx : List ℕ) (p c q : NE) :
    (wPT p c q).eval 𝔼 ctx = C.wP pW (p.eval 𝔼 ctx) (c.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [wPT, NE.eval, CPar.wP]
theorem bPT_eval (ctx : List ℕ) (j i : NE) : (bPT j i).eval 𝔼 ctx = C.bP pB (j.eval 𝔼 ctx) (i.eval 𝔼 ctx) := by
  simp [bPT, NE.eval, CPar.bP]
theorem dsPT_eval (ctx : List ℕ) (j l' q : NE) :
    (dsPT j l' q).eval 𝔼 ctx = C.dsP o (j.eval 𝔼 ctx) (l'.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [dsPT, NE.eval, CPar.dsP]
theorem csPT_eval (ctx : List ℕ) (j a q : NE) :
    (csPT j a q).eval 𝔼 ctx = C.csP o (j.eval 𝔼 ctx) (a.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [csPT, NE.eval, CPar.csP]
theorem vZT_eval (ctx : List ℕ) (j m q : NE) :
    (vZT j m q).eval 𝔼 ctx = C.vZ o (j.eval 𝔼 ctx) (m.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [vZT, zbPT, NE.eval, CPar.vZ, CPar.zbP]
theorem sZT_eval (ctx : List ℕ) (j m f : NE) :
    (sZT j m f).eval 𝔼 ctx = C.sZ o (j.eval 𝔼 ctx) (m.eval 𝔼 ctx) (f.eval 𝔼 ctx) := by
  simp [sZT, zbPT, NE.eval, CPar.sZ, CPar.zbP]
theorem xPT_eval (ctx : List ℕ) (j l' q : NE) :
    (xPT j l' q).eval 𝔼 ctx = C.xP o (j.eval 𝔼 ctx) (l'.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [xPT, NE.eval, CPar.xP]
theorem uPT_eval (ctx : List ℕ) (h j q : NE) :
    (uPT h j q).eval 𝔼 ctx = C.uP o (h.eval 𝔼 ctx) (j.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [uPT, NE.eval, CPar.uP]
theorem gPT_eval (ctx : List ℕ) (h a q : NE) :
    (gPT h a q).eval 𝔼 ctx = C.gP o (h.eval 𝔼 ctx) (a.eval 𝔼 ctx) (q.eval 𝔼 ctx) := by
  simp [gPT, NE.eval, CPar.gP]
theorem mPT_eval (ctx : List ℕ) (x : NE) : (mPT x).eval 𝔼 ctx = C.mP o (x.eval 𝔼 ctx) := by
  simp [mPT, NE.eval, CPar.mP]
theorem pPT_eval (ctx : List ℕ) (x : NE) : (pPT x).eval 𝔼 ctx = C.pP o (x.eval 𝔼 ctx) := by
  simp [pPT, NE.eval, CPar.pP]
theorem fPT_eval (ctx : List ℕ) (x : NE) : (fPT x).eval 𝔼 ctx = C.fP o (x.eval 𝔼 ctx) := by
  simp [fPT, NE.eval, CPar.fP]
theorem ePT_eval (ctx : List ℕ) (x : NE) : (ePT x).eval 𝔼 ctx = C.eP o (x.eval 𝔼 ctx) := by
  simp [ePT, NE.eval, CPar.eP]
theorem e2PT_eval (ctx : List ℕ) (x : NE) : (e2PT x).eval 𝔼 ctx = C.e2P o (x.eval 𝔼 ctx) := by
  simp [e2PT, NE.eval, CPar.e2P]
theorem sPT_eval (ctx : List ℕ) (j : NE) : (sPT j).eval 𝔼 ctx = C.sP o (j.eval 𝔼 ctx) := by
  simp [sPT, NE.eval, CPar.sP]

theorem mixET_eval (ctx : List ℕ) (q : NE) (x y : TE) :
    (mixET q x y).eval 𝔼 ctx = mixE o (q.eval 𝔼 ctx) (x.eval 𝔼 ctx) (y.eval 𝔼 ctx) := by
  simp only [mixET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, mixE, en52, Nat.cast_one]

theorem aET_eval (ctx : List ℕ) (u : NE) : (aET u).eval 𝔼 ctx = C.aE pq pρ pκ o (u.eval 𝔼 ctx) := by
  simp only [aET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, eqWT_eval, FPT.geZG_eval, en0, en1, en47, en48, en49, en52,
    en36, en15, en8, en37, ez0, ez1, ez2, ez3, ez4]
  generalize u.eval 𝔼 ctx = x
  match x with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | 8 => rfl
  | 9 => rfl
  | c + 10 => simp [CPar.aE]

theorem dsET_eval (ctx : List ℕ) (v : NE) : (dsET v).eval 𝔼 ctx = C.dsE pW o (v.eval 𝔼 ctx) := by
  simp only [dsET, mixET_eval, TE.eval, NE.eval, wPT_eval, CPar.dsE, en1, en2]

theorem csET_eval (ctx : List ℕ) (v : NE) : (csET v).eval 𝔼 ctx = C.csE pW o (v.eval 𝔼 ctx) := by
  simp only [csET, mixET_eval, TE.eval, NE.eval, wPT_eval, CPar.csE, en1]

theorem zStepT_eval (ctx : List ℕ) (j m f : NE) :
    (zStepT j m f).eval 𝔼 ctx = C.zStep pB o (j.eval 𝔼 ctx) (m.eval 𝔼 ctx) (f.eval 𝔼 ctx) := by
  simp only [zStepT, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, bPT_eval, vZT_eval, sZT_eval, CPar.zStep, en4, en38,
    ez5, ez6, ez7, Nat.cast_ofNat]

theorem zET_eval (ctx : List ℕ) (v : NE) : (zET v).eval 𝔼 ctx = C.zE pB o (v.eval 𝔼 ctx) := by
  simp only [zET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, zStepT_eval, CPar.zE, en20, ez5, Nat.cast_zero]

theorem xET_eval (ctx : List ℕ) (v : NE) : (xET v).eval 𝔼 ctx = C.xE o (v.eval 𝔼 ctx) := by
  simp only [xET, SelT.cmulT_eval, TE.eval, NE.eval, dsPT_eval, vZT_eval, CPar.xE, en2, en4]

theorem shUT_eval (ctx : List ℕ) (h : NE) : (shUT h).eval 𝔼 ctx = C.shU (h.eval 𝔼 ctx) := by
  simp only [shUT, NE.eval, Cmp.sel_eq, CPar.shU, en39, en40]

theorem shGT_eval (ctx : List ℕ) (h : NE) : (shGT h).eval 𝔼 ctx = C.shG (h.eval 𝔼 ctx) := by
  simp only [shGT, NE.eval, Cmp.sel_eq, CPar.shG, en41, en5]

theorem uET_eval (ctx : List ℕ) {v : NE} (hv : v.LvLt ctx.length) :
    (uET ctx.length v).eval 𝔼 ctx = C.uE o (v.eval 𝔼 ctx) := by
  simp only [uET, TE.eval, NE.eval, Cmp.sel_eq, SelT.cmulT_eval, uPT_eval, xPT_eval, vZT_eval, shUT_eval,
    SelT.getD_snoc_self, NE.eval_snoc _ hv, CPar.uE, en2, en4, en1, en52]

theorem gET_eval (ctx : List ℕ) {v : NE} (hv : v.LvLt ctx.length) :
    (gET ctx.length v).eval 𝔼 ctx = C.gE o (v.eval 𝔼 ctx) := by
  simp only [gET, TE.eval, NE.eval, SelT.cmulT_eval, uPT_eval, csPT_eval, shGT_eval, SelT.getD_snoc_self,
    NE.eval_snoc _ hv, CPar.gE, en2, en1]

theorem mET_eval (ctx : List ℕ) (x : NE) : (mET x).eval 𝔼 ctx = C.mE o (x.eval 𝔼 ctx) := by
  simp only [mET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, gPT_eval, CPar.mE, en1, en52, ez8]

theorem pET_eval (ctx : List ℕ) (x : NE) : (pET x).eval 𝔼 ctx = C.pE o (x.eval 𝔼 ctx) := by
  simp only [pET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, pPT_eval, mPT_eval, CPar.pE, Nat.cast_zero]

theorem shET_eval (ctx : List ℕ) (e : TE) : (shET e).eval 𝔼 ctx = C.shE (e.eval 𝔼 ctx) := by
  simp only [shET, TE.eval, NE.eval, ZE.eval, Cmp.sel_le, CPar.shE, en21, en8, en42, ez9]

theorem fET_eval (ctx : List ℕ) (x : NE) : (fET x).eval 𝔼 ctx = C.fE o (x.eval 𝔼 ctx) := by
  simp only [fET, shET_eval, TE.eval, pPT_eval, CPar.fE]

theorem fRT_eval (ctx : List ℕ) (x : NE) : (fRT x).eval 𝔼 ctx = C.fR o (x.eval 𝔼 ctx) := by
  simp only [fRT, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, fPT_eval, CPar.fR, en18, en19]

theorem eET_eval (ctx : List ℕ) (x : NE) : (eET x).eval 𝔼 ctx = C.eE o (x.eval 𝔼 ctx) := by
  simp only [eET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, FPT.geZG_eval, fPT_eval, CPar.eE, en18, en0, en52,
    Nat.cast_one]

theorem e2ET_eval (ctx : List ℕ) (x : NE) : (e2ET x).eval 𝔼 ctx = C.e2E o (x.eval 𝔼 ctx) := by
  simp only [e2ET, TE.eval, NE.eval, ZE.eval, Cmp.sel_lt, eqWT_eval, CPar.e2E, en18, en52, Nat.cast_one]

theorem codeNT_eval (ctx : List ℕ) (x : NE) : (codeNT x).eval 𝔼 ctx = C.codeN (x.eval 𝔼 ctx) := by
  simp only [codeNT, NE.eval, Cmp.sel_lt, CPar.codeN, en18]

theorem wST_eval (ctx : List ℕ) {pe : NE → NE} {pef : ℕ → ℕ}
    (hpe : ∀ (ctx' : List ℕ) (x : NE), (pe x).eval 𝔼 ctx' = pef (x.eval 𝔼 ctx')) (b j : NE) :
    (wST ctx.length pe b j).eval 𝔼 ctx = C.wS pef o (b.eval 𝔼 ctx) (j.eval 𝔼 ctx) := by
  simp only [wST, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, hpe, fPT_eval, fRT_eval, sPT_eval, gPT_eval,
    SelT.getD_snoc_self, CPar.wS, en46, en45, en1, en52, Nat.cast_zero]

theorem sET_eval (ctx : List ℕ) (j : NE) : (sET ctx.length j).eval 𝔼 ctx = C.sE o (j.eval 𝔼 ctx) := by
  simp only [sET, TE.eval, NE.eval, ZE.eval, Cmp.sel_eq, Cmp.sel_lt, ePT_eval, codeNT_eval, SelT.getD_snoc_self,
    CPar.sE, en46]
  rw [wST_eval C pq pρ pκ pW pB o tabs ctx (ePT_eval C pq pρ pκ pW pB o tabs),
    wST_eval C pq pρ pκ pW pB o tabs ctx (e2PT_eval C pq pρ pκ pW pB o tabs)]
  simp [NE.eval]

theorem preET_eval (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length) :
    (preET ctx.length u).eval 𝔼 ctx = C.preE pq pρ pκ pW pB o (u.eval 𝔼 ctx) := by
  simp only [preET, TE.eval, NE.eval, Cmp.sel_lt, CPar.preE, aET_eval, dsET_eval, csET_eval, zET_eval,
    xET_eval, mET_eval, pET_eval, fET_eval, eET_eval, e2ET_eval, sET_eval, en22, en24, en25, en26, en27, en28,
    en29, en30, en31, en32, en33, en34]
  rw [uET_eval C pq pρ pκ pW pB o tabs ctx (by simp [NE.LvLt, hu]),
    gET_eval C pq pρ pκ pW pB o tabs ctx (by simp [NE.LvLt, hu])]
  simp [NE.eval]

theorem recET_eval (ctx : List ℕ) (a b c d : NE) :
    (recET a b c d).eval 𝔼 ctx = C.recE (a.eval 𝔼 ctx) (b.eval 𝔼 ctx) (c.eval 𝔼 ctx) (d.eval 𝔼 ctx) := by
  simp only [recET, TE.eval, ZE.eval, NE.eval, CPar.recE, en44, en43]

theorem rET_eval (ctx : List ℕ) (u : NE) : (rET u).eval 𝔼 ctx = C.rE o (u.eval 𝔼 ctx) := by
  simp only [rET, TE.eval, NE.eval, Cmp.sel_eq, recET_eval, sPT_eval, CPar.rE, en58, en59]

theorem tET_eval (ctx : List ℕ) (u : NE) : (tET ctx.length u).eval 𝔼 ctx = C.tE o (u.eval 𝔼 ctx) := by
  simp only [tET, TE.eval, NE.eval, Cmp.sel_eq, CPar.tE]
  rw [RowT.bitDotT_evalE _ _ (by simp [sPT, NE.LvLt]) (by simp [NE.LvLt]),
    RowT.bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    RowT.bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    RowT.bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    RowT.bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    RowT.bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt]),
    RowT.bitDotT_evalE _ _ (by simp [NE.LvLt]) (by simp [NE.LvLt])]
  simp [NE.eval, sPT_eval]

theorem preP_eval : preP.eval 𝔼 [] = List.ofFn (fun u : Fin C.nPre => C.preE pq pρ pκ pW pB o u) := by
  rw [ofFn_eq_range (f := C.preE pq pρ pκ pW pB o)]
  simp only [preP, PE.eval, NE.eval, en35]
  refine List.map_congr_left fun u _ => ?_
  have := preET_eval C pq pρ pκ pW pB o tabs [u] (u := .lv 0) (by simp [NE.LvLt])
  simpa [NE.eval] using this

theorem ang1P_eval (hT : Tabs C tabs) :
    ang1P.eval 𝔼 [] = AngC.Ang C.W C.prec C.bB (C.sP o 4) (C.sP o 5) (C.oA1 o) := by
  rw [ang1P]
  erw [angT_eval 𝔼 [] (prec := C.prec) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [sPT, NE.LvLt]) (by simp [sPT, NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simpa [NE.eval] using (⟨hT.are, hT.aim, hT.pwa⟩ : AngTabs 𝔼 C.prec C.bB 1 2 0))]
  simp [NE.eval, sPT_eval]

theorem ang2P_eval (hT : Tabs C tabs) :
    ang2P.eval 𝔼 [] = AngC.Ang C.W C.prec C.bB (C.sP o 10) (C.sP o 11) (C.oA2 o) := by
  rw [ang2P]
  erw [angT_eval 𝔼 [] (prec := C.prec) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [sPT, NE.LvLt]) (by simp [sPT, NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simpa [NE.eval] using (⟨hT.are, hT.aim, hT.pwa⟩ : AngTabs 𝔼 C.prec C.bB 1 2 0))]
  simp [NE.eval, sPT_eval]

theorem recP_eval : recP.eval 𝔼 [] = List.ofFn (fun u : Fin 2 => C.rE o u) := by
  rw [ofFn_eq_range (f := C.rE o)]
  simp only [recP, PE.eval, NE.eval]
  refine List.map_congr_left fun u _ => ?_
  have := rET_eval C pq pρ pκ pW pB o tabs [u] (.lv 0)
  simpa [NE.eval] using this

theorem gateTabs (hT : Tabs C tabs) : GateTabs 𝔼 C.qQ C.bF 3 4 0 :=
  ⟨fun i hi => hT.pw i hi, ⟨fun s hs => hT.gre s hs, fun s hs => hT.gim s hs, fun i hi => hT.pw i (by gomega)⟩⟩

theorem gate1P_eval (hT : Tabs C tabs) :
    gate1P.eval 𝔼 [] = GtC.Gate C.W C.qQ C.bF (C.sP o 3) (C.oG1 o) := by
  rw [gate1P]
  erw [gateT_eval 𝔼 [] (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [sPT, NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simpa [NE.eval] using gateTabs C pq pρ pκ pW pB o tabs hT)]
  simp [NE.eval, sPT_eval]

theorem gate2P_eval (hT : Tabs C tabs) :
    gate2P.eval 𝔼 [] = GtC.Gate C.W C.qQ C.bF (C.sP o 9) (C.oG2 o) := by
  rw [gate2P]
  erw [gateT_eval 𝔼 [] (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [sPT, NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt])
    (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.LvLt]) (by simp [NE.eval])
    (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval]) (by simp [NE.eval])
    (by simpa [NE.eval] using gateTabs C pq pρ pκ pW pB o tabs hT)]
  simp [NE.eval, sPT_eval]

theorem outP_eval : outP.eval 𝔼 [] = List.ofFn (fun u : Fin 2 => C.tE o u) := by
  rw [ofFn_eq_range (f := C.tE o)]
  simp only [outP, PE.eval, NE.eval]
  refine List.map_congr_left fun u _ => ?_
  have := tET_eval C pq pρ pκ pW pB o tabs [u] (.lv 0)
  simpa [NE.eval] using this

/-- **The template interprets to the column-word block.** -/
theorem colT_eval (hT : Tabs C tabs) : colT.eval 𝔼 [] = C.Col pq pρ pκ pW pB o := by
  simp only [colT, PE.eval, CPar.Col, preP_eval, ang1P_eval C pq pρ pκ pW pB o tabs hT,
    ang2P_eval C pq pρ pκ pW pB o tabs hT, recP_eval, gate1P_eval C pq pρ pκ pW pB o tabs hT,
    gate2P_eval C pq pρ pκ pW pB o tabs hT, outP_eval]

end Val

end ColT

end Gen

end LinearQuerySynthesis
