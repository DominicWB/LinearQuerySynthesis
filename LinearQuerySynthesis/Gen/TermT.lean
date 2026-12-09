/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.HelpT
import LinearQuerySynthesis.FbCirc.TermCirc

/-!
# Counted generation: the template of the terminal records

`TermT.termT ms`: the template of the terminal block `TmC.TPar.Term pr p1 p2 msrc o` (the register fields, the
masses and cumulative floors, the two labels, the two angle searches, the record indices, the two gate-field blocks
and the three output words), the matrix source given by the template function `ms`. Its environment has the fifteen
fields of the record, the positions `pr`, `p1`, `p2`, `o`, the offsets of the parts, the powers and constants, and
the three numbers of the source of `oprog2`; its tables are the powers `2^i`, the numerators of the roots at the
two precisions and the supplied matrix.

* `TermT.termT_eval`: the template interprets to the block.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC TmC HelpT

namespace TermT

/-- The numbers of the terminal block. -/
def prms (T : TPar) (pr p1 p2 o jz dd2 mb : ℕ) : List ℕ :=
  [T.W, T.A, T.d, T.cR0, T.cTW, T.eSc, T.qQ, T.eLb, T.E, T.prec, T.bB, T.K₁, T.K₂, T.Kh, T.bF, T.tD, (2 ^ T.tD + T.cR0 - 1) / T.cR0, (2 ^ T.tD + T.cTW - 1) / T.cTW, 2 ^ T.eSc, 2 ^ T.qQ, 2 ^ (T.qQ - (2 * T.E + 2)), 2 ^ T.bB, 2 ^ T.qQ + 1, 2 ^ T.prec, 2 ^ (T.bB - 1), 2 ^ GtC.sF T.bF, 4 ^ GtC.sF T.bF, 2 ^ GtC.pF T.bF, 2 ^ (T.bF - 1), 2 ^ T.bF, pr, p1, p2, o, T.nPre, T.oA1 o, T.oA2 o, T.oR o, T.oG1 o, T.oG2 o, T.oT o, T.pIdx (T.oA1 o), T.pIdx (T.oA2 o), GtC.pH T.qQ (T.oG1 o), GtC.pR T.qQ T.bF (T.oG1 o), GtC.pH T.qQ (T.oG2 o), GtC.pR T.qQ T.bF (T.oG2 o), T.oC, T.oD, T.oP, T.oF, T.oE, T.oS1, T.oL, T.oE2, T.oS2, T.K₁ + T.K₂, T.K₁ + T.K₂ + T.Kh, jz, dd2, mb]

/-- The environment of the terminal block; `tabs`: the powers, the numerators of the roots at the precisions
`prec` and `pF bF`, the supplied matrix. -/
def env (T : TPar) (pr p1 p2 o jz dd2 mb : ℕ) (tabs : ℕ → ℕ → ℤ) : Env :=
  { en := fun i => (prms T pr p1 p2 o jz dd2 mb).getD i 0, tz := tabs }

section Prm

variable (T : TPar) (pr p1 p2 o jz dd2 mb : ℕ) (tabs : ℕ → ℕ → ℤ)

@[simp] theorem en0 : (env T pr p1 p2 o jz dd2 mb tabs).en 0 = T.W := rfl
@[simp] theorem en1 : (env T pr p1 p2 o jz dd2 mb tabs).en 1 = T.A := rfl
@[simp] theorem en2 : (env T pr p1 p2 o jz dd2 mb tabs).en 2 = T.d := rfl
@[simp] theorem en3 : (env T pr p1 p2 o jz dd2 mb tabs).en 3 = T.cR0 := rfl
@[simp] theorem en4 : (env T pr p1 p2 o jz dd2 mb tabs).en 4 = T.cTW := rfl
@[simp] theorem en5 : (env T pr p1 p2 o jz dd2 mb tabs).en 5 = T.eSc := rfl
@[simp] theorem en6 : (env T pr p1 p2 o jz dd2 mb tabs).en 6 = T.qQ := rfl
@[simp] theorem en7 : (env T pr p1 p2 o jz dd2 mb tabs).en 7 = T.eLb := rfl
@[simp] theorem en8 : (env T pr p1 p2 o jz dd2 mb tabs).en 8 = T.E := rfl
@[simp] theorem en9 : (env T pr p1 p2 o jz dd2 mb tabs).en 9 = T.prec := rfl
@[simp] theorem en10 : (env T pr p1 p2 o jz dd2 mb tabs).en 10 = T.bB := rfl
@[simp] theorem en11 : (env T pr p1 p2 o jz dd2 mb tabs).en 11 = T.K₁ := rfl
@[simp] theorem en12 : (env T pr p1 p2 o jz dd2 mb tabs).en 12 = T.K₂ := rfl
@[simp] theorem en13 : (env T pr p1 p2 o jz dd2 mb tabs).en 13 = T.Kh := rfl
@[simp] theorem en14 : (env T pr p1 p2 o jz dd2 mb tabs).en 14 = T.bF := rfl
@[simp] theorem en15 : (env T pr p1 p2 o jz dd2 mb tabs).en 15 = T.tD := rfl
@[simp] theorem en16 : (env T pr p1 p2 o jz dd2 mb tabs).en 16 = (2 ^ T.tD + T.cR0 - 1) / T.cR0 := rfl
@[simp] theorem en17 : (env T pr p1 p2 o jz dd2 mb tabs).en 17 = (2 ^ T.tD + T.cTW - 1) / T.cTW := rfl
@[simp] theorem en18 : (env T pr p1 p2 o jz dd2 mb tabs).en 18 = 2 ^ T.eSc := rfl
@[simp] theorem en19 : (env T pr p1 p2 o jz dd2 mb tabs).en 19 = 2 ^ T.qQ := rfl
@[simp] theorem en20 : (env T pr p1 p2 o jz dd2 mb tabs).en 20 = 2 ^ (T.qQ - (2 * T.E + 2)) := rfl
@[simp] theorem en21 : (env T pr p1 p2 o jz dd2 mb tabs).en 21 = 2 ^ T.bB := rfl
@[simp] theorem en22 : (env T pr p1 p2 o jz dd2 mb tabs).en 22 = 2 ^ T.qQ + 1 := rfl
@[simp] theorem en23 : (env T pr p1 p2 o jz dd2 mb tabs).en 23 = 2 ^ T.prec := rfl
@[simp] theorem en24 : (env T pr p1 p2 o jz dd2 mb tabs).en 24 = 2 ^ (T.bB - 1) := rfl
@[simp] theorem en25 : (env T pr p1 p2 o jz dd2 mb tabs).en 25 = 2 ^ GtC.sF T.bF := rfl
@[simp] theorem en26 : (env T pr p1 p2 o jz dd2 mb tabs).en 26 = 4 ^ GtC.sF T.bF := rfl
@[simp] theorem en27 : (env T pr p1 p2 o jz dd2 mb tabs).en 27 = 2 ^ GtC.pF T.bF := rfl
@[simp] theorem en28 : (env T pr p1 p2 o jz dd2 mb tabs).en 28 = 2 ^ (T.bF - 1) := rfl
@[simp] theorem en29 : (env T pr p1 p2 o jz dd2 mb tabs).en 29 = 2 ^ T.bF := rfl
@[simp] theorem en30 : (env T pr p1 p2 o jz dd2 mb tabs).en 30 = pr := rfl
@[simp] theorem en31 : (env T pr p1 p2 o jz dd2 mb tabs).en 31 = p1 := rfl
@[simp] theorem en32 : (env T pr p1 p2 o jz dd2 mb tabs).en 32 = p2 := rfl
@[simp] theorem en33 : (env T pr p1 p2 o jz dd2 mb tabs).en 33 = o := rfl
@[simp] theorem en34 : (env T pr p1 p2 o jz dd2 mb tabs).en 34 = T.nPre := rfl
@[simp] theorem en35 : (env T pr p1 p2 o jz dd2 mb tabs).en 35 = T.oA1 o := rfl
@[simp] theorem en36 : (env T pr p1 p2 o jz dd2 mb tabs).en 36 = T.oA2 o := rfl
@[simp] theorem en37 : (env T pr p1 p2 o jz dd2 mb tabs).en 37 = T.oR o := rfl
@[simp] theorem en38 : (env T pr p1 p2 o jz dd2 mb tabs).en 38 = T.oG1 o := rfl
@[simp] theorem en39 : (env T pr p1 p2 o jz dd2 mb tabs).en 39 = T.oG2 o := rfl
@[simp] theorem en40 : (env T pr p1 p2 o jz dd2 mb tabs).en 40 = T.oT o := rfl
@[simp] theorem en41 : (env T pr p1 p2 o jz dd2 mb tabs).en 41 = T.pIdx (T.oA1 o) := rfl
@[simp] theorem en42 : (env T pr p1 p2 o jz dd2 mb tabs).en 42 = T.pIdx (T.oA2 o) := rfl
@[simp] theorem en43 : (env T pr p1 p2 o jz dd2 mb tabs).en 43 = GtC.pH T.qQ (T.oG1 o) := rfl
@[simp] theorem en44 : (env T pr p1 p2 o jz dd2 mb tabs).en 44 = GtC.pR T.qQ T.bF (T.oG1 o) := rfl
@[simp] theorem en45 : (env T pr p1 p2 o jz dd2 mb tabs).en 45 = GtC.pH T.qQ (T.oG2 o) := rfl
@[simp] theorem en46 : (env T pr p1 p2 o jz dd2 mb tabs).en 46 = GtC.pR T.qQ T.bF (T.oG2 o) := rfl
@[simp] theorem en47 : (env T pr p1 p2 o jz dd2 mb tabs).en 47 = T.oC := rfl
@[simp] theorem en48 : (env T pr p1 p2 o jz dd2 mb tabs).en 48 = T.oD := rfl
@[simp] theorem en49 : (env T pr p1 p2 o jz dd2 mb tabs).en 49 = T.oP := rfl
@[simp] theorem en50 : (env T pr p1 p2 o jz dd2 mb tabs).en 50 = T.oF := rfl
@[simp] theorem en51 : (env T pr p1 p2 o jz dd2 mb tabs).en 51 = T.oE := rfl
@[simp] theorem en52 : (env T pr p1 p2 o jz dd2 mb tabs).en 52 = T.oS1 := rfl
@[simp] theorem en53 : (env T pr p1 p2 o jz dd2 mb tabs).en 53 = T.oL := rfl
@[simp] theorem en54 : (env T pr p1 p2 o jz dd2 mb tabs).en 54 = T.oE2 := rfl
@[simp] theorem en55 : (env T pr p1 p2 o jz dd2 mb tabs).en 55 = T.oS2 := rfl
@[simp] theorem en56 : (env T pr p1 p2 o jz dd2 mb tabs).en 56 = T.K₁ + T.K₂ := rfl
@[simp] theorem en57 : (env T pr p1 p2 o jz dd2 mb tabs).en 57 = T.K₁ + T.K₂ + T.Kh := rfl
@[simp] theorem en58 : (env T pr p1 p2 o jz dd2 mb tabs).en 58 = jz := rfl
@[simp] theorem en59 : (env T pr p1 p2 o jz dd2 mb tabs).en 59 = dd2 := rfl
@[simp] theorem en60 : (env T pr p1 p2 o jz dd2 mb tabs).en 60 = mb := rfl
@[simp] theorem tz_eq (t i : ℕ) : (env T pr p1 p2 o jz dd2 mb tabs).tz t i = tabs t i := rfl

end Prm

/-- The tables of the terminal block. -/
structure Tabs (T : TPar) (tabs : ℕ → ℕ → ℤ) : Prop where
  ang : ∀ pr p1 p2 o jz dd2 mb, AngTabs (env T pr p1 p2 o jz dd2 mb tabs) T.prec T.bB 1 2 0
  gate : ∀ pr p1 p2 o jz dd2 mb, GateTabs (env T pr p1 p2 o jz dd2 mb tabs) T.qQ T.bF 3 4 0

/-! ### The prefix -/

/-- `segA pr o u` -/
def segAT (u : NE) : TE :=
  .ite .eq u (l 0) (SelT.divT (.var (.prm 30)) (l 0) (.prm 16) (l 0) (.prm 15)) <|
  .ite .eq u (l 1) (.sub (.var (.prm 30)) (.mul (.cst (.ofN (.prm 3))) (.var (.prm 33)))) <|
  .ite .eq u (l 2) (SelT.divT (.var (.add (.prm 33) (l 1))) (l 0) (.prm 17) (l 0) (.prm 15)) <|
  .ite .eq u (l 3) (.sub (.var (.add (.prm 33) (l 1))) (.mul (.cst (.ofN (.prm 18))) (.sar (.var (.add (.prm 33) (l 1))) (.prm 5)))) <|
  .ite .eq u (l 4) (.sub (.var (.add (.prm 33) (l 3))) (.mul (.cst (.ofN (.prm 19))) (.sar (.var (.add (.prm 33) (l 3))) (.prm 6)))) <|
  .ite .eq u (l 5) (.sar (.var (.add (.prm 33) (l 3))) (.prm 7)) <|
  FPT.geZG (.prm 0) (.sub (.cst (.sub (.ofN (.prm 2)) (zl 1))) (.var (.add (.prm 33) (l 2))))

/-- `o + x` for the parameter `x`. -/
def oP (x : NE) : NE := .add (.prm 33) x

/-- `eE o k` -/
def eET (k : NE) : TE :=
  .ite .lt k (.prm 2)
    (.mul (FPT.geZG (.prm 0) (.sub (.var (.add (.prm 33) (l 4))) (.var (.add (oP (.prm 50)) k))))
      (FPT.geZG (.prm 0) (.sub (.sub (.var (.add (.add (oP (.prm 50)) k) (l 1))) (.cst (zl 1)))
        (.var (.add (.prm 33) (l 4))))))
    (FPT.geZG (.prm 0) (.sub (.var (.add (.prm 33) (l 4))) (.var (.add (oP (.prm 50)) (.prm 2)))))

/-- `fNext o k` -/
def fNextT (k : NE) : TE :=
  .ite .lt k (.prm 2) (.var (.add (.add (oP (.prm 50)) k) (l 1))) (.cst (.ofN (.prm 19)))

/-- `codeN k` -/
def codeNZ (k : NE) : ZE := .ite .lt k (.prm 2) (.mul (zl 2) (.ofN k)) (zl 1)

/-- The four sums of a segment with the indicator at offset `oe`, the loop variable at depth `k`. -/
def segST (k : ℕ) (oe : NE) (j : NE) (first : Bool) : TE :=
  if first then
    .ite .eq j (l 0) (.sum (.add (.prm 2) (l 1)) (.mul (.var (.add (oP oe) (.lv k))) (.var (.add (oP (.prm 50)) (.lv k))))) <|
    .ite .eq j (l 1) (.sum (.add (.prm 2) (l 1)) (.mul (.var (.add (oP oe) (.lv k)))
      (.sub (fNextT (.lv k)) (.var (.add (oP (.prm 50)) (.lv k)))))) <|
    .ite .eq j (l 2) (.sum (.add (.prm 2) (l 1)) (.mul (.var (.add (oP oe) (.lv k))) (.cst (codeNZ (.lv k))))) <|
    .ite .eq j (l 3) (.sum (.prm 2) (.mul (.var (.add (oP oe) (.lv k))) (.var (.add (oP (.prm 47)) (.mul (l 2) (.lv k)))))) <|
    .ite .eq j (l 4) (.sum (.prm 2) (.mul (.var (.add (oP oe) (.lv k)))
      (.var (.add (.add (oP (.prm 47)) (.mul (l 2) (.lv k))) (l 1))))) <|
    .sub (.cst (zl 1)) (.var (.add (oP oe) (.prm 2)))
  else
    .ite .eq j (l 0) (.sum (.add (.prm 2) (l 1)) (.mul (.var (.add (oP oe) (.lv k))) (.var (.add (oP (.prm 50)) (.lv k))))) <|
    .ite .eq j (l 1) (.sum (.add (.prm 2) (l 1)) (.mul (.var (.add (oP oe) (.lv k)))
      (.sub (fNextT (.lv k)) (.var (.add (oP (.prm 50)) (.lv k)))))) <|
    .ite .eq j (l 2) (.sum (.prm 2) (.mul (.var (.add (oP oe) (.lv k))) (.var (.add (oP (.prm 47)) (.mul (l 2) (.lv k)))))) <|
    .ite .eq j (l 3) (.sum (.prm 2) (.mul (.var (.add (oP oe) (.lv k)))
      (.var (.add (.add (oP (.prm 47)) (.mul (l 2) (.lv k))) (l 1))))) <|
    .sub (.cst (zl 1)) (.var (.add (oP oe) (.prm 2)))

/-- `segL o j` -/
def segLT (j : NE) : TE :=
  .ite .eq j (l 0) (.sar (.var (.add (.prm 33) (l 5))) (l 1)) <|
  .ite .eq j (l 1) (.sub (.var (.add (.prm 33) (l 5))) (.mul (.cst (zl 2)) (.var (oP (.prm 53))))) <|
  .mul (FPT.geZG (.prm 0) (.sub (.cst (.sub (.mul (zl 2) (.ofN (.prm 2))) (zl 1))) (.var (.add (.prm 33) (l 5)))))
    (.sub (.cst (zl 1)) (.var (.add (oP (.prm 53)) (l 1))))

/-- `eqW W x y` -/
def eqWT (x y : TE) : TE := .mul (FPT.geZG (.prm 0) (.sub x y)) (FPT.geZG (.prm 0) (.sub y x))

/-- `fE o k` -/
def fET (k : NE) : TE :=
  .ite .lt k (.prm 2) (.mul (.var (.add (oP (.prm 53)) (l 2))) (eqWT (.cst (.ofN k)) (.var (oP (.prm 53)))))
    (.sub (.cst (zl 1)) (.var (.add (oP (.prm 53)) (l 2))))

/-- `xsE msrc o j`, the loop variable at depth `k`. -/
def xsET (ms : NE → TE) (k : ℕ) (j : NE) : TE :=
  .sum (.prm 2) (.mul (.var (.add (.add (.prm 33) (l 7)) (.lv k)))
    (ms (.add (.mul (l 2) (.add (.mul (.div j (l 2)) (.prm 2)) (.lv k))) (.mod j (l 2)))))

/-- `nE o i` -/
def nET (i : NE) : TE :=
  .add (.mul (.var (.add (oP (.prm 47)) (.mul (l 2) i))) (.var (.add (oP (.prm 47)) (.mul (l 2) i))))
    (.mul (.var (.add (.add (oP (.prm 47)) (.mul (l 2) i)) (l 1)))
      (.var (.add (.add (oP (.prm 47)) (.mul (l 2) i)) (l 1))))

/-- `shE e` -/
def shET (e : TE) : TE :=
  .ite .le (.add (.mul (l 2) (.prm 8)) (l 2)) (.prm 6) (.mul e (.cst (.ofN (.prm 20))))
    (.sar e (.sub (.add (.mul (l 2) (.prm 8)) (l 2)) (.prm 6)))

/-- `preE pr msrc o u`, the loop variable at depth `k`. -/
def preET (ms : NE → TE) (k : ℕ) (u : NE) : TE :=
  .ite .lt u (l 7) (segAT u) <|
  .ite .lt u (.prm 47) (eqWT (.cst (.ofN (.sub u (l 7)))) (.var (.add (.prm 33) (l 2)))) <|
  .ite .lt u (.prm 48) (xsET ms k (.sub u (.prm 47))) <|
  .ite .lt u (.prm 49) (nET (.sub u (.prm 48))) <|
  .ite .lt u (.prm 50) (.sum (.sub u (.prm 49)) (.var (.add (oP (.prm 48)) (.lv k)))) <|
  .ite .lt u (.prm 51) (shET (.var (.add (oP (.prm 49)) (.sub u (.prm 50))))) <|
  .ite .lt u (.prm 52) (eET (.sub u (.prm 51))) <|
  .ite .lt u (.prm 53) (segST k (.prm 51) (.sub u (.prm 52)) true) <|
  .ite .lt u (.prm 54) (segLT (.sub u (.prm 53))) <|
  .ite .lt u (.prm 55) (fET (.sub u (.prm 54))) <|
  segST k (.prm 54) (.sub u (.prm 55)) false

/-! ### The records and the outputs -/

/-- `recE o pnf pidx plen pleft` -/
def recET (pnf pidx plen pleft : NE) : TE :=
  .add (.mul (.mul (.var (.add (.prm 33) (l 6))) (.var pnf)) (.var pidx))
    (.mul (.cst (.ofN (.prm 21))) (.add (.var plen) (.mul (.cst (.ofN (.prm 22))) (.var pleft))))

/-- `rE o u` -/
def rET (u : NE) : TE :=
  .ite .eq u (l 0) (recET (.add (oP (.prm 52)) (l 5)) (.prm 41) (.add (oP (.prm 52)) (l 1)) (oP (.prm 52)))
    (recET (.add (oP (.prm 55)) (l 4)) (.prm 42) (.add (oP (.prm 55)) (l 1)) (oP (.prm 55)))

/-- `bitE pv m` -/
def bitET (pv m : NE) : TE :=
  .sub (.sar (.var pv) m) (.mul (.cst (zl 2)) (.sar (.var pv) (.add m (l 1))))

/-- `bitDot pv p K`, the loop variable at depth `k`. -/
def bitDotT (k : ℕ) (pv q K : NE) : TE := .sum K (.mul (bitET pv (.lv k)) (.var (.add q (.lv k))))

/-- `tE p1 p2 o u`, the loop variable at depth `k`. -/
def tET (k : ℕ) (u : NE) : TE :=
  .ite .eq u (l 0)
    (.add (.add (.add (bitDotT k (.add (oP (.prm 52)) (l 2)) (l 0) (.prm 11)) (bitDotT k (.prm 37) (.prm 11) (.prm 12)))
      (bitDotT k (.prm 43) (.prm 56) (.prm 13))) (bitDotT k (.prm 44) (.prm 57) (.prm 14))) <|
  .ite .eq u (l 1)
    (.add (.add (bitDotT k (.add (.prm 37) (l 1)) (.prm 11) (.prm 12)) (bitDotT k (.prm 45) (.prm 56) (.prm 13)))
      (bitDotT k (.prm 46) (.prm 57) (.prm 14))) <|
  .mul (eqWT (.var (.prm 31)) (.cst (zl 0)))
    (.add (.mul (eqWT (.var (.prm 32)) (.cst (zl 0))) (.var (.prm 40)))
      (.mul (eqWT (.var (.prm 32)) (.cst (zl 1))) (.var (.add (.prm 40) (l 1)))))

/-- The prefix. -/
def preP (ms : NE → TE) : PE := .ofFn (.prm 34) (preET ms 1 (.lv 0))

/-- The first angle search. -/
def ang1P : PE :=
  angT 0 (.prm 0) (.prm 10) (.add (oP (.prm 52)) (l 3)) (.add (oP (.prm 52)) (l 4)) (.prm 35)
    (.prm 23) (.prm 24) (.prm 21) 1 2 0

/-- The second angle search. -/
def ang2P : PE :=
  angT 0 (.prm 0) (.prm 10) (.add (oP (.prm 55)) (l 2)) (.add (oP (.prm 55)) (l 3)) (.prm 36)
    (.prm 23) (.prm 24) (.prm 21) 1 2 0

/-- The two record indices. -/
def recP : PE := .ofFn (l 2) (rET (.lv 0))

/-- The first gate-field block. -/
def gate1P : PE :=
  gateT 0 (.prm 0) (.prm 6) (.prm 14) (.add (oP (.prm 52)) (l 1)) (.prm 38) (.prm 25) (.prm 26)
    (.prm 27) (.prm 28) (.prm 29) 3 4 0

/-- The second gate-field block. -/
def gate2P : PE :=
  gateT 0 (.prm 0) (.prm 6) (.prm 14) (.add (oP (.prm 55)) (l 1)) (.prm 39) (.prm 25) (.prm 26)
    (.prm 27) (.prm 28) (.prm 29) 3 4 0

/-- The three output words. -/
def outP : PE := .ofFn (l 3) (tET 1 (.lv 0))

/-- **The template of the terminal block**, the matrix source given by `ms`. -/
def termT (ms : NE → TE) : PE :=
  .app (.app (.app (.app (.app (.app (preP ms) ang1P) ang2P) recP) gate1P) gate2P) outP

end TermT

end Gen

end LinearQuerySynthesis
