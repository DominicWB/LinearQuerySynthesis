/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Tmpl

/-!
# Counted generation: the template of a selection stage

The program of a selection stage (`SelC.Par.prog`) as a template `SelT.progT`: a constant of the
template language, interpreted in the environment `SelT.env P` of the stage's parameters (its seven
fields and twenty-six derived numbers, the offsets of the layout and the constants of the divisions).

* `SelT.progT_eval`: the template interprets to the program, `progT.eval (env P) [] = P.prog`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp SelC

namespace SelT

/-! ### The environment -/

/-- The parameters of a stage: its fields, the offsets of its layout and the constants of its
divisions. -/
def prms (P : Par) : List ℕ :=
  [P.n, P.s, P.K, P.b, P.DX, P.W, P.E1, P.q2, P.nIn, P.L, P.oNA, P.oR2, P.oB, P.oW1, P.oQ1,
    P.oW2, P.oQ2, P.oAcc, P.oH, P.oIdx, P.oU, P.SZ, P.total, 2 ^ P.b, P.offs, P.dT,
    P.offs * (P.L * P.L), (2 ^ P.dT + P.L * P.L - 1) / (P.L * P.L), P.offs * P.L,
    (2 ^ P.dT + P.L - 1) / P.L, 3 * (P.DX * P.DX) * 2 ^ P.b, P.DX * P.DX, P.n - P.s]

/-- The environment of a stage. -/
def env (P : Par) : Env := { en := fun i => (prms P).getD i 0 }

section Prm

variable (P : Par)

@[simp] theorem en0 : (env P).en 0 = P.n := rfl
@[simp] theorem en1 : (env P).en 1 = P.s := rfl
@[simp] theorem en2 : (env P).en 2 = P.K := rfl
@[simp] theorem en3 : (env P).en 3 = P.b := rfl
@[simp] theorem en4 : (env P).en 4 = P.DX := rfl
@[simp] theorem en5 : (env P).en 5 = P.W := rfl
@[simp] theorem en6 : (env P).en 6 = P.E1 := rfl
@[simp] theorem en7 : (env P).en 7 = P.q2 := rfl
@[simp] theorem en8 : (env P).en 8 = P.nIn := rfl
@[simp] theorem en9 : (env P).en 9 = P.L := rfl
@[simp] theorem en10 : (env P).en 10 = P.oNA := rfl
@[simp] theorem en11 : (env P).en 11 = P.oR2 := rfl
@[simp] theorem en12 : (env P).en 12 = P.oB := rfl
@[simp] theorem en13 : (env P).en 13 = P.oW1 := rfl
@[simp] theorem en14 : (env P).en 14 = P.oQ1 := rfl
@[simp] theorem en15 : (env P).en 15 = P.oW2 := rfl
@[simp] theorem en16 : (env P).en 16 = P.oQ2 := rfl
@[simp] theorem en17 : (env P).en 17 = P.oAcc := rfl
@[simp] theorem en18 : (env P).en 18 = P.oH := rfl
@[simp] theorem en19 : (env P).en 19 = P.oIdx := rfl
@[simp] theorem en20 : (env P).en 20 = P.oU := rfl
@[simp] theorem en21 : (env P).en 21 = P.SZ := rfl
@[simp] theorem en22 : (env P).en 22 = P.total := rfl
@[simp] theorem en23 : (env P).en 23 = 2 ^ P.b := rfl
@[simp] theorem en24 : (env P).en 24 = P.offs := rfl
@[simp] theorem en25 : (env P).en 25 = P.dT := rfl
@[simp] theorem en26 : (env P).en 26 = P.offs * (P.L * P.L) := rfl
@[simp] theorem en27 : (env P).en 27 = (2 ^ P.dT + P.L * P.L - 1) / (P.L * P.L) := rfl
@[simp] theorem en28 : (env P).en 28 = P.offs * P.L := rfl
@[simp] theorem en29 : (env P).en 29 = (2 ^ P.dT + P.L - 1) / P.L := rfl
@[simp] theorem en30 : (env P).en 30 = 3 * (P.DX * P.DX) * 2 ^ P.b := rfl
@[simp] theorem en31 : (env P).en 31 = P.DX * P.DX := rfl
@[simp] theorem en32 : (env P).en 32 = P.n - P.s := rfl

end Prm

/-! ### Notation -/

/-- `n` -/ abbrev pn : NE := .prm 0
/-- `s` -/ abbrev ps : NE := .prm 1
/-- `K` -/ abbrev pK : NE := .prm 2
/-- `b` -/ abbrev pb : NE := .prm 3
/-- `W` -/ abbrev pW : NE := .prm 5
/-- `q2` -/ abbrev pq2 : NE := .prm 7
/-- `nIn` -/ abbrev pnIn : NE := .prm 8
/-- `L` -/ abbrev pL : NE := .prm 9
/-- `oNA` -/ abbrev poNA : NE := .prm 10
/-- `oR2` -/ abbrev poR2 : NE := .prm 11
/-- `oB` -/ abbrev poB : NE := .prm 12
/-- `oW1` -/ abbrev poW1 : NE := .prm 13
/-- `oQ1` -/ abbrev poQ1 : NE := .prm 14
/-- `oW2` -/ abbrev poW2 : NE := .prm 15
/-- `oQ2` -/ abbrev poQ2 : NE := .prm 16
/-- `oAcc` -/ abbrev poAcc : NE := .prm 17
/-- `oH` -/ abbrev poH : NE := .prm 18
/-- `oIdx` -/ abbrev poIdx : NE := .prm 19
/-- `oU` -/ abbrev poU : NE := .prm 20
/-- `SZ` -/ abbrev pSZ : NE := .prm 21
/-- `total` -/ abbrev ptotal : NE := .prm 22

/-- A natural-number literal. -/
abbrev l (k : ℕ) : NE := .lit k

/-- An integer literal. -/
abbrev zl (k : ℕ) : ZE := .ofN (.lit k)

/-! ### Positions -/

/-- `mI s a c p` -/
def mIT (s a c p : NE) : NE := .add (.mul (l 2) (.add (.mul a s) c)) p

/-- `sb j` -/
def sbT (j : NE) : NE := .add (.add pnIn pn) (.mul j pSZ)

/-- `xI r a p` -/
def xIT (r a p : NE) : NE := mIT ps r a p

/-- `uIn j r` -/
def uInT (j r : NE) : NE := .add (.add pnIn (.mul j pSZ)) r

/-- `tI j a c p` -/
def tIT (j a c p : NE) : NE := .add (sbT j) (mIT ps a c p)

/-- `eI j z a c p` -/
def eIT (j z a c p : NE) : NE := .add (.add (sbT j) (.mul (.add (l 1) z) pq2)) (mIT ps a c p)

/-- `nI j z k w a c p` -/
def nIT (j z k w a c p : NE) : NE :=
  .add (.add (.add (.add (.add (sbT j) poNA) (.mul z (.mul (l 2) (.mul pK pq2))))
    (.mul (.sub k (l 1)) (.mul (l 2) pq2))) (.mul w pq2)) (mIT ps a c p)

/-- `r2I j a c p` -/
def r2IT (j a c p : NE) : NE := .add (.add (sbT j) poR2) (mIT ps a c p)

/-- `bI j` -/
def bIT (j : NE) : NE := .add (sbT j) poB

/-- `wI j z r a p` -/
def wIT (j z r a p : NE) : NE := .add (.add (sbT j) (.ite .eq z (l 0) poW1 poW2)) (mIT ps r a p)

/-- `qI j z r` -/
def qIT (j z r : NE) : NE := .add (.add (sbT j) (.ite .eq z (l 0) poQ1 poQ2)) r

/-- `accI j r` -/
def accIT (j r : NE) : NE := .add (.add (sbT j) poAcc) r

/-- `hI j r` -/
def hIT (j r : NE) : NE := .add (.add (sbT j) poH) r

/-- `idxI j` -/
def idxIT (j : NE) : NE := .add (sbT j) poIdx

section Pos

variable (P : Par) (ctx : List ℕ)

@[simp] theorem mIT_eval (s a c p : NE) : (mIT s a c p).eval (env P) ctx =
    mI (s.eval (env P) ctx) (a.eval (env P) ctx) (c.eval (env P) ctx) (p.eval (env P) ctx) := rfl
@[simp] theorem sbT_eval (j : NE) : (sbT j).eval (env P) ctx = P.sb (j.eval (env P) ctx) := rfl
@[simp] theorem xIT_eval (r a p : NE) : (xIT r a p).eval (env P) ctx =
    P.xI (r.eval (env P) ctx) (a.eval (env P) ctx) (p.eval (env P) ctx) := rfl
@[simp] theorem uInT_eval (j r : NE) : (uInT j r).eval (env P) ctx =
    P.uIn (j.eval (env P) ctx) (r.eval (env P) ctx) := rfl
@[simp] theorem tIT_eval (j a c p : NE) : (tIT j a c p).eval (env P) ctx =
    P.tI (j.eval (env P) ctx) (a.eval (env P) ctx) (c.eval (env P) ctx) (p.eval (env P) ctx) := rfl
@[simp] theorem eIT_eval (j z a c p : NE) : (eIT j z a c p).eval (env P) ctx =
    P.eI (j.eval (env P) ctx) (z.eval (env P) ctx) (a.eval (env P) ctx) (c.eval (env P) ctx)
      (p.eval (env P) ctx) := rfl
@[simp] theorem nIT_eval (j z k w a c p : NE) : (nIT j z k w a c p).eval (env P) ctx =
    P.nI (j.eval (env P) ctx) (z.eval (env P) ctx) (k.eval (env P) ctx) (w.eval (env P) ctx)
      (a.eval (env P) ctx) (c.eval (env P) ctx) (p.eval (env P) ctx) := rfl
@[simp] theorem r2IT_eval (j a c p : NE) : (r2IT j a c p).eval (env P) ctx =
    P.r2I (j.eval (env P) ctx) (a.eval (env P) ctx) (c.eval (env P) ctx) (p.eval (env P) ctx) := rfl
@[simp] theorem bIT_eval (j : NE) : (bIT j).eval (env P) ctx = P.bI (j.eval (env P) ctx) := rfl
@[simp] theorem wIT_eval (j z r a p : NE) : (wIT j z r a p).eval (env P) ctx =
    P.wI (j.eval (env P) ctx) (z.eval (env P) ctx) (r.eval (env P) ctx) (a.eval (env P) ctx)
      (p.eval (env P) ctx) := by
  simp only [wIT, NE.eval, Par.wI, en13, en15, Cmp.sel_eq, sbT_eval, mIT_eval, en1]
@[simp] theorem qIT_eval (j z r : NE) : (qIT j z r).eval (env P) ctx =
    P.qI (j.eval (env P) ctx) (z.eval (env P) ctx) (r.eval (env P) ctx) := by
  simp only [qIT, NE.eval, Par.qI, en14, en16, Cmp.sel_eq, sbT_eval]
@[simp] theorem accIT_eval (j r : NE) : (accIT j r).eval (env P) ctx =
    P.accI (j.eval (env P) ctx) (r.eval (env P) ctx) := rfl
@[simp] theorem hIT_eval (j r : NE) : (hIT j r).eval (env P) ctx =
    P.hI (j.eval (env P) ctx) (r.eval (env P) ctx) := rfl
@[simp] theorem idxIT_eval (j : NE) : (idxIT j).eval (env P) ctx = P.idxI (j.eval (env P) ctx) := rfl

end Pos

/-! ### Expressions -/

/-- `cmulE p x0 x1 y0 y1` -/
def cmulT (p : NE) (x0 x1 y0 y1 : TE) : TE :=
  .ite .eq p (l 0) (.sub (.mul x0 y0) (.mul x1 y1)) (.add (.mul x0 y1) (.mul x1 y0))

/-- `gramTerm p x0 x1 y0 y1` -/
def gramT (p : NE) (x0 x1 y0 y1 : TE) : TE :=
  .ite .eq p (l 0) (.add (.mul x0 y0) (.mul x1 y1)) (.sub (.mul x0 y1) (.mul x1 y0))

/-- `wTerm p m0 m1 y0 y1` -/
def wTermT (p : NE) (m0 m1 y0 y1 : TE) : TE :=
  .ite .eq p (l 0) (.add (.mul m0 y0) (.mul m1 y1)) (.sub (.mul m1 y0) (.mul m0 y1))

section Basic

variable (E : Env) (ctx : List ℕ)

@[simp] theorem cmulT_eval (p : NE) (x0 x1 y0 y1 : TE) : (cmulT p x0 x1 y0 y1).eval E ctx =
    Par.cmulE (p.eval E ctx) (x0.eval E ctx) (x1.eval E ctx) (y0.eval E ctx) (y1.eval E ctx) := by
  simp only [cmulT, TE.eval, NE.eval, Cmp.sel_eq, Par.cmulE]

@[simp] theorem gramT_eval (p : NE) (x0 x1 y0 y1 : TE) : (gramT p x0 x1 y0 y1).eval E ctx =
    Par.gramTerm (p.eval E ctx) (x0.eval E ctx) (x1.eval E ctx) (y0.eval E ctx)
      (y1.eval E ctx) := by
  simp only [gramT, TE.eval, NE.eval, Cmp.sel_eq, Par.gramTerm]

@[simp] theorem wTermT_eval (p : NE) (m0 m1 y0 y1 : TE) : (wTermT p m0 m1 y0 y1).eval E ctx =
    Par.wTerm (p.eval E ctx) (m0.eval E ctx) (m1.eval E ctx) (y0.eval E ctx) (y1.eval E ctx) := by
  simp only [wTermT, TE.eval, NE.eval, Cmp.sel_eq, Par.wTerm]

@[simp] theorem getD_snoc_self (r : ℕ) : (ctx ++ [r]).getD ctx.length 0 = r := by
  rw [getD_snoc]; simp

end Basic

/-- `tE j a c p`, the loop variable at depth `k`. -/
def tET (k : ℕ) (j a c p : NE) : TE :=
  .sum pn (.mul (.var (uInT j (.lv k)))
    (gramT p (.var (xIT (.lv k) a (l 0))) (.var (xIT (.lv k) a (l 1)))
      (.var (xIT (.lv k) c (l 0))) (.var (xIT (.lv k) c (l 1)))))

theorem tET_eval (P : Par) (ctx : List ℕ) {j a c p : NE} (hj : j.LvLt ctx.length)
    (ha : a.LvLt ctx.length) (hc : c.LvLt ctx.length) (hp : p.LvLt ctx.length) :
    (tET ctx.length j a c p).eval (env P) ctx = P.tE (j.eval (env P) ctx) (a.eval (env P) ctx)
      (c.eval (env P) ctx) (p.eval (env P) ctx) := by
  simp only [tET, TE.eval, NE.eval, en0, Par.tE, gramT_eval, xIT_eval, uInT_eval, getD_snoc_self,
    NE.eval_snoc _ hj, NE.eval_snoc _ ha, NE.eval_snoc _ hc, NE.eval_snoc _ hp]

/-- `prodE s A B a c p`, with index templates `A`, `B`. -/
def prodT (k : ℕ) (s : NE) (A B : NE → NE → NE → NE) (a c p : NE) : TE :=
  .sum s (cmulT p (.var (A a (.lv k) (l 0))) (.var (A a (.lv k) (l 1)))
    (.var (B (.lv k) c (l 0))) (.var (B (.lv k) c (l 1))))

theorem prodT_eval (E : Env) (ctx : List ℕ) (s : NE) {A B : NE → NE → NE → NE}
    {fA fB : ℕ → ℕ → ℕ → ℕ}
    (hA : ∀ m x y z, (A x y z).eval E (ctx ++ [m]) =
      fA (x.eval E (ctx ++ [m])) (y.eval E (ctx ++ [m])) (z.eval E (ctx ++ [m])))
    (hB : ∀ m x y z, (B x y z).eval E (ctx ++ [m]) =
      fB (x.eval E (ctx ++ [m])) (y.eval E (ctx ++ [m])) (z.eval E (ctx ++ [m])))
    {a c p : NE} (ha : a.LvLt ctx.length) (hc : c.LvLt ctx.length) (hp : p.LvLt ctx.length) :
    (prodT ctx.length s A B a c p).eval E ctx =
      Par.prodE (s.eval E ctx) fA fB (a.eval E ctx) (c.eval E ctx) (p.eval E ctx) := by
  simp only [prodT, TE.eval, cmulT_eval, hA, hB, NE.eval, getD_snoc_self, NE.eval_snoc _ ha,
    NE.eval_snoc _ hc, NE.eval_snoc _ hp, Par.prodE]

/-- `eC j z` -/
def eCZ (j z : NE) : ZE :=
  .mul (.sub (.sub (.sub (.ofN pn) (.mul (zl 4) (.ofN ps))) (.mul (zl 4) (.ofN j)))
    (.mul (zl 4) (.ofN z))) (.ofN (.prm 31))

/-- `dlt a c p · X` -/
def dltZ (a c p : NE) (X : ZE) : ZE := .ite .eq a c (.ite .eq p (l 0) X (zl 0)) (zl 0)

section Z

variable (P : Par) (ctx : List ℕ)

@[simp] theorem eCZ_eval (j z : NE) : (eCZ j z).eval (env P) ctx =
    P.eC (j.eval (env P) ctx) (z.eval (env P) ctx) := by
  simp only [eCZ, ZE.eval, NE.eval, en0, en1, en31, Par.eC]
  push_cast; ring

theorem dltZ_eval (E : Env) (a c p : NE) (X : ZE) : (dltZ a c p X).eval E ctx =
    Par.dlt (a.eval E ctx) (c.eval E ctx) (p.eval E ctx) * X.eval E ctx := by
  simp only [dltZ, ZE.eval, NE.eval, Cmp.sel_eq, Par.dlt]
  split_ifs <;> simp_all

end Z

/-- `eE j z a c p` -/
def eET (j z a c p : NE) : TE :=
  .add (.cst (dltZ a c p (eCZ j z))) (.mul (.cst (.ofN pn)) (.var (tIT j a c p)))

theorem eET_eval (P : Par) (ctx : List ℕ) (j z a c p : NE) : (eET j z a c p).eval (env P) ctx =
    P.eE (j.eval (env P) ctx) (z.eval (env P) ctx) (a.eval (env P) ctx) (c.eval (env P) ctx)
      (p.eval (env P) ctx) := by
  simp only [eET, TE.eval, dltZ_eval, eCZ_eval, ZE.eval, NE.eval, en0, tIT_eval, Par.eE]

/-- `divE e m o t`, with `om = o · m` and `mg = ⌈2^t / m⌉`. -/
def divT (e : TE) (om mg o t : NE) : TE :=
  .sub (.sar (.mul (.add e (.cst (.ofN om))) (.cst (.ofN mg))) t) (.cst (.ofN o))

theorem divT_eval (E : Env) (ctx : List ℕ) (e : TE) {om mg o t : NE} (m : ℕ)
    (hom : om.eval E ctx = o.eval E ctx * m) (hmg : mg.eval E ctx = (2 ^ t.eval E ctx + m - 1) / m) :
    (divT e om mg o t).eval E ctx = divE (e.eval E ctx) m (o.eval E ctx) (t.eval E ctx) := by
  simp only [divT, TE.eval, ZE.eval, hom, hmg, divE]

/-- `nE j z k w a c p`, the loop variables at depth `k`. -/
def nET (k : ℕ) (j z kk w a c p : NE) : TE :=
  .ite .le kk (l 1)
    (.ite .eq w (l 0)
      (divT (.mul (prodT k ps (eIT j z) (eIT j z) a c p) (.cst (.ofN (.prm 23))))
        (.prm 26) (.prm 27) (.prm 24) (.prm 25))
      (divT (.mul (.add (.cst (dltZ a c p (.ofN pL))) (.var (eIT j z a c p)))
        (.cst (.ofN (.prm 23)))) (.prm 28) (.prm 29) (.prm 24) (.prm 25)))
    (.ite .eq w (l 0)
      (.sar (prodT k ps (nIT j z (.sub kk (l 1)) (l 0)) (nIT j z (.sub kk (l 1)) (l 0)) a c p) pb)
      (.add (.var (nIT j z (.sub kk (l 1)) (l 1) a c p))
        (.sar (prodT k ps (nIT j z (.sub kk (l 1)) (l 0)) (nIT j z (.sub kk (l 1)) (l 1)) a c p)
          pb)))

theorem nET_eval (P : Par) (ctx : List ℕ) {j z kk w a c p : NE} (hj : j.LvLt ctx.length)
    (hz : z.LvLt ctx.length) (hk : kk.LvLt ctx.length) (hw : w.LvLt ctx.length)
    (ha : a.LvLt ctx.length) (hc : c.LvLt ctx.length) (hp : p.LvLt ctx.length) :
    (nET ctx.length j z kk w a c p).eval (env P) ctx =
      P.nE (j.eval (env P) ctx) (z.eval (env P) ctx) (kk.eval (env P) ctx) (w.eval (env P) ctx)
        (a.eval (env P) ctx) (c.eval (env P) ctx) (p.eval (env P) ctx) := by
  have _ := hw  -- not needed by this proof; kept in the statement
  have hE : ∀ m x y q, (eIT j z x y q).eval (env P) (ctx ++ [m]) =
      P.eI (j.eval (env P) ctx) (z.eval (env P) ctx) (x.eval (env P) (ctx ++ [m]))
        (y.eval (env P) (ctx ++ [m])) (q.eval (env P) (ctx ++ [m])) := fun m x y q => by
    rw [eIT_eval, NE.eval_snoc _ hj, NE.eval_snoc _ hz]
  have hN : ∀ (w' : ℕ) (wt : NE), wt.eval (env P) ctx = w' → wt.LvLt ctx.length →
      ∀ m x y q, (nIT j z (.sub kk (l 1)) wt x y q).eval (env P) (ctx ++ [m]) =
      P.nI (j.eval (env P) ctx) (z.eval (env P) ctx) (kk.eval (env P) ctx - 1) w'
        (x.eval (env P) (ctx ++ [m])) (y.eval (env P) (ctx ++ [m])) (q.eval (env P) (ctx ++ [m])) :=
    fun w' wt hw' hwt m x y q => by
      rw [nIT_eval, NE.eval_snoc _ hj, NE.eval_snoc _ hz, NE.eval_snoc _ hwt, hw']
      simp only [NE.eval, NE.eval_snoc _ hk]
  have hN0 := hN 0 (l 0) rfl trivial
  have hN1 := hN 1 (l 1) rfl trivial
  simp only [nET, TE.eval, NE.eval, Cmp.sel_le, Cmp.sel_eq, Par.nE]
  split_ifs
  · rw [divT_eval _ _ _ (P.L * P.L) (by simp only [NE.eval, en24, en26])
      (by simp only [NE.eval, en25, en27])]
    simp only [TE.eval, ZE.eval, NE.eval, en23, en24, en25, prodT_eval _ _ _ hE hE ha hc hp, en1]
  · rw [divT_eval _ _ _ P.L (by simp only [NE.eval, en24, en28])
      (by simp only [NE.eval, en25, en29])]
    simp only [TE.eval, ZE.eval, NE.eval, en23, en24, en25, en9, dltZ_eval, eIT_eval]
  · simp only [NE.eval, en3, en1, prodT_eval _ _ _ hN0 hN0 ha hc hp]
  · simp only [NE.eval, en3, en1, nIT_eval, prodT_eval _ _ _ hN0 hN1 ha hc hp]

/-- `r2E j a c p` -/
def r2ET (k : ℕ) (j a c p : NE) : TE :=
  prodT k ps (nIT j (l 1) pK (l 1)) (nIT j (l 1) pK (l 1)) a c p

theorem r2ET_eval (P : Par) (ctx : List ℕ) {j a c p : NE} (hj : j.LvLt ctx.length)
    (ha : a.LvLt ctx.length) (hc : c.LvLt ctx.length) (hp : p.LvLt ctx.length) :
    (r2ET ctx.length j a c p).eval (env P) ctx = P.r2E (j.eval (env P) ctx) (a.eval (env P) ctx)
      (c.eval (env P) ctx) (p.eval (env P) ctx) := by
  have hN : ∀ m x y q, (nIT j (l 1) pK (l 1) x y q).eval (env P) (ctx ++ [m]) =
      P.nI (j.eval (env P) ctx) 1 P.K 1 (x.eval (env P) (ctx ++ [m]))
        (y.eval (env P) (ctx ++ [m])) (q.eval (env P) (ctx ++ [m])) := fun m x y q => by
    rw [nIT_eval, NE.eval_snoc _ hj]; rfl
  simp only [r2ET, prodT_eval _ _ _ hN hN ha hc hp, NE.eval, en1, Par.r2E]

/-- `bE j` -/
def bET (k : ℕ) (j : NE) : TE :=
  .sub (.sum ps (.var (nIT j (l 0) pK (l 1) (.lv k) (.lv k) (l 0))))
    (.sum ps (.var (nIT j (l 1) pK (l 1) (.lv k) (.lv k) (l 0))))

theorem bET_eval (P : Par) (ctx : List ℕ) {j : NE} (hj : j.LvLt ctx.length) :
    (bET ctx.length j).eval (env P) ctx = P.bE (j.eval (env P) ctx) := by
  simp only [bET, TE.eval, NE.eval, en1, en2, nIT_eval, getD_snoc_self, NE.eval_snoc _ hj,
    Par.bE]

/-- `mOf j z` -/
def mOfT (j z : NE) (a c p : NE) : NE := .ite .eq z (l 0) (nIT j (l 1) pK (l 1) a c p) (r2IT j a c p)

@[simp] theorem mOfT_eval (P : Par) (ctx : List ℕ) (j z a c p : NE) :
    (mOfT j z a c p).eval (env P) ctx = P.mOf (j.eval (env P) ctx) (z.eval (env P) ctx)
      (a.eval (env P) ctx) (c.eval (env P) ctx) (p.eval (env P) ctx) := by
  simp only [mOfT, NE.eval, Cmp.sel_eq, nIT_eval, r2IT_eval, Par.mOf, en2]
  split_ifs <;> rfl

/-- `wE j z r a p` -/
def wET (k : ℕ) (j z r a p : NE) : TE :=
  .sum ps (wTermT p (.var (mOfT j z a (.lv k) (l 0))) (.var (mOfT j z a (.lv k) (l 1)))
    (.var (xIT r (.lv k) (l 0))) (.var (xIT r (.lv k) (l 1))))

theorem wET_eval (P : Par) (ctx : List ℕ) {j z r a p : NE} (hj : j.LvLt ctx.length)
    (hz : z.LvLt ctx.length) (hr : r.LvLt ctx.length) (ha : a.LvLt ctx.length)
    (hp : p.LvLt ctx.length) :
    (wET ctx.length j z r a p).eval (env P) ctx = P.wE (j.eval (env P) ctx) (z.eval (env P) ctx)
      (r.eval (env P) ctx) (a.eval (env P) ctx) (p.eval (env P) ctx) := by
  simp only [wET, TE.eval, NE.eval, en1, wTermT_eval, mOfT_eval, xIT_eval, getD_snoc_self,
    NE.eval_snoc _ hj, NE.eval_snoc _ hz, NE.eval_snoc _ hr, NE.eval_snoc _ ha,
    NE.eval_snoc _ hp, Par.wE]

/-- `qE j z r` -/
def qET (k : ℕ) (j z r : NE) : TE :=
  .sum ps (.sub (.mul (.var (xIT r (.lv k) (l 0))) (.var (wIT j z r (.lv k) (l 0))))
    (.mul (.var (xIT r (.lv k) (l 1))) (.var (wIT j z r (.lv k) (l 1)))))

theorem qET_eval (P : Par) (ctx : List ℕ) {j z r : NE} (hj : j.LvLt ctx.length)
    (hz : z.LvLt ctx.length) (hr : r.LvLt ctx.length) :
    (qET ctx.length j z r).eval (env P) ctx =
      P.qE (j.eval (env P) ctx) (z.eval (env P) ctx) (r.eval (env P) ctx) := by
  simp only [qET, TE.eval, NE.eval, en1, wIT_eval, xIT_eval, getD_snoc_self, NE.eval_snoc _ hj,
    NE.eval_snoc _ hz, NE.eval_snoc _ hr, Par.qE]

/-- `testE j r` -/
def testET (j r : NE) : TE :=
  .sub (.sub (.mul (.cst (.ofN (.prm 30))) (.var (bIT j)))
    (.mul (.cst (zl 4)) (.add (.mul (.var (bIT j)) (.var (qIT j (l 0) r)))
      (.var (qIT j (l 1) r))))) (.cst (zl 1))

theorem testET_eval (P : Par) (ctx : List ℕ) (j r : NE) :
    (testET j r).eval (env P) ctx = P.testE (j.eval (env P) ctx) (r.eval (env P) ctx) := by
  simp only [testET, TE.eval, ZE.eval, NE.eval, en30, bIT_eval, qIT_eval, Par.testE]
  push_cast; rfl

/-- `geZ W e` -/
def geZT (e : TE) : TE := .add (.cst (zl 1)) (.sar e (.sub pW (l 1)))

@[simp] theorem geZT_eval (P : Par) (ctx : List ℕ) (e : TE) :
    (geZT e).eval (env P) ctx = geZ P.W (e.eval (env P) ctx) := by
  simp only [geZT, TE.eval, ZE.eval, NE.eval, en5, geZ]
  push_cast; rfl

/-- `accE j r` -/
def accET (j r : NE) : TE := .mul (.sub (.cst (zl 1)) (.var (uInT j r))) (geZT (testET j r))

theorem accET_eval (P : Par) (ctx : List ℕ) (j r : NE) :
    (accET j r).eval (env P) ctx = P.accE (j.eval (env P) ctx) (r.eval (env P) ctx) := by
  simp only [accET, TE.eval, ZE.eval, NE.eval, uInT_eval, geZT_eval, testET_eval, Par.accE]
  push_cast; rfl

/-- `hE j r` (for `r ≤ n`). -/
def hET (k : ℕ) (j r : NE) : TE :=
  .mul (.var (accIT j r)) (geZT (.sub (.cst (zl 0)) (.sum (.min r pn) (.var (accIT j (.lv k))))))

theorem hET_eval (P : Par) (ctx : List ℕ) {j r : NE} (hj : j.LvLt ctx.length)
    (hrn : r.eval (env P) ctx ≤ P.n) :
    (hET ctx.length j r).eval (env P) ctx = P.hE (j.eval (env P) ctx) (r.eval (env P) ctx) := by
  simp only [hET, TE.eval, ZE.eval, NE.eval, en0, accIT_eval, geZT_eval, getD_snoc_self,
    NE.eval_snoc _ hj, Par.hE, Nat.min_eq_left hrn]
  push_cast; rfl

/-- `idxE j` -/
def idxET (k : ℕ) (j : NE) : TE := .sum pn (.mul (.cst (.ofN (.lv k))) (.var (hIT j (.lv k))))

theorem idxET_eval (P : Par) (ctx : List ℕ) {j : NE} (hj : j.LvLt ctx.length) :
    (idxET ctx.length j).eval (env P) ctx = P.idxE (j.eval (env P) ctx) := by
  simp only [idxET, TE.eval, ZE.eval, NE.eval, en0, hIT_eval, getD_snoc_self, NE.eval_snoc _ hj,
    Par.idxE]

/-- `uE j r` -/
def uET (j r : NE) : TE := .add (.var (uInT j r)) (.var (hIT j r))

theorem uET_eval (P : Par) (ctx : List ℕ) (j r : NE) :
    (uET j r).eval (env P) ctx = P.uE (j.eval (env P) ctx) (r.eval (env P) ctx) := rfl

/-- `dE r` (for `r ≤ n`). -/
def dET (k : ℕ) (r : NE) : TE :=
  .add (.mul (.var (uInT ps r)) (.add (.cst (.ofN (.prm 32)))
      (.sum ps (.mul (.cst (.ofN (.lv k))) (.var (hIT (.lv k) r))))))
    (.mul (.sub (.cst (zl 1)) (.var (uInT ps r)))
      (.sum (.min r pn) (.sub (.cst (zl 1)) (.var (uInT ps (.lv k))))))

theorem dET_eval (P : Par) (ctx : List ℕ) {r : NE} (hr : r.LvLt ctx.length)
    (hrn : r.eval (env P) ctx ≤ P.n) :
    (dET ctx.length r).eval (env P) ctx = P.dE (r.eval (env P) ctx) := by
  simp only [dET, TE.eval, ZE.eval, NE.eval, en0, en1, en32, uInT_eval, hIT_eval, getD_snoc_self,
    NE.eval_snoc _ hr, Par.dE, Nat.min_eq_left hrn]
  push_cast; rfl

/-- Discharges the side conditions on the loop variables used. -/
macro "lvlt" : tactic => `(tactic| simp only [NE.LvLt, and_self, and_true, true_and, *])

/-- `dec3 e f` -/
def dec3T (e : NE) (f : NE → NE → NE → TE) : TE :=
  f (.div e (.mul (l 2) ps)) (.mod (.div e (l 2)) ps) (.mod e (l 2))

/-- `stepE j o`, the loop variables at depth `k`. -/
def stepET (k : ℕ) (j o : NE) : TE :=
  .ite .lt o pq2 (dec3T o (tET k j)) <|
  .ite .lt o (.mul (l 3) pq2) (dec3T (.mod (.sub o pq2) pq2) (eET j (.div (.sub o pq2) pq2))) <|
  .ite .lt o poR2
    (dec3T (.mod (.mod (.mod (.sub o poNA) (.mul (l 2) (.mul pK pq2))) (.mul (l 2) pq2)) pq2)
      (nET k j (.div (.sub o poNA) (.mul (l 2) (.mul pK pq2)))
        (.add (.div (.mod (.sub o poNA) (.mul (l 2) (.mul pK pq2))) (.mul (l 2) pq2)) (l 1))
        (.div (.mod (.mod (.sub o poNA) (.mul (l 2) (.mul pK pq2))) (.mul (l 2) pq2)) pq2))) <|
  .ite .lt o poB (dec3T (.sub o poR2) (r2ET k j)) <|
  .ite .lt o poW1 (bET k j) <|
  .ite .lt o poQ1 (dec3T (.sub o poW1) (wET k j (l 0))) <|
  .ite .lt o poW2 (qET k j (l 0) (.sub o poQ1)) <|
  .ite .lt o poQ2 (dec3T (.sub o poW2) (wET k j (l 1))) <|
  .ite .lt o poAcc (qET k j (l 1) (.sub o poQ2)) <|
  .ite .lt o poH (accET j (.sub o poAcc)) <|
  .ite .lt o poIdx (hET k j (.sub o poH)) <|
  .ite .lt o poU (idxET k j) <|
  uET j (.sub o poU)

theorem stepET_eval (P : Par) (ctx : List ℕ) {j o : NE} (hj : j.LvLt ctx.length)
    (ho : o.LvLt ctx.length) :
    (stepET ctx.length j o).eval (env P) ctx = P.stepE (j.eval (env P) ctx) (o.eval (env P) ctx) := by
  simp only [stepET, TE.eval, NE.eval, Cmp.sel_lt, en7, en11, en12, en13, en14, en15, en16,
    en17, en18, en19, en20, Par.stepE]
  by_cases h1 : o.eval (env P) ctx < P.q2
  · simp only [h1, ↓reduceIte, dec3T, Par.dec3]
    rw [tET_eval P ctx hj (by lvlt) (by lvlt) (by lvlt)]
    simp only [NE.eval, en1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : o.eval (env P) ctx < 3 * P.q2
  · simp only [h2, ↓reduceIte, dec3T, Par.dec3, eET_eval, NE.eval, en1, en7]
  simp only [h2, ↓reduceIte]
  by_cases h3 : o.eval (env P) ctx < P.oR2
  · simp only [h3, ↓reduceIte, dec3T, Par.dec3]
    rw [nET_eval P ctx hj (by lvlt) (by lvlt) (by lvlt) (by lvlt) (by lvlt) (by lvlt)]
    simp only [NE.eval, en1, en2, en7, en10]
  simp only [h3, ↓reduceIte]
  by_cases h4 : o.eval (env P) ctx < P.oB
  · simp only [h4, ↓reduceIte, dec3T, Par.dec3]
    rw [r2ET_eval P ctx hj (by lvlt) (by lvlt) (by lvlt)]
    simp only [NE.eval, en1, en11]
  simp only [h4, ↓reduceIte]
  by_cases h5 : o.eval (env P) ctx < P.oW1
  · simp only [h5, ↓reduceIte]; exact bET_eval P ctx hj
  simp only [h5, ↓reduceIte]
  by_cases h6 : o.eval (env P) ctx < P.oQ1
  · simp only [h6, ↓reduceIte, dec3T, Par.dec3]
    rw [wET_eval P ctx hj (by lvlt) (by lvlt) (by lvlt) (by lvlt)]
    simp only [NE.eval, en1, en13]
  simp only [h6, ↓reduceIte]
  by_cases h7 : o.eval (env P) ctx < P.oW2
  · simp only [h7, ↓reduceIte]
    rw [qET_eval P ctx hj (by lvlt) (by lvlt)]
    simp only [NE.eval, en14]
  simp only [h7, ↓reduceIte]
  by_cases h8 : o.eval (env P) ctx < P.oQ2
  · simp only [h8, ↓reduceIte, dec3T, Par.dec3]
    rw [wET_eval P ctx hj (by lvlt) (by lvlt) (by lvlt) (by lvlt)]
    simp only [NE.eval, en1, en15]
  simp only [h8, ↓reduceIte]
  by_cases h9 : o.eval (env P) ctx < P.oAcc
  · simp only [h9, ↓reduceIte]
    rw [qET_eval P ctx hj (by lvlt) (by lvlt)]
    simp only [NE.eval, en16]
  simp only [h9, ↓reduceIte]
  by_cases h10 : o.eval (env P) ctx < P.oH
  · simp only [h10, ↓reduceIte, accET_eval, NE.eval, en17]
  simp only [h10, ↓reduceIte]
  by_cases h11 : o.eval (env P) ctx < P.oIdx
  · have hr : (NE.sub o poH).eval (env P) ctx ≤ P.n := by
      simp only [NE.eval, en18]; simp only [Par.oIdx] at h11; omega
    simp only [h11, ↓reduceIte]
    rw [hET_eval P ctx hj hr]
    simp only [NE.eval, en18]
  simp only [h11, ↓reduceIte]
  by_cases h12 : o.eval (env P) ctx < P.oU
  · simp only [h12, ↓reduceIte]; exact idxET_eval P ctx hj
  simp only [h12, ↓reduceIte, uET_eval, NE.eval, en20]

/-- `exprAt u`, the loop variables at depth `k`. -/
def exprAtT (k : ℕ) (u : NE) : TE :=
  .ite .lt u pn (.cst (zl 0)) <|
  .ite .lt u (.add pn (.mul ps pSZ)) (stepET k (.div (.sub u pn) pSZ) (.mod (.sub u pn) pSZ)) <|
  dET k (.sub u (.add pn (.mul ps pSZ)))

theorem exprAtT_eval (P : Par) (ctx : List ℕ) {u : NE} (hu : u.LvLt ctx.length)
    (hut : u.eval (env P) ctx < P.total) :
    (exprAtT ctx.length u).eval (env P) ctx = P.exprAt (u.eval (env P) ctx) := by
  simp only [exprAtT, TE.eval, NE.eval, Cmp.sel_lt, en0, en1, en21, Par.exprAt]
  by_cases h1 : u.eval (env P) ctx < P.n
  · simp [h1, ZE.eval, NE.eval]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval (env P) ctx < P.n + P.s * P.SZ
  · simp only [h2, ↓reduceIte]
    rw [stepET_eval P ctx (by lvlt) (by lvlt)]
    simp only [NE.eval, en0, en21]
  simp only [h2, ↓reduceIte]
  have hr : (NE.sub u (.add pn (.mul ps pSZ))).eval (env P) ctx ≤ P.n := by
    simp only [NE.eval, en0, en1, en21]; simp only [Par.total] at hut; omega
  rw [dET_eval P ctx (by simp only [NE.LvLt, hu, and_self]) hr]
  simp only [NE.eval, en0, en1, en21]

/-- **The template of a selection stage.** -/
def progT : PE := .ofFn ptotal (exprAtT 1 (.lv 0))

/-- **The template interprets to the program of the stage.** -/
theorem progT_eval (P : Par) : progT.eval (env P) [] = P.prog := by
  simp only [progT, PE.eval, NE.eval, en22, Par.prog, ofFn_eq_range (f := P.exprAt)]
  refine List.map_congr_left fun u hu => ?_
  have := exprAtT_eval P [u] (u := .lv 0) (by simp [NE.LvLt]) (by simpa [NE.eval] using hu)
  simpa [NE.eval] using this

end SelT

end Gen

end LinearQuerySynthesis
