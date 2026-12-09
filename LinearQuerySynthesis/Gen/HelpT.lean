/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.FPT
import LinearQuerySynthesis.FbCirc.GateCirc

/-!
# Counted generation: the templates of the integer square root, the angle search and the gate fields

Template fragments for the blocks `SqC.Sq`, `AngC.Ang` and `GtC.Gate`, used inside the terminal, row and column
blocks. Their scalars and offsets are natural-number expressions of the enclosing environment, and their constants
come from tables of that environment: the powers `2^i` (`tpw`) and the numerators of the roots of unity
(`tre`, `tim`: `rre prec (s + 3)`, `rim prec (s + 3)`).

* `HelpT.sqT_eval`, `HelpT.angT_eval`, `HelpT.gateT_eval`: the fragments interpret to the blocks.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC

namespace HelpT

/-- A natural-number literal. -/
abbrev l (k : ℕ) : NE := .lit k

/-- An integer literal. -/
abbrev zl (k : ℕ) : ZE := .ofN (.lit k)

/-! ### The integer square root -/

/-- `prevE o u` -/
def prevT (o u : NE) : TE := .ite .eq u (l 0) (.cst (zl 0)) (.var (.sub (.add o u) (l 1)))

/-- The power `2^(K - 1 - u)` from the table `tpw`. -/
def pwKT (K u : NE) (tpw : ℕ) : TE := .cst (.tab tpw (.sub (.sub K (l 1)) u))

/-- `sqE W K px o u` -/
def sqET (W K px o u : NE) (tpw : ℕ) : TE :=
  .add (prevT o u) (.mul (pwKT K u tpw)
    (FPT.geZG W (.sub (.var px) (.mul (.add (prevT o u) (pwKT K u tpw))
      (.add (prevT o u) (pwKT K u tpw))))))

/-- **`Sq W K px o`**, the loop variable at depth `k`. -/
def sqT (k : ℕ) (W K px o : NE) (tpw : ℕ) : PE := .ofFn K (sqET W K px o (.lv k) tpw)

theorem prevT_eval (E : Env) (ctx : List ℕ) (o u : NE) :
    (prevT o u).eval E ctx = SqC.prevE (o.eval E ctx) (u.eval E ctx) := by
  simp only [prevT, TE.eval, ZE.eval, NE.eval, Cmp.sel_eq, SqC.prevE]
  split_ifs <;> simp

theorem sqT_eval (E : Env) (ctx : List ℕ) {W K px o : NE} {tpw : ℕ} (hW : W.LvLt ctx.length)
    (hK : K.LvLt ctx.length) (hpx : px.LvLt ctx.length) (ho : o.LvLt ctx.length)
    (hpw : ∀ i < K.eval E ctx, E.tz tpw i = 2 ^ i) :
    (sqT ctx.length W K px o tpw).eval E ctx =
      SqC.Sq (W.eval E ctx) (K.eval E ctx) (px.eval E ctx) (o.eval E ctx) := by
  rw [SqC.Sq, ofFn_eq_range (f := SqC.sqE (W.eval E ctx) (K.eval E ctx) (px.eval E ctx) (o.eval E ctx))]
  simp only [sqT, PE.eval]
  refine List.map_congr_left fun u hu => ?_
  have hu' := List.mem_range.1 hu
  have h2 : E.tz tpw (K.eval E ctx - 1 - u) = 2 ^ (K.eval E ctx - 1 - u) := hpw _ (by omega)
  simp only [sqET, pwKT, TE.eval, ZE.eval, NE.eval, FPT.geZG_eval, prevT_eval, SelT.getD_snoc_self,
    NE.eval_snoc _ hW, NE.eval_snoc _ hK, NE.eval_snoc _ hpx, NE.eval_snoc _ ho, h2, SqC.sqE]

/-! ### The angle search -/

/-- `o + 3 s + j`, `s = (u - 6) / 3` -/
def o3T (o u : NE) (j : ℕ) : NE := .add (.add o (.mul (l 3) (.div (.sub u (l 6)) (l 3)))) (l j)

/-- The step of the angle search, the constants from the tables `tre`, `tim` at `s = (u - 6) / 3`. -/
def angStepT (W o u p2prec : NE) (tre tim : ℕ) : TE :=
  .ite .eq (.mod (.sub u (l 6)) (l 3)) (l 0)
    (FPT.geZG W (.sub (.mul (.var (o3T o u 5)) (.cst (.tab tre (.div (.sub u (l 6)) (l 3)))))
      (.mul (.var (o3T o u 4)) (.cst (.tab tim (.div (.sub u (l 6)) (l 3))))))) <|
  .ite .eq (.mod (.sub u (l 6)) (l 3)) (l 1)
    (.add (.mul (.var (o3T o u 6))
        (.add (.mul (.var (o3T o u 4)) (.cst (.tab tre (.div (.sub u (l 6)) (l 3)))))
          (.mul (.var (o3T o u 5)) (.cst (.tab tim (.div (.sub u (l 6)) (l 3)))))))
      (.mul (.sub (.cst (zl 1)) (.var (o3T o u 6))) (.mul (.var (o3T o u 4)) (.cst (.ofN p2prec))))) <|
  .add (.mul (.var (o3T o u 6))
      (.sub (.mul (.var (o3T o u 5)) (.cst (.tab tre (.div (.sub u (l 6)) (l 3)))))
        (.mul (.var (o3T o u 4)) (.cst (.tab tim (.div (.sub u (l 6)) (l 3)))))))
    (.mul (.sub (.cst (zl 1)) (.var (o3T o u 6))) (.mul (.var (o3T o u 5)) (.cst (.ofN p2prec))))

/-- `angE W prec b px py o u`, the loop variable at depth `k`; `p2prec = 2^prec`, `p2b1 = 2^(b-1)`,
`p2b = 2^b`. -/
def angET (k : ℕ) (W b px py o u p2prec p2b1 p2b : NE) (tre tim tpw : ℕ) : TE :=
  .ite .eq u (l 0) (.mul (FPT.geZG W (.sub (.var px) (.cst (zl 1)))) (FPT.geZG W (.var py))) <|
  .ite .eq u (l 1)
    (.mul (FPT.geZG W (.sub (.cst (zl 0)) (.var px))) (FPT.geZG W (.sub (.var py) (.cst (zl 1))))) <|
  .ite .eq u (l 2)
    (.mul (FPT.geZG W (.sub (.cst (.sub (zl 0) (zl 1))) (.var px)))
      (FPT.geZG W (.sub (.cst (zl 0)) (.var py)))) <|
  .ite .eq u (l 3)
    (.sub (.cst (zl 1)) (.add (.var o) (.add (.var (.add o (l 1))) (.var (.add o (l 2)))))) <|
  .ite .eq u (l 4)
    (.add (.mul (.sub (.var o) (.var (.add o (l 2)))) (.var px))
      (.mul (.sub (.var (.add o (l 1))) (.var (.add o (l 3)))) (.var py))) <|
  .ite .eq u (l 5)
    (.add (.mul (.sub (.var o) (.var (.add o (l 2)))) (.var py))
      (.mul (.sub (.var (.add o (l 3))) (.var (.add o (l 1)))) (.var px))) <|
  .ite .lt u (.add (l 6) (.mul (l 3) (.sub b (l 1)))) (angStepT W o u p2prec tre tim) <|
  .ite .eq u (.add (l 6) (.mul (l 3) (.sub b (l 1))))
    (.add (.add (.mul (.var (.add o (l 1))) (.cst (.ofN p2b1)))
        (.add (.mul (.var (.add o (l 2))) (.cst (.mul (zl 2) (.ofN p2b1))))
          (.mul (.var (.add o (l 3))) (.cst (.mul (zl 3) (.ofN p2b1))))))
      (.sum (.sub b (l 1)) (.mul (.var (.add (.add o (.mul (l 3) (.lv k))) (l 6)))
        (.cst (.tab tpw (.sub (.sub (.sub b (l 1)) (l 1)) (.lv k))))))) <|
  .sub (.sar (.add (.var (.add (.add o (l 6)) (.mul (l 3) (.sub b (l 1))))) (.cst (zl 1))) (l 1))
    (.mul (.cst (.ofN p2b)) (.sar (.add (.var (.add (.add o (l 6)) (.mul (l 3) (.sub b (l 1)))))
      (.cst (zl 1))) (.add b (l 1))))

/-- **`Ang W prec b px py o`**, the loop variables at depths `k`, `k + 1`. -/
def angT (k : ℕ) (W b px py o p2prec p2b1 p2b : NE) (tre tim tpw : ℕ) : PE :=
  .ofFn (.add (l 8) (.mul (l 3) (.sub b (l 1))))
    (angET (k + 1) W b px py o (.lv k) p2prec p2b1 p2b tre tim tpw)

/-- The tables of the angle search: the numerators of the roots and the powers. -/
structure AngTabs (E : Env) (prec b : ℕ) (tre tim tpw : ℕ) : Prop where
  re : ∀ s < AngC.nS b, E.tz tre s = AngC.rre prec (s + 3)
  im : ∀ s < AngC.nS b, E.tz tim s = AngC.rim prec (s + 3)
  pw : ∀ i < AngC.nS b, E.tz tpw i = 2 ^ i

theorem angET_eval (E : Env) (ctx : List ℕ) {W b px py o u p2prec p2b1 p2b : NE} {prec : ℕ}
    {tre tim tpw : ℕ} (hW : W.LvLt ctx.length) (hb : b.LvLt ctx.length) (hpx : px.LvLt ctx.length)
    (hpy : py.LvLt ctx.length) (ho : o.LvLt ctx.length) (hu : u.LvLt ctx.length)
    (hp1 : p2prec.LvLt ctx.length) (hp2 : p2b1.LvLt ctx.length) (hp3 : p2b.LvLt ctx.length)
    (e1 : p2prec.eval E ctx = 2 ^ prec) (e2 : p2b1.eval E ctx = 2 ^ (b.eval E ctx - 1))
    (e3 : p2b.eval E ctx = 2 ^ b.eval E ctx) (hT : AngTabs E prec (b.eval E ctx) tre tim tpw) :
    (angET ctx.length W b px py o u p2prec p2b1 p2b tre tim tpw).eval E ctx =
      AngC.angE (W.eval E ctx) prec (b.eval E ctx) (px.eval E ctx) (py.eval E ctx) (o.eval E ctx)
        (u.eval E ctx) := by
  -- these hypotheses are not needed by this proof; they are kept in the statement
  have _ := hW
  have _ := hpx
  have _ := hpy
  have _ := hu
  have _ := hp1
  have _ := hp2
  have _ := hp3
  simp only [angET, TE.eval, ZE.eval, NE.eval, Cmp.sel_eq, Cmp.sel_lt, FPT.geZG_eval, AngC.angE,
    AngC.nS]
  by_cases h0 : u.eval E ctx = 0
  · simp [h0]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval E ctx = 1
  · simp [h1]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval E ctx = 2
  · simp [h2]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u.eval E ctx = 3
  · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : u.eval E ctx = 4
  · simp [h4]
  simp only [h4, ↓reduceIte]
  by_cases h5 : u.eval E ctx = 5
  · simp [h5]
  simp only [h5, ↓reduceIte]
  by_cases h6 : u.eval E ctx < 6 + 3 * (b.eval E ctx - 1)
  · simp only [h6, ↓reduceIte]
    have hs : (u.eval E ctx - 6) / 3 < AngC.nS (b.eval E ctx) := by simp only [AngC.nS]; omega
    have r1 := hT.re _ hs
    have r2 := hT.im _ hs
    simp only [angStepT, o3T, TE.eval, ZE.eval, NE.eval, Cmp.sel_eq, FPT.geZG_eval, r1, r2, e1]
    split_ifs <;> push_cast <;> rfl
  simp only [h6, ↓reduceIte]
  by_cases h7 : u.eval E ctx = 6 + 3 * (b.eval E ctx - 1)
  · simp only [h7, ↓reduceIte, e2]
    push_cast
    congr 1
    congr 1
    refine List.map_congr_left fun s hs => ?_
    have hs' := List.mem_range.1 hs
    have r := hT.pw (b.eval E ctx - 1 - 1 - s) (by simp only [AngC.nS]; omega)
    simp only [SelT.getD_snoc_self, NE.eval_snoc _ ho, NE.eval_snoc _ hb, r]
  simp only [h7, ↓reduceIte, e3]
  push_cast
  ring_nf

theorem angT_eval (E : Env) (ctx : List ℕ) {W b px py o p2prec p2b1 p2b : NE} {prec : ℕ}
    {tre tim tpw : ℕ} (hW : W.LvLt ctx.length) (hb : b.LvLt ctx.length) (hpx : px.LvLt ctx.length)
    (hpy : py.LvLt ctx.length) (ho : o.LvLt ctx.length)
    (hp1 : p2prec.LvLt ctx.length) (hp2 : p2b1.LvLt ctx.length) (hp3 : p2b.LvLt ctx.length)
    (e1 : p2prec.eval E ctx = 2 ^ prec) (e2 : p2b1.eval E ctx = 2 ^ (b.eval E ctx - 1))
    (e3 : p2b.eval E ctx = 2 ^ b.eval E ctx) (hT : AngTabs E prec (b.eval E ctx) tre tim tpw) :
    (angT ctx.length W b px py o p2prec p2b1 p2b tre tim tpw).eval E ctx =
      AngC.Ang (W.eval E ctx) prec (b.eval E ctx) (px.eval E ctx) (py.eval E ctx) (o.eval E ctx) := by
  rw [AngC.Ang, ofFn_eq_range (f := AngC.angE (W.eval E ctx) prec (b.eval E ctx) (px.eval E ctx)
    (py.eval E ctx) (o.eval E ctx))]
  simp only [angT, PE.eval, NE.eval, AngC.nA, AngC.nS]
  refine List.map_congr_left fun u _ => ?_
  have hl : (ctx ++ [u]).length = ctx.length + 1 := by simp
  have := angET_eval (E := E) (ctx := ctx ++ [u]) (W := W) (b := b) (px := px) (py := py) (o := o)
    (u := .lv ctx.length) (p2prec := p2prec) (p2b1 := p2b1) (p2b := p2b) (prec := prec)
    (tre := tre) (tim := tim) (tpw := tpw) (hW.mono (by simp)) (hb.mono (by simp))
    (hpx.mono (by simp)) (hpy.mono (by simp)) (ho.mono (by simp)) (by simp [NE.LvLt])
    (hp1.mono (by simp)) (hp2.mono (by simp)) (hp3.mono (by simp))
    (by rw [NE.eval_snoc _ hp1]; exact e1) (by rw [NE.eval_snoc _ hp2, NE.eval_snoc _ hb]; exact e2)
    (by rw [NE.eval_snoc _ hp3, NE.eval_snoc _ hb]; exact e3) (by rw [NE.eval_snoc _ hb]; exact hT)
  rw [hl] at this
  rw [this]
  simp only [NE.eval_snoc _ hW, NE.eval_snoc _ hb, NE.eval_snoc _ hpx, NE.eval_snoc _ hpy,
    NE.eval_snoc _ ho, NE.eval, SelT.getD_snoc_self]

/-! ### The gate fields -/

/-- `g1E W q b pd o u`, the loop variable at depth `k`; `p2sF = 2^(sF b)`, `p4sF = 4^(sF b)`. -/
def g1ET (k : ℕ) (W q pd o u p2sF p4sF : NE) (tpw : ℕ) : TE :=
  .ite .lt u (.add q (l 1))
    (FPT.geZG W (.sub (.sub (.var pd) (.cst (zl 1))) (.cst (.tab tpw u)))) <|
  .ite .eq u (.add q (l 1)) (.sum (.add q (l 1)) (.var (.add o (.lv k)))) <|
  .ite .eq u (.add (.add q (l 1)) (l 1))
    (.add (.cst (zl 1)) (.sum (.add q (l 1)) (.mul (.var (.add o (.lv k))) (.cst (.tab tpw (.lv k)))))) <|
  .ite .eq u (.add (.add q (l 1)) (l 2)) (FPT.geZG W (.sub (.var pd) (.cst (zl 1)))) <|
  .ite .eq u (.add (.add q (l 1)) (l 3))
    (.mul (.sub (.mul (.cst (zl 2)) (.var pd)) (.var (.add (.add o (.add q (l 1))) (l 1))))
      (.cst (.ofN p2sF))) <|
  .ite .eq u (.add (.add q (l 1)) (l 4))
    (.mul (.var (.add (.add o (.add q (l 1))) (l 2)))
      (.sub (.mul (.cst (zl 4)) (.var pd)) (.var (.add (.add o (.add q (l 1))) (l 1))))) <|
  .mul (.mul (.var (.add (.add o (.add q (l 1))) (l 1))) (.var (.add (.add o (.add q (l 1))) (l 4))))
    (.cst (.ofN p4sF))

/-- The tables of the gate fields: the powers and the numerators of the roots at precision `pF b`. -/
structure GateTabs (E : Env) (q b : ℕ) (tre tim tpw : ℕ) : Prop where
  pw : ∀ i < GtC.Ks q b, E.tz tpw i = 2 ^ i
  ang : AngTabs E (GtC.pF b) b tre tim tpw

/-- **`Gate W q b pd o`**, the loop variables at depths `k`, `k + 1`; `p2sF = 2^(sF b)`,
`p4sF = 4^(sF b)`, `p2pF = 2^(pF b)`, `p2b1 = 2^(b - 1)`, `p2b = 2^b`. -/
def gateT (k : ℕ) (W q b pd o p2sF p4sF p2pF p2b1 p2b : NE) (tre tim tpw : ℕ) : PE :=
  .app (.app (.app (.ofFn (.add (.add q (l 1)) (l 6)) (g1ET (k + 1) W q pd o (.lv k) p2sF p4sF tpw))
      (sqT k W (.add (.add q (.add (.mul (l 2) b) (l 10))) (l 2)) (.add (.add o (.add q (l 1))) (l 5))
        (.add o (.add (.add q (l 1)) (l 6))) tpw))
    (angT k W b (.add (.add o (.add q (l 1))) (l 3))
      (.add (.add o (.add (.add q (l 1)) (l 6))) (.sub (.add (.add q (.add (.mul (l 2) b) (l 10))) (l 2)) (l 1)))
      (.add (.add o (.add (.add q (l 1)) (l 6))) (.add (.add q (.add (.mul (l 2) b) (l 10))) (l 2)))
      p2pF p2b1 p2b tre tim tpw))
    (.one (.mul (.var (.add (.add o (.add q (l 1))) (l 2)))
      (.var (.add (.add (.add (.add o (.add (.add q (l 1)) (l 6))) (.add (.add q (.add (.mul (l 2) b) (l 10))) (l 2)))
        (l 7)) (.mul (l 3) (.sub b (l 1)))))))

theorem g1ET_eval (E : Env) (ctx : List ℕ) {W q pd o u p2sF p4sF : NE} {b tpw : ℕ}
    (hq : q.LvLt ctx.length) (ho : o.LvLt ctx.length)
    (e1 : p2sF.eval E ctx = 2 ^ GtC.sF b) (e2 : p4sF.eval E ctx = 4 ^ GtC.sF b)
    (hT : ∀ i < GtC.nC (q.eval E ctx), E.tz tpw i = 2 ^ i) :
    (g1ET ctx.length W q pd o u p2sF p4sF tpw).eval E ctx =
      GtC.g1E (W.eval E ctx) (q.eval E ctx) b (pd.eval E ctx) (o.eval E ctx) (u.eval E ctx) := by
  have _ := hq  -- not needed by this proof; kept in the statement
  simp only [g1ET, TE.eval, ZE.eval, NE.eval, Cmp.sel_eq, Cmp.sel_lt, FPT.geZG_eval, GtC.g1E, GtC.nC]
  by_cases h0 : u.eval E ctx < q.eval E ctx + 1
  · simp [h0, hT _ (by simpa [GtC.nC] using h0)]
  simp only [h0, ↓reduceIte]
  by_cases h1 : u.eval E ctx = q.eval E ctx + 1
  · simp only [h1, ↓reduceIte]
    congr 1
    refine List.map_congr_left fun k' _ => ?_
    simp [NE.eval_snoc _ ho]
  simp only [h1, ↓reduceIte]
  by_cases h2 : u.eval E ctx = q.eval E ctx + 1 + 1
  · simp only [h2, ↓reduceIte]
    push_cast
    congr 2
    refine List.map_congr_left fun k' hk' => ?_
    have := hT k' (by simpa [GtC.nC] using List.mem_range.1 hk')
    simp [NE.eval_snoc _ ho, this]
  simp only [h2, ↓reduceIte]
  by_cases h3 : u.eval E ctx = q.eval E ctx + 1 + 2
  · simp [h3]
  simp only [h3, ↓reduceIte]
  by_cases h4 : u.eval E ctx = q.eval E ctx + 1 + 3
  · simp [h4, e1]
  simp only [h4, ↓reduceIte]
  by_cases h5 : u.eval E ctx = q.eval E ctx + 1 + 4
  · simp [h5]
  simp only [h5, ↓reduceIte, e2]
  push_cast
  rfl

theorem gateT_eval (E : Env) (ctx : List ℕ) {W q b pd o p2sF p4sF p2pF p2b1 p2b : NE}
    {tre tim tpw : ℕ} (hW : W.LvLt ctx.length) (hq : q.LvLt ctx.length) (hb : b.LvLt ctx.length)
    (hpd : pd.LvLt ctx.length) (ho : o.LvLt ctx.length) (hs1 : p2sF.LvLt ctx.length)
    (hs2 : p4sF.LvLt ctx.length) (hp1 : p2pF.LvLt ctx.length) (hp2 : p2b1.LvLt ctx.length)
    (hp3 : p2b.LvLt ctx.length)
    (e1 : p2sF.eval E ctx = 2 ^ GtC.sF (b.eval E ctx)) (e2 : p4sF.eval E ctx = 4 ^ GtC.sF (b.eval E ctx))
    (e3 : p2pF.eval E ctx = 2 ^ GtC.pF (b.eval E ctx)) (e4 : p2b1.eval E ctx = 2 ^ (b.eval E ctx - 1))
    (e5 : p2b.eval E ctx = 2 ^ b.eval E ctx)
    (hT : GateTabs E (q.eval E ctx) (b.eval E ctx) tre tim tpw) :
    (gateT ctx.length W q b pd o p2sF p4sF p2pF p2b1 p2b tre tim tpw).eval E ctx =
      GtC.Gate (W.eval E ctx) (q.eval E ctx) (b.eval E ctx) (pd.eval E ctx) (o.eval E ctx) := by
  have hl : ∀ k, (l k).LvLt ctx.length := fun _ => trivial
  simp only [gateT, PE.eval, GtC.Gate]
  congr 1
  congr 1
  congr 1
  · rw [ofFn_eq_range (f := GtC.g1E (W.eval E ctx) (q.eval E ctx) (b.eval E ctx) (pd.eval E ctx)
      (o.eval E ctx))]
    simp only [NE.eval, GtC.n1, GtC.nC]
    refine List.map_congr_left fun u _ => ?_
    have hl' : (ctx ++ [u]).length = ctx.length + 1 := by simp
    have := g1ET_eval (E := E) (ctx := ctx ++ [u]) (W := W) (q := q) (pd := pd) (o := o)
      (u := .lv ctx.length) (p2sF := p2sF) (p4sF := p4sF) (b := b.eval E ctx) (tpw := tpw)
      (hq.mono (by simp)) (ho.mono (by simp)) (by rw [NE.eval_snoc _ hs1]; exact e1)
      (by rw [NE.eval_snoc _ hs2]; exact e2)
      (fun i hi => hT.pw i (by rw [NE.eval_snoc _ hq] at hi; simp only [GtC.nC, GtC.Ks] at hi ⊢; omega))
    rw [hl'] at this
    rw [this]
    simp only [NE.eval_snoc _ hW, NE.eval_snoc _ hq, NE.eval_snoc _ hpd, NE.eval_snoc _ ho, NE.eval,
      SelT.getD_snoc_self]
  · rw [sqT_eval E ctx hW (by simp [NE.LvLt, hq, hb]) (by simp [NE.LvLt, hq, ho])
      (by simp [NE.LvLt, hq, ho]) (fun i hi => hT.pw i (by simp only [NE.eval] at hi; simp only [GtC.Ks, GtC.sF]; omega))]
    simp only [NE.eval, GtC.Ks, GtC.sF, GtC.oS, GtC.n1, GtC.nC]
  · rw [angT_eval E ctx (prec := GtC.pF (b.eval E ctx)) hW hb (by simp [NE.LvLt, hq, ho])
      (by simp [NE.LvLt, hq, ho, hb]) (by simp [NE.LvLt, hq, ho, hb]) hp1 hp2 hp3 e3 e4 e5 hT.ang]
    simp only [NE.eval, GtC.Ks, GtC.sF, GtC.oS, GtC.oA, GtC.n1, GtC.nC]

end HelpT

end Gen

end LinearQuerySynthesis
