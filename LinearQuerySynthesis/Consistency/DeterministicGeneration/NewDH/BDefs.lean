import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Hinted

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

structure RelY (Y : Lay) (F : Fx) (Zb : ℕ) (CR : CRep) (y : CSY) (s : St) : Prop where
  rel : HV.RelV Y F Zb y.cs s
  cache : CR y.c (cArr Y s)

theorem relV_of_low {Zb : ℕ} {Y : Lay} {F : Fx} {cs : CS} {s s' : St} (h : HV.RelV Y F Zb cs s)
    (hr : ∀ j < Y.BB, s'.reg j = s.reg j) (ha : ∀ A < Y.g + 2 + 2 * Y.T, s'.arr A = s.arr A) (hg : 3 ≤ Y.g)
    (hb : 8 ≤ Y.b) : HV.RelV Y F Zb cs s' := by
  have hBB : Y.b + 8 ≤ Y.BB := by simp only [Lay.BB]; omega
  have kr : ∀ j < Y.b + 8, s'.reg j = s.reg j := fun j hj => hr j (by omega)
  obtain ⟨ectx, env, rk, rW, rz0, rz1, rpW, rt, rnv, rsh, rows, vm, hh4, hh5⟩ := h
  obtain ⟨e1, e2, e3, e4⟩ := env
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := ectx
    refine ⟨?_, ?_, ?_, ?_, fun u hu => ?_, h5, h6, h7⟩
    · rw [kr 0 (by omega)]; exact h0
    · rw [kr 1 (by omega)]; exact h1
    · rw [kr 2 (by omega)]; exact h2
    · rw [kr 3 (by omega)]; exact h3
    · rw [ha 0 (by omega)]; exact h4 u hu
  · refine ⟨fun i => by rw [ha Y.g (by omega)]; exact e1 i, fun i => by rw [ha (Y.g + 1) (by omega)]; exact e2 i,
      fun t ht i => ?_, e4⟩
    rw [ha (Y.g + 2 + 2 * t) (by omega), ha (Y.g + 3 + 2 * t) (by omega)]
    exact e3 t ht i
  · rw [kr _ (by omega)]; exact rk
  · rw [kr _ (by omega)]; exact rW
  · rw [kr _ (by omega)]; exact rz0
  · rw [kr _ (by omega)]; exact rz1
  · rw [kr _ (by omega)]; exact rpW
  · rw [kr _ (by omega)]; exact rt
  · rw [kr _ (by omega)]; exact rnv
  · rw [kr _ (by omega)]; exact rsh
  · intro i hi; refine ⟨(rows i hi).1, fun j hj => ?_⟩; rw [ha 1 (by omega)]; exact (rows i hi).2 j hj
  · intro i; rw [ha 2 (by omega)]; exact vm i
  · rw [kr 4 (by omega)]; exact hh4
  · rw [kr 5 (by omega)]; exact hh5

def YTSpecY (Y : Lay) (F : Fx) (Zb Kx : ℕ) (CR : CRep) (x : YT) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szYT x ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (y : CSY) (s : St), ctx.length = L → Bnd ctx bctx → ytLtV F.E F.Z Zb ctx x →
    BcW F.W [x.eval F.E ctx] → YC.YLetsOK [x.eval F.E ctx] y.t → GoodY F y →
    FitY F (y.next F [x.eval F.E ctx]) → RelY Y F Zb CR y s → CtxAt s Y.CB ctx →
    RelY Y F Zb CR (y.next F [x.eval F.E ctx]) (P.run s).val ∧ GoodY F (y.next F [x.eval F.E ctx]) ∧
    (P.run s).val.out = s.out ++ tp F (y.gs F [x.eval F.E ctx]) ∧ FrY Y L d s (P.run s).val ∧
    Win F.W y.nv (y.next F [x.eval F.E ctx]).nv s (P.run s).val ∧
    (P.run s).cost ≤ Kx * szYT x * ytBg F.E F.Z ctx x * cB Zb +
      Kx * (szYT x * (YT.ob F.E bctx x + 1) + (y.gs F [x.eval F.E ctx]).length +
        (y.ins [x.eval F.E ctx]).length * (F.W + 1)) * (F.v + cB F.Z)

def YPSpecY (Y : Lay) (F : Fx) (Zb Kx : ℕ) (CR : CRep) (q : YP) (L d : ℕ) (P : Prog) : Prop :=
  L + d + szYP q ≤ Y.D →
  ∀ (ctx bctx : List ℕ) (y : CSY) (s : St), ctx.length = L → Bnd ctx bctx → ypLtV F.E F.Z Zb ctx q →
    BcW F.W (q.eval F.E ctx) → YC.YLetsOK (q.eval F.E ctx) y.t → GoodY F y →
    FitY F (y.next F (q.eval F.E ctx)) → RelY Y F Zb CR y s → CtxAt s Y.CB ctx →
    RelY Y F Zb CR (y.next F (q.eval F.E ctx)) (P.run s).val ∧ GoodY F (y.next F (q.eval F.E ctx)) ∧
    (P.run s).val.out = s.out ++ tp F (y.gs F (q.eval F.E ctx)) ∧ FrY Y L d s (P.run s).val ∧
    Win F.W y.nv (y.next F (q.eval F.E ctx)).nv s (P.run s).val ∧
    (P.run s).cost ≤ Kx * szYP q * ypBg F.E F.Z ctx q * cB Zb +
      Kx * (szYP q * (YP.ob F.E bctx q + 1) + (y.gs F (q.eval F.E ctx)).length +
        (y.ins (q.eval F.E ctx)).length * (F.W + 1)) * (F.v + cB F.Z)

def LeafAt (lc : LeafC) (CR : CRep) (Y : Lay) (F : Fx) (Zb Kx : ℕ) : Prop :=
  (∀ (t : RT.XT) (L d : ℕ), YTSpecY Y F Zb Kx CR (.wd t) L d (lc.wd Y t L d)) ∧
    (∀ (a : AT) (g : G1) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bc1 a g) L d (lc.bc Y (.bc1 a g) L d)) ∧
    (∀ (a : AT) (g : GC) (L d : ℕ), YTSpecY Y F Zb Kx CR (.bcE a g) L d (lc.bc Y (.bcE a g) L d)) ∧
    (∀ (a : AT) (g : GC) (h : NE) (L d : ℕ),
      YTSpecY Y F Zb Kx CR (.bcH a g h) L d (lc.bc Y (.bcH a g h) L d)) ∧
    (∀ (a : AT) (k : NE) (L d : ℕ), YTSpecY Y F Zb Kx CR (.raw a k) L d (lc.bc Y (.raw a k) L d))

def LeafOK (lc : LeafC) (CR : Lay → Fx → CRep) (Kx KN KZ KB : ℕ) : Prop :=
  ∀ (Y : Lay) (F : Fx) (Zb : ℕ), HV.HypV Y F Zb KN KZ KB → F.sh = 0 → CacheRoom Y → LeafAt lc (CR Y F) Y F Zb Kx

def ClrOK (lc : LeafC) (CR : Lay → Fx → CRep) (Ki KN KZ KB : ℕ) : Prop :=
  ∀ (Y : Lay) (F : Fx) (Zb : ℕ), HV.HypV Y F Zb KN KZ KB → F.sh = 0 → CacheRoom Y → ClrAt (lc.clr Y) (CR Y F) Y F Ki

end LinearQuerySynthesis.IBC.D11G.GY.Hinted
