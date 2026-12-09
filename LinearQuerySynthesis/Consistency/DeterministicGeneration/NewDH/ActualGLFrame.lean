import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFull
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem GInv.of_scratch {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {k0 n j d : ℕ} {gs : List Gt} {s t : St} (h : GInv Y G c₀ ns ls k0 gs s)
    (hc0 : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) {R A : ℕ → Prop} (fr : Only R A s t)
    (hr : ∀ r, KeptR Y n j d r → ¬R r) (ha : ∀ a, KeptA Y j d a → ¬A a) (rk : ¬R Y.RK)
    (ga : ∀ a, Y.GA ≤ a → a < Y.GA+3 → ¬A a) : GInv Y G c₀ ns ls k0 gs t := by
  have f := (fr.gfr hr ha).mono (d':=0) hn.le hj.le (by omega)
  apply GInv.mk' (h.ctx.of_only f.only H.ga hc0 (fun _ a b => b a) (fun _ a b => b a))
  · apply h.store.of_eq; intro i hi
    rw [fr.2.1 _ (ga _ (by omega) (by omega)),fr.2.1 _ (ga _ (by omega) (by omega)),
        fr.2.1 _ (ga _ (by omega) (by omega))]; simp
  · exact (fr.1 _ rk).trans h.rk

theorem fullP_frame {Y : GLay} {n j d r A Lr Q : ℕ} (hn : n+1≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D)
    (hL : Lr=Y.OL d ∨ Lr=Y.LL j ∨ Lr=Y.S d 11 ∨ Lr=Y.S d 12) (hQ : Q=Y.S d 13 ∨ Q=Y.S d 14)
    (hA : A=Y.OA d ∨ A=Y.XA d ∨ A=Y.YA d ∨ A=Y.LA j) :
    (KeptR Y n j d r → ¬WM Y n d Lr Q r) ∧ (KeptA Y j d r → r≠A) ∧ ¬WM Y n d Lr Q Y.RK ∧
    (Y.GA ≤ r → r < Y.GA+3 → r≠A) := by
  simp only [KeptR,KeptA,WM,GLay.ns,GLay.LL,GLay.OL,GLay.WR,GLay.tb,GLay.S,GLay.BB,
    GLay.OA,GLay.LA,GLay.XA,GLay.YA,GLay.RK,GLay.GA] at *
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem fullP_ginv {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {k0 n j d A Lr : ℕ} {gs : List Gt} {s : St} {w : GlW} (h : GInv Y G c₀ ns ls k0 gs s)
    (hn : ns.length=n) (hj : ls.length=j) (hc : c₀.length=Y.L0) (hnD : n+1≤Y.D) (hjD : j≤Y.D)
    (hdD : d≤Y.D) (hL : Lr=Y.OL d ∨ Lr=Y.LL j ∨ Lr=Y.S d 11 ∨ Lr=Y.S d 12)
    (hA : A=Y.OA d ∨ A=Y.XA d ∨ A=Y.YA d ∨ A=Y.LA j) (ok : wOk G c₀ ns w)
    (hs : w.sz≤Y.D) (vb : VB G.Z ns ls) (hl : (w.eval G.E c₀ ns ls).length < 2^G.Z)
    (mat : MatOk Y G n j d A Lr (Y.S d 13) w) :
    let t := ((Y.fullP n j d w A Lr).run s).val
    let xs := w.eval G.E c₀ ns ls
    GInv Y G c₀ ns ls k0 gs t ∧ GFr Y n j d s t ∧ LStore t A 0 xs ∧ t.reg Lr = xs.length ∧
    ((Y.fullP n j d w A Lr).run s).cost ≤ wmcF G c₀ ns ls w := by
  obtain ⟨xs,ln,fr,tc⟩ := fullP_of_mat H mat hn hj hnD hjD hdD hc hL hA h.ctx ok hs vb hl
  have frame := fun r => fullP_frame (r:=r) hnD hjD hdD hL (Or.inl rfl : Y.S d 13=Y.S d 13 ∨ Y.S d 13=Y.S d 14) hA
  exact ⟨h.of_scratch H hc hn hj fr (fun r => (frame r).1) (fun r => (frame r).2.1) (frame 0).2.2.1
      (fun r => (frame r).2.2.2),fr.gfr (fun r => (frame r).1) (fun r => (frame r).2.1),xs,ln,tc⟩

end LinearQuerySynthesis.IBC.D11G.GLM
