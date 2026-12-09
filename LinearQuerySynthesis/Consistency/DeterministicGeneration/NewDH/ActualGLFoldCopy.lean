import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem GInv.with_list {Y : GLay} {G : GPar} {c₀ ns : List ℕ} {ls : List (List ℕ)} {k : ℕ} {gs : List Gt} {s : St} {l : List ℕ}
    (iv : GInv Y G c₀ ns ls k gs s) (len : s.reg (Y.LL ls.length)=l.length) (st : LStore s (Y.LA ls.length) 0 l) :
    GInv Y G c₀ ns (ls++[l]) k gs s := by
  refine ⟨iv.env,iv.c0,iv.nsC,?_,iv.store,iv.rk⟩
  intro j hj
  by_cases h : j<ls.length
  · rw [List.getD_append _ _ _ _ h]; exact iv.lsC j h
  · have eq : j=ls.length := by simp only [List.length_append,List.length_singleton] at hj; omega
    subst j
    rw [show (ls++[l]).getD ls.length []=l by
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_refl _)]; simp]
    exact ⟨len,st⟩

set_option maxHeartbeats 1000000 in
theorem fold_transfer {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k i A Ar B Br : ℕ} {gs : List Gt} {l : List ℕ} {s : St} (iv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (ctr : n ≤ i ∧ i ≤ n+1)
    (slots : (A=Y.OA d ∧ Ar=Y.OL d ∧ B=Y.LA j ∧ Br=Y.LL j) ∨ (A=Y.LA j ∧ Ar=Y.LL j ∧ B=Y.OA d ∧ Br=Y.OL d))
    (len : s.reg Ar=l.length) (st : LStore s A 0 l) (z : RB G.Z .l l) :
    let P := GLay.copyP (Y.ns i) (Y.S d 9) A Ar B Br
    let t := (P.run s).val
    GInv Y G c₀ ns ls k gs t ∧ LStore t B 0 l ∧ t.reg Br=l.length ∧
    (n < i → t.reg (Y.ns n)=s.reg (Y.ns n)) ∧ GFr Y n j d s t ∧ (P.run s).cost≤24*cB G.Z*(l.length+1) := by
  obtain ⟨st',len',fr,c⟩ := copyP_spec H (r:=Y.ns i) (t:=Y.S d 9) (A:=A) (Ar:=Ar) (B:=B) (Br:=Br) (s:=s)
    (ns_lt_BB (by omega)).le (S_lt_BB hdd (by decide)).le
    (by rcases slots with ⟨_,rfl,_,_⟩|⟨_,rfl,_,_⟩; exact (OL_lt_BB hdd).le; exact (LL_lt_BB hjd).le)
    (by rcases slots with ⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩; exact (LL_lt_BB hjd).le; exact (OL_lt_BB hdd).le)
    (by simp only [GLay.OA,GLay.LA,GLay.AA] at *; omega) (by simp only [GLay.OA,GLay.LA,GLay.AA] at *; omega)
    (by simp only [GLay.OA,GLay.LA] at *; omega) (by simp only [GLay.S,GLay.ns]; omega)
    (by simp only [GLay.LL,GLay.OL,GLay.ns] at *; omega) (by simp only [GLay.LL,GLay.OL,GLay.ns] at *; omega)
    (by simp only [GLay.S,GLay.LL,GLay.OL] at *; omega) (by simp only [GLay.LL,GLay.OL] at *; omega)
    len st z.1 z.2
  have keepR : ∀ r, KeptR Y n j d r → ¬(r=Br ∨ r=Y.ns i ∨ r=Y.S d 9) := by
    intro r h; simp only [KeptR,GLay.ns,GLay.LL,GLay.OL,GLay.WR,GLay.S,GLay.tb] at *; omega
  have keepA : ∀ a, KeptA Y j d a → a≠B := by
    intro a h; simp only [KeptA,GLay.LA,GLay.OA,GLay.XA,GLay.YA] at *; omega
  have inv := iv.of_scratch H hc hn hj fr keepR keepA
    (by simp only [GLay.RK,GLay.LL,GLay.OL,GLay.ns,GLay.S] at *; omega)
    (by intro a h l; simp only [GLay.GA,GLay.LA,GLay.OA] at *; omega)
  exact ⟨inv,st',len',fun h=>fr.1 _ (by simp only [GLay.LL,GLay.OL,GLay.ns,GLay.S] at *; omega),fr.gfr keepR keepA,c⟩

end LinearQuerySynthesis.IBC.D11G.GLM
