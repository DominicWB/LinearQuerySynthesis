import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMaterialize
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def addMat (Y : GLay) (n j d B i q : ℕ) (w : GlW) : Prog :=
  .seq (mvi (Y.S d i) 0) (Y.matP n j d B (Y.S d i) (Y.S d q) w)

set_option maxHeartbeats 800000 in
theorem add_mat {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k i q B M : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G c₀ ns ls k gs s) (hc : c₀.length=Y.L0)
    (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (slots : (B=Y.XA d ∧ i=11 ∧ q=13) ∨ (B=Y.YA d ∧ i=12 ∧ q=14)) (w : GlW)
    (ok : wOk G c₀ ns w) (sz : w.sz≤Y.D) (vb : VB G.Z ns ls) (mq : s.reg (Y.S d q)=M)
    (mz : M<2^G.Z) (fit : M≤(w.eval G.E c₀ ns ls).length) :
    let P := addMat Y n j d B i q w
    let t := (P.run s).val
    GInv Y G c₀ ns ls k gs t ∧ LStore t B 0 ((w.eval G.E c₀ ns ls).take M) ∧ t.reg (Y.S d i)=M ∧
    (∀ a, a≠B → t.arr a=s.arr a) ∧ (∀ l, 11 ≤ l → l<16 → l≠i → l≠q → t.reg (Y.S d l)=s.reg (Y.S d l)) ∧
    GFr Y n j d s t ∧ (P.run s).cost≤4*cB G.Z+wmcP G c₀ ns ls w M := by
  let t := s.setReg (Y.S d i) 0
  have hi : i<16 := by omega
  have hq : q<16 := by omega
  have f₀:=add_set Y n d i hi s 0
  have i' := add_inv H iv hc hn hj hnd hjd hdd f₀
  have vq : t.reg (Y.S d q)=M := (sR_ne _ _ (by simp only [GLay.S]; omega)).trans mq
  obtain ⟨st,ln,_,f,c⟩ := matP_spec H n j d B (Y.S d i) (Y.S d q) w c₀ ns ls t M [] hn hj hnd hjd hdd hc
    (by rcases slots with ⟨_,rfl,_⟩|⟨_,rfl,_⟩; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl)))
    (by rcases slots with ⟨_,_,rfl⟩|⟨_,_,rfl⟩; exact Or.inl rfl;exact Or.inr rfl)
    (by rcases slots with ⟨rfl,_,_⟩|⟨rfl,_,_⟩;exact Or.inr (Or.inl rfl);exact Or.inr (Or.inr (Or.inl rfl)))
    i'.ctx ok sz vb vq mz (sR_self ..) (by intro a ha; simp at ha) (by simp [min_eq_left fit,mz])
  have f₁:=f.mono (R':=addRegs Y n d) (A':=addArrays Y d) (fun _ h=>add_wm (add_reg hi rfl) (add_reg hq rfl) h)
    (fun _ h=>by rcases slots with ⟨e,_,_⟩|⟨e,_,_⟩;exact Or.inl (h.trans e);exact Or.inr (Or.inl (h.trans e)))
  have fr:=data_trans f₀ f₁
  have c₀' := mvi_cost_le (Z:=G.Z) (s:=s) (d:=Y.S d i) (k:=0) (lt_Z_of_BB H (S_lt_BB hdd hi).le) (by simp)
  let t' := ((Y.matP n j d B (Y.S d i) (Y.S d q) w).run t).val
  change LStore t' B 0 _ at st
  change t'.reg _=_ at ln
  refine ⟨add_inv H iv hc hn hj hnd hjd hdd fr,?_,?_,?_,?_,add_gfr hnd hjd hdd fr,Nat.add_le_add c₀' c⟩
  · change LStore t' B 0 _; simpa only [List.nil_append] using st
  · change t'.reg _=_; simpa only [List.length_nil,Nat.zero_add,min_eq_left fit] using ln
  · intro a h; exact f.2.1 a h
  · intro l ll ul ni nq
    change t'.reg _=_
    rw [f.1 _ (by simp only [WM,GLay.S,GLay.ns,GLay.tb,GLay.BB]; omega),sR_ne _ _ (by simp only [GLay.S]; omega)]

end LinearQuerySynthesis.IBC.D11G.GLM
