import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddMat
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddSize
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def addPrep (Y : GLay) (n j d : ℕ) (x y : GlW) (c : GlE) :=
  Prog.seq (zeroLen Y n j d 11 x) (.seq (zeroLen Y n j d 12 y) (.seq (addMin Y d)
    (.seq (addMat Y n j d (Y.XA d) 11 13 x) (.seq (addMat Y n j d (Y.YA d) 12 14 y) (Y.codeE n j d c (Y.S d 13))))))

theorem addCP_groups (Y : GLay) (n j d : ℕ) (x y : GlW) (c : GlE) :
    (Y.addCP n j d x y c).run=((addPrep Y n j d x y c).seq (Y.addP d)).run := by
  funext s
  simp only [GLay.addCP,addPrep,zeroLen,addMin,addMat,Prog.run,Nat.add_assoc]

set_option maxHeartbeats 2400000 in
theorem add_prep {Y : GLay} {G : GPar} (H : GHyp Y G) {ctx ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G ctx ns ls k gs s)
    (hc : ctx.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (x y : GlW) (c : GlE) (okx : wOk G ctx ns x) (oky : wOk G ctx ns y) (okc : eOk G ns c)
    (szx : x.sz≤Y.D) (szy : y.sz≤Y.D) (vb : VB G.Z ns ls) (zx : (x.eval G.E ctx ns ls).length<2^G.Z)
    (zy : (y.eval G.E ctx ns ls).length<2^G.Z) :
    let xs := x.eval G.E ctx ns ls
    let ys := y.eval G.E ctx ns ls
    let m := min xs.length ys.length
    let P := addPrep Y n j d x y c
    let t := (P.run s).val
    GInv Y G ctx ns ls k gs t ∧ LStore t (Y.XA d) 0 (xs.take m) ∧ LStore t (Y.YA d) 0 (ys.take m) ∧
    t.reg (Y.S d 11)=m ∧ t.reg (Y.S d 13)=c.eval G.E ns ls ∧ c.eval G.E ns ls<2^G.Z ∧ GFr Y n j d s t ∧
    (P.run s).cost≤28*cB G.Z+wmcL G ns x+wmcL G ns y+wmcP G ctx ns ls x m+wmcP G ctx ns ls y m+emc G c := by
  let xs := x.eval G.E ctx ns ls
  let ys := y.eval G.E ctx ns ls
  let m := min xs.length ys.length
  have mz : m<2^G.Z := (Nat.min_le_left ..).trans_lt zx
  let p₁ := zeroLen Y n j d 11 x
  let p₂ := zeroLen Y n j d 12 y
  let p₃ := addMin Y d
  let p₄ := addMat Y n j d (Y.XA d) 11 13 x
  let p₅ := addMat Y n j d (Y.YA d) 12 14 y
  let p₆ := Y.codeE n j d c (Y.S d 13)
  let s₁ := (p₁.run s).val
  let s₂ := (p₂.run s₁).val
  let s₃ := (p₃.run s₂).val
  let s₄ := (p₄.run s₃).val
  let s₅ := (p₅.run s₄).val
  let s₆ := (p₆.run s₅).val
  obtain ⟨i₁,v₁,_,f₁,c₁⟩:=add_length H iv hc hn hj hnd hjd hdd (i:=11) (by decide) x okx szx zx
  obtain ⟨i₂,v₂,r₂,f₂,c₂⟩:=add_length H i₁ hc hn hj hnd hjd hdd (i:=12) (by decide) y oky szy zy
  obtain ⟨q₁,q₂,f₃,c₃⟩:=add_min H (n:=n) hdd ((r₂ 11 (by decide) (by decide) (by decide)).trans v₁) v₂ zx zy
  have i₃:=add_inv H i₂ hc hn hj hnd hjd hdd f₃
  obtain ⟨i₄,st₄,ln₄,_,r₄,f₄,c₄⟩:=add_mat H i₃ hc hn hj hnd hjd hdd (B:=Y.XA d) (i:=11) (q:=13)
    (Or.inl ⟨rfl,rfl,rfl⟩) x okx szx vb q₁ mz (Nat.min_le_left ..)
  obtain ⟨i₅,st₅,_,a₅,r₅,f₅,c₅⟩:=add_mat H i₄ hc hn hj hnd hjd hdd (B:=Y.YA d) (i:=12) (q:=14)
    (Or.inr ⟨rfl,rfl,rfl⟩) y oky szy vb ((r₄ 14 (by decide) (by decide) (by decide) (by decide)).trans q₂) mz (Nat.min_le_right ..)
  obtain ⟨v₆,z₆,f₆,c₆⟩:=codeE_spec H (s:=s₅) c i₅.ctx hn hj (by omega) hjd hdd okc vb (S_lt_BB hdd (i:=13) (by decide))
  have fr₆ := f₆.mono (R':=addRegs Y n d) (A':=addArrays Y d) (fun _ h=>by
    rcases h with e|e|e|e
    all_goals first | exact add_reg (by decide) e | exact Or.inr (Or.inr (Or.inr (Or.inr e)))) (fun _ h=>h.elim)
  have m₅ : s₅.reg (Y.S d 11)=m := (r₅ 11 (by decide) (by decide) (by decide) (by decide)).trans ln₄
  have m₆ : s₆.reg (Y.S d 11)=m := (f₆.1 _ (by simp only [GLay.S,GLay.BB]; omega)).trans m₅
  have xf : s₆.arr (Y.XA d)=s₄.arr (Y.XA d) := (f₆.2.1 _ id).trans (a₅ _ (by simp [GLay.XA,GLay.YA]; omega))
  have yf : s₆.arr (Y.YA d)=s₅.arr (Y.YA d) := f₆.2.1 _ id
  refine ⟨add_inv H i₅ hc hn hj hnd hjd hdd fr₆,(fun u h=>by change s₆.arr _ _=_; rw [xf];exact st₄ u h),
    (fun u h=>by change s₆.arr _ _=_; rw [yf];exact st₅ u h),m₆,v₆,z₆,
    ((((f₁.trans f₂).trans (add_gfr hnd hjd hdd f₃)).trans f₄).trans f₅).trans (add_gfr hnd hjd hdd fr₆),?_⟩
  · change (p₁.run s).cost+((p₂.run s₁).cost+((p₃.run s₂).cost+((p₄.run s₃).cost+((p₅.run s₄).cost+(p₆.run s₅).cost))))≤_
    change (p₁.run s).cost≤_ at c₁
    change (p₂.run s₁).cost≤_ at c₂
    change (p₃.run s₂).cost≤_ at c₃
    change (p₄.run s₃).cost≤4*cB G.Z+wmcP G ctx ns ls x m at c₄
    change (p₅.run s₄).cost≤4*cB G.Z+wmcP G ctx ns ls y m at c₅
    change (p₆.run s₅).cost≤_ at c₆
    change _≤28*cB G.Z+wmcL G ns x+wmcL G ns y+wmcP G ctx ns ls x m+wmcP G ctx ns ls y m+emc G c
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
