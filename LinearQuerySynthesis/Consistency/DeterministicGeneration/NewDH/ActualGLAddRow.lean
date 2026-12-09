import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddData
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddGates
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def addRow (Y : GLay) (d : ℕ) : Prog := .seq (addRead Y d) (.seq (addGates Y d) (addEnd Y d))

set_option maxHeartbeats 1100000 in
theorem add_row {Y : GLay} {G : GPar} (H : GHyp Y G) {ctx ns : List ℕ} {ls : List (List ℕ)}
    {n j d k a b c u : ℕ} {gs : List Gt} {os : List ℕ} {s : St}
    (iv : GInv Y G ctx ns ls k gs s) (hc : ctx.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j)
    (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D) (cnt : s.reg (Y.S d 15)=u)
    (xa : s.arr (Y.XA d) u=a) (yb : s.arr (Y.YA d) u=b) (cn : s.reg (Y.S d 13)=c)
    (len : s.reg (Y.OL d)=os.length) (st : LStore s (Y.OA d) 0 os)
    (zu : u<2^G.Z) (za : a<2^G.Z) (zb : b<2^G.Z) (zc : c<2^G.Z) (zo : os.length+1<2^G.Z) (hk : k+gs.length+5<2^G.Z) :
    let K := k+gs.length
    let t := ((addRow Y d).run s).val
    GInv Y G ctx ns ls k (gs++fullAdd K a b c) t ∧ t.reg (Y.S d 13)=(K+4:ℕ) ∧
    t.reg (Y.OL d)=(os.length+1:ℕ) ∧ LStore t (Y.OA d) 0 (os++[K+1]) ∧ t.reg (Y.S d 15)=u ∧
    t.arr (Y.XA d)=s.arr (Y.XA d) ∧ t.arr (Y.YA d)=s.arr (Y.YA d) ∧
    GFr Y n j d s t ∧ ((addRow Y d).run s).cost≤120*cB G.Z := by
  let s₁ := ((addRead Y d).run s).val
  let s₂ := ((addGates Y d).run s₁).val
  let s₃ := ((addEnd Y d).run s₂).val
  obtain ⟨va,vb,fr,c₁⟩ := add_read H hdd cnt xa yb zu za zb
  have f₁ := fr.mono (R':=addRegs Y n d) (A':=addArrays Y d)
    (fun _ h=>h.elim (fun e=>add_reg (by decide : 9<16) e) (fun e=>add_reg (by decide : 10<16) e))
    (fun _ h=>h.elim)
  have iv₁ := add_inv H iv hc hn hj hnd hjd hdd f₁
  have cn₁ := (fr.1 (Y.S d 13) (by simp [GLay.S])).trans cn
  obtain ⟨iv₂,v₁,v₄,fg,c₂⟩ := add_gates H iv₁ hc (by omega) (by omega) hdd va vb cn₁ za zb zc hk
  have gf : GFr Y n j d s₁ s₂ := fg.gfr (fun r h f=>red_kept (by omega) hjd hdd h
    (f.elim Or.inl (fun ⟨i,hi,e⟩=>Or.inr (Or.inr ⟨i,by omega,e⟩)))) (fun A ha h=>by
      simp only [gateArr,KeptA,GLay.LA,GLay.OA,GLay.XA,GLay.YA,GLay.GA] at *; omega)
  have pR (i : ℕ) (hi : 10 < i) : s₂.reg (Y.S d i)=s.reg (Y.S d i) := by
    rw [fg.1 _ (by intro h; rcases h with e|⟨z,hz,e⟩ <;> simp only [GLay.S,GLay.RK] at * <;> omega),
      fr.1 _ (by simp only [GLay.S]; omega)]
  have len₂ : s₂.reg (Y.OL d)=os.length := by
    rw [fg.1 _ (by intro h; rcases h with e|⟨z,hz,e⟩ <;> simp only [GLay.OL,GLay.S,GLay.RK] at * <;> omega),
      fr.1 _ (by simp only [GLay.OL,GLay.S]; omega)]; exact len
  have ar₂ (A : ℕ) (ha : ¬gateArr Y A) : s₂.arr A=s.arr A := (fg.2.1 _ ha).trans (fr.2.1 _ id)
  have st₂ : LStore s₂ (Y.OA d) 0 os := fun i hi=>by rw [ar₂ _ (by simp only [gateArr,GLay.OA,GLay.GA]; omega)]; exact st i hi
  obtain ⟨cr,ol,os',fe,c₃⟩ := add_end H hdd v₁ v₄ len₂ st₂ (by omega) (by omega) zo
  have f₃ := fe.mono (R':=addRegs Y n d) (A':=addArrays Y d)
    (fun _ h=>h.elim (fun e=>Or.inr (Or.inl e)) (fun e=>add_reg (by decide : 13<16) e))
    (fun _ h=>Or.inr (Or.inr h))
  refine ⟨add_inv H iv₂ hc hn hj hnd hjd hdd f₃,cr,ol,os',?_,?_,?_,?_,?_⟩
  · change s₃.reg (Y.S d 15)=u
    rw [fe.1 _ (by simp only [GLay.S,GLay.OL]; omega),pR 15 (by decide)]; exact cnt
  · exact (fe.2.1 _ (by simp only [GLay.XA,GLay.OA]; omega)).trans (ar₂ _ (by simp only [gateArr,GLay.XA,GLay.GA]; omega))
  · exact (fe.2.1 _ (by simp only [GLay.YA,GLay.OA]; omega)).trans (ar₂ _ (by simp only [gateArr,GLay.YA,GLay.GA]; omega))
  · exact ((add_gfr hnd hjd hdd f₁).trans gf).trans (add_gfr hnd hjd hdd f₃)
  · change ((addRead Y d).run s).cost+(((addGates Y d).run s₁).cost+((addEnd Y d).run s₂).cost)≤_
    change ((addGates Y d).run s₁).cost≤_ at c₂
    change ((addEnd Y d).run s₂).cost≤_ at c₃
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
