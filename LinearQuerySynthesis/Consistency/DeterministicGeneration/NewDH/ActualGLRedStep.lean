import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def reduceOp : GlR → ℕ → ℕ → YC.Bld ℕ
  | .xor => YC.xorG
  | .and => YC.andG
  | .or => YC.orG

private theorem rreg01 {Y : GLay} {d r : ℕ} (h : ((r=Y.RK ∨ r=Y.S d 0) ∨ (r=Y.RK ∨ r=Y.S d 1)) ∨
    r=Y.RK ∨ r=Y.WR d) : r=Y.RK ∨ r=Y.WR d ∨ r=Y.S d 0 ∨ r=Y.S d 1 := by tauto

set_option maxHeartbeats 1000000 in
theorem red_step {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {d k a b : ℕ} {gs : List Gt} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (o : GlR) (ha : s.reg (Y.WR d)=a) (hb : s.reg (Y.S d 9)=b) (za : a<2^G.Z) (zb : b<2^G.Z)
    (hk : k+gs.length+((reduceOp o a b).run (k+gs.length)).1.length < 2^G.Z) :
    let P := Y.redStep d o
    let t := (P.run s).val
    let cell := (reduceOp o a b).run (k+gs.length)
    GInv Y G c₀ ns ls k (gs++cell.1) t ∧ t.reg (Y.WR d)=(cell.2:ℤ) ∧ cell.2<2^G.Z ∧
    Only (fun r=>r=Y.RK ∨ r=Y.WR d ∨ r=Y.S d 0 ∨ r=Y.S d 1) (gateArr Y) s t ∧ (P.run s).cost≤60*cB G.Z := by
  have w : redReg Y d (Y.WR d) := Or.inl rfl
  have rr (i) (hi : i<16) : redReg Y d (Y.S d i) := Or.inr ⟨i,hi,rfl⟩
  have one {o : Bool} (hk : k+gs.length+1<2^G.Z) := red_binary H inv hc hn hj hd w w (rr 9 (by decide)) o ha hb za zb hk
  cases o with
  | xor =>
    change k+gs.length+1<2^G.Z at hk
    obtain ⟨iv,wr,fr,tc⟩ := one (o:=true) hk
    exact ⟨iv,wr,by change k+gs.length<2^G.Z; omega,fr.mono (fun _ h=>h.elim Or.inl (fun e=>Or.inr (Or.inl e))) (fun _ h=>h),
      tc.trans (by omega)⟩
  | and =>
    change k+gs.length+1<2^G.Z at hk
    obtain ⟨iv,wr,fr,tc⟩ := one (o:=false) hk
    exact ⟨iv,wr,by change k+gs.length<2^G.Z; omega,fr.mono (fun _ h=>h.elim Or.inl (fun e=>Or.inr (Or.inl e))) (fun _ h=>h),
      tc.trans (by omega)⟩
  | or =>
    let K := k+gs.length
    let g₁ := Gt.and a b
    let g₂ := Gt.xor a b
    let p₁ := Y.gm (Y.S d 0) (.imm 3) (.reg (Y.WR d)) (.reg (Y.S d 9))
    let t₁ := (p₁.run s).val
    let p₂ := Y.gm (Y.S d 1) (.imm 4) (.reg (Y.WR d)) (.reg (Y.S d 9))
    let t₂ := (p₂.run t₁).val
    let p₃ := Y.gm (Y.WR d) (.imm 4) (.reg (Y.S d 0)) (.reg (Y.S d 1))
    change k+gs.length+3<2^G.Z at hk
    obtain ⟨i₁,v₁,f₁,c₁⟩ := red_binary H inv hc hn hj hd (rr 0 (by decide)) w (rr 9 (by decide)) false ha hb za zb (by omega)
    change GInv Y G c₀ ns ls k (gs++[g₁]) t₁ at i₁
    change t₁.reg (Y.S d 0)=K at v₁
    change Only _ _ s t₁ at f₁
    have a₁ : t₁.reg (Y.WR d)=a := (f₁.1 _ (by simp only [GLay.RK,GLay.WR,GLay.S]; omega)).trans ha
    have b₁ : t₁.reg (Y.S d 9)=b := (f₁.1 _ (by simp only [GLay.RK,GLay.S]; omega)).trans hb
    obtain ⟨i₂,v₂,f₂,c₂⟩ := red_binary H i₁ hc hn hj hd (rr 1 (by decide)) w (rr 9 (by decide)) true a₁ b₁ za zb (by simp; omega)
    change GInv Y G c₀ ns ls k ((gs++[g₁])++[g₂]) t₂ at i₂
    change Only _ _ t₁ t₂ at f₂
    change t₂.reg (Y.S d 1)=_ at v₂
    have a₂ : t₂.reg (Y.S d 0)=K := (f₂.1 _ (by simp only [GLay.RK,GLay.S]; omega)).trans v₁
    have b₂ : t₂.reg (Y.S d 1)=(K+1:ℕ) := by simpa [K,Nat.add_assoc] using v₂
    obtain ⟨i₃,v₃,f₃,c₃⟩ := red_binary H i₂ hc hn hj hd w (rr 0 (by decide)) (rr 1 (by decide)) true a₂ b₂
      (by dsimp [K]; omega) (by dsimp [K]; omega) (by simp; omega)
    have fin : (reduceOp GlR.or a b).run K = ([g₁,g₂,.xor K (K+1)],K+2) := rfl
    dsimp only
    change GInv Y G c₀ ns ls k (((gs++[g₁])++[g₂])++[.xor K (K+1)]) (p₃.run t₂).val at i₃
    change (p₃.run t₂).val.reg (Y.WR d)=((k+((gs++[g₁])++[g₂]).length : ℕ):ℤ) at v₃
    rw [show (reduceOp GlR.or a b).run (k+gs.length)=_ from fin]
    refine ⟨?_,?_,by change K+2<2^G.Z; dsimp [K]; omega,?_,?_⟩
    · change GInv Y G c₀ ns ls k (gs++[g₁,g₂,.xor K (K+1)]) (p₃.run t₂).val
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using i₃
    · change (p₃.run t₂).val.reg (Y.WR d)=_
      simpa [K,Nat.add_assoc] using v₃
    · exact ((f₁.trans f₂).trans f₃).mono (fun _=>rreg01) (fun _ h=>h.elim (fun h=>h.elim id id) id)
    · change (p₁.run s).cost + ((p₂.run t₁).cost + (p₃.run t₂).cost) ≤ _
      change (p₁.run s).cost ≤ _ at c₁
      change (p₂.run t₁).cost ≤ _ at c₂
      change (p₃.run t₂).cost ≤ _ at c₃
      omega

end LinearQuerySynthesis.IBC.D11G.GLM
