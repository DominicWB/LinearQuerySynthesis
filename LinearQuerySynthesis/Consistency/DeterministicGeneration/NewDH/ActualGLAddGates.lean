import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def addGates (Y : GLay) (d : ℕ) : Prog := .seq (Y.gm (Y.S d 0) (.imm 4) (.reg (Y.S d 9)) (.reg (Y.S d 10))) (.seq (Y.gm (Y.S d 1) (.imm 4) (.reg (Y.S d 0)) (.reg (Y.S d 13))) (.seq (Y.gm (Y.S d 2) (.imm 3) (.reg (Y.S d 9)) (.reg (Y.S d 10))) (.seq (Y.gm (Y.S d 3) (.imm 3) (.reg (Y.S d 0)) (.reg (Y.S d 13))) ((Y.gm (Y.S d 4) (.imm 4) (.reg (Y.S d 2)) (.reg (Y.S d 3)))))))

set_option maxHeartbeats 1500000 in
theorem add_gates {Y : GLay} {G : GPar} (H : GHyp Y G) {ctx ns : List ℕ} {ls : List (List ℕ)}
    {d k a b c : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G ctx ns ls k gs s) (hc : ctx.length=Y.L0)
    (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (a₀ : s.reg (Y.S d 9)=a) (b₀ : s.reg (Y.S d 10)=b) (c₀' : s.reg (Y.S d 13)=c)
    (za : a<2^G.Z) (zb : b<2^G.Z) (zc : c<2^G.Z) (hk : k+gs.length+5<2^G.Z) :
    let K := k+gs.length
    let t := ((addGates Y d).run s).val
    GInv Y G ctx ns ls k (gs++fullAdd K a b c) t ∧ t.reg (Y.S d 1)=(K+1:ℕ) ∧ t.reg (Y.S d 4)=(K+4:ℕ) ∧
    Only (fun r=>r=Y.RK ∨ ∃ i<5, r=Y.S d i) (gateArr Y) s t ∧ ((addGates Y d).run s).cost≤100*cB G.Z := by
  let K:=k+gs.length
  have rr (i : ℕ) (hi : i<16) : redReg Y d (Y.S d i) := Or.inr ⟨i,hi,rfl⟩
  have fR {i r : ℕ} (hi : i<5) (h : r=Y.RK ∨ r=Y.S d i) : r=Y.RK ∨ ∃ j<5, r=Y.S d j := h.elim Or.inl (fun e=>Or.inr ⟨i,hi,e⟩)
  let p0 := (Y.gm (Y.S d 0) (.imm 4) (.reg (Y.S d 9)) (.reg (Y.S d 10)))
  let s1 := (p0.run s).val
  let g1 := gs++[Gt.xor (a) (b)]
  have a1 : s.reg (Y.S d 9)=(a:ℕ) := a₀
  have b1 : s.reg (Y.S d 10)=(b:ℕ) := b₀
  obtain ⟨iv1,w1,f1,c1⟩ := red_binary H iv hc hn hj hd (rr 0 (by decide)) (rr 9 (by decide)) (rr 10 (by decide))
    true a1 b1 za zb (by omega)
  change GInv Y G ctx ns ls k g1 s1 at iv1
  change Only _ _ s s1 at f1
  change (p0.run s).cost≤_ at c1
  change s1.reg (Y.S d 0)=(k+gs.length:ℕ) at w1
  have v1 : s1.reg (Y.S d 0)=K := by simpa only [K] using w1
  let p1 := (Y.gm (Y.S d 1) (.imm 4) (.reg (Y.S d 0)) (.reg (Y.S d 13)))
  let s2 := (p1.run s1).val
  let g2 := g1++[Gt.xor (K) (c)]
  have a2 : s1.reg (Y.S d 0)=(K:ℕ) := v1
  have b2 : s1.reg (Y.S d 13)=(c:ℕ) := by rw [f1.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact c₀'
  obtain ⟨iv2,w2,f2,c2⟩ := red_binary H iv1 hc hn hj hd (rr 1 (by decide)) (rr 0 (by decide)) (rr 13 (by decide))
    true a2 b2 (by dsimp only [K]; omega) zc (by simp [g1]; omega)
  change GInv Y G ctx ns ls k g2 s2 at iv2
  change Only _ _ s1 s2 at f2
  change (p1.run s1).cost≤_ at c2
  change s2.reg (Y.S d 1)=(k+g1.length:ℕ) at w2
  have v2 : s2.reg (Y.S d 1)=((K+1:ℕ):ℤ) := by simpa only [K,g1,List.length_append,List.length_singleton,Nat.add_assoc] using w2
  let p2 := (Y.gm (Y.S d 2) (.imm 3) (.reg (Y.S d 9)) (.reg (Y.S d 10)))
  let s3 := (p2.run s2).val
  let g3 := g2++[Gt.and (a) (b)]
  have a3 : s2.reg (Y.S d 9)=(a:ℕ) := by rw [f2.1 _ (by simp only [GLay.RK,GLay.S]; omega),f1.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact a₀
  have b3 : s2.reg (Y.S d 10)=(b:ℕ) := by rw [f2.1 _ (by simp only [GLay.RK,GLay.S]; omega),f1.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact b₀
  obtain ⟨iv3,w3,f3,c3⟩ := red_binary H iv2 hc hn hj hd (rr 2 (by decide)) (rr 9 (by decide)) (rr 10 (by decide))
    false a3 b3 za zb (by simp [g1,g2]; omega)
  change GInv Y G ctx ns ls k g3 s3 at iv3
  change Only _ _ s2 s3 at f3
  change (p2.run s2).cost≤_ at c3
  change s3.reg (Y.S d 2)=(k+g2.length:ℕ) at w3
  have v3 : s3.reg (Y.S d 2)=((K+2:ℕ):ℤ) := by simpa only [K,g1,g2,List.length_append,List.length_singleton,Nat.add_assoc] using w3
  let p3 := (Y.gm (Y.S d 3) (.imm 3) (.reg (Y.S d 0)) (.reg (Y.S d 13)))
  let s4 := (p3.run s3).val
  let g4 := g3++[Gt.and (K) (c)]
  have a4 : s3.reg (Y.S d 0)=(K:ℕ) := by rw [f3.1 _ (by simp only [GLay.RK,GLay.S]; omega),f2.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact v1
  have b4 : s3.reg (Y.S d 13)=(c:ℕ) := by rw [f3.1 _ (by simp only [GLay.RK,GLay.S]; omega),f2.1 _ (by simp only [GLay.RK,GLay.S]; omega),f1.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact c₀'
  obtain ⟨iv4,w4,f4,c4⟩ := red_binary H iv3 hc hn hj hd (rr 3 (by decide)) (rr 0 (by decide)) (rr 13 (by decide))
    false a4 b4 (by dsimp only [K]; omega) zc (by simp [g1,g2,g3]; omega)
  change GInv Y G ctx ns ls k g4 s4 at iv4
  change Only _ _ s3 s4 at f4
  change (p3.run s3).cost≤_ at c4
  change s4.reg (Y.S d 3)=(k+g3.length:ℕ) at w4
  have v4 : s4.reg (Y.S d 3)=((K+3:ℕ):ℤ) := by simpa only [K,g1,g2,g3,List.length_append,List.length_singleton,Nat.add_assoc] using w4
  let p4 := (Y.gm (Y.S d 4) (.imm 4) (.reg (Y.S d 2)) (.reg (Y.S d 3)))
  let s5 := (p4.run s4).val
  let g5 := g4++[Gt.xor (K+2) (K+3)]
  have a5 : s4.reg (Y.S d 2)=(K+2:ℕ) := by rw [f4.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact v3
  have b5 : s4.reg (Y.S d 3)=(K+3:ℕ) := v4
  obtain ⟨iv5,w5,f5,c5⟩ := red_binary H iv4 hc hn hj hd (rr 4 (by decide)) (rr 2 (by decide)) (rr 3 (by decide))
    true a5 b5 (by dsimp only [K]; omega) (by dsimp only [K]; omega) (by simp [g1,g2,g3,g4]; omega)
  change GInv Y G ctx ns ls k g5 s5 at iv5
  change Only _ _ s4 s5 at f5
  change (p4.run s4).cost≤_ at c5
  change s5.reg (Y.S d 4)=(k+g4.length:ℕ) at w5
  have v5 : s5.reg (Y.S d 4)=((K+4:ℕ):ℤ) := by simpa only [K,g1,g2,g3,g4,List.length_append,List.length_singleton,Nat.add_assoc] using w5
  have kept (i : ℕ) (hi : i<5) (s t : St) (f : Only (fun r=>r=Y.RK ∨ r=Y.S d i) (gateArr Y) s t) :=
    f.mono (fun _=>fR hi) (fun _ h=>h)
  have trans {R A : ℕ→Prop} {s t u : St} (f : Only R A s t) (g : Only R A t u) : Only R A s u :=
    (f.trans g).mono (fun _ h=>h.elim id id) (fun _ h=>h.elim id id)
  have state : ((addGates Y d).run s).val=s5 := rfl
  dsimp only; rw [state]
  refine ⟨?_,?_,v5,?_,?_⟩
  · simpa only [g5,g4,g3,g2,g1,fullAdd,List.append_assoc,List.nil_append,List.cons_append] using iv5
  · rw [f5.1 _ (by simp only [GLay.RK,GLay.S]; omega),f4.1 _ (by simp only [GLay.RK,GLay.S]; omega),
      f3.1 _ (by simp only [GLay.RK,GLay.S]; omega)]; exact v2
  · exact trans (kept 0 (by decide) _ _ f1) (trans (kept 1 (by decide) _ _ f2) (trans (kept 2 (by decide) _ _ f3) (trans (kept 3 (by decide) _ _ f4) (kept 4 (by decide) _ _ f5))))
  · change (p0.run s).cost+((p1.run s1).cost+((p2.run s2).cost+((p3.run s3).cost+(p4.run s4).cost)))≤_
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
