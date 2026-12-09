import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.BldNF
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMaterialize
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLPure
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedIter
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedStart
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedStep
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

private def redBit : GlR→ZMod 2
  | .and => 1
  | _ => 0

private theorem red_den_cons (o : GlR) (a : ℕ) (l : List ℕ) :
    o.den (a::l) = l.foldlM (reduceOp o) a := by
  cases o
  · exact YC.xorAcc_eq_foldlM l a
  · exact YC.andAcc_eq_foldlM l a
  · exact YC.orAcc_eq_foldlM l a

private theorem red_den_nil (o : GlR) (k : ℕ) : (o.den []).run k = ([.const (redBit o)],k) := by cases o <;> rfl

set_option maxHeartbeats 1100000 in
theorem redP_spec {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {d k : ℕ} {gs : List Gt} {l : List ℕ} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (o : GlR) (xs : LStore s (Y.XA d) 0 l) (m : s.reg (Y.S d 11)=l.length)
    (fit : l.length<2^G.Z) (val : ∀ x ∈ l, x<2^G.Z)
    (hk : k+gs.length+((o.den l).run (k+gs.length)).1.length < 2^G.Z) :
    let P := Y.redP d o
    let t := (P.run s).val
    let out := (o.den l).run (k+gs.length)
    GInv Y G c₀ ns ls k (gs++out.1) t ∧ t.reg (Y.WR d)=(out.2:ℤ) ∧ out.2<2^G.Z ∧
    GFr Y ns.length ls.length d s t ∧ (P.run s).cost ≤ 80*cB G.Z*(l.length+1) := by
  let M := mvi (Y.S d 12) 0
  let R := rdA (Y.WR d) (Y.XA d) (Y.S d 12)
  let N := opi .monus (Y.S d 14) (Y.S d 11) 1
  let L := forM (Y.S d 14) (Y.S d 15) (redBody Y d o)
  let Q := Y.gm (Y.WR d) (.imm (GLay.redE o)) (.imm 0) (.imm 0)
  let P := Prog.seq M (.seq R (.seq N L))
  obtain ⟨v,c⟩ := ite_reg (P:=P) (Q:=Q) (s:=s) (lt_Z_of_BB H (S_lt_BB (i:=11) hd (by decide)).le)
    (by rw [m,Int.natAbs_natCast]; exact fit)
  change ((Y.redP d o).run s).val=_ at v
  change ((Y.redP d o).run s).cost≤_ at c
  dsimp only
  have hcb := one_le_cB G.Z
  cases l with
  | nil =>
    have z : ¬s.reg (Y.S d 11)≠0 := by simp [m]
    rw [ite_f z] at v c
    rw [red_den_nil] at hk ⊢
    obtain ⟨iv,wr,fr,tc⟩ := gm_spec H (.const (redBit o)) inv hc (WR_lt_BB hd) (WR_nk hn hj hd) (WR_ne_RK d)
      (t:=.imm (GLay.redE o)) (x:=.imm 0) (y:=.imm 0) (by cases o <;> rfl) rfl rfl
      (simple_imm (lit_lt H (by cases o <;> decide))) (simple_imm (lit_lt H (by decide))) (simple_imm (lit_lt H (by decide))) hk
    have hf := fr.gfr (fun r hr h=>red_kept hn hj hd hr (h.elim Or.inl (fun wr=>Or.inr (Or.inl wr))))
      (fun a ha h=>by simp only [KeptA,GLay.GA,GLay.LA,GLay.OA,GLay.XA,GLay.YA] at *; omega)
    rw [v]; refine ⟨iv,wr,by change k+gs.length+1<2^G.Z at hk; omega,hf,?_⟩
    change (Q.run s).cost ≤ _ at tc
    simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons a as =>
    have z : s.reg (Y.S d 11)≠0 := by rw [m]; simp; omega
    rw [ite_t z] at v c
    rw [red_den_cons] at hk ⊢
    obtain ⟨iv,xs',m',start,fr,tc⟩ := red_start H inv hc hn hj hd xs m fit (val a (by simp))
    let t := ((redStart Y d).run s).val
    obtain ⟨iv',wr,az,fr',tl⟩ := red_loop H iv hc hn hj hd o xs' m' start fit val hk
    have eq : (P.run s).val=(L.run t).val := rfl
    have eqc : (P.run s).cost=((redStart Y d).run s).cost+(L.run t).cost := by
      simp only [P,redStart,L,M,R,N,t,run_seq_cost,run_seq_val,Nat.add_assoc]
    rw [v,eq]; refine ⟨iv',wr,az,fr.trans fr',?_⟩
    change (L.run t).cost ≤ _ at tl
    rw [eqc] at c
    rw [List.length_cons,show 80*cB G.Z*(as.length+1+1)=as.length*(80*cB G.Z)+160*cB G.Z by ring]
    have := Nat.mul_le_mul_left as.length (show 73*cB G.Z≤80*cB G.Z by omega)
    omega

theorem spec_red {Y : GLay} {G : GPar} (H : GHyp Y G) (o : GlR) (w : GlW) (n j d : ℕ) :
    GSpec Y G (.red o w) n j d := by
  intro hnd hjd hdd c₀ ns ls k gs s hc hn hj ok vb hk iv
  simp only [Gl.sz] at hnd hjd hdd
  let l := w.eval G.E c₀ ns ls
  let P := Y.fullP n j d w (Y.XA d) (Y.S d 11)
  let t := (P.run s).val
  obtain ⟨i₁,f₁,x₁,l₁,c₁⟩ := fullP_ginv H (d:=d) (A:=Y.XA d) (Lr:=Y.S d 11) iv hn hj hc
    (by omega) (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl rfl)) ok.1
    (by omega) vb ok.2 (matP_spec H _ _ _ _ _ _ w)
  obtain ⟨i₂,w₂,r₂,f₂,c₂⟩ := redP_spec H (d:=d) i₁ hc (by omega) (by omega) (by omega) o x₁ l₁
    ok.2 (value_bounded H iv.env (by simp only [GLay.BB]; omega) vb w ok.1) hk
  have f₂' : GFr Y n j d t ((Y.redP d o).run t).val := by simpa only [hn,hj] using f₂
  refine ⟨i₂,w₂,r₂,f₁.trans f₂',?_⟩
  change (P.run s).cost + ((Y.redP d o).run t).cost ≤ wmcF G c₀ ns ls w + 80*cB G.Z*(l.length+1)
  exact Nat.add_le_add c₁ c₂

end LinearQuerySynthesis.IBC.D11G.GLM
