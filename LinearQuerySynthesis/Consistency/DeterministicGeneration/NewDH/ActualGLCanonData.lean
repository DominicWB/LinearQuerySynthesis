import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGatesE
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ab.GLEqB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.YMono
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOkAll
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonPrice
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWires
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonWords
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCostOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic F1bW1i

def gadgetRun (E : Env) (ctx : List ℕ) (a : AT) (p : Gl .l) :=
  (Gl.den E ctx [] [] p).run (a.eval E ctx).length

structure EntryData (E : Env) (Z : ℕ) (ctx bounds : List ℕ) (u : YT) (a : AT) (p : Gl .l) : Prop where
  argSize : szAT a+1≤szYT u
  depth : p.sz≤161*szYT u
  argOK : atLtV E Z ctx a
  ok : glOk (gparF E (Z+16)) ctx [] [] p (a.eval E ctx).length
  entry : u.eval E ctx=.bc (a.eval E ctx) (gadgetRun E ctx a p).1 (gadgetRun E ctx a p).2
  room : (a.eval E ctx).length+(gadgetRun E ctx a p).1.length<2^Z
  argOb : a.ob E bounds≤YT.ob E bounds u
  gateOb : (gadgetRun E ctx a p).1.length≤YT.ob E bounds u
  cost : glmc (gparF E (Z+16)) ctx [] [] p (a.eval E ctx).length≤
    400000*szYT u*(YT.ob E bounds u+1)*cB (Z+16)

theorem data_bc1 {E : Env} {Z Zb t : ℕ} {ctx b : List ℕ} (a : AT) (g : G1)
    (tab : E.TabOK) (bounded : Bnd ctx b) (h : ytLtV E Z Zb ctx (.bc1 a g)) (hs : szYT (.bc1 a g)<2^Z)
    (hok : YC.YLetsOK [(YT.bc1 a g).eval E ctx] t) : EntryData E Z ctx b (.bc1 a g) a (oneWord g) := by
  let k:=(a.eval E ctx).length
  let r:=(g.eval E ctx).run k
  have rr : gadgetRun E ctx a (oneWord g)=(r.1,[r.2]) := one_den .. 
  have room : k+r.1.length<2^Z := GLMd.bc1_room h k
  have vars : (YC.YE.bc (a.eval E ctx) r.1 [r.2]).VarsLt (t+0) := hok 0 (by simp)
  have vr : r.2<2^Z := (vars.2.2 r.2 (by simp)).trans room
  have count:=YGen.G1.gates_le tab bounded g k
  refine ⟨by simp [szYT],one_size a g,h.1,one_ok a g h hs vr,?_,?_,by simp [YT.ob];omega,?_,one_cost a g k tab bounded⟩
  · rw [rr];rfl
  · rw [rr];exact room
  · rw [rr];change r.1.length≤_;simp only [YT.ob];change r.1.length≤_ at count;omega

theorem data_bcE {E : Env} {Z Zb : ℕ} {ctx b : List ℕ} (a : AT) (g : GC)
    (tab : E.TabOK) (bounded : Bnd ctx b) (h : ytLtV E Z Zb ctx (.bcE a g)) (hs : szYT (.bcE a g)<2^Z) :
    EntryData E Z ctx b (.bcE a g) a (GC.gl g) := by
  let k:=(a.eval E ctx).length
  let r:=(g.eval E ctx).run k
  have rr : gadgetRun E ctx a (GC.gl g)=r := by unfold gadgetRun;rw [YGen.GC.den_gl]
  have room : k+r.1.length+r.2.length<2^Z := GLMd.bcE_room h k
  have count : r.1.length+r.2.length≤GC.ob E b g := YGen.GC.gates_le tab bounded g k
  have up : 2^Z≤2^(Z+16) := Nat.pow_le_pow_right (by decide) (by omega)
  have ok:=YT.gl_ok_bcE E (Z+16) Zb ctx a g (W11ag.ytLtV_mono (by omega) le_rfl ctx _ h) (hs.trans_le up)
  have cost:=YT.glmc_le_bcE (G:=gparF E (Z+16)) (fun _=>le_rfl) (fun _=>le_rfl) tab bounded a g k
  refine ⟨by simp [szYT],(GC.gl_sz_le g).trans (Nat.mul_le_mul_left _ (by simp [szYT];omega)),h.1,ok,?_,?_,by simp [YT.ob];omega,?_,?_⟩
  · rw [rr];rfl
  · rw [rr];change k+r.1.length<_;omega
  · rw [rr];simp only [YT.ob];omega
  · exact cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))

theorem data_bcH {E : Env} {Z Zb : ℕ} {ctx b : List ℕ} (a : AT) (g : GC) (h : NE)
    (tab : E.TabOK) (bounded : Bnd ctx b) (ht : ytLtV E Z Zb ctx (.bcH a g h)) (hs : szYT (.bcH a g h)<2^Z) :
    EntryData E Z ctx b (.bcH a g h) a (pickWord g h) := by
  let k:=(a.eval E ctx).length
  let r:=(g.eval E ctx).run k
  have rr : gadgetRun E ctx a (pickWord g h)=(r.1,[r.2.getD (h.eval E ctx) 0]) := pick_den .. 
  have room : k+r.1.length+r.2.length<2^Z := GLMd.bcH_room ht k
  have count : r.1.length+r.2.length≤GC.ob E b g := YGen.GC.gates_le tab bounded g k
  refine ⟨by simp [szYT];omega,pick_size a g h,ht.1,pick_ok a g h ht hs,?_,?_,by simp [YT.ob];omega,?_,pick_cost a g h k tab bounded⟩
  · rw [rr];rfl
  · rw [rr];change k+r.1.length<_;omega
  · rw [rr];simp only [YT.ob];omega

end LinearQuerySynthesis.IBC.D11G.GLM
