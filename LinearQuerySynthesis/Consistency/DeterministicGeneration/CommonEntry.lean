import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YGatesE
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.Tool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Generate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGArgs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGHeader
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonCharge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonData
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualPrepared
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen RegReloc GLM

/-- Emit one Boolean-circuit instruction using its typed gate-list program. -/
def blockEntry (Y : Lay) (a : AT) (p : Gl .l) (L d : ℕ) : Prog :=
  .seq (argPrep Y a L d) (.seq (generate Y p L d) (.seq (genHeader Y d (Y.BB+12)) (emit Y d)))

set_option maxHeartbeats 1500000 in
theorem block_entry_spec {Y : Lay} {F : Fx} {Zb : ℕ} (H : HypB Y F 12 12) (room : CacheRoom Y)
    (u : YT) (a : AT) (p : Gl .l) (L d : ℕ)
    (build : ∀ (ctx bounds : List ℕ) (t : ℕ), Bnd ctx bounds → ytLtV F.E F.Z Zb ctx u →
      szYT u<2^F.Z → YC.YLetsOK [u.eval F.E ctx] t → EntryData F.E F.Z ctx bounds u a p) :
    YTSpecY Y F Zb blockK (BCYc.crY Y F) u L d (blockEntry Y a p L d) := by
  intro hD ctx bc y s hl hb hlt width hok hy fit hr hc
  have bb : Y.BB=Y.b+8+5*Y.D := rfl
  have ff:=H.fr
  have hs : szYT u<2^F.Z := by omega
  have dat:=build ctx bc y.t hb hlt hs hok
  let args:=a.eval F.E ctx
  let v:=gadgetRun F.E ctx a p
  let e:=YC.YE.bc args v.1 v.2
  have ev : u.eval F.E ctx=e := dat.entry
  rw [ev] at width hok fit ⊢
  have sz:=dat.argSize
  have hd : d<Y.D := by omega
  have hL : L≤Y.D := by omega
  have reg : Y.BB+12<2^(F.Z+16) := by
    rw [pow_add]; norm_num; omega
  have hW : v.2.length≤F.W := width _ _ _ (List.mem_singleton_self _)
  have vars : ∀ pr∈args, pr.1<y.t := (show e.VarsLt y.t from hok 0 (by simp)).1
  have fit0 := y.next_mono F [e]
  have hroom : args.length+v.1.length<2^F.Z := dat.room
  obtain ⟨rel₁,fr₁,ar₁,out₁,hc₁,as₁,na₁,c₁⟩ := arg_prep (L:=L) (d:=d) a H room (by omega) hl hb dat.argOK
    (by change args.length<_;omega) hy (FitY.mono fit fit0.1 fit0.2.1 fit0.2.2) hr hc vars
  obtain ⟨rel₂,fr₂,ar₂,out₂,arr₂,gates,outputs,na₂,no₂,next,c₂⟩:=generate_spec H room p ctx hL hd
    dat.depth hs hl hc₁ rel₁ na₁ dat.ok hroom
  have as₂ : BCY.LSt ((generate Y p L d).run ((argPrep Y a L d).run s).val).val Y.AA 0 (ATY.awOf F y.cs args) := by
    intro i hi; rw [arr₂];exact as₁ i hi
  obtain ⟨rd,rel₃,fr₃,ar₃,out₃,c₃⟩:=gen_header H room hd hL hy (FitY.mono fit fit0.1 fit0.2.1 fit0.2.2)
    rel₂ (by omega : F.Z≤F.Z+16) (by omega : Y.BB+11<Y.BB+12) reg as₂ gates outputs na₂ no₂ next hroom hW
  obtain ⟨rel₄,good,out₄,fr₄,win,c₄⟩:=emit_prepared H room hL hd hy fit rel₃ hok hW hroom rd
  dsimp only [blockEntry,run_seq_val,run_seq_cost]
  refine ⟨rel₄,good,out₄.trans (by rw [out₃,out₂,out₁]),((fr₁.trans fr₂).trans fr₃).trans fr₄,?_,?_⟩
  · intro i hi
    exact (win i hi).trans ((congrFun (congrFun ar₃ 1) i).trans ((congrFun ar₂ i).trans (congrFun ar₁ i)))
  · let B:=szYT u*(YT.ob F.E bc u+1)+(y.gs F [e]).length+(y.ins [e]).length*(F.W+1)
    have one : (y.ins [e]).length=1 := rfl
    have bud : szYT u*(YT.ob F.E bc u+1)+F.W+1≤B := by dsimp only [B];rw [one,one_mul];omega
    have val:=AT.length_le H.tabOK a hb
    have charge:=block_charge (Z:=F.Z) (v:=F.v) (a:=szAT a) (na:=args.length) (ng:=v.1.length) (no:=v.2.length)
      (by omega : 0<szYT u) (by omega) dat.argOb val dat.gateOb hW bud H.Z1
    have cgg:=dat.cost
    change _ ≤ _ + blockK*B*(F.v+cB F.Z)
    apply le_trans _ (Nat.le_add_left _ _)
    apply le_trans _ charge
    dsimp only [gadgetRun,v,args] at *
    omega

end LinearQuerySynthesis.IBC.D11G.GY.Block
