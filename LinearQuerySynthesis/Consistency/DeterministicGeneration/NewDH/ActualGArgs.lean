import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcBridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualArgs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualRawData
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

def argPrep (Y : Lay) (a : AT) (L d : ℕ) : Prog :=
  .seq (mvi (Y.SR d) 0) (ATY.codeAT Y Y.AA (Y.SR d) a L (d+1))

theorem arg_prep {Y : Lay} {F : Fx} {y : CSY} {s : St} {ctx bctx : List ℕ} {L d : ℕ}
    (a : AT) (H : HypB Y F 12 12) (room : CacheRoom Y)
    (hD : L+(d+1)+szAT a≤Y.D) (hctx : ctx.length=L) (hbnd : Bnd ctx bctx)
    (hlt : atLtV F.E F.Z ctx a) (len : (a.eval F.E ctx).length<2^F.Z)
    (hy : GoodY F y) (hf : FitY F y) (hr : RelY Y F (BCYc.crY Y F) y s) (hc : CtxAt s Y.CB ctx)
    (vars : ∀ pr∈a.eval F.E ctx, pr.1<y.t) :
    let s' := ((argPrep Y a L d).run s).val
    RelY Y F (BCYc.crY Y F) y s' ∧ FrY Y L d s s' ∧ s'.arr 1=s.arr 1 ∧ s'.out=s.out ∧
      CtxAt s' Y.CB ctx ∧ BCY.LSt s' Y.AA 0 (ATY.awOf F y.cs (a.eval F.E ctx)) ∧
      s'.reg (Y.SR d)=((a.eval F.E ctx).length : ℤ) ∧
      ((argPrep Y a L d).run s).cost ≤ (8+ATY.KA 12 12*szAT a*(a.ob F.E bctx+1))*cB F.Z := by
  have BB : Y.BB=Y.b+8+5*Y.D := rfl
  have CB : Y.CB=Y.b+8 := rfl
  have SB : Y.SB=Y.b+8+Y.D := rfl
  have SR : Y.SR d=Y.SB+4*d := rfl
  have AA : Y.AA=Y.a+Y.D := rfl
  have z:=H.fr
  have g:=H.g3
  have ga:=H.ga
  have hat:=H.b8
  have free : Free Y L d (Y.SR d) := ⟨by omega,fun _ _=>by omega,fun _ _=>by omega⟩
  let s₁ := s.setReg (Y.SR d) 0
  have keep : KeepR Y (·=Y.SR d) s s₁ := keepR_setReg s (Y.SR d) 0
  have rel₁ := rel_free_reg H hr keep (by omega)
  have fr₁ := fr_of_keepR (by omega : L≤Y.D) (by omega : d≤Y.D) keep (fun _ he=>he ▸ free)
  have arr : ATY.ArrOK Y F Y.AA := ⟨by omega,by omega,Or.inr (by omega),by omega⟩
  obtain ⟨wr,pos,frm,rel₂,ctx₂,c₂⟩:=ATY.args_for_entry (rp:=Y.SR d) (L:=L) (d:=d+1) (p:=0)
    H a arr (by omega) room hD (Or.inr ⟨by omega,by omega⟩) (by omega) hctx hbnd hlt hy hf vars
    rel₁ (CtxAt.of_fr hc hctx fr₁) (sR_self ..) (by simpa using len)
  have fr₂ : Fr Y L d s₁ _ := ⟨fun j hj=>frm.1 _ (by omega) (by omega) (Or.inl (by omega)),
    fun j hj=>frm.1 _ (by omega) (by omega) (Or.inl (by omega)),
    fun j hj=>frm.1 _ (by omega) (by omega) (Or.inr ⟨by omega,by omega⟩),
    fun A ha _ _=>frm.2.1 A (by omega)⟩
  have hp : 2^(F.Z+1)=2^F.Z*2 := pow_succ _ _
  have c₁:=mvi_cost_le (Z:=F.Z) (s:=s) (d:=Y.SR d) (k:=0) (by omega) (by simp)
  refine ⟨rel₂,GY.Fr.toY (fr₁.trans fr₂),(frm.2.1 1 (by omega)).trans (congrFun keep.2.1 1),
    frm.2.2.trans keep.2.2,ctx₂,?_,by change ((ATY.codeAT Y Y.AA (Y.SR d) a L (d+1)).run s₁).val.reg _=_; simpa using pos,?_⟩
  · apply BCY.lst_of_word; exact wr.1
  · exact (Nat.add_le_add c₁ c₂).trans_eq (by ring)

end LinearQuerySynthesis.IBC.D11G.GY.Block
