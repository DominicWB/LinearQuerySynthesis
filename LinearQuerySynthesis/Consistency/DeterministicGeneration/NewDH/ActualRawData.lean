import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcBridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualArgs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualCore
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.ToolV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

theorem rel_free_reg {Y : Lay} {F : Fx} {K₁ K₂ : ℕ} {y : CSY} {s s' : St} {r : ℕ}
    (H : HypB Y F K₁ K₂) (h : RelY Y F (BCYc.crY Y F) y s)
    (keep : KeepR Y (· = r) s s') (hr : Y.b+8 ≤ r) : RelY Y F (BCYc.crY Y F) y s' := by
  have hb := H.b8
  have hg := H.g3
  have ha := H.ga
  exact ⟨h.rel.of_frame keep.1 (fun A _ => congrFun keep.2.1 A) (fun _ he => he ▸ hr)
    (by omega) (by omega) ha, (cArr_eq keep.2.1) ▸ h.cache⟩

def rawData (Y : Lay) (a : AT) (k : NE) (L d : ℕ) : Prog :=
  .seq (mvi (Y.SR d) 0) (.seq (ATY.codeAT Y Y.AA (Y.SR d) a L (d+1)) (Y.callN L k (Y.SL d)))

theorem raw_data {Y : Lay} {F : Fx} {y : CSY} {s : St} {ctx bctx : List ℕ} {L d : ℕ}
    (a : AT) (k : NE) (H : HypB Y F 12 12) (room : CacheRoom Y)
    (hD : L+d+szYT (.raw a k) ≤ Y.D) (hctx : ctx.length = L) (hbnd : Bnd ctx bctx)
    (hlt : atLtV F.E F.Z ctx a ∧ k.Lt F.E ctx F.Z ∧ (a.eval F.E ctx).length + k.eval F.E ctx < 2^F.Z)
    (hy : GoodY F y) (hf : FitY F y) (hr : RelY Y F (BCYc.crY Y F) y s) (hc : CtxAt s Y.CB ctx)
    (hvars : ∀ pr ∈ a.eval F.E ctx, pr.1 < y.t) :
    let s' := ((rawData Y a k L d).run s).val
    RelY Y F (BCYc.crY Y F) y s' ∧ FrY Y L d s s' ∧ s'.arr 1 = s.arr 1 ∧ s'.out = s.out ∧
      BCY.LSt s' Y.AA 0 (ATY.awOf F y.cs (a.eval F.E ctx)) ∧
      s'.reg (Y.SR d) = ((a.eval F.E ctx).length : ℤ) ∧ s'.reg (Y.SL d) = (k.eval F.E ctx : ℤ) ∧
      ((rawData Y a k L d).run s).cost ≤
        (8 + ATY.KA 12 12 * szAT a * (a.ob F.E bctx+1) + (k.ob + 24*szNE k + 8))*cB F.Z := by
  have sA : 1 ≤ szAT a := by cases a <;> simp [szAT]
  have sK := one_le_szNE k
  simp only [szYT] at hD
  have BB : Y.BB = Y.b+8+5*Y.D := rfl
  have CB : Y.CB = Y.b+8 := rfl
  have SB : Y.SB = Y.b+8+Y.D := rfl
  have SR : Y.SR d = Y.SB+4*d := rfl
  have SL : Y.SL d = Y.SB+4*d+1 := rfl
  have AA : Y.AA = Y.a+Y.D := rfl
  have z := H.fr
  have g := H.g3
  have ga := H.ga
  have hat := H.b8
  have srfree : Free Y L d (Y.SR d) := ⟨by omega, fun _ _ => by omega, fun _ _ => by omega⟩
  have slfree : Free Y L d (Y.SL d) := ⟨by omega, fun _ _ => by omega, fun _ _ => by omega⟩
  let s₁ := ((mvi (Y.SR d) 0).run s).val
  let s₂ := ((ATY.codeAT Y Y.AA (Y.SR d) a L (d+1)).run s₁).val
  let s₃ := ((Y.callN L k (Y.SL d)).run s₂).val
  have e₁ : s₁ = s.setReg (Y.SR d) 0 := rfl
  have keep : KeepR Y (· = Y.SR d) s s₁ := keepR_setReg .. 
  have rel₁ := rel_free_reg H hr keep (by omega)
  have fr₁ := fr_of_keepR (by omega : L ≤ Y.D) (by omega : d ≤ Y.D) keep (fun _ he => he ▸ srfree)
  have arr : ATY.ArrOK Y F Y.AA := ⟨by omega, by omega, Or.inr (by omega), by omega⟩
  obtain ⟨wr, pos, frm, rel₂, ctx₂, tc₂⟩ := ATY.args_for_entry (rp := Y.SR d) (L := L) (d := d+1) (p := 0)
    H a arr (by omega) room (by omega) (Or.inr ⟨by omega, by omega⟩) (by omega) hctx hbnd hlt.1 hy hf hvars
    rel₁ (CtxAt.of_fr hc hctx fr₁) (sR_self ..) (by have := hlt.2.2; omega)
  obtain ⟨keep₃, val₃, tc₃⟩ := ATY.callN_specA (HypA.of_hypB H) (s := s₂) k (r := Y.SL d)
    (by omega) hctx hlt.2.1 (by omega) rel₂.rel.env ctx₂ (by omega)
  have rel₃ := rel_free_reg H rel₂ keep₃ (by omega)
  have fr₃ := fr_of_keepR (by omega : L ≤ Y.D) (by omega : d ≤ Y.D) keep₃ (fun _ he => he ▸ slfree)
  have fr₂ : Fr Y L d s₁ s₂ :=
    ⟨fun j hj => frm.1 _ (by omega) (by omega) (Or.inl (by omega)),
     fun j hj => frm.1 _ (by omega) (by omega) (Or.inl (by omega)),
     fun j hj => frm.1 _ (by omega) (by omega) (Or.inr ⟨by omega, by omega⟩),
     fun A ha _ _ => frm.2.1 A (by omega)⟩
  have rarg : s₃.reg (Y.SR d) = ((a.eval F.E ctx).length : ℤ) := by
    rw [keep₃.1 _ (by omega) (by omega)]
    simpa using pos
  refine ⟨rel₃, GY.Fr.toY ((fr₁.trans fr₂).trans fr₃), ?_, ?_, ?_, rarg, val₃, ?_⟩
  · exact (congrFun keep₃.2.1 1).trans ((frm.2.1 1 (by omega)).trans (congrFun keep.2.1 1))
  · exact keep₃.2.2.trans (frm.2.2.trans keep.2.2)
  · apply BCY.lst_of_word
    intro j hj
    change s₃.arr Y.AA _ = _
    rw [congrFun keep₃.2.1 Y.AA]
    exact wr.1 j hj
  · have hp : 2^(F.Z+1) = 2^F.Z * 2 := pow_succ _ _
    have tc₁ := mvi_cost_le (Z := F.Z) (s := s) (d := Y.SR d) (k := 0) (by omega) (by simp)
    change ((mvi (Y.SR d) 0).run s).cost + (((ATY.codeAT Y Y.AA (Y.SR d) a L (d+1)).run s₁).cost +
      ((Y.callN L k (Y.SL d)).run s₂).cost) ≤ _
    exact (Nat.add_le_add tc₁ (Nat.add_le_add tc₂ tc₃)).trans_eq (by ring)

end LinearQuerySynthesis.IBC.D11G.GY.Block
