import LinearQuerySynthesis.Consistency.DeterministicGeneration.BlockRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGHeader
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLCanonOut
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLHyp
import LinearQuerySynthesis.Consistency.DeterministicGeneration.OuterLayout
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Relocate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Windows
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.ToolV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen RegReloc GLM

def generate (Y : Lay) (p : Gl .l) (L d : ℕ) : Prog :=
  let B := blockLayout Y p.sz L
  .seq (F1bW1l.mv (Y.BB+12) (Y.SR d)) (.seq (prog (swapWindows Y.CB (B.tb 0) L) (code B p 0 0 0))
    (copyOut Y d p.sz L))

/-- Physical compilation leaves the outer state intact up to its declared result-length register. -/
theorem generate_spec {Y : Lay} {F : Fx} {y : CSY} {s : St} {L d size k : ℕ}
    (H : HypB Y F 12 12) (room : CacheRoom Y) (p : Gl .l) (ctx : List ℕ)
    (hL : L≤Y.D) (hd : d<Y.D) (depth : p.sz≤161*size) (hs : size<2^F.Z)
    (hl : ctx.length=L) (hctx : CtxAt s Y.CB ctx) (hr : RelY Y F (BCYc.crY Y F) y s)
    (cnt : s.reg (Y.SR d)=k) (ok : glOk (gparF F.E (F.Z+16)) ctx [] [] p k)
    (bound : k+((Gl.den F.E ctx [] [] p).run k).1.length<2^F.Z) :
    let val := (Gl.den F.E ctx [] [] p).run k
    let t := ((generate Y p L d).run s).val
    RelY Y F (BCYc.crY Y F) y t ∧ FrY Y L d s t ∧ t.arr 1=s.arr 1 ∧ t.out=s.out ∧
      t.arr Y.AA=s.arr Y.AA ∧ BCY.GSt t (Y.AA+1) k val.1 ∧ BCY.LSt t (Y.AA+4) 0 val.2 ∧
      t.reg (Y.SR d)=k ∧ t.reg (Y.SL d)=val.2.length ∧ t.reg (Y.BB+12)=(k+val.1.length : ℕ) ∧
      ((generate Y p L d).run s).cost ≤ 8*cB (F.Z+16) + (glmc (gparF F.E (F.Z+16)) ctx [] [] p k +
      24*cB (F.Z+16)*(val.2.length+1)) := by
  let B := blockLayout Y p.sz L
  let v := (Gl.den F.E ctx [] [] p).run k
  let s₁ := s.setReg (Y.BB+12) (s.reg (Y.SR d))
  let m := prog (swapWindows Y.CB (B.tb 0) L) (code B p 0 0 0)
  let s₂ := (m.run s₁).val
  let s₃ := ((copyOut Y d p.sz L).run s₂).val
  have bb : Y.BB=Y.b+8+5*Y.D := rfl
  have cb : Y.CB=Y.b+8 := rfl
  have sb : Y.SB=Y.b+8+Y.D := rfl
  have sr : Y.SR d=Y.SB+4*d := rfl
  have sl : Y.SL d=Y.SB+4*d+1 := rfl
  have aa : Y.AA=Y.a+Y.D := rfl
  have rc : Y.g+2+2*Y.T+6≤Y.a := room
  have b8:=H.b8
  have g3:=H.g3
  have hfr:=H.fr
  have wide : 2^F.Z≤2^(F.Z+16) := Nat.pow_le_pow_right (by decide) (by omega)
  have shifted : 2^(F.Z+16)=2^F.Z*65536 := by rw [pow_add];norm_num
  have big : 2^(F.Z+16+1)=2^(F.Z+16)*2 := pow_succ _ _
  have addr : Y.BB+12<2^(F.Z+16) := by omega
  have cm:=F1bW1l.mv_cost_le (Z:=F.Z+16) (s:=s) (d:=Y.BB+12) (x:=Y.SR d)
    (by omega) (by omega) (by rw [cnt,Int.natAbs_natCast];omega)
  have low₁ (i : ℕ) (hi : i<Y.BB+12) : s₁.reg i=s.reg i := F1bW1l.sR_ne s _ (by omega)
  have env : EnvAt s₁ Y.g Y.T F.E := hr.rel.env
  have ctx₁ : CtxAt s₁ Y.CB ctx := by
    intro i hi; rw [low₁ _ (by omega)];exact hctx i hi
  have n₁ : s₁.reg (Y.BB+12)=k := (F1bW1l.sR_self ..).trans cnt
  have spec:=run_physical H p ctx k s₁ hL depth hs (by decide : 12≤16) hl env ctx₁ n₁ ok (bound.trans_le wide)
  obtain ⟨gs,nxt,no,os,rb,lr,la,out,cg⟩:=spec
  have gh:=block_hyp H hL depth hs (by decide : 12≤16)
  obtain ⟨oc,nc,lc,rcnt,ac,ot,cc⟩:=copy_out (s:=s₂) (os:=v.2) gh hd ⟨no,os⟩ rb
  have low (i : ℕ) (hi : i<Y.BB) (neq : i≠Y.SL d) : s₃.reg i=s.reg i :=
    (lc i hi neq).trans ((lr i (by omega)).trans (low₁ i (by omega)))
  have arr (i : ℕ) (hi : i≤Y.AA) : s₃.arr i=s.arr i :=
    (ac _ (by omega)).trans (la _ (by omega))
  have rel:=hr.rel.of_frame (Ch:=(·=Y.SL d)) low (fun i hi=>arr i (by omega))
    (fun i hi=>by change i=Y.SL d at hi;omega) (by omega) (by omega) H.ga
  have ca : cArr Y s₃=cArr Y s := by
    funext i j; unfold cArr;rw [arr _ (by have := i.isLt;omega)]
  have fm : FrY Y L d s s₃ :=
    ⟨fun i hi=>low i (by omega) (by omega),fun i hi=>low _ (by omega) (by omega),
     fun i hi=>low _ (by omega) (by omega),fun i hi _ _ _=>arr _ (by omega)⟩
  have gates : BCY.GSt s₃ (Y.AA+1) k v.1 := by
    intro i hi
    have keep (i : ℕ) (hi : i≠Y.AA+4) : s₃.arr i=s₂.arr i := ac i hi
    rw [keep (Y.AA+1) (by omega),keep (Y.AA+1+1) (by omega),keep (Y.AA+1+2) (by omega)]
    exact gs i hi
  exact ⟨⟨rel,ca ▸ hr.cache⟩,fm,arr _ (by omega),ot.trans out,arr _ le_rfl,gates,oc,
    (low _ (by omega) (by omega)).trans cnt,nc,rcnt.trans nxt,Nat.add_le_add cm (Nat.add_le_add cg cc)⟩

end LinearQuerySynthesis.IBC.D11G.GY.Block
