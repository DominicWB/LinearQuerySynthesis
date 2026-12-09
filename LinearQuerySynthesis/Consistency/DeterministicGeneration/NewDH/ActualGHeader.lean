import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ae.BcDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.Cache
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.BcY.HypB
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ag.Cp.ATDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGArgs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualHeader
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualPrepared
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualRawHeader
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false
namespace LinearQuerySynthesis.IBC.D11G.GY.Block
open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

def genRegs (Y : Lay) (d : ℕ) : List (ℕ × Option ℕ) :=
  [(0,some Y.b),(1,some (Y.b+1)),(2,some (Y.b+2)),(5,some (Y.b+6)),(9,some (Y.SR d)),(11,some (Y.SL d))]

def genHeader (Y : Lay) (d next : ℕ) : Prog :=
  .seq (header Y.BB (genRegs Y d)) (opr .monus (Y.BB+10) next (Y.SR d))

set_option maxHeartbeats 1500000 in
theorem gen_header {Y : Lay} {F : Fx} {L d next Z : ℕ} {y : CSY} {s : St} {args : List (ℕ×ℕ)} {gs : List Gt} {os : List ℕ}
    (H : HypB Y F 12 12) (room : CacheRoom Y) (hd : d<Y.D) (hL : L≤Y.D)
    (hy : GoodY F y) (fit : FitY F y) (hr : RelY Y F (BCYc.crY Y F) y s)
    (fZ : F.Z≤Z) (nr : Y.BB+11<next) (nz : next<2^Z)
    (aa : BCY.LSt s Y.AA 0 (ATY.awOf F y.cs args)) (ga : BCY.GSt s (Y.AA+1) args.length gs)
    (oa : BCY.LSt s (Y.AA+4) 0 os) (na : s.reg (Y.SR d)=args.length) (no : s.reg (Y.SL d)=os.length)
    (nxt : s.reg next=(args.length+gs.length : ℕ)) (big : args.length+gs.length<2^F.Z) (w : os.length≤F.W) :
    let t := ((genHeader Y d next).run s).val
    Prepared Y F y t args gs os ∧ RelY Y F (BCYc.crY Y F) y t ∧ FrY Y L d s t ∧ t.arr=s.arr ∧ t.out=s.out ∧
    ((genHeader Y d next).run s).cost≤48*cB F.Z+8*cB Z := by
  have BB : Y.BB=Y.b+8+5*Y.D := rfl
  have SR : Y.SR d=Y.b+8+Y.D+4*d := rfl
  have SL : Y.SL d=Y.b+8+Y.D+4*d+1 := rfl
  have AA : Y.AA=Y.a+Y.D := rfl
  have R : Y.g+2+2*Y.T+6≤Y.a := room
  have fitY:=H.fr
  have g:=H.g3
  have b:=H.b8
  have hp : 2^(F.Z+1)=2^F.Z*2 := pow_succ _ _
  have hz : 2^F.Z≤2^Z := Nat.pow_le_pow_right (by decide) fZ
  have fy : y.k+(y.nv+2)*(F.W+1)<2^F.Z := fit.1
  have nv : y.nv+2≤(y.nv+2)*(F.W+1) := Nat.le_mul_of_pos_right _ (by omega)
  have fw : F.W+1≤(y.nv+2)*(F.W+1) := Nat.le_mul_of_pos_left _ (by omega)
  have z0 : F.z0<y.k:=hy.good.z0
  have rk : s.reg Y.b=(y.k : ℤ):=hr.rel.rk
  have nvreg : s.reg (Y.b+6)=(y.nv : ℤ):=hr.rel.rnv
  obtain ⟨set,keep,arr,out,c₁⟩:=header_spec (Z:=F.Z) (b:=Y.BB) (by omega) (genRegs Y d) s
    (by simp [genRegs]) (by
      intro i j h
      simp only [genRegs,List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with e|e|e|e|e|e <;> cases e <;>
        simp [source,rk,hr.rel.rW,hr.rel.rz0,nvreg,na,no] <;> omega)
  let h := (header Y.BB (genRegs Y d)).run s |>.val
  have low (i : ℕ) (hi : i<Y.BB) : h.reg i=s.reg i := keep i (fun _ _ _=>by omega)
  have kn : h.reg next=(args.length+gs.length : ℕ) := (keep next (by
    intro i j hi; simp only [genRegs,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with e|e|e|e|e|e <;> cases e <;> omega)).trans nxt
  have sl : h.reg (Y.SR d)=args.length := (low _ (by omega)).trans na
  have e : Op.monus.app (h.reg next) (h.reg (Y.SR d)) = (gs.length : ℤ) := by rw [kn,sl];simp [Op.app]
  have hz1:=H.Z1
  have wide : 2^(Z+1)=2^Z*2:=pow_succ _ _
  have cf:=opr_cost_le (Z:=Z) (s:=h) (o:=.monus) (d:=Y.BB+10) (x:=next) (y:=Y.SR d) (by omega) (by omega) (by omega) (by omega)
    (by rw [kn,Int.natAbs_natCast];omega) (by rw [sl,Int.natAbs_natCast];omega) (by rw [e,Int.natAbs_natCast];omega)
  let t:=h.setReg (Y.BB+10) gs.length
  have eq : ((genHeader Y d next).run s).val=t := by
    change ((opr .monus _ _ _).run h).val=_; rw [opr_run]; simp only [e];rfl
  have same (i : ℕ) (hi : i≠Y.BB+10) : t.reg i=h.reg i := sR_ne _ _ hi
  have low' (i : ℕ) (hi : i<Y.BB) : t.reg i=s.reg i := (same _ (by omega)).trans (low _ hi)
  have ar : t.arr=s.arr := arr
  dsimp only;rw [eq]
  refine ⟨?_,⟨GY.relV_of_low hr.rel low' (fun A _=>congrFun ar A) g b,?_⟩,?_,ar,out,?_⟩
  · refine ⟨?_,?_,?_,?_,?_,sR_self ..,?_,?_,?_,?_⟩
    · exact (same _ (by omega)).trans ((set 0 (some Y.b) (by simp [genRegs])).trans hr.rel.rk)
    · exact (same _ (by omega)).trans ((set 1 (some (Y.b+1)) (by simp [genRegs])).trans hr.rel.rW)
    · exact (same _ (by omega)).trans ((set 2 (some (Y.b+2)) (by simp [genRegs])).trans hr.rel.rz0)
    · exact (same _ (by omega)).trans ((set 5 (some (Y.b+6)) (by simp [genRegs])).trans hr.rel.rnv)
    · exact (same _ (by omega)).trans ((set 9 (some (Y.SR d)) (by simp [genRegs])).trans na)
    · exact (same _ (by omega)).trans ((set 11 (some (Y.SL d)) (by simp [genRegs])).trans no)
    · intro i hi; rw [ar];exact aa i hi
    · intro i hi; rw [ar];exact ga i hi
    · intro i hi; rw [ar];exact oa i hi
  · have c : cArr Y t=cArr Y s := by funext i j; unfold cArr;rw [ar]
    rw [c]; exact hr.cache
  · have cb : Y.CB=Y.b+8 := rfl
    have sb : Y.SB=Y.b+8+Y.D := rfl
    exact ⟨fun j hj=>low' _ (by omega),
      fun j hj=>low' _ (by omega),
      fun j hj=>low' _ (by omega),fun A _ _ _ _=>congrFun ar A⟩
  · change ((header Y.BB (genRegs Y d)).run s).cost+((opr .monus (Y.BB+10) next (Y.SR d)).run h).cost≤_
    simp only [genRegs,List.length_cons,List.length_nil] at c₁
    exact Nat.add_le_add c₁ cf

end LinearQuerySynthesis.IBC.D11G.GY.Block
