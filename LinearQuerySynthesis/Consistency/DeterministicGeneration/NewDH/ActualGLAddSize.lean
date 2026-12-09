import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMLen
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.GLFits
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def zeroLen (Y : GLay) (n j d i : ℕ) (w : GlW) :=
  Prog.seq (mvi (Y.S d i) 0) (Y.lenW n j d w (Y.S d i))

theorem add_length {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k i : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G c₀ ns ls k gs s) (hc : c₀.length=Y.L0)
    (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (hi : 11 ≤ i ∧ i<16) (w : GlW) (ok : wOk G c₀ ns w) (sz : w.sz≤Y.D) (fit : (w.eval G.E c₀ ns ls).length<2^G.Z) :
    let P := zeroLen Y n j d i w
    let t := (P.run s).val
    GInv Y G c₀ ns ls k gs t ∧ t.reg (Y.S d i)=(w.eval G.E c₀ ns ls).length ∧
    (∀ j, 11 ≤ j → j<16 → i≠j → t.reg (Y.S d j)=s.reg (Y.S d j)) ∧
    GFr Y n j d s t ∧ (P.run s).cost≤4*cB G.Z+wmcL G ns w := by
  let t := s.setReg (Y.S d i) 0
  have f₀ := add_set Y n d i hi.2 s 0
  have iv' := add_inv H iv hc hn hj hnd hjd hdd f₀
  obtain ⟨o,f,c⟩ := lenW_spec H hn hj hnd hjd hdd hc (r:=Y.S d i) ⟨i,hi.1,hi.2,rfl⟩ w t 0 iv'.ctx ok sz
    (sR_self ..) (by simpa using fit)
  have f₁ := f.mono (R':=addRegs Y n d) (A':=addArrays Y d) (fun _=>add_wl hi.2) (fun _ h=>h.elim)
  have fr := data_trans f₀ f₁
  have c₀' := mvi_cost_le (Z:=G.Z) (s:=s) (d:=Y.S d i) (k:=0) (lt_Z_of_BB H (S_lt_BB hdd hi.2).le) (by simp)
  refine ⟨add_inv H iv hc hn hj hnd hjd hdd fr,by change ((Y.lenW n j d w (Y.S d i)).run t).val.reg _=_; simpa using o,?_,add_gfr hnd hjd hdd fr,?_⟩
  · intro j l u ne
    change ((Y.lenW n _ d w _).run t).val.reg _=_
    rw [f.1 _ (by simp only [WL,WB,GLay.S,GLay.ns,GLay.tb,GLay.BB]; omega),sR_ne _ _ (by simp only [GLay.S]; omega)]
  · exact Nat.add_le_add c₀' c

def addMin (Y : GLay) (d : ℕ) := Prog.seq (opr .monus (Y.S d 13) (Y.S d 11) (Y.S d 12))
  (.seq (opr .monus (Y.S d 13) (Y.S d 11) (Y.S d 13)) (mv (Y.S d 14) (Y.S d 13)))

theorem add_min {Y : GLay} {G : GPar} (H : GHyp Y G) {n d x y : ℕ} {s : St} (hd : d≤Y.D)
    (hx : s.reg (Y.S d 11)=x) (hy : s.reg (Y.S d 12)=y) (zx : x<2^G.Z) (zy : y<2^G.Z) :
    let P := addMin Y d
    let t := (P.run s).val
    t.reg (Y.S d 13)=(min x y:ℕ) ∧ t.reg (Y.S d 14)=(min x y:ℕ) ∧
    Only (addRegs Y n d) (addArrays Y d) s t ∧ (P.run s).cost≤12*cB G.Z := by
  let a := Y.S d 11
  let b := Y.S d 12
  let r := Y.S d 13
  let q := Y.S d 14
  let s₁ := s.setReg r (x-y:ℕ)
  let s₂ := s₁.setReg r (min x y:ℕ)
  let s₃ := s₂.setReg q (min x y:ℕ)
  have op (u v : ℕ) : Op.monus.app (u:ℤ) (v:ℤ)=((u-v:ℕ):ℤ) := by simp [Op.app]; omega
  have id : x-(x-y)=min x y := by omega
  have u : s₁.reg a=x := (sR_ne _ _ (by simp [a,r,GLay.S])).trans hx
  have v : s₁.reg r=(x-y:ℕ) := sR_self ..
  have z : s₂.reg r=(min x y:ℕ) := sR_self ..
  have e₁ : ((opr .monus r a b).run s).val=s₁ := by rw [opr_run]; simp only [show s.reg a=x from hx,show s.reg b=y from hy,op]; rfl
  have e₂ : ((opr .monus r a r).run s₁).val=s₂ := by rw [opr_run]; simp only [u,v,op,id]; rfl
  have e₃ : ((mv q r).run s₂).val=s₃ := by rw [mv_run]; simp only [z]; rfl
  have hz (i : ℕ) (hi : i<16) := lt_Z_of_BB H (S_lt_BB (i:=i) hd hi).le
  have ca := opr_cost_le (s:=s) (o:=.monus) (hz 13 (by decide)) (hz 11 (by decide)) (hz 12 (by decide))
    (by rw [hx,Int.natAbs_natCast]; exact zx) (by rw [hy,Int.natAbs_natCast]; exact zy)
    (by rw [hx,hy,op,Int.natAbs_natCast]; omega)
  have cb := opr_cost_le (s:=s₁) (o:=.monus) (d:=r) (x:=a) (y:=r) (hz 13 (by decide)) (hz 11 (by decide)) (hz 13 (by decide))
    (by rw [u,Int.natAbs_natCast]; exact zx) (by rw [v,Int.natAbs_natCast]; omega)
    (by rw [u,v,op,Int.natAbs_natCast,id]; omega)
  have cc := mv_cost_le (s:=s₂) (d:=q) (x:=r) (hz 14 (by decide)) (hz 13 (by decide))
    (by rw [z,Int.natAbs_natCast]; omega)
  have ee : ((addMin Y d).run s).val=s₃ := by change ((mv q r).run ((opr .monus r a r).run ((opr .monus r a b).run s).val).val).val=_; rw [e₁,e₂,e₃]
  dsimp only; rw [ee]
  refine ⟨(sR_ne _ _ (by simp [q,GLay.S])).trans z,sR_self ..,
    data_trans (data_trans (add_set Y n d 13 (by decide) s _) (add_set Y n d 13 (by decide) s₁ _))
      (add_set Y n d 14 (by decide) s₂ _),?_⟩
  · change ((opr .monus r a b).run s).cost + (((opr .monus r a r).run ((opr .monus r a b).run s).val).cost+
      ((mv q r).run ((opr .monus r a r).run ((opr .monus r a b).run s).val).val).cost)≤_
    rw [e₁,e₂]
    change ((opr .monus r a b).run s).cost≤_ at ca
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
