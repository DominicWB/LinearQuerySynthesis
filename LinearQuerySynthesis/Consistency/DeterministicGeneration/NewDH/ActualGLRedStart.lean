import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def redStart (Y : GLay) (d : ℕ) : Prog :=
  .seq (mvi (Y.S d 12) 0) (.seq (rdA (Y.WR d) (Y.XA d) (Y.S d 12)) (opi .monus (Y.S d 14) (Y.S d 11) 1))

set_option maxHeartbeats 800000 in
theorem red_start {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {d k a : ℕ} {gs : List Gt} {l : List ℕ} {s : St} (iv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (ha : LStore s (Y.XA d) 0 (a::l)) (hlen : s.reg (Y.S d 11)=((a::l).length:ℕ))
    (hL : l.length+1<2^G.Z) (hv : a<2^G.Z) :
    let P := redStart Y d
    let t := (P.run s).val
    GInv Y G c₀ ns ls k gs t ∧ LStore t (Y.XA d) 0 (a::l) ∧ t.reg (Y.S d 14)=l.length ∧
    t.reg (Y.WR d)=a ∧ GFr Y ns.length ls.length d s t ∧ (P.run s).cost≤12*cB G.Z := by
  let s₁ := s.setReg (Y.S d 12) 0
  let s₂ := s₁.setReg (Y.WR d) a
  let s₃ := s₂.setReg (Y.S d 14) l.length
  have hz (i : ℕ) (hi : i<16) := lt_Z_of_BB H (S_lt_BB (i:=i) hd hi).le
  have one : 1<2^G.Z := by have := one_le_two_pow_Z H; omega
  have val0 : s₁.arr (Y.XA d) 0=a := ha 0 (by simp)
  have idx : s₁.reg (Y.S d 12)=0 := sR_self ..
  have len₂ : s₂.reg (Y.S d 11)=(l.length+1 : ℕ) := by
    change (s₁.setReg _ _).reg _=_
    rw [sR_ne _ _ (by simp only [GLay.S,GLay.WR]; omega)]
    change (s.setReg _ _).reg _=_
    rw [sR_ne _ _ (by simp only [GLay.S]; omega),hlen]; rfl
  have val₂ : ((rdA (Y.WR d) (Y.XA d) (Y.S d 12)).run s₁).val=s₂ := by
    rw [rdA_run]; simp only [idx,Int.toNat_zero,val0]; rfl
  have sub : Op.monus.app ((l.length+1:ℕ):ℤ) 1 = (l.length:ℤ) := by simp [Op.app]
  have val₃ : ((opi .monus (Y.S d 14) (Y.S d 11) 1).run s₂).val=s₃ := by
    rw [opi_run]; simp only [len₂,sub]; rfl
  have fr := (((Only.setReg s (Y.S d 12) 0).trans (Only.setReg s₁ (Y.WR d) a)).trans
    (Only.setReg s₂ (Y.S d 14) l.length)).mono (R':=redReg Y d) (A':=fun _=>False)
    (fun _ h=>h.elim (fun h=>h.elim (fun e=>Or.inr ⟨12,by decide,e⟩) Or.inl)
      (fun e=>Or.inr ⟨14,by decide,e⟩)) (fun _ h=>h.elim (fun h=>h.elim id id) id)
  have c₁ := mvi_cost_le (Z:=G.Z) (s:=s) (d:=Y.S d 12) (k:=0) (hz 12 (by decide)) (by simp)
  have c₂ := rdA_cost_le (Z:=G.Z) (d:=Y.WR d) (A:=Y.XA d) (r:=Y.S d 12) (s:=s₁) (lt_Z_of_BB H (WR_lt_BB hd).le)
    (by have h:=H.fit; simp only [GLay.AA,GLay.XA] at *; omega) (hz 12 (by decide)) (by rw [idx]; simp)
    (by rw [idx,Int.toNat_zero,val0,Int.natAbs_natCast]; exact hv)
  have c₃ := opi_cost_le (Z:=G.Z) (s:=s₂) (x:=Y.S d 11) (d:=Y.S d 14) (k:=1) (o:=.monus)
    (hz 14 (by decide)) (hz 11 (by decide)) one (by rw [len₂,Int.natAbs_natCast]; exact hL)
    (by rw [len₂,sub,Int.natAbs_natCast]; omega)
  have e : ((redStart Y d).run s).val=s₃ := by
    change ((opi _ _ _ _).run ((rdA _ _ _).run s₁).val).val=_
    rw [val₂,val₃]
  dsimp only; rw [e]
  refine ⟨red_inv H iv hc rfl rfl hn hj hd fr, (fun i hi=>ha i hi), sR_self ..,?_,?_,?_⟩
  · change (s₂.setReg _ _).reg _=_
    rw [sR_ne _ _ (by simp only [GLay.WR,GLay.S]; omega)]; exact sR_self ..
  · exact fr.gfr (fun _ h f=>red_kept hn hj hd h (Or.inr f)) (fun _ _ h=>h)
  · change ((mvi (Y.S d 12) 0).run s).cost+(((rdA (Y.WR d) (Y.XA d) (Y.S d 12)).run s₁).cost+
      ((opi .monus (Y.S d 14) (Y.S d 11) 1).run ((rdA (Y.WR d) (Y.XA d) (Y.S d 12)).run s₁).val).cost)≤_
    rw [val₂]; omega

end LinearQuerySynthesis.IBC.D11G.GLM
