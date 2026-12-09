import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedStep
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def redBody (Y : GLay) (d : ℕ) (o : GlR) : Prog :=
  .seq (opi .add (Y.S d 12) (Y.S d 15) 1) (.seq (rdA (Y.S d 9) (Y.XA d) (Y.S d 12)) (Y.redStep d o))

theorem rstep_frame {Y : GLay} {d r : ℕ}
    (h : (r=Y.S d 12 ∨ r=Y.S d 9) ∨ r=Y.RK ∨ r=Y.WR d ∨ r=Y.S d 0 ∨ r=Y.S d 1) :
    r=Y.RK ∨ redReg Y d r := by
  rcases h with (r|r)|r|r|r|r
  · exact Or.inr (Or.inr ⟨12,by decide,r⟩)
  · exact Or.inr (Or.inr ⟨9,by decide,r⟩)
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  · exact Or.inr (Or.inr ⟨0,by decide,r⟩)
  · exact Or.inr (Or.inr ⟨1,by decide,r⟩)

theorem red_iter {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {d k a b u : ℕ} {gs : List Gt} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (o : GlR) (cnt : s.reg (Y.S d 15)=u) (hu : u+1<2^G.Z) (ha : s.reg (Y.WR d)=a)
    (hb : s.arr (Y.XA d) (u+1)=b) (za : a<2^G.Z) (zb : b<2^G.Z)
    (hk : k+gs.length+((reduceOp o a b).run (k+gs.length)).1.length < 2^G.Z) :
    let P := redBody Y d o
    let t := (P.run s).val
    let cell := (reduceOp o a b).run (k+gs.length)
    GInv Y G c₀ ns ls k (gs++cell.1) t ∧ t.reg (Y.WR d)=(cell.2:ℤ) ∧ cell.2<2^G.Z ∧
    t.reg (Y.S d 15)=u ∧ Only (fun r=>r=Y.RK ∨ redReg Y d r) (gateArr Y) s t ∧ (P.run s).cost≤68*cB G.Z := by
  let p := opi .add (Y.S d 12) (Y.S d 15) 1
  let q := rdA (Y.S d 9) (Y.XA d) (Y.S d 12)
  let s₁ := (p.run s).val
  let s₂ := (q.run s₁).val
  have hz (i : ℕ) (hi : i<16) := lt_Z_of_BB H (S_lt_BB (i:=i) hd hi).le
  have eq₁ : s₁=s.setReg (Y.S d 12) ((u+1:ℕ):ℤ) := by simp [s₁,p,opi_run,cnt,Op.app]
  have id₁ : s₁.reg (Y.S d 12)=(u+1:ℕ) := by rw [eq₁,sR_self]
  have eq₂ : s₂=s₁.setReg (Y.S d 9) b := by simp [s₂,q,rdA_run,eq₁,hb]
  have f₁ : Only (·=Y.S d 12) (fun _=>False) s s₁ := eq₁ ▸ Only.setReg .. 
  have f₂ : Only (·=Y.S d 9) (fun _=>False) s₁ s₂ := eq₂ ▸ Only.setReg ..
  have f := f₁.trans f₂
  have iv := red_inv H inv hc rfl rfl hn hj hd (f.mono
    (fun _ h=>h.elim (fun e=>Or.inr ⟨12,by decide,e⟩) (fun e=>Or.inr ⟨9,by decide,e⟩)) (fun _ h=>h.elim id id))
  have ha₂ := (f.1 (Y.WR d) (by simp only [GLay.WR,GLay.S]; omega)).trans ha
  have hb₂ : s₂.reg (Y.S d 9)=b := by rw [eq₂,sR_self]
  obtain ⟨ib,wr,bound,fb,cb⟩ := red_step H iv hc hn hj hd o ha₂ hb₂ za zb hk
  have intZ : ((u:ℤ)+1).natAbs < 2^G.Z := by
    rw [show (u:ℤ)+1 = ((u+1:ℕ):ℤ) by push_cast; rfl,Int.natAbs_natCast]
    exact hu
  have addc : (p.run s).cost≤4*cB G.Z := opi_cost_le (hz 12 (by decide)) (hz 15 (by decide))
    (by change 1<2^G.Z; have := one_le_two_pow_Z H; omega) (by rw [cnt,Int.natAbs_natCast]; omega)
    (by rw [cnt]; exact intZ)
  have rc : (q.run s₁).cost≤4*cB G.Z := rdA_cost_le (hz 9 (by decide))
    (by have h:=H.fit; simp only [GLay.AA,GLay.XA] at *; omega) (hz 12 (by decide))
    (by rw [id₁,Int.natAbs_natCast]; exact hu) (by rw [id₁,Int.toNat_natCast,eq₁,sR_arr,hb]; simpa using zb)
  dsimp only
  refine ⟨ib,wr,bound,?_,?_,?_⟩
  · change ((Y.redStep d o).run s₂).val.reg (Y.S d 15)=u
    rw [fb.1 _ (by simp only [GLay.RK,GLay.WR,GLay.S]; omega),f.1 _ (by simp only [GLay.S]; omega)]
    exact cnt
  · exact (f.trans fb).mono (fun _=>rstep_frame) (fun _ h=>h.elim (fun v=>v.elim False.elim False.elim) id)
  · change (p.run s).cost + ((q.run s₁).cost+((Y.redStep d o).run s₂).cost) ≤ _
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
