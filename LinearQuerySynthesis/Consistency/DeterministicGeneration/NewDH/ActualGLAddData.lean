import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def addRead (Y : GLay) (d : ℕ) := Prog.seq (rdA (Y.S d 9) (Y.XA d) (Y.S d 15))
  (rdA (Y.S d 10) (Y.YA d) (Y.S d 15))

theorem add_read {Y : GLay} {G : GPar} (H : GHyp Y G) {a b u d : ℕ} {s : St} (hd : d≤Y.D)
    (cnt : s.reg (Y.S d 15)=u) (xa : s.arr (Y.XA d) u=a) (yb : s.arr (Y.YA d) u=b)
    (zu : u<2^G.Z) (za : a<2^G.Z) (zb : b<2^G.Z) :
    let t := ((addRead Y d).run s).val
    t.reg (Y.S d 9)=a ∧ t.reg (Y.S d 10)=b ∧ Only (fun r=>r=Y.S d 9 ∨ r=Y.S d 10) (fun _=>False) s t ∧
    ((addRead Y d).run s).cost≤8*cB G.Z := by
  let p := rdA (Y.S d 9) (Y.XA d) (Y.S d 15)
  let q := rdA (Y.S d 10) (Y.YA d) (Y.S d 15)
  let s₁ := s.setReg (Y.S d 9) a
  let s₂ := s₁.setReg (Y.S d 10) b
  have u₁ : s₁.reg (Y.S d 15)=u := (sR_ne _ _ (by simp [GLay.S])).trans cnt
  have y₁ : s₁.arr (Y.YA d) u=b := yb
  have e₁ : (p.run s).val=s₁ := by simp [p,rdA_run,cnt,xa,s₁]
  have e₂ : (q.run s₁).val=s₂ := by simp [q,rdA_run,u₁,y₁,s₂]
  have hz (i : ℕ) (hi : i<16) := lt_Z_of_BB H (S_lt_BB (i:=i) hd hi).le
  have c₁ : (p.run s).cost≤4*cB G.Z := rdA_cost_le (hz 9 (by decide))
    (by have h:=H.fit; simp only [GLay.XA,GLay.AA] at *; omega) (hz 15 (by decide))
    (by rw [cnt,Int.natAbs_natCast]; exact zu) (by rw [cnt,Int.toNat_natCast,xa,Int.natAbs_natCast]; exact za)
  have c₂ : (q.run s₁).cost≤4*cB G.Z := rdA_cost_le (hz 10 (by decide))
    (by have h:=H.fit; simp only [GLay.YA,GLay.AA] at *; omega) (hz 15 (by decide))
    (by rw [u₁,Int.natAbs_natCast]; exact zu) (by rw [u₁,Int.toNat_natCast,y₁,Int.natAbs_natCast]; exact zb)
  have run : ((addRead Y d).run s).val=s₂ := by change (q.run (p.run s).val).val=_; rw [e₁,e₂]
  dsimp only; rw [run]
  exact ⟨(sR_ne _ _ (by simp [GLay.S])).trans (sR_self ..),sR_self ..,
    ((Only.setReg s (Y.S d 9) a).trans (Only.setReg s₁ (Y.S d 10) b)).mono (fun _ h=>h) (fun _ h=>h.elim id id),
    by change (p.run s).cost+(q.run (p.run s).val).cost≤_; rw [e₁]; omega⟩

def addEnd (Y : GLay) (d : ℕ) := Prog.seq (pushA (Y.OA d) (Y.OL d) (Y.S d 1)) (mv (Y.S d 13) (Y.S d 4))

theorem add_end {Y : GLay} {G : GPar} (H : GHyp Y G) {d x c : ℕ} {os : List ℕ} {s : St} (hd : d≤Y.D)
    (xs : s.reg (Y.S d 1)=x) (cs : s.reg (Y.S d 4)=c) (len : s.reg (Y.OL d)=os.length)
    (st : LStore s (Y.OA d) 0 os) (zx : x<2^G.Z) (zc : c<2^G.Z) (zo : os.length+1<2^G.Z) :
    let t := ((addEnd Y d).run s).val
    t.reg (Y.S d 13)=c ∧ t.reg (Y.OL d)=(os.length+1:ℕ) ∧ LStore t (Y.OA d) 0 (os++[x]) ∧
    Only (fun r=>r=Y.OL d ∨ r=Y.S d 13) (·=Y.OA d) s t ∧ ((addEnd Y d).run s).cost≤12*cB G.Z := by
  let p:=pushA (Y.OA d) (Y.OL d) (Y.S d 1)
  let q:=mv (Y.S d 13) (Y.S d 4)
  let s₁ := (s.setArr (Y.OA d) os.length x).setReg (Y.OL d) ((os.length:ℤ)+1)
  let s₂ := s₁.setReg (Y.S d 13) c
  have e := pushA_run (Y.OA d) (Y.OL d) (Y.S d 1) s _ len
  rw [xs] at e; change (p.run s).val=s₁ at e
  have cv : s₁.reg (Y.S d 4)=c := (sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega)).trans cs
  have e₂ : (q.run s₁).val=s₂ := by simp [q,mv_run,cv,s₂]
  have eq : ((addEnd Y d).run s).val=s₂ := by change (q.run (p.run s).val).val=_; rw [e,e₂]
  have st' := st.snoc x; rw [Nat.zero_add] at st'
  have hz (i : ℕ) (hi : i<16) := lt_Z_of_BB H (S_lt_BB (i:=i) hd hi).le
  have c₁ : (p.run s).cost≤8*cB G.Z := pushA_cost
    (by have h:=H.fit; simp only [GLay.OA,GLay.AA] at *; omega) (lt_Z_of_BB H (OL_lt_BB hd).le) (hz 1 (by decide))
    len zo (by rw [xs,Int.natAbs_natCast]; exact zx)
  have c₂ : (q.run s₁).cost≤4*cB G.Z := mv_cost_le (hz 13 (by decide)) (hz 4 (by decide)) (by rw [cv,Int.natAbs_natCast]; exact zc)
  dsimp only; rw [eq]
  refine ⟨sR_self ..,?_,(fun i hi=>st' i hi),?_,?_⟩
  · dsimp only [s₂]; rw [sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega)]; dsimp [s₁]; simp
  · exact (((Only.setArr s (Y.OA d) os.length x).trans (Only.setReg _ (Y.OL d) ((os.length:ℤ)+1))).trans
      (Only.setReg s₁ (Y.S d 13) c)).mono (fun _ h=>h.elim (fun h=>h.elim False.elim Or.inl) Or.inr)
      (fun _ h=>h.elim (fun h=>h.elim id False.elim) False.elim)
  · change (p.run s).cost+(q.run (p.run s).val).cost≤_; rw [e]; omega

end LinearQuerySynthesis.IBC.D11G.GLM
