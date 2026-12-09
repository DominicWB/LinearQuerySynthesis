import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def negScratch (Y : GLay) (d r : ℕ) : Prop := r=Y.S d 0 ∨ r=Y.S d 9 ∨ r=Y.S d 15 ∨ r=Y.OL d
def negArr (Y : GLay) (d A : ℕ) : Prop := A=Y.OA d ∨ A=Y.GA ∨ A=Y.GA+1 ∨ A=Y.GA+2

theorem neg_keptR {Y : GLay} {n j d r : ℕ} (hn : n≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D) :
    KeptR Y n j d r → ¬(r=Y.RK ∨ negScratch Y d r) := by
  simp only [KeptR,negScratch,GLay.ns,GLay.LL,GLay.OL,GLay.WR,GLay.S,GLay.tb,GLay.RK]; omega

theorem neg_keptA {Y : GLay} {j d A : ℕ} (hj : j≤Y.D) (hd : d≤Y.D) :
    KeptA Y j d A → ¬negArr Y d A := by
  simp only [KeptA,negArr,GLay.LA,GLay.OA,GLay.XA,GLay.YA,GLay.GA]; omega

theorem neg_scratch {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {s t : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (fr : Only (negScratch Y d) (·=Y.OA d) s t) : GInv Y G c₀ ns ls k gs t := by
  apply inv.of_scratch H hc hn hj fr
  · intro r h x; exact neg_keptR hnd hjd hdd h (Or.inr x)
  · intro A h x; exact neg_keptA hjd hdd h (Or.inl x)
  · simp only [negScratch,GLay.RK,GLay.OL,GLay.S]; omega
  · intro A h b; simp only [GLay.GA,GLay.OA] at *; omega

def negBody (Y : GLay) (d : ℕ) : Prog :=
  .seq (rdA (Y.S d 9) (Y.XA d) (Y.S d 15)) (.seq (Y.gm (Y.S d 0) (.imm 2) (.reg (Y.S d 9)) (.imm 0))
      (pushA (Y.OA d) (Y.OL d) (Y.S d 0)))

private theorem row_regs {Y : GLay} {d r : ℕ}
    (h : (r=Y.S d 9 ∨ (r=Y.RK ∨ r=Y.S d 0)) ∨ (False ∨ r=Y.OL d)) :
    r=Y.RK ∨ negScratch Y d r := by unfold negScratch; tauto

private theorem row_arrays {Y : GLay} {d A : ℕ}
    (h : (False ∨ (A=Y.GA ∨ A=Y.GA+1 ∨ A=Y.GA+2)) ∨ (A=Y.OA d ∨ False)) :
    negArr Y d A := by unfold negArr; tauto

set_option maxHeartbeats 1200000 in
theorem neg_step {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k u x : ℕ} {gs : List Gt} {os : List ℕ} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (hcns : s.reg (Y.S d 15)=u) (ha : s.arr (Y.XA d) u=x) (hos : LStore s (Y.OA d) 0 os)
    (hol : s.reg (Y.OL d)=os.length) (hx : x<2^G.Z) (huz : u<2^G.Z) (hl : os.length+1<2^G.Z)
    (hk : k+gs.length+1<2^G.Z) :
    let t := ((negBody Y d).run s).val
    GInv Y G c₀ ns ls k (gs++[.not x]) t ∧ LStore t (Y.OA d) 0 (os++[k+gs.length]) ∧
    t.reg (Y.OL d)=(os.length+1 : ℕ) ∧ t.reg (Y.S d 15)=u ∧
    Only (fun r => r=Y.RK ∨ negScratch Y d r) (negArr Y d) s t ∧
    ((negBody Y d).run s).cost≤32*cB G.Z := by
  let rd := rdA (Y.S d 9) (Y.XA d) (Y.S d 15)
  let s₁ := (rd.run s).val
  let gm := Y.gm (Y.S d 0) (.imm 2) (.reg (Y.S d 9)) (.imm 0)
  let s₂ := (gm.run s₁).val
  have hz (i : ℕ) (hi : i<16) := lt_Z_of_BB H (S_lt_BB (i:=i) hdd hi).le
  have ax : Y.XA d<2^G.Z := by have h:=H.fit; simp only [GLay.AA,GLay.XA] at *; omega
  have ao : Y.OA d<2^G.Z := by have h:=H.fit; simp only [GLay.AA,GLay.OA] at *; omega
  have read : s₁ = s.setReg (Y.S d 9) (x:ℤ) := by simp [s₁,rd,rdA_run,hcns,ha]
  have f₁ : Only (·=Y.S d 9) (fun _ => False) s s₁ := read ▸ Only.setReg s _ _
  have sx : s₁.reg (Y.S d 9)=x := by rw [read,sR_self]
  have c₁ : (rd.run s).cost≤4*cB G.Z := rdA_cost_le (hz 9 (by decide)) ax (hz 15 (by decide))
    (by rw [hcns]; simpa using huz) (by rw [hcns,Int.toNat_natCast,ha]; simpa using hx)
  have inv₁ := neg_scratch H inv hc hn hj hnd hjd hdd (f₁.mono (fun _ hr => Or.inr (Or.inl hr)) (fun _ h=>h.elim))
  have nk : ¬KeptR Y ns.length ls.length 0 (Y.S d 0) := by
    simp only [KeptR,GLay.S,GLay.ns,GLay.LL,GLay.OL,GLay.WR,GLay.tb,hn,hj]; omega
  obtain ⟨inv₂,wr,fg,cg⟩ := gm_spec H (.not x) inv₁ hc (S_lt_BB hdd (by decide)) nk
    (by simp only [GLay.S,GLay.RK]; omega) (t:=.imm 2) (x:=.reg (Y.S d 9)) (y:=.imm 0)
    rfl sx rfl (simple_imm (lit_lt H (by decide))) (simple_reg (hz 9 (by decide)) (by rw [sx]; simpa using hx))
    (simple_imm (lit_lt H (by decide))) hk
  change s₂.reg (Y.S d 0) = _ at wr
  change Only _ _ s₁ s₂ at fg
  have ol₁ : s₁.reg (Y.OL d)=os.length := by rw [read,sR_ne _ _ (by simp only [GLay.OL,GLay.S]; omega)]; exact hol
  have ol₂ : s₂.reg (Y.OL d)=os.length := by rw [fg.1 _ (by simp only [GLay.OL,GLay.RK,GLay.S]; omega)]; exact ol₁
  have ar₂ : s₂.arr (Y.OA d)=s.arr (Y.OA d) := by
    rw [fg.2.1 _ (by simp only [GLay.OA,GLay.GA]; omega),read]; rfl
  have os₂ : LStore s₂ (Y.OA d) 0 os := fun i hi => by rw [ar₂]; exact hos i hi
  have endp := pushA_run (Y.OA d) (Y.OL d) (Y.S d 0) s₂ os.length ol₂
  rw [wr] at endp
  let s₃ := (s₂.setArr (Y.OA d) os.length (k+gs.length : ℕ)).setReg (Y.OL d) ((os.length:ℤ)+1)
  change _=s₃ at endp
  have pf := (Only.setArr s₂ (Y.OA d) os.length (k+gs.length : ℕ)).trans
      (Only.setReg _ (Y.OL d) ((os.length:ℤ)+1))
  have inv₃ := neg_scratch H inv₂ hc hn hj hnd hjd hdd (pf.mono
    (fun _ h => h.elim False.elim (fun hr=>Or.inr (Or.inr (Or.inr hr)))) (fun _ h=>h.elim id False.elim))
  have store := os₂.snoc (k+gs.length)
  rw [Nat.zero_add] at store
  have c₃ := pushA_cost (Z:=G.Z) ao (lt_Z_of_BB H (OL_lt_BB hdd).le) (hz 0 (by decide)) ol₂ hl
      (by rw [wr]; simp; omega)
  have heq : ((negBody Y d).run s).val=s₃ := endp
  dsimp only
  rw [heq]
  refine ⟨inv₃, (fun i hi => store i hi), by dsimp [s₃]; simp, ?_, ?_, ?_⟩
  · dsimp only [s₃]
    rw [sR_ne _ _ (by simp only [GLay.S,GLay.OL]; omega)]
    simp only [_root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
    rw [fg.1 _ (by simp only [GLay.S,GLay.RK]; omega),read,sR_ne _ _ (by simp only [GLay.S]; omega)]
    exact hcns
  · exact ((f₁.trans fg).trans pf).mono (fun _ => row_regs) (fun _ => row_arrays)
  · change (rd.run s).cost + ((gm.run s₁).cost + ((pushA (Y.OA d) (Y.OL d) (Y.S d 0)).run s₂).cost) ≤ _
    change (gm.run s₁).cost ≤ _ at cg
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
