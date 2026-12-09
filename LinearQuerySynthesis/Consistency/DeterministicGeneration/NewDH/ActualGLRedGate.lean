import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def redReg (Y : GLay) (d r : ℕ) : Prop := r=Y.WR d ∨ ∃ i < 16, r=Y.S d i
def gateArr (Y : GLay) (a : ℕ) : Prop := a=Y.GA ∨ a=Y.GA+1 ∨ a=Y.GA+2

theorem red_kept {Y : GLay} {n j d r : ℕ} (hn : n≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D) :
    KeptR Y n j d r → ¬(r=Y.RK ∨ redReg Y d r) := by
  intro h hr
  simp only [redReg] at hr
  rcases hr with rk|wr|⟨i,hi,r⟩ <;> simp only [KeptR,GLay.RK,GLay.S,GLay.WR,GLay.ns,GLay.LL,GLay.OL,GLay.tb] at * <;> omega

theorem red_lt {Y : GLay} {d r : ℕ} (hd : d≤Y.D) (hr : redReg Y d r) : r<Y.BB := by
  rcases hr with r|⟨i,hi,r⟩
  · exact r ▸ WR_lt_BB hd
  · exact r ▸ S_lt_BB hd hi

theorem red_ne_rk {Y : GLay} {d r : ℕ} (hr : redReg Y d r) : r≠Y.RK := by
  rcases hr with r|⟨i,hi,r⟩ <;> simp only [GLay.RK,GLay.S,GLay.WR] at * <;> omega

theorem red_inv {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {s t : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (fr : Only (redReg Y d) (fun _=>False) s t) : GInv Y G c₀ ns ls k gs t := by
  apply inv.of_scratch H hc hn hj fr
  · intro r h f; exact red_kept hnd hjd hdd h (Or.inr f)
  · intro _ _ h; exact h
  · intro h; exact red_ne_rk h rfl
  · intro _ _ _ h; exact h

def rgGate (o : Bool) (a b : ℕ) : Gt := if o then .xor a b else .and a b
def rgTag (o : Bool) : ℤ := if o then 4 else 3

theorem red_binary {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {d k dst u v a b : ℕ} {gs : List Gt} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (rd : redReg Y d dst) (ru : redReg Y d u) (rv : redReg Y d v) (o : Bool)
    (ha : s.reg u=a) (hb : s.reg v=b) (za : a<2^G.Z) (zb : b<2^G.Z) (hk : k+gs.length+1<2^G.Z) :
    let P := Y.gm dst (.imm (rgTag o)) (.reg u) (.reg v)
    let t := (P.run s).val
    GInv Y G c₀ ns ls k (gs++[rgGate o a b]) t ∧ t.reg dst=(k+gs.length : ℕ) ∧
    Only (fun r=>r=Y.RK ∨ r=dst) (gateArr Y) s t ∧ (P.run s).cost ≤ 20*cB G.Z := by
  have hnk : ¬KeptR Y ns.length ls.length 0 dst := by
    intro h
    rcases rd with e | ⟨i,hi,e⟩ <;> simp only [KeptR,GLay.S,GLay.WR,GLay.ns,GLay.LL,GLay.OL,GLay.tb] at * <;> omega
  apply gm_spec H _ inv hc (red_lt hd rd) hnk (red_ne_rk rd)
  · cases o <;> rfl
  · cases o <;> exact ha
  · cases o <;> exact hb
  · apply simple_imm; apply lit_lt H; cases o <;> decide
  · apply simple_reg (lt_Z_of_BB H (red_lt hd ru).le); rw [ha]; simpa using za
  · apply simple_reg (lt_Z_of_BB H (red_lt hd rv).le); rw [hb]; simpa using zb
  · exact hk

end LinearQuerySynthesis.IBC.D11G.GLM
