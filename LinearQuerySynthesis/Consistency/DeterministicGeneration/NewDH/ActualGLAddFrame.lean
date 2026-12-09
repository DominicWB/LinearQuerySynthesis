import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMLen
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFrame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

def addRegs (Y : GLay) (n d r : ℕ) : Prop :=
  (∃ i<16, r=Y.S d i) ∨ r=Y.OL d ∨ r=Y.ns n ∨ (Y.tb Y.L0≤r ∧ r<Y.tb (Y.L0+Y.D)) ∨ Y.BB≤r
def addArrays (Y : GLay) (d A : ℕ) : Prop := A=Y.XA d ∨ A=Y.YA d ∨ A=Y.OA d

theorem add_reg {Y : GLay} {n d r i : ℕ} (h : i<16) (e : r=Y.S d i) : addRegs Y n d r := Or.inl ⟨i,h,e⟩

theorem add_keptR {Y : GLay} {n j d r : ℕ} (hn : n+1≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D) :
    KeptR Y n j d r → ¬addRegs Y n d r := by
  intro h f; rcases f with ⟨i,hi,f⟩|f|f|f|f <;> simp only [KeptR,GLay.ns,GLay.LL,GLay.OL,GLay.WR,GLay.S,GLay.tb,GLay.BB] at * <;> omega

theorem add_keptA {Y : GLay} {j d a : ℕ} (hj : j≤Y.D) (hd : d≤Y.D) : KeptA Y j d a → ¬addArrays Y d a := by
  simp only [KeptA,addArrays,GLay.LA,GLay.OA,GLay.XA,GLay.YA]; omega

theorem add_inv {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {s t : St} (iv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (f : Only (addRegs Y n d) (addArrays Y d) s t) : GInv Y G c₀ ns ls k gs t := by
  apply iv.of_scratch H hc hn hj f (fun _=>add_keptR hnd hjd hdd) (fun _=>add_keptA hjd hdd)
  · intro f; rcases f with ⟨i,hi,f⟩|f|f|f|f <;> simp only [GLay.ns,GLay.OL,GLay.RK,GLay.S,GLay.BB,GLay.tb] at * <;> omega
  · intro a h f; simp only [addArrays,GLay.GA,GLay.XA,GLay.YA,GLay.OA] at *; omega

theorem add_gfr {Y : GLay} {n j d : ℕ} {s t : St} (hn : n+1≤Y.D) (hj : j≤Y.D) (hd : d≤Y.D)
    (f : Only (addRegs Y n d) (addArrays Y d) s t) : GFr Y n j d s t :=
  f.gfr (fun _=>add_keptR hn hj hd) (fun _=>add_keptA hj hd)

theorem data_trans {R A : ℕ→Prop} {s t u : St} (f : Only R A s t) (g : Only R A t u) : Only R A s u :=
  (f.trans g).mono (fun _ h=>h.elim id id) (fun _ h=>h.elim id id)

theorem add_set (Y : GLay) (n d i : ℕ) (hi : i<16) (s : St) (x : ℤ) :
    Only (addRegs Y n d) (addArrays Y d) s (s.setReg (Y.S d i) x) :=
  (Only.setReg ..).mono (fun _ e=>add_reg hi e) (fun _ h=>h.elim)

theorem add_wm {Y : GLay} {n d L Q r : ℕ}
    (hL : addRegs Y n d L) (hQ : addRegs Y n d Q) (h : WM Y n d L Q r) : addRegs Y n d r := by
  rcases h with l|q|e|e|e|e|e|e|e|e|e|e|e
  · exact l ▸ hL
  · exact q ▸ hQ
  all_goals first | exact add_reg (by decide) e | exact Or.inr (Or.inr (Or.inl e)) |
    exact Or.inr (Or.inr (Or.inr (Or.inl e))) | exact Or.inr (Or.inr (Or.inr (Or.inr e)))

theorem add_wl {Y : GLay} {n d r i : ℕ} (hi : i<16) (h : WL Y n d (Y.S d i) r) : addRegs Y n d r := by
  unfold WL WB at h
  rcases h with (e|e|e|e|e|e|e)|e|e
  all_goals first | exact add_reg (by decide) e | exact add_reg hi e | exact Or.inr (Or.inr (Or.inl e)) |
    exact Or.inr (Or.inr (Or.inr (Or.inl e))) | exact Or.inr (Or.inr (Or.inr (Or.inr e)))

end LinearQuerySynthesis.IBC.D11G.GLM
