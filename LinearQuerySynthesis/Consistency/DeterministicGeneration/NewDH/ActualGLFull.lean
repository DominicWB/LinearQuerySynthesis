import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMLen
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAppend
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

private theorem full_keep {Y : GLay} {n j d r Lr : ℕ} (hn : n+1 ≤ Y.D) (hj : j ≤ Y.D) (hd : d ≤ Y.D)
    (hL : Lr = Y.OL d ∨ Lr = Y.LL j ∨ Lr = Y.S d 11 ∨ Lr = Y.S d 12)
    (hr : KeptR Y n j 0 r) : ¬WM Y n d Lr (Y.S d 13) r := by
  simp only [KeptR, WM, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at *
  omega

private theorem wl_wm {Y : GLay} {n d Lr r : ℕ} (h : WL Y n d (Y.S d 13) r) :
    WM Y n d Lr (Y.S d 13) r := by unfold WL WB at h; unfold WM; tauto

theorem fullP_of_mat {Y : GLay} {G : GPar} (H : GHyp Y G) {n j d A Lr : ℕ} {w : GlW}
    (hmat : MatOk Y G n j d A Lr (Y.S d 13) w) {c₀ ns : List ℕ} {ls : List (List ℕ)} {s : St}
    (hn : ns.length=n) (hj : ls.length=j) (hnD : n+1 ≤ Y.D) (hjD : j≤Y.D) (hdD : d≤Y.D)
    (h0 : c₀.length=Y.L0) (hL : Lr=Y.OL d ∨ Lr=Y.LL j ∨ Lr=Y.S d 11 ∨ Lr=Y.S d 12)
    (hA : A=Y.OA d ∨ A=Y.XA d ∨ A=Y.YA d ∨ A=Y.LA j) (hc : GCtx Y G c₀ ns ls s)
    (hok : wOk G c₀ ns w) (hsz : w.sz≤Y.D) (hv : VB G.Z ns ls) (hf : (w.eval G.E c₀ ns ls).length < 2 ^ G.Z) :
    let xs := w.eval G.E c₀ ns ls
    let s' := ((Y.fullP n j d w A Lr).run s).val
    LStore s' A 0 xs ∧ s'.reg Lr = xs.length ∧ Only (WM Y n d Lr (Y.S d 13)) (·=A) s s' ∧
    ((Y.fullP n j d w A Lr).run s).cost ≤ wmcF G c₀ ns ls w := by
  let q := Y.S d 13
  let xs := w.eval G.E c₀ ns ls
  let s₁ := ((mvi q 0).run s).val
  let s₂ := ((Y.lenW n j d w q).run s₁).val
  let s₃ := ((mvi Lr 0).run s₂).val
  have wq : WM Y n d Lr q q := Or.inr (Or.inl rfl)
  have wl : WM Y n d Lr q Lr := Or.inl rfl
  have h1 : Only (WM Y n d Lr q) (fun _ => False) s s₁ :=
    (Only.setReg s q 0).mono (fun r hr => hr ▸ wq) (fun _ h => h)
  have ctx' {u : St} (hu : Only (WM Y n d Lr q) (fun _ => False) s u) : GCtx Y G c₀ ns ls u :=
    hc.of_only hu H.ga h0 (fun r hr => full_keep hnD hjD hdD hL (by simpa only [hn,hj] using hr)) (fun _ _ h => h)
  obtain ⟨cnt, fr, tl⟩ := lenW_spec H hn hj hnD hjD hdD h0 (r:=q) ⟨13,by decide,by decide,rfl⟩
    w s₁ 0 (ctx' h1) hok hsz (sR_self ..) (by simpa using hf)
  have fr' : Only (WM Y n d Lr q) (fun _ => False) s₁ s₂ := fr.mono (fun r h => wl_wm h) (fun _ h => h)
  have h2 : Only (WM Y n d Lr q) (fun _ => False) s s₂ :=
    (h1.trans fr').mono (fun _ h => h.elim id id) (fun _ h => h.elim id id)
  have h3 : Only (WM Y n d Lr q) (fun _ => False) s s₃ :=
    (h2.trans (Only.setReg s₂ Lr 0)).mono (fun _ h => h.elim id (fun e => e ▸ wl)) (fun _ h => h.elim id id)
  have ne : q ≠ Lr := by dsimp [q]; simp only [GLay.S, GLay.LL, GLay.OL] at *; omega
  have hq : s₃.reg q = xs.length := by change (s₂.setReg Lr 0).reg q = _; rw [sR_ne _ _ ne]; simpa [s₂,xs] using cnt
  obtain ⟨store,len,_,frame,tm⟩ := hmat c₀ ns ls s₃ xs.length [] hn hj hnD hjD hdD h0 hL (Or.inl rfl) hA
    (ctx' h3) hok hsz hv hq hf (sR_self ..) (by intro i hi; simp at hi) (by simpa [xs] using hf)
  have hqZ := lt_Z_of_BB H (S_lt_BB (Y:=Y) (i:=13) hdD (by decide)).le
  have hlZ : Lr < 2^G.Z := lt_Z_of_BB H (by
    rcases hL with e|e|e|e <;> rw [e]
    · exact (OL_lt_BB hdD).le
    · exact (LL_lt_BB hjD).le
    · exact (S_lt_BB hdD (by decide)).le
    · exact (S_lt_BB hdD (by decide)).le)
  have c₁ := mvi_cost_le (Z:=G.Z) (s:=s) (d:=q) (k:=0) hqZ (by simp)
  have c₃ := mvi_cost_le (Z:=G.Z) (s:=s₂) (d:=Lr) (k:=0) hlZ (by simp)
  have heq : ((Y.fullP n j d w A Lr).run s).val = ((Y.matP n j d A Lr (Y.S d 13) w).run s₃).val := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [heq]; simpa only [xs, List.take_length, List.nil_append] using store
  · rw [heq]; simpa only [xs, List.length_nil, Nat.zero_add, min_self] using len
  · exact (h3.trans frame).mono (fun _ h => h.elim id id) (fun _ h => h.elim False.elim id)
  · change ((mvi q 0).run s).cost + (((Y.lenW n j d w q).run s₁).cost +
      (((mvi Lr 0).run s₂).cost + ((Y.matP n j d A Lr q w).run s₃).cost)) ≤ _
    change _ ≤ wmcL G ns w + wmcP G c₀ ns ls w xs.length + 8*cB G.Z
    change ((Y.matP n j d A Lr q w).run s₃).cost ≤ wmcP G c₀ ns ls w xs.length at tm
    omega

end LinearQuerySynthesis.IBC.D11G.GLM
