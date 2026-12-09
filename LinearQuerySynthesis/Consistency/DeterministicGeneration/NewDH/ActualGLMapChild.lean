import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapRun
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

theorem map_call_fit (b : ℕ→YC.Bld ℕ) (k M Z u : ℕ) (hu : u<M)
    (hk : k+(mapPrefix b k M).1.length < 2^Z) :
    k+(mapPrefix b k u).1.length+((b u).run (k+(mapPrefix b k u).1.length)).1.length < 2^Z := by
  have h := mapPrefix_mono b k (u:=u+1) (M:=M) hu
  rw [mapPrefix_succ,List.length_append] at h
  omega

theorem map_child_frame {Y : GLay} {n j d a : ℕ} {s t : St} (fr : GFr Y a j (d+1) s t) (hna : n<a) :
    t.arr (Y.OA d)=s.arr (Y.OA d) ∧ t.reg (Y.OL d)=s.reg (Y.OL d) ∧ t.reg (Y.ns n)=s.reg (Y.ns n) ∧
    t.reg (Y.S d 9)=s.reg (Y.S d 9) ∧ GFr Y n j d s t := by
  refine ⟨fr.2.1 _ (Or.inr (Or.inr (Or.inl ?_))),fr.1 _ (Or.inr (Or.inr (Or.inr (Or.inl ?_)))),
    fr.1 _ (Or.inr (Or.inl ?_)),fr.1 _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))),fr.mono hna.le le_rfl (by omega)⟩
  · simp only [GLay.OA]; omega
  · simp only [GLay.OL]; omega
  · simp only [GLay.ns]; omega
  · simp only [GLay.S]; omega

theorem map_count_call {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d+1≤Y.D)
    (m : NE) (ok : G.okN m ns) :
    let P := Y.callN n m (Y.ns 0) (Y.S d 8)
    let t := (P.run s).val
    GInv Y G c₀ ns ls k gs t ∧ t.reg (Y.S d 8)=m.eval G.E ns ∧ m.eval G.E ns<2^G.Z ∧
    GFr Y n j d s t ∧ (P.run s).cost ≤ G.cN m +4*cB G.Z := by
  obtain ⟨v,z,f,c⟩ := callN_spec H (r:=Y.S d 8) hn (by simp only [GLay.ns,GLay.BB]; omega)
    ok iv.env iv.nsC (S_lt_BB (by omega) (by decide))
  have fr := f.mono (R':=mapR Y n d) (A':=fun a=>a=Y.OA d)
    (fun r h=>by unfold mapR; rcases h with e|b; exact Or.inr (Or.inr (Or.inr (Or.inl e))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr b)))))
    (fun _ h=>h.elim)
  exact ⟨map_inv H iv hc hn hj hnd hjd (by omega) fr,v,z,map_gfr hnd hjd (by omega) fr,c⟩

end LinearQuerySynthesis.IBC.D11G.GLM
