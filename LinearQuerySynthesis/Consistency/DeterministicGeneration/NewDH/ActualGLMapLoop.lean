import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapFrame
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLMapRun
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 2000000 in
theorem map_loop {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k M : ℕ} {gs : List Gt} {s : St} (iv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n+1≤Y.D) (hjd : j≤Y.D) (hdd : d+1≤Y.D)
    (b : ℕ→YC.Bld ℕ) (C : ℕ→ℕ→ℕ) (extra : ℕ→ℤ→Prop) (start : extra 0 (s.reg (Y.S d 9)))
    (p : Prog) (m : s.reg (Y.S d 8)=M) (z : M<2^G.Z) (ol : s.reg (Y.OL d)=0)
    (body : ∀ u<M, ∀ t, let pre := mapPrefix b (k+gs.length) u
      let cell := (b u).run (k+(gs++pre.1).length)
      let t' := (p.run t).val
      GInv Y G c₀ ns ls k (gs++pre.1) t → t.reg (Y.ns n)=u → extra u (t.reg (Y.S d 9)) →
      GInv Y G c₀ ns ls k ((gs++pre.1)++cell.1) t' ∧ t'.reg (Y.WR (d+1))=cell.2 ∧ cell.2<2^G.Z ∧
        t'.arr (Y.OA d)=t.arr (Y.OA d) ∧ t'.reg (Y.OL d)=t.reg (Y.OL d) ∧ t'.reg (Y.ns n)=u ∧
        extra (u+1) (t'.reg (Y.S d 9)) ∧ GFr Y n j d t t' ∧ (p.run t).cost≤C u (k+(gs++pre.1).length)) :
    let P := forM (Y.S d 8) (Y.ns n) (.seq p (Y.appendP d))
    let t := (P.run s).val
    let out := mapPrefix b (k+gs.length) M
    GInv Y G c₀ ns ls k (gs++out.1) t ∧ GRes Y d .l out.2 t ∧ RB G.Z .l out.2 ∧ GFr Y n j d s t ∧
    (P.run s).cost ≤ 6*cB G.Z + ∑ u ∈ Finset.range M, (C u (k+gs.length+(mapPrefix b (k+gs.length) u).1.length)+13*cB G.Z) := by
  let pre := mapPrefix b (k+gs.length)
  let I : ℕ→St→Prop := fun u t=>GInv Y G c₀ ns ls k (gs++(pre u).1) t ∧
    LStore t (Y.OA d) 0 (pre u).2 ∧ t.reg (Y.OL d)=u ∧ (∀ x∈(pre u).2, x<2^G.Z) ∧
    extra u (t.reg (Y.S d 9)) ∧ GFr Y n j d s t
  have ctl : Y.OL d≠Y.ns n := by simp only [GLay.OL,GLay.ns]; omega
  have cs : Y.S d 9≠Y.ns n := by simp only [GLay.S,GLay.ns]; omega
  have cfr := map_counter Y n d s 0
  have h₀ : I 0 (s.setReg (Y.ns n) 0) := by
    dsimp only [I,pre]; rw [mapPrefix_zero,List.append_nil]; dsimp only
    exact ⟨map_inv H iv hc hn hj hnd hjd (by omega) cfr, (fun i hi=>by simp at hi), (sR_ne _ _ ctl).trans ol,
      by simp, by rw [sR_ne _ _ cs]; exact start,map_gfr hnd hjd (by omega) cfr⟩
  let D := fun u=>C u (k+gs.length+(pre u).1.length)+8*cB G.Z
  have step : ∀ u<M, ∀ t, I u t → t.reg (Y.ns n)=u →
      I (u+1) (((Prog.seq p (Y.appendP d)).run t).val.setReg (Y.ns n) ((u+1:ℕ):ℤ)) ∧
      ((Prog.seq p (Y.appendP d)).run t).val.reg (Y.ns n)=u ∧ ((Prog.seq p (Y.appendP d)).run t).cost≤D u := by
    intro u hu t ⟨inv,store,len,elems,ex,fr⟩ cnt
    let t' := (p.run t).val
    let t'' := ((Y.appendP d).run t').val
    let cell := (b u).run (k+gs.length+(pre u).1.length)
    have stepK : k+(gs++(pre u).1).length=k+gs.length+(pre u).1.length := by simp [Nat.add_assoc]
    have lenu : (pre u).2.length=u := mapPrefix_length b _ u
    obtain ⟨inv',word,z',keepA,keepL,cnt',ex',fr',tc⟩ := body u hu t inv cnt ex
    change GInv Y G c₀ ns ls k ((gs++(pre u).1)++((b u).run (k+(gs++(pre u).1).length)).1) t' at inv'
    rw [stepK] at inv' word z' tc
    have os' : LStore t' (Y.OA d) 0 (pre u).2 := fun i hi=>by rw [show t'.arr _=_ from keepA]; exact store i hi
    obtain ⟨iv₂,st₂,le₂,co₂,ex₂,fr₂,tc₂⟩ := map_append H inv' hc hn hj hnd hjd hdd os'
      (by rw [lenu]; exact keepL.trans len) cnt' word z' (by rw [lenu]; omega)
    have last := map_counter Y n d t'' ((u+1:ℕ):ℤ)
    have iv₃ := map_inv H iv₂ hc hn hj hnd hjd (by omega) last
    change GInv Y G c₀ ns ls k ((gs++(pre u).1)++cell.1) (t''.setReg (Y.ns n) ((u+1:ℕ):ℤ)) at iv₃
    change t''.reg (Y.OL d)=((pre u).2.length+1:ℕ) at le₂
    have succ : pre (u+1) = ((pre u).1++cell.1,(pre u).2++[cell.2]) := mapPrefix_succ b _ u
    refine ⟨?_,co₂,?_⟩
    · change I (u+1) (t''.setReg (Y.ns n) ((u+1:ℕ):ℤ))
      dsimp only [I]; rw [succ]; dsimp only
      refine ⟨by simpa only [List.append_assoc] using iv₃, (fun i hi=>st₂ i hi), ?_, ?_, ?_, ?_⟩
      · rw [sR_ne _ _ ctl]; simpa only [lenu] using le₂
      · intro x hx; rcases List.mem_append.mp hx with h|h
        · exact elems x h
        · exact List.mem_singleton.mp h ▸ z'
      · rw [sR_ne _ _ cs,show t''.reg (Y.S d 9)=t'.reg (Y.S d 9) from ex₂]; exact ex'
      · exact ((fr.trans fr').trans fr₂).trans (map_gfr hnd hjd (by omega) last)
    · change (p.run t).cost+((Y.appendP d).run t').cost ≤ _
      exact Nat.add_le_add tc tc₂
  obtain ⟨res,_,tc⟩ := forM_spec (Z:=G.Z) (rc:=Y.S d 8) (ru:=Y.ns n) (body:=.seq p (Y.appendP d))
    I D (lt_Z_of_BB H (S_lt_BB (by omega) (by decide)).le) (lt_Z_of_BB H (ns_lt_BB (by omega)).le)
    (by simp only [GLay.S,GLay.ns]; omega) m z h₀ step
  obtain ⟨inv,store,len,ev,_,fr⟩ := res
  refine ⟨inv,⟨?_,store⟩,⟨?_,ev⟩,fr,?_⟩
  · rw [mapPrefix_length]; exact len
  · rw [mapPrefix_length]; exact z
  · apply tc.trans; apply Nat.add_le_add_left; apply Finset.sum_le_sum; intro u _
    dsimp only [D,pre]; omega

end LinearQuerySynthesis.IBC.D11G.GLM
