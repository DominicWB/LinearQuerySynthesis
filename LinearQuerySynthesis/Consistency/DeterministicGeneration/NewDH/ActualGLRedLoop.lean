import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLAddRow
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLFoldRun
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedGate
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedIter
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLRedStep
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

set_option maxHeartbeats 1400000 in
theorem red_loop {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {d k a : ℕ} {gs : List Gt} {l : List ℕ} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length≤Y.D) (hj : ls.length≤Y.D) (hd : d≤Y.D)
    (o : GlR) (xs : LStore s (Y.XA d) 0 (a::l)) (m : s.reg (Y.S d 14)=l.length) (start : s.reg (Y.WR d)=a)
    (fit : l.length+1<2^G.Z) (val : ∀ x ∈ a::l, x<2^G.Z)
    (hk : k+gs.length+((l.foldlM (reduceOp o) a).run (k+gs.length)).1.length < 2^G.Z) :
    let P := forM (Y.S d 14) (Y.S d 15) (redBody Y d o)
    let t := (P.run s).val
    let out := (l.foldlM (reduceOp o) a).run (k+gs.length)
    GInv Y G c₀ ns ls k (gs++out.1) t ∧ t.reg (Y.WR d)=(out.2:ℤ) ∧ out.2<2^G.Z ∧
    GFr Y ns.length ls.length d s t ∧ (P.run s).cost ≤ 6*cB G.Z+l.length*(73*cB G.Z) := by
  let R := fun r=>r=Y.RK ∨ redReg Y d r
  let A := gateArr Y
  let pre := foldPrefix (reduceOp o) a l (k+gs.length)
  let I : ℕ→St→Prop := fun u t=>Only R A s t ∧ GInv Y G c₀ ns ls k (gs++(pre u).1) t ∧
    t.reg (Y.WR d)=(pre u).2 ∧ (pre u).2<2^G.Z
  have sc (t : St) (v : ℤ) : Only (redReg Y d) (fun _=>False) t (t.setReg (Y.S d 15) v) :=
    (Only.setReg ..).mono (fun _ e=>Or.inr ⟨15,by decide,e⟩) (fun _ e=>e)
  have ctl : Y.WR d ≠ Y.S d 15 := by simp only [GLay.WR,GLay.S]; omega
  have h₀ : I 0 (s.setReg (Y.S d 15) 0) := by
    dsimp only [I,pre]; rw [foldPrefix_zero,List.append_nil]
    exact ⟨(sc _ _).mono (fun _ h=>Or.inr h) (fun _ h=>h.elim),
      red_inv H inv hc rfl rfl hn hj hd (sc _ _),(sR_ne _ _ ctl).trans start,val a (by simp)⟩
  have step : ∀ u < l.length, ∀ t, I u t → t.reg (Y.S d 15)=u →
      I (u+1) (((redBody Y d o).run t).val.setReg (Y.S d 15) ((u+1:ℕ):ℤ)) ∧
      ((redBody Y d o).run t).val.reg (Y.S d 15)=u ∧ ((redBody Y d o).run t).cost≤68*cB G.Z := by
    intro u hu t ⟨fr,iv,wr,az⟩ cnt
    let cur := pre u
    let next := (reduceOp o cur.2 l[u]).run (k+(gs++cur.1).length)
    have suc : pre (u+1) = (cur.1++next.1,next.2) := by
      simpa only [pre,cur,next,List.length_append,Nat.add_assoc] using
        foldPrefix_succ (reduceOp o) a l (k+gs.length) u hu
    have bound := foldPrefix_le (reduceOp o) a l (k+gs.length) (u+1)
    change (pre (u+1)).1.length ≤ _ at bound
    rw [suc,List.length_append] at bound
    have v := xs (u+1) (by simp; omega)
    have elt : t.arr (Y.XA d) (u+1)=l[u] := by
      rw [fr.2.1 _ (by simp only [A,gateArr,GLay.XA,GLay.GA]; omega)]
      simpa only [Nat.zero_add,List.getElem_cons_succ] using v
    have nk : k+(gs++cur.1).length+next.1.length<2^G.Z := by rw [List.length_append]; omega
    obtain ⟨iv₂,wr₂,zb,cnt₂,f₂,tc⟩ := red_iter H iv hc hn hj hd o cnt (by omega) wr elt az
      (val l[u] (List.mem_cons_of_mem _ (List.getElem_mem hu))) nk
    let t₂ := ((redBody Y d o).run t).val
    change GInv Y G c₀ ns ls k ((gs++cur.1)++next.1) t₂ at iv₂
    change t₂.reg (Y.WR d)=next.2 at wr₂
    have iv₃ := red_inv H iv₂ hc rfl rfl hn hj hd (sc t₂ ((u+1:ℕ):ℤ))
    have f₃ := (sc t₂ ((u+1:ℕ):ℤ)).mono (R':=R) (A':=A) (fun _ h=>Or.inr h) (fun _ h=>h.elim)
    refine ⟨?_,cnt₂,tc⟩
    dsimp only [I]; rw [suc]
    exact ⟨((fr.trans f₂).trans f₃).mono (fun _ h=>h.elim (fun v=>v.elim id id) id)
      (fun _ h=>h.elim (fun v=>v.elim id id) id),by simpa only [List.append_assoc] using iv₃,
      (sR_ne _ _ ctl).trans wr₂,zb⟩
  obtain ⟨final,_,cost⟩ := forM_spec (Z:=G.Z) (rc:=Y.S d 14) (ru:=Y.S d 15) (body:=redBody Y d o)
    I (fun _=>68*cB G.Z) (lt_Z_of_BB H (S_lt_BB hd (by decide)).le)
    (lt_Z_of_BB H (S_lt_BB hd (by decide)).le) (by simp [GLay.S]) m (by omega) h₀ step
  obtain ⟨fr,iv,wr,az⟩ := final
  change GInv _ _ _ _ _ _ (gs++(pre l.length).1) _ at iv
  dsimp only [pre] at iv wr az
  rw [foldPrefix_end] at iv wr az
  refine ⟨iv,wr,az,fr.gfr (fun _=>red_kept hn hj hd) ?_,?_⟩
  · intro a h hA; simp only [A,KeptA,gateArr,GLay.LA,GLay.OA,GLay.XA,GLay.YA,GLay.GA] at *; omega
  · rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at cost
    simpa only [show 68*cB G.Z+5*cB G.Z=73*cB G.Z by omega] using cost

end LinearQuerySynthesis.IBC.D11G.GLM
