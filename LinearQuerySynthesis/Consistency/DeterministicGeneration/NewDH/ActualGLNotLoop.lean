import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.ActualGLNotStep
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GLM
open Exec Gen SLC Refined Refined.YGen RandomSubcubic

private theorem range_end (k u : ℕ) :
    List.range' k u ++ [k+u] = List.range' k (u+1) := by
  induction u generalizing k with
  | zero => simp
  | succ u ih =>
    rw [List.range'_succ, List.cons_append, List.range'_succ (s:=k) (n:=u+1)]
    congr 1
    simpa only [Nat.add_assoc, Nat.one_add, Nat.add_comm, Nat.add_left_comm] using ih (k+1)

set_option maxHeartbeats 1400000 in
theorem neg_loop {Y : GLay} {G : GPar} (H : GHyp Y G) {c₀ ns : List ℕ} {ls : List (List ℕ)}
    {n j d k : ℕ} {gs : List Gt} {xs : List ℕ} {s : St} (inv : GInv Y G c₀ ns ls k gs s)
    (hc : c₀.length=Y.L0) (hn : ns.length=n) (hj : ls.length=j) (hnd : n≤Y.D) (hjd : j≤Y.D) (hdd : d≤Y.D)
    (hxs : LStore s (Y.XA d) 0 xs) (hlen : s.reg (Y.S d 11)=xs.length) (hzero : s.reg (Y.OL d)=0)
    (hval : ∀ x ∈ xs, x<2^G.Z) (hk : k+gs.length+xs.length<2^G.Z) :
    let P := forM (Y.S d 11) (Y.S d 15) (negBody Y d)
    let t := (P.run s).val
    GInv Y G c₀ ns ls k (gs++xs.map Gt.not) t ∧ LStore t (Y.OA d) 0 (List.range' (k+gs.length) xs.length) ∧
      t.reg (Y.OL d)=xs.length ∧ GFr Y n j d s t ∧
      (P.run s).cost≤6*cB G.Z + xs.length*(37*cB G.Z) := by
  let rs := fun r => r=Y.RK ∨ negScratch Y d r
  let as' := negArr Y d
  let I : ℕ → St → Prop := fun u t =>
    Only rs as' s t ∧ GInv Y G c₀ ns ls k (gs++(xs.take u).map Gt.not) t ∧
      LStore t (Y.OA d) 0 (List.range' (k+gs.length) u) ∧ t.reg (Y.OL d)=u
  have scr (t : St) (v : ℤ) :
      Only (negScratch Y d) (·=Y.OA d) t (t.setReg (Y.S d 15) v) :=
    (Only.setReg t _ _).mono (fun _ hr => Or.inr (Or.inr (Or.inl hr))) (fun _ h=>h.elim)
  have reg (t : St) (v : ℤ) : Only rs as' t (t.setReg (Y.S d 15) v) :=
    (scr t v).mono (fun _ x => Or.inr x) (fun _ x=>Or.inl x)
  have ctl : Y.OL d ≠ Y.S d 15 := by simp only [GLay.OL,GLay.S]; omega
  have h₀ : I 0 (s.setReg (Y.S d 15) 0) := by
    refine ⟨reg s 0, ?_, ?_, (sR_ne _ _ ctl).trans hzero⟩
    · simpa using neg_scratch H inv hc hn hj hnd hjd hdd (scr s 0)
    · intro i hi; simp at hi
  have step : ∀ u < xs.length, ∀ t, I u t → t.reg (Y.S d 15)=u →
      I (u+1) (((negBody Y d).run t).val.setReg (Y.S d 15) ((u+1:ℕ):ℤ)) ∧
      ((negBody Y d).run t).val.reg (Y.S d 15)=u ∧ ((negBody Y d).run t).cost≤32*cB G.Z := by
    intro u hu t ⟨fi,iv,os,ol⟩ cnt
    let pref := gs++(xs.take u).map Gt.not
    have lp : pref.length=gs.length+u := by simp [pref,Nat.min_eq_left hu.le]
    have ha : t.arr (Y.XA d) u = xs[u] := by
      rw [fi.2.1 _ (by simp only [as',negArr,GLay.XA,GLay.OA,GLay.GA]; omega)]
      simpa only [Nat.zero_add] using hxs u hu
    obtain ⟨i₂,os₂,ol₂,cnt₂,fr₂,tc⟩ := neg_step H (gs:=pref) iv hc hn hj hnd hjd hdd cnt ha os
      (by simpa using ol) (hval _ (List.getElem_mem hu)) (by omega) (by simp; omega) (by rw [lp]; omega)
    let t₂ := ((negBody Y d).run t).val
    have hn' := neg_scratch H i₂ hc hn hj hnd hjd hdd (scr t₂ (u+1 : ℕ))
    have gates : pref++[Gt.not xs[u]] = gs++(xs.take (u+1)).map Gt.not := by
      rw [← List.take_concat_get' xs u hu,List.map_append,List.append_assoc]; rfl
    have wires : List.range' (k+gs.length) u ++ [k+pref.length] = List.range' (k+gs.length) (u+1) := by
      rw [lp,←Nat.add_assoc,range_end]
    refine ⟨⟨?_, gates ▸ hn', ?_, ?_⟩,cnt₂,tc⟩
    · exact ((fi.trans fr₂).trans (reg t₂ (u+1 : ℕ))).mono
        (fun _ h=>h.elim (fun h=>h.elim id id) id) (fun _ h=>h.elim (fun h=>h.elim id id) id)
    · rw [wires] at os₂
      exact fun i hi=>os₂ i hi
    · rw [sR_ne _ _ ctl]; simpa using ol₂
  obtain ⟨out,_,cost⟩ := forM_spec (Z:=G.Z) (rc:=Y.S d 11) (ru:=Y.S d 15) (body:=negBody Y d)
    I (fun _=>32*cB G.Z) (lt_Z_of_BB H (S_lt_BB hdd (by decide)).le)
    (lt_Z_of_BB H (S_lt_BB hdd (by decide)).le) (by simp [GLay.S]) hlen (by omega) h₀ step
  obtain ⟨fr,iv,store,len⟩ := out
  refine ⟨by simpa using iv,store,len,fr.gfr (fun _=>neg_keptR hnd hjd hdd) (fun _=>neg_keptA hjd hdd),?_⟩
  rw [Finset.sum_const,Finset.card_range,smul_eq_mul] at cost
  simpa only [show 32*cB G.Z + 5*cB G.Z=37*cB G.Z by omega] using cost

end LinearQuerySynthesis.IBC.D11G.GLM
