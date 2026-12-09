import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# List values on the machine

* `pushLoop`: the counted loop that computes one element per iteration and appends it to an array (the
  shape of `matP` on `var`, `rng`, `rng'`, `rep`, and of `copyP`);
* `copyP_spec`: a list copied from one array to another.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem pushA_run (A Lr x : ℕ) (t : St) (a : ℕ) (hL : t.reg Lr = (a : ℤ)) :
    ((pushA A Lr x).run t).val = (t.setArr A a (t.reg x)).setReg Lr ((a : ℤ) + 1) := by
  simp only [pushA, run_seq_val, wrA_run, opi_run, hL, Int.toNat_natCast]
  simp [St.setArr, St.setReg, hL, Op.app]

theorem pushA_cost {Z A Lr x a : ℕ} {t : St} (hA : A < 2 ^ Z) (hLr : Lr < 2 ^ Z) (hx : x < 2 ^ Z)
    (hL : t.reg Lr = (a : ℤ)) (ha : a + 1 < 2 ^ Z) (hv : (t.reg x).natAbs < 2 ^ Z) :
    ((pushA A Lr x).run t).cost ≤ 8 * cB Z := by
  have c1 : ((wrA A Lr x).run t).cost ≤ 4 * cB Z :=
    wrA_cost_le hA hLr hx (by rw [hL]; simp; omega) hv
  have e1 : ((wrA A Lr x).run t).val.reg Lr = (a : ℤ) := by rw [wrA_run]; exact hL
  have c2 : ((opi .add Lr Lr 1).run ((wrA A Lr x).run t).val).cost ≤ 4 * cB Z :=
    opi_cost_le hLr hLr (by simp only [Int.natAbs_one]; omega) (by rw [e1]; simp; omega)
      (by rw [e1]; simp only [Op.app]; rw [show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega)
  have : ((pushA A Lr x).run t).cost = ((wrA A Lr x).run t).cost + ((opi .add Lr Lr 1).run ((wrA A Lr x).run t).val).cost :=
    rfl
  omega

/-- **The append loop**: `forM rc ru (body; pushA A Lr x)`, the body leaving `f u` in `x` at iteration `u`. -/
theorem pushLoop (H : GHyp Y G) {rc ru x A Lr : ℕ} {body : Prog} {Rb : ℕ → Prop} (f : ℕ → ℕ) (cb : ℕ)
    {s : St} {cnt : ℕ} {acc : List ℕ}
    (hrc : rc ≤ Y.BB) (hru : ru ≤ Y.BB) (hx : x ≤ Y.BB) (hLr : Lr ≤ Y.BB) (hA : A ≤ Y.AA)
    (hcr : rc ≠ ru) (hLru : Lr ≠ ru) (hxL : x ≠ Lr) (hxu : x ≠ ru) (hRL : ¬ Rb Lr) (hRu : ¬ Rb ru)
    (hcnt : s.reg rc = cnt) (hcntZ : acc.length + cnt < 2 ^ G.Z) (hLs : s.reg Lr = acc.length)
    (hacc : LStore s A 0 acc) (hf : ∀ u < cnt, f u < 2 ^ G.Z)
    (hbody : ∀ u < cnt, ∀ t, Only (fun r => r = Lr ∨ r = ru ∨ r = x ∨ Rb r) (· = A) s t → t.reg ru = u →
      (body.run t).val.reg x = f u ∧ Only (fun r => r = x ∨ Rb r) (fun _ => False) t (body.run t).val ∧
        (body.run t).cost ≤ cb) :
    LStore ((forM rc ru (.seq body (pushA A Lr x))).run s).val A 0 (acc ++ (List.range cnt).map f) ∧
      ((forM rc ru (.seq body (pushA A Lr x))).run s).val.reg Lr = (acc.length + cnt : ℕ) ∧
      ((forM rc ru (.seq body (pushA A Lr x))).run s).val.reg ru = cnt ∧
      Only (fun r => r = Lr ∨ r = ru ∨ r = x ∨ Rb r) (· = A) s ((forM rc ru (.seq body (pushA A Lr x))).run s).val ∧
      ((forM rc ru (.seq body (pushA A Lr x))).run s).cost ≤ 6 * cB G.Z + cnt * (cb + 13 * cB G.Z) := by
  have hfit := H.fit
  let I : ℕ → St → Prop := fun u t => Only (fun r => r = Lr ∨ r = ru ∨ r = x ∨ Rb r) (· = A) s t ∧
    LStore t A 0 (acc ++ (List.range u).map f) ∧ t.reg Lr = (acc.length + u : ℕ)
  have h0 : I 0 (s.setReg ru 0) := ⟨(Only.setReg s ru 0).mono (fun r h => Or.inr (Or.inl h)) (fun _ h => h.elim),
    by intro i hi; simp only [List.range_zero, List.map_nil, List.append_nil, sR_arr] at hi ⊢; exact hacc i hi,
    by rw [sR_ne _ _ hLru, hLs]; simp⟩
  have hstep : ∀ u < cnt, ∀ t, I u t → t.reg ru = u →
      I (u + 1) (((Prog.seq body (pushA A Lr x)).run t).val.setReg ru ((u + 1 : ℕ) : ℤ)) ∧
        ((Prog.seq body (pushA A Lr x)).run t).val.reg ru = u ∧
        ((Prog.seq body (pushA A Lr x)).run t).cost ≤ cb + 8 * cB G.Z := by
    intro u hu t ⟨i1, i2, i3⟩ hru'
    obtain ⟨b1, b2, b3⟩ := hbody u hu t i1 hru'
    have nL : ¬ (Lr = x ∨ Rb Lr) := fun h => h.elim (fun h' => hxL h'.symm) hRL
    have nu : ¬ (ru = x ∨ Rb ru) := fun h => h.elim (fun h' => hxu h'.symm) hRu
    generalize ht1 : (body.run t).val = t1 at b1 b2
    have hL1 : t1.reg Lr = (acc.length + u : ℕ) := by rw [b2.1 _ nL]; exact i3
    have hu1 : t1.reg ru = (u : ℤ) := by rw [b2.1 _ nu]; exact hru'
    have hA1 : t1.arr A = t.arr A := b2.2.1 A (fun h => h)
    have e2 := pushA_run A Lr x t1 (acc.length + u) hL1
    have hrun : ((Prog.seq body (pushA A Lr x)).run t).val =
        (t1.setArr A (acc.length + u) (f u : ℤ)).setReg Lr (((acc.length + u : ℕ) : ℤ) + 1) := by
      rw [← b1, ← e2, ← ht1]; rfl
    have hcost : ((Prog.seq body (pushA A Lr x)).run t).cost = (body.run t).cost + ((pushA A Lr x).run t1).cost := by
      rw [← ht1]; rfl
    have c2 := pushA_cost (Z := G.Z) (A := A) (Lr := Lr) (x := x) (t := t1) (a := acc.length + u)
      (by omega) (lt_Z_of_BB H hLr) (lt_Z_of_BB H hx) hL1 (by omega) (by rw [b1]; simpa using hf u hu)
    rw [hrun, hcost]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, by omega⟩
    · refine ((((i1.trans b2).trans (Only.setArr t1 A (acc.length + u) (f u : ℤ))).trans
        (Only.setReg _ Lr _)).trans (Only.setReg _ ru _)).mono (fun r hr => ?_) (fun B hB => ?_)
      · rcases hr with (((h | h) | h) | h) | h
        · exact h
        · rcases h with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · exact h.elim
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hB with (((h | h) | h) | h) | h <;> first | exact h | exact h.elim
    · have e : acc ++ (List.range (u + 1)).map f = (acc ++ (List.range u).map f) ++ [f u] := by
        simp [List.range_succ]
      rw [e]
      have hs : LStore t1 A 0 (acc ++ (List.range u).map f) := fun i hi => by rw [hA1]; exact i2 i hi
      have h2 := hs.snoc (f u)
      have hl : 0 + (acc ++ (List.range u).map f).length = acc.length + u := by simp
      rw [hl] at h2
      intro i hi; simp only [sR_arr]; exact h2 i hi
    · rw [sR_ne _ _ hLru, sR_self]; push_cast; ring
    · rw [sR_ne _ _ (Ne.symm hLru)]; simp only [St.setArr]; exact hu1
  obtain ⟨r1, r2, r3⟩ := forM_spec (Z := G.Z) (rc := rc) (ru := ru) (body := .seq body (pushA A Lr x)) I
    (fun _ => cb + 8 * cB G.Z) (s := s) (m := cnt) (lt_Z_of_BB H hrc) (lt_Z_of_BB H hru) hcr hcnt (by omega) h0 hstep
  refine ⟨r1.2.1, r1.2.2, r2, r1.1, ?_⟩
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at r3
  have : cnt * (cb + 8 * cB G.Z + 5 * cB G.Z) = cnt * (cb + 13 * cB G.Z) := by ring
  omega

theorem map_getD_range (l : List ℕ) : (List.range l.length).map (fun u => l.getD u 0) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simpa using h1)]

/-- **A list copied** from array `A` (length in `Ar`) to array `B` (length into `Br`). -/
theorem copyP_spec (H : GHyp Y G) {r t A Ar B Br : ℕ} {s : St} {l : List ℕ}
    (hr : r ≤ Y.BB) (ht : t ≤ Y.BB) (hAr : Ar ≤ Y.BB) (hBr : Br ≤ Y.BB) (hA : A ≤ Y.AA) (hB : B ≤ Y.AA)
    (hAB : A ≠ B) (hrt : r ≠ t) (hrAr : r ≠ Ar) (hrBr : r ≠ Br) (htBr : t ≠ Br) (hArBr : Ar ≠ Br)
    (hlen : s.reg Ar = l.length) (hl : LStore s A 0 l) (hlZ : l.length < 2 ^ G.Z) (hel : ∀ x ∈ l, x < 2 ^ G.Z) :
    LStore ((GLay.copyP r t A Ar B Br).run s).val B 0 l ∧ ((GLay.copyP r t A Ar B Br).run s).val.reg Br = l.length ∧
      Only (fun x => x = Br ∨ x = r ∨ x = t) (· = B) s ((GLay.copyP r t A Ar B Br).run s).val ∧
      ((GLay.copyP r t A Ar B Br).run s).cost ≤ 24 * cB G.Z * (l.length + 1) := by
  set s0 := s.setReg Br 0 with hs0
  have c0 : ((mvi Br 0).run s).cost ≤ 4 * cB G.Z := mvi_cost_le (lt_Z_of_BB H hBr) (by simp only [Int.natAbs_zero]; omega)
  have hcnt : s0.reg Ar = l.length := by rw [hs0, sR_ne _ _ hArBr]; exact hlen
  have hL0 : s0.reg Br = (([] : List ℕ).length : ℕ) := by rw [hs0, sR_self]; rfl
  obtain ⟨p1, p2, p3, p4, p5⟩ := pushLoop (Rb := fun _ => False) H (rc := Ar) (ru := r) (x := t) (A := B) (Lr := Br)
    (body := rdA t A r) (fun u => l.getD u 0) (4 * cB G.Z) (s := s0) (cnt := l.length) (acc := [])
    hAr hr ht hBr hB (Ne.symm hrAr) (Ne.symm hrBr) htBr (Ne.symm hrt) id id hcnt (by simpa using hlZ) hL0
    (fun i hi => absurd hi (by simp))
    (fun u hu => by rw [List.getD_eq_getElem _ _ hu]; exact hel _ (List.getElem_mem hu))
    (fun u hu t' ho hru => by
      have hAt : t'.arr A = s.arr A := by rw [ho.2.1 A (fun h => hAB h)]; rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [rdA_run]; simp only [sR_self, hru, Int.toNat_natCast, hAt]
        have := hl u hu; rw [Nat.zero_add] at this; rw [this, List.getD_eq_getElem _ _ hu]
      · rw [rdA_run]; exact (Only.setReg t' t _).mono (fun x h => Or.inl h) (fun _ h => h)
      · have hv : (t'.arr A (t'.reg r).toNat).natAbs < 2 ^ G.Z := by
          rw [hru, Int.toNat_natCast, hAt]; have := hl u hu; rw [Nat.zero_add] at this; rw [this]
          simpa using hel _ (List.getElem_mem hu)
        exact rdA_cost_le (lt_Z_of_BB H ht) (by have := H.fit; omega) (lt_Z_of_BB H hr)
          (by rw [hru]; simp; omega) hv)
  have hrun : ((GLay.copyP r t A Ar B Br).run s).val = ((forM Ar r (.seq (rdA t A r) (pushA B Br t))).run s0).val := rfl
  have hcost : ((GLay.copyP r t A Ar B Br).run s).cost =
      ((mvi Br 0).run s).cost + ((forM Ar r (.seq (rdA t A r) (pushA B Br t))).run s0).cost := rfl
  rw [hrun, hcost]
  simp only [List.nil_append, map_getD_range] at p1
  refine ⟨p1, by simpa using p2, ?_, ?_⟩
  · exact ((Only.setReg s Br 0).trans p4).mono (fun x hx => by simp at hx; omega) (fun _ h => by revert h; simp)
  · have : l.length * (4 * cB G.Z + 13 * cB G.Z) ≤ 24 * cB G.Z * l.length := by nlinarith
    nlinarith

end GLM

end D11G

end IBC

end LinearQuerySynthesis
