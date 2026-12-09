import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMExpr
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMLen
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMMat2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMNodeA
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTest
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

/-- The first `u` elements of a filtered map. -/
def flist (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (c : GlB) (e : GlE) (u : ℕ) : List ℕ :=
  ((List.range u).filter fun v => c.eval E c₀ (ns ++ [v])).map fun v => e.eval E (ns ++ [v]) ls

theorem flist_succ (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (c : GlB) (e : GlE) (u : ℕ) :
    flist E c₀ ns ls c e (u + 1) = flist E c₀ ns ls c e u ++
      (if c.eval E c₀ (ns ++ [u]) then [e.eval E (ns ++ [u]) ls] else []) := by
  simp only [flist, List.range_succ, List.filter_append, List.map_append]
  congr 1
  by_cases h : c.eval E c₀ (ns ++ [u]) = true <;> simp [List.filter, h]

theorem flist_length (E : Env) (c₀ ns : List ℕ) (ls : List (List ℕ)) (c : GlB) (e : GlE) (u : ℕ) :
    (flist E c₀ ns ls c e u).length = GlB.cnt E c₀ ns u c := by
  simp [flist, GlB.cnt]

private theorem wm_bool_count {Y : GLay} {n d Lr Q z : ℕ}
    (h : (WM Y n d Lr Q z ∨ (z = Y.S d 2 ∨ z = Y.S d 3 ∨ z = Y.S d 4 ∨
      (Y.tb Y.L0 ≤ z ∧ z < Y.tb (Y.L0+Y.D)) ∨ Y.BB ≤ z)) ∨ z = Y.ns n) : WM Y n d Lr Q z := by
  rcases h with (w | test) | idx
  · exact w
  · unfold WM; tauto
  · unfold WM; tauto

private theorem wm_bool_store {Y : GLay} {n d Lr Q z : ℕ}
    (h : (((((WM Y n d Lr Q z ∨ (z = Y.S d 2 ∨ z = Y.S d 3 ∨ z = Y.S d 4 ∨
       (Y.tb Y.L0 ≤ z ∧ z < Y.tb (Y.L0+Y.D)) ∨ Y.BB ≤ z)) ∨
       (z = Y.S d 9 ∨ z = Y.S d 0 ∨ z = Y.S d 1 ∨ Y.BB ≤ z)) ∨ False) ∨
       z = Lr) ∨ z = Q) ∨ z = Y.ns n) : WM Y n d Lr Q z := by
  rcases h with (((((w | b) | e) | f) | l) | q) | i
  · exact w
  · exact wm_bool_count (Or.inl (Or.inr b))
  · unfold WM; rcases e with h|h|h|h <;> tauto
  · exact f.elim
  · exact Or.inl l
  · exact Or.inr (Or.inl q)
  · exact wm_bool_count (Or.inr i)

set_option maxHeartbeats 8500000 in
theorem fmap_step (H : GHyp Y G) {n j d A Lr Q : ℕ} (m : NE) (c : GlB) (e : GlE)
    {c₀ ns : List ℕ} {ls : List (List ℕ)} {s1 : St} {q : ℕ} {acc : List ℕ}
    (hn : ns.length = n) (hj : ls.length = j) (hnD : n+1 ≤ Y.D) (hjD : j ≤ Y.D) (hdD : d ≤ Y.D)
    (hc0 : c₀.length = Y.L0) (hLr : Lr = Y.OL d ∨ Lr = Y.LL j ∨ Lr = Y.S d 11 ∨ Lr = Y.S d 12)
    (hQ : Q = Y.S d 13 ∨ Q = Y.S d 14) (hA : A = Y.OA d ∨ A = Y.XA d ∨ A = Y.YA d ∨ A = Y.LA j)
    (hc1 : GCtx Y G c₀ ns ls s1) (hok : wOk G c₀ ns (.fmap m c e))
    (hsz : F1bW1i.szNE m + c.sz + e.sz + 1 ≤ Y.D) (hvb : VB G.Z ns ls)
    (hqZ : q < 2 ^ G.Z) (a2 : m.eval G.E ns < 2 ^ G.Z)
    (hfit : acc.length + min q (flist G.E c₀ ns ls c e (m.eval G.E ns)).length < 2^G.Z) : let M := m.eval G.E ns
    let fl := flist G.E c₀ ns ls c e
    let I : ℕ → St → Prop := fun u t => Only (WM Y n d Lr Q) (· = A) s1 t ∧
      LStore t A 0 (acc ++ (fl u).take q) ∧ t.reg Lr = (acc.length + min q (fl u).length : ℕ) ∧
      t.reg Q = (q - min q (fl u).length : ℕ)
    ∀ u < M, ∀ t, I u t → t.reg (Y.ns n) = u →
      I (u + 1) (((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip)).run t).val.setReg (Y.ns n) ((u + 1 : ℕ) : ℤ)) ∧
      ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip)).run t).val.reg (Y.ns n) = u ∧
      ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
        (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
        .skip)).run t).cost ≤ bmc G c + emc G e + 16 * cB G.Z := by
  intro M fl I
  change acc.length + min q (fl M).length < 2^G.Z at hfit
  change M < 2^G.Z at a2
  have hfit2 := H.fit
  simp only [GLay.OL, GLay.LL, GLay.S, GLay.OA, GLay.XA, GLay.YA, GLay.LA, GLay.AA, GLay.BB] at hLr hQ hA hfit2
  have hflm : ∀ u, u ≤ M → (fl u).length ≤ (fl M).length := fun u hu => by
    dsimp only [fl]; simp only [flist_length]; exact cnt_mono _ _ _ _ hu
  have hS4 : Y.S d 4 < Y.BB := S_lt_BB hdD (by omega)
  have hS9 : Y.S d 9 < Y.BB := S_lt_BB hdD (by omega)
  have hQZ : Q < 2 ^ G.Z := by simp only [GLay.BB] at *; omega
  have hLrZ : Lr < 2 ^ G.Z := by simp only [GLay.BB] at *; omega
  intro u hu t ⟨i1, i2, i3, i4⟩ hu'
  have hct : GCtx Y G c₀ ns ls t := hc1.of_only i1 H.ga hc0
    (fun z hz h => by
      simp only [WM, KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB] at hz h ⊢; omega)
    (fun B hB h => by subst h; simp only [KeptA, GLay.LA, GLay.OA, GLay.XA, GLay.YA] at hB; omega)
  have hct' : GCtx Y G c₀ (ns ++ [u]) ls t := ⟨hct.env, hct.c0, ctxAt_append hct.nsC (fun i hi => by
    simp only [List.length_singleton] at hi
    have : i = 0 := by omega
    subst this
    rw [show Y.ns 0 + ns.length + 0 = Y.ns n by simp only [GLay.ns]; omega, hu']; rfl), hct.lsC⟩
  have hvb' : VB G.Z (ns ++ [u]) ls := hvb.push_ns (by omega)
  obtain ⟨b1, b2, b3⟩ := codeB_spec H (n := n + 1) (d := d) (c₀ := c₀) (ns := ns ++ [u]) (ls := ls)
    (by simp [hn]) (by omega) (by omega) hdD hc0 c t hct' (by omega) (hok.2 u hu).1
  have hct1 : GCtx Y G c₀ (ns ++ [u]) ls ((Y.codeB (n + 1) d c (Y.S d 4)).run t).val := hct'.of_only b2 H.ga hc0
    (fun z hz h => by
      simp only [KeptR, GLay.ns, GLay.LL, GLay.OL, GLay.WR, GLay.tb, GLay.S, GLay.BB, List.length_append,
        List.length_singleton] at hz h; omega)
    (fun _ _ h => h)
  generalize ht1 : ((Y.codeB (n + 1) d c (Y.S d 4)).run t).val = t1 at b1 b2 hct1
  have hL1' : t1.reg Lr = (acc.length + min q (fl u).length : ℕ) := by
    rw [b2.1 _ (by simp only [GLay.S, GLay.tb, GLay.BB] at *; omega)]; exact i3
  have hQ1' : t1.reg Q = (q - min q (fl u).length : ℕ) := by
    rw [b2.1 _ (by simp only [GLay.S, GLay.tb, GLay.BB] at *; omega)]; exact i4
  have hA1' : t1.arr A = t.arr A := b2.2.1 A (fun h => h)
  have hn1 : t1.reg (Y.ns n) = u := by rw [b2.1 _ (by simp only [GLay.S, GLay.tb, GLay.ns, GLay.BB]; omega)]; exact hu'
  have hfs : fl (u+1) = fl u ++ (if c.eval G.E c₀ (ns ++ [u]) then [e.eval G.E (ns ++ [u]) ls] else []) :=
    flist_succ G.E c₀ ns ls c e u
  have hlen1 : (fl (u + 1)).length ≤ (fl M).length := hflm (u + 1) (by omega)
  obtain ⟨t1a, t1b⟩ := ite_reg (Z := G.Z) (P := .ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9))
      (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip) (Q := .skip) (s := t1) (lt_Z_of_BB H hS4.le)
    (by rw [b1]; have := one_le_two_pow_Z H; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
  have hrunB : ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
      (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
      .skip)).run t).val = ((Prog.ite (.reg (Y.S d 4))
      (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
      .skip).run t1).val := by rw [← ht1]; rfl
  have hcostB : ((Prog.seq (Y.codeB (n + 1) d c (Y.S d 4)) (.ite (.reg (Y.S d 4))
      (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
      .skip)).run t).cost = ((Y.codeB (n + 1) d c (Y.S d 4)).run t).cost + ((Prog.ite (.reg (Y.S d 4))
      (.ite (.reg Q) (.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) .skip)
      .skip).run t1).cost := by rw [← ht1]; rfl
  rw [hrunB, hcostB]
  -- the state stays `t1` (no element appended)
  have keep : (fl (u + 1)).take q = (fl u).take q → min q (fl (u + 1)).length = min q (fl u).length →
      I (u + 1) (t1.setReg (Y.ns n) ((u + 1 : ℕ) : ℤ)) := fun e1 e2 =>
    ⟨((i1.trans b2).trans (Only.setReg t1 _ _)).mono (fun _ hz => wm_bool_count hz)
        (fun _ h => by revert h; simp),
      by rw [e1]; intro i hi; simp only [sR_arr]; rw [hA1']; exact i2 i hi,
      by rw [sR_ne _ _ (by simp only [GLay.ns] at *; omega), hL1', e2],
      by rw [sR_ne _ _ (by simp only [GLay.ns] at *; omega), hQ1', e2]⟩
  have hco := one_le_cB G.Z
  by_cases htest : c.eval G.E c₀ (ns ++ [u]) = true
  · have hne : t1.reg (Y.S d 4) ≠ 0 := by rw [b1, htest]; simp
    rw [ite_t hne] at t1a t1b
    simp only [htest, ↓reduceIte] at hfs
    by_cases hqf : q ≤ (fl u).length
    · have hne2 : ¬ t1.reg Q ≠ 0 := by rw [hQ1']; simp; omega
      obtain ⟨t2a, t2b⟩ := ite_reg (Z := G.Z) (P := .seq (Y.codeE (n + 1) j d e (Y.S d 9))
          (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) (Q := .skip) (s := t1) hQZ
        (by rw [hQ1', Int.natAbs_natCast]; omega)
      rw [ite_f hne2] at t2a t2b
      simp only [run_skip, val_pure, cost_pure] at t2a t2b
      rw [t1a, t2a]
      refine ⟨keep (by rw [hfs, List.take_append_of_le_length hqf]) (by rw [hfs]; simp; omega), hn1, ?_⟩
      have := b3; omega
    · have hne2 : t1.reg Q ≠ 0 := by rw [hQ1']; simp; omega
      obtain ⟨t2a, t2b⟩ := ite_reg (Z := G.Z) (P := .seq (Y.codeE (n + 1) j d e (Y.S d 9))
          (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))) (Q := .skip) (s := t1) hQZ
        (by rw [hQ1', Int.natAbs_natCast]; omega)
      rw [ite_t hne2] at t2a t2b
      have hmin : min q (fl u).length = (fl u).length := by omega
      rw [hmin] at hL1' hQ1'
      obtain ⟨c1, c2, c3, c4⟩ := codeE_spec H (n := n + 1) (j := j) (d := d) (r := Y.S d 9) e hct1 (by simp [hn])
        hj (by omega) hjD hdD (hok.2 u hu).2 hvb' hS9
      generalize ht2 : ((Y.codeE (n + 1) j d e (Y.S d 9)).run t1).val = t2 at c1 c3
      have hL2 : t2.reg Lr = (acc.length + (fl u).length : ℕ) := by
        rw [c3.1 _ (by simp only [GLay.S, GLay.BB] at *; omega)]; exact hL1'
      have hQ2 : t2.reg Q = (q - (fl u).length : ℕ) := by
        rw [c3.1 _ (by simp only [GLay.S, GLay.BB] at *; omega)]; exact hQ1'
      have hA2 : t2.arr A = t.arr A := by rw [c3.2.1 A (fun h => h), hA1']
      have e3 := pushA_run A Lr (Y.S d 9) t2 (acc.length + (fl u).length) hL2
      have c5 := pushA_cost (Z := G.Z) (A := A) (Lr := Lr) (x := Y.S d 9) (t := t2)
        (a := acc.length + (fl u).length) (by omega) hLrZ (lt_Z_of_BB H hS9.le) hL2
        (by rw [hfs] at hlen1; simp at hlen1; omega) (by rw [c1]; simpa using c2)
      generalize ht3 : ((pushA A Lr (Y.S d 9)).run t2).val = t3 at e3
      have hQ3 : t3.reg Q = (q - (fl u).length : ℕ) := by
        rw [e3, sR_ne _ _ (by simp only [GLay.S] at *; omega)]; simp only [St.setArr]; exact hQ2
      have e4 : ((opi .sub Q Q 1).run t3).val = t3.setReg Q ((q - ((fl u).length + 1) : ℕ) : ℤ) := by
        rw [opi_run, hQ3]; simp only [Op.app]; congr 2
        rw [Nat.cast_sub (by omega : (fl u).length ≤ q), Nat.cast_sub (by omega : (fl u).length + 1 ≤ q)]
        push_cast; ring
      have c6 : ((opi .sub Q Q 1).run t3).cost ≤ 4 * cB G.Z :=
        opi_cost_le hQZ hQZ (by simp only [Int.natAbs_one]; omega) (by rw [hQ3, Int.natAbs_natCast]; omega)
          (by rw [hQ3]; simp only [Op.app]; rw [← Nat.cast_one, ← Nat.cast_sub (by omega), Int.natAbs_natCast]; omega)
      have hrunI : ((Prog.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))).run
          t1).val = t3.setReg Q ((q - ((fl u).length + 1) : ℕ) : ℤ) := by rw [← e4, ← ht3, ← ht2]; rfl
      have hcostI : ((Prog.seq (Y.codeE (n + 1) j d e (Y.S d 9)) (.seq (pushA A Lr (Y.S d 9)) (opi .sub Q Q 1))).run
          t1).cost = ((Y.codeE (n + 1) j d e (Y.S d 9)).run t1).cost + (((pushA A Lr (Y.S d 9)).run t2).cost +
            ((opi .sub Q Q 1).run t3).cost) := by rw [← ht3, ← ht2]; rfl
      rw [t1a, t2a, hrunI]
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · rw [e3]
        refine ((((((i1.trans b2).trans c3).trans (Only.setArr t2 A _ _)).trans (Only.setReg _ Lr _)).trans
          (Only.setReg _ Q _)).trans (Only.setReg _ (Y.ns n) _)).mono (fun z hz => ?_) (fun B hB => ?_)
        · exact wm_bool_store hz
        · revert hB; simp
      · have el : acc ++ (fl (u + 1)).take q = (acc ++ fl u) ++ [e.eval G.E (ns ++ [u]) ls] := by
          rw [hfs, List.take_of_length_le (by simp; omega), List.append_assoc]
        rw [el, e3]
        have i2' : LStore t A 0 (acc ++ fl u) := by
          simpa only [List.take_of_length_le (by omega : (fl u).length ≤ q)] using i2
        have hs2 : LStore t2 A 0 (acc ++ fl u) := fun i hi => by rw [hA2]; exact i2' i hi
        have h2 := hs2.snoc (e.eval G.E (ns ++ [u]) ls)
        have hl : 0 + (acc ++ fl u).length = acc.length + (fl u).length := by simp
        rw [hl] at h2
        intro i hi; simp only [sR_arr]; rw [c1]; exact h2 i hi
      · rw [sR_ne _ _ (by simp only [GLay.ns] at *; omega), sR_ne _ _ (by omega), e3, sR_self, hfs]
        simp only [List.length_append, List.length_singleton]
        rw [show min q ((fl u).length + 1) = (fl u).length + 1 by omega]; push_cast; ring
      · rw [sR_ne _ _ (by simp only [GLay.ns] at *; omega), sR_self, hfs]
        simp only [List.length_append, List.length_singleton]
        rw [show min q ((fl u).length + 1) = (fl u).length + 1 by omega]
      · rw [sR_ne _ _ (by simp only [GLay.ns] at *; omega), e3, sR_ne _ _ (by simp only [GLay.ns] at *; omega)]
        simp only [St.setArr]
        rw [c3.1 _ (by simp only [GLay.S, GLay.ns, GLay.BB]; omega)]; exact hn1
      · have := b3; have := c4; omega
  · have hne : ¬ t1.reg (Y.S d 4) ≠ 0 := by rw [b1]; simp [htest]
    rw [ite_f hne] at t1a t1b
    simp only [htest, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hfs
    simp only [run_skip, val_pure, cost_pure] at t1a t1b
    rw [t1a]
    exact ⟨keep (by rw [hfs]) (by rw [hfs]), hn1, by have := b3; omega⟩

end GLM

end D11G

end IBC

end LinearQuerySynthesis
