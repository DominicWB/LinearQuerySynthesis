import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11w.GLDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# Wire expressions, tests and gates on the machine

* `codeE_spec`: a wire expression (`num`: one call; `get j i`: one call, a bounds test, one array read);
* `argsP_spec`, `codeB_spec`: the arguments of a table test and the tests (`and` short-circuit);
* `codeG_spec`: one gate of the gadget into the store (its wire into `WR d`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem ite_t {c : Prop} [Decidable c] (h : c) {α : Type} (a b : α) : (if c then a else b) = a := by
  simp [h]

theorem ite_f {c : Prop} [Decidable c] (h : ¬ c) {α : Type} (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem one_le_two_pow_Z (H : GHyp Y G) : 8 ≤ 2 ^ G.Z :=
  calc (8 : ℕ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ G.Z := Nat.pow_le_pow_right (by norm_num) H.Z3

/-- An `ite` on a register: the branch and its cost plus `cB Z + 1`. -/
theorem ite_reg {Z x : ℕ} {P Q : Prog} {s : St} (hx : x < 2 ^ Z) (hv : (s.reg x).natAbs < 2 ^ Z) :
    ((Prog.ite (.reg x) P Q).run s).val = (if s.reg x ≠ 0 then P.run s else Q.run s).val ∧
      ((Prog.ite (.reg x) P Q).run s).cost ≤ cB Z + 1 + (if s.reg x ≠ 0 then P.run s else Q.run s).cost := by
  have hc : (Arg.reg x).cost s ≤ cB Z := by simp only [Arg.cost]; exact acc_le hx hv
  by_cases h : s.reg x ≠ 0
  · rw [run_ite_pos _ _ _ _ (by simpa [Arg.val] using h), ite_t h]; exact ⟨rfl, by simp only; omega⟩
  · rw [run_ite_neg _ _ _ _ (by simpa [Arg.val] using h), ite_f h]; exact ⟨rfl, by simp only; omega⟩

theorem getD_mem {α : Type} {l : List (List α)} {j : ℕ} (h : j < l.length) : l.getD j [] ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

/-- **A wire expression** into `r`. -/
theorem codeE_spec (H : GHyp Y G) {n j d r : ℕ} (e : GlE) {c₀ ns : List ℕ} {ls : List (List ℕ)} {s : St}
    (hc : GCtx Y G c₀ ns ls s) (hn : ns.length = n) (hj : ls.length = j) (hnD : n ≤ Y.D) (hjD : j ≤ Y.D)
    (hdD : d ≤ Y.D) (hok : eOk G ns e) (hvb : VB G.Z ns ls) (hr : r < Y.BB) :
    ((Y.codeE n j d e r).run s).val.reg r = (e.eval G.E ns ls : ℤ) ∧ e.eval G.E ns ls < 2 ^ G.Z ∧
      Only (fun x => x = r ∨ x = Y.S d 0 ∨ x = Y.S d 1 ∨ Y.BB ≤ x) (fun _ => False) s
        ((Y.codeE n j d e r).run s).val ∧
      ((Y.codeE n j d e r).run s).cost ≤ emc G e := by
  have hnc : Y.ns 0 + n ≤ Y.BB := by simp only [GLay.ns, GLay.BB]; omega
  have h8 := one_le_two_pow_Z H
  have hZr : r < 2 ^ G.Z := lt_Z_of_BB H hr.le
  cases e with
  | num e =>
    obtain ⟨v1, v2, v3, v4⟩ := callN_spec H hn hnc hok hc.env hc.nsC hr
    refine ⟨v1, v2, v3.mono (fun x hx => ?_) (fun _ h => h), by simp only [emc]; exact v4⟩
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  | get jj i =>
    by_cases hjj : jj < j
    · have hS0 : Y.S d 0 < Y.BB := S_lt_BB hdD (by omega)
      have hS1 : Y.S d 1 < Y.BB := S_lt_BB hdD (by omega)
      obtain ⟨a1, a2, a3, a4⟩ := callN_spec H (r := Y.S d 0) hn hnc hok hc.env hc.nsC hS0
      set s1 := ((Y.callN n i (Y.ns 0) (Y.S d 0)).run s).val with hs1
      obtain ⟨l1, l2⟩ := hc.lsC jj (by omega)
      set l := ls.getD jj [] with hl
      have hlm : l ∈ ls := getD_mem (by omega)
      have hlen : l.length < 2 ^ G.Z := (hvb.2 l hlm).1
      have hLL : Y.LL jj < Y.BB := LL_lt_BB (by omega)
      have hLL1 : s1.reg (Y.LL jj) = (l.length : ℤ) := by
        rw [a3.1 _ (by simp only [GLay.LL, GLay.S, GLay.BB]; omega)]; exact l1
      have hLA1 : s1.arr (Y.LA jj) = s.arr (Y.LA jj) := a3.2.1 _ (fun h => h)
      set iv := i.eval G.E ns with hiv
      set s2 := s1.setReg (Y.S d 1) (Op.app .lt (iv : ℤ) (l.length : ℤ)) with hs2
      have e2 : ((opr .lt (Y.S d 1) (Y.S d 0) (Y.LL jj)).run s1).val = s2 := by
        rw [opr_run]; simp only [a1, hLL1, hs2]
      have c2 : ((opr .lt (Y.S d 1) (Y.S d 0) (Y.LL jj)).run s1).cost ≤ 4 * cB G.Z :=
        opr_cost_le (lt_Z_of_BB H hS1.le) (lt_Z_of_BB H hS0.le) (lt_Z_of_BB H hLL.le)
          (by rw [a1]; simpa using a2) (by rw [hLL1]; simpa using hlen)
          (by rw [a1, hLL1]; simp only [Op.app]; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
      have hv2 : s2.reg (Y.S d 1) = if iv < l.length then 1 else 0 := by
        rw [hs2, sR_self]; simp only [Op.app]; congr 1; simp
      have hval : (ls.getD jj []).getD iv 0 = if iv < l.length then l[iv]?.getD 0 else 0 := by
        rw [← hl]; split
        · rfl
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      have hcode : Y.codeE n j d (.get jj i) r = .seq (Y.callN n i (Y.ns 0) (Y.S d 0))
          (.seq (opr .lt (Y.S d 1) (Y.S d 0) (Y.LL jj))
            (.ite (.reg (Y.S d 1)) (rdA r (Y.LA jj) (Y.S d 0)) (mvi r 0))) := by
        simp only [GLay.codeE, hjj, ↓reduceIte]
      obtain ⟨t1, t2⟩ := ite_reg (Z := G.Z) (P := rdA r (Y.LA jj) (Y.S d 0)) (Q := mvi r 0) (s := s2)
        (lt_Z_of_BB H hS1.le) (by rw [hv2]; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
      have hs2S0 : s2.reg (Y.S d 0) = (iv : ℤ) := by
        rw [hs2, sR_ne _ _ (by simp only [GLay.S]; omega)]; exact a1
      have hrun : ((Y.codeE n j d (.get jj i) r).run s).val =
          ((Prog.ite (.reg (Y.S d 1)) (rdA r (Y.LA jj) (Y.S d 0)) (mvi r 0)).run s2).val := by
        rw [hcode]; simp only [run_seq_val]; rw [← hs1, e2]
      have hcost : ((Y.codeE n j d (.get jj i) r).run s).cost = ((Y.callN n i (Y.ns 0) (Y.S d 0)).run s).cost +
          (((opr .lt (Y.S d 1) (Y.S d 0) (Y.LL jj)).run s1).cost +
            ((Prog.ite (.reg (Y.S d 1)) (rdA r (Y.LA jj) (Y.S d 0)) (mvi r 0)).run s2).cost) := by
        rw [hcode]; simp only [run_seq_cost]; rw [← hs1, e2]
      have hOnly2 : Only (fun x => x = Y.S d 0 ∨ x = Y.S d 1 ∨ Y.BB ≤ x) (fun _ => False) s s2 := by
        refine ((a3.trans (Only.setReg s1 (Y.S d 1) _)).mono (fun x hx => ?_) (fun _ h => by tauto))
        rcases hx with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)
      by_cases hin : iv < l.length
      · have hne : s2.reg (Y.S d 1) ≠ 0 := by rw [hv2, ite_t hin]; norm_num
        rw [ite_t hne] at t1 t2
        have harr : s2.arr (Y.LA jj) iv = (l[iv] : ℤ) := by
          rw [show s2.arr = s1.arr from rfl, hLA1]
          have := l2 iv hin; rwa [Nat.zero_add] at this
        have hel : l[iv] < 2 ^ G.Z := (hvb.2 l hlm).2 _ (List.getElem_mem hin)
        have er : ((rdA r (Y.LA jj) (Y.S d 0)).run s2).val = s2.setReg r (l[iv] : ℤ) := by
          rw [rdA_run]; simp only [hs2S0, Int.toNat_natCast, harr]
        have ecost : ((rdA r (Y.LA jj) (Y.S d 0)).run s2).cost ≤ 4 * cB G.Z :=
          rdA_cost_le hZr (by have := H.fit; simp only [GLay.LA, GLay.AA, GLay.BB] at this ⊢; omega)
            (lt_Z_of_BB H hS0.le) (by rw [hs2S0]; simpa using (show iv < 2 ^ G.Z from a2))
            (by rw [hs2S0, Int.toNat_natCast, harr]; simpa using hel)
        have hgv : (GlE.get jj i).eval G.E ns ls = l[iv] := by
          show (ls.getD jj []).getD iv 0 = _
          rw [hval, ite_t hin, List.getElem?_eq_getElem hin]; rfl
        refine ⟨?_, lt_of_eq_of_lt hgv hel, ?_, ?_⟩
        · rw [hrun, t1, er, sR_self, hgv]
        · rw [hrun, t1, er]
          refine (hOnly2.trans (Only.setReg s2 r _)).mono (fun x hx => ?_) (fun _ h => by tauto)
          rcases hx with (h | h | h) | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
        · rw [hcost]; simp only [emc]; have := one_le_cB G.Z; omega
      · have hne : ¬ s2.reg (Y.S d 1) ≠ 0 := by rw [hv2, ite_f hin]; simp
        rw [ite_f hne] at t1 t2
        have er : ((mvi r 0).run s2).val = s2.setReg r 0 := rfl
        have ecost : ((mvi r 0).run s2).cost ≤ 4 * cB G.Z := mvi_cost_le hZr (by simp only [Int.natAbs_zero]; omega)
        have hgv : (GlE.get jj i).eval G.E ns ls = 0 := by
          show (ls.getD jj []).getD iv 0 = _
          rw [hval, ite_f hin]
        refine ⟨?_, lt_of_eq_of_lt hgv (Nat.two_pow_pos _), ?_, ?_⟩
        · rw [hrun, t1, er, sR_self, hgv]; simp
        · rw [hrun, t1, er]
          refine (hOnly2.trans (Only.setReg s2 r _)).mono (fun x hx => ?_) (fun _ h => by tauto)
          rcases hx with (h | h | h) | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact Or.inl h
        · rw [hcost]; simp only [emc]; have := one_le_cB G.Z; omega
    · have hcode : Y.codeE n j d (.get jj i) r = mvi r 0 := by simp only [GLay.codeE, hjj, ↓reduceIte]
      have hgv : (GlE.get jj i).eval G.E ns ls = 0 := by
        show (ls.getD jj []).getD (i.eval G.E ns) 0 = _
        rw [List.getD_eq_default ls [] (by omega : ls.length ≤ jj)]; simp
      rw [hcode]
      refine ⟨?_, lt_of_eq_of_lt hgv (Nat.two_pow_pos _), ?_, ?_⟩
      · rw [hgv]; exact sR_self _ _ _
      · exact (Only.setReg s r 0).mono (fun x hx => Or.inl hx) (fun _ h => h)
      · have := mvi_cost_le (Z := G.Z) (d := r) (k := 0) (s := s) hZr (by simp only [Int.natAbs_zero]; omega)
        simp only [emc]; omega

end GLM

end D11G

end IBC

end LinearQuerySynthesis
