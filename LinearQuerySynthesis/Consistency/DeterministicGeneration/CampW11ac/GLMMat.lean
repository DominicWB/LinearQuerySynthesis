import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMLen
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMList
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GLMTool
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.GStore
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11ac.LoopM
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

/-!
# The prefix of a wire-list expression appended to an array

* `takeP_spec`: `S d 8:= min q len`, `Q:= q - min q len`;
* `takeLoop`: `takeP` then the append loop (the cases `var`, `rng`, `rng'`, `rep` of `matP`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GLM

open Exec Gen SLC Refined Refined.YGen RandomSubcubic

variable {Y : GLay} {G : GPar}

theorem monus_nat (a b : ℕ) : Op.app .monus (a : ℤ) (b : ℤ) = ((a - b : ℕ) : ℤ) := by
  simp only [Op.app]
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, max_eq_left (by omega)]
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right (by omega)]; simp

/-- **`takeP`**: the count `min q len` into `S d 8`, the quota decreased by it. -/
theorem takeP_spec (H : GHyp Y G) {d Q L : ℕ} {s : St} {q len : ℕ} (hdD : d ≤ Y.D) (hQ : Q ≤ Y.BB) (hL : L ≤ Y.BB)
    (hQ8 : Q ≠ Y.S d 8) (hq : s.reg Q = q) (hl : s.reg L = len) (hqZ : q < 2 ^ G.Z)
    (hlZ : len < 2 ^ G.Z) :
    ((Y.takeP d Q L).run s).val.reg (Y.S d 8) = (min q len : ℕ) ∧
      ((Y.takeP d Q L).run s).val.reg Q = (q - min q len : ℕ) ∧
      Only (fun x => x = Y.S d 8 ∨ x = Q) (fun _ => False) s ((Y.takeP d Q L).run s).val ∧
      ((Y.takeP d Q L).run s).cost ≤ 12 * cB G.Z := by
  have h8 : Y.S d 8 ≤ Y.BB := (S_lt_BB hdD (by omega)).le
  set t1 := s.setReg (Y.S d 8) ((q - len : ℕ) : ℤ) with ht1
  have e1 : ((opr .monus (Y.S d 8) Q L).run s).val = t1 := by rw [opr_run, hq, hl, monus_nat]
  have c1 : ((opr .monus (Y.S d 8) Q L).run s).cost ≤ 4 * cB G.Z :=
    opr_cost_le (lt_Z_of_BB H h8) (lt_Z_of_BB H hQ) (lt_Z_of_BB H hL) (by rw [hq]; simp; omega)
      (by rw [hl]; simp; omega) (by rw [hq, hl, monus_nat, Int.natAbs_natCast]; omega)
  have hq1 : t1.reg Q = q := by rw [ht1, sR_ne _ _ hQ8, hq]
  have h81 : t1.reg (Y.S d 8) = ((q - len : ℕ) : ℤ) := by rw [ht1, sR_self]
  set t2 := t1.setReg (Y.S d 8) ((min q len : ℕ) : ℤ) with ht2
  have hmin : q - (q - len) = min q len := by omega
  have e2 : ((opr .monus (Y.S d 8) Q (Y.S d 8)).run t1).val = t2 := by
    rw [opr_run]; simp only [hq1, h81, monus_nat, hmin, ht2]
  have c2 : ((opr .monus (Y.S d 8) Q (Y.S d 8)).run t1).cost ≤ 4 * cB G.Z :=
    opr_cost_le (lt_Z_of_BB H h8) (lt_Z_of_BB H hQ) (lt_Z_of_BB H h8) (by rw [hq1]; simp; omega)
      (by rw [h81, Int.natAbs_natCast]; omega) (by rw [hq1, h81, monus_nat, Int.natAbs_natCast]; omega)
  have hq2 : t2.reg Q = q := by rw [ht2, sR_ne _ _ hQ8, hq1]
  have h82 : t2.reg (Y.S d 8) = ((min q len : ℕ) : ℤ) := by rw [ht2, sR_self]
  set t3 := t2.setReg Q ((q - min q len : ℕ) : ℤ) with ht3
  have e3 : ((opr .sub Q Q (Y.S d 8)).run t2).val = t3 := by
    rw [opr_run, hq2, h82, ht3]; simp only [Op.app]; push_cast [Nat.min_le_left]; ring_nf
  have c3 : ((opr .sub Q Q (Y.S d 8)).run t2).cost ≤ 4 * cB G.Z :=
    opr_cost_le (lt_Z_of_BB H hQ) (lt_Z_of_BB H hQ) (lt_Z_of_BB H h8) (by rw [hq2]; simp; omega)
      (by rw [h82, Int.natAbs_natCast]; omega)
      (by rw [hq2, h82]; simp only [Op.app]; rw [← Nat.cast_sub (Nat.min_le_left _ _), Int.natAbs_natCast]; omega)
  have hrun : ((Y.takeP d Q L).run s).val = t3 := by
    show ((opr .sub Q Q (Y.S d 8)).run ((opr .monus (Y.S d 8) Q (Y.S d 8)).run
      ((opr .monus (Y.S d 8) Q L).run s).val).val).val = t3
    rw [e1, e2, e3]
  have hcost : ((Y.takeP d Q L).run s).cost = ((opr .monus (Y.S d 8) Q L).run s).cost +
      (((opr .monus (Y.S d 8) Q (Y.S d 8)).run t1).cost + ((opr .sub Q Q (Y.S d 8)).run t2).cost) := by
    show ((opr .monus (Y.S d 8) Q L).run s).cost + (((opr .monus (Y.S d 8) Q (Y.S d 8)).run
      ((opr .monus (Y.S d 8) Q L).run s).val).cost + ((opr .sub Q Q (Y.S d 8)).run ((opr .monus (Y.S d 8) Q (Y.S d 8)).run
        ((opr .monus (Y.S d 8) Q L).run s).val).val).cost) = _
    rw [e1, e2]
  rw [hrun, hcost]
  refine ⟨by rw [ht3, sR_ne _ _ (Ne.symm hQ8), h82], by rw [ht3, sR_self], ?_, by omega⟩
  exact (((Only.setReg s _ _).trans (Only.setReg t1 _ _)).trans (Only.setReg t2 Q _)).mono
    (fun x hx => by omega) (fun _ h => by revert h; simp)

/-- **`takeP` then the append loop.** -/
theorem takeLoop (H : GHyp Y G) {n d A Lr Q L x : ℕ} {body : Prog} {Rb : ℕ → Prop} (f : ℕ → ℕ) (cb : ℕ)
    {t : St} {q len : ℕ} {acc : List ℕ} (hnD : n + 1 ≤ Y.D) (hdD : d ≤ Y.D)
    (hQ : Q ≤ Y.BB) (hL : L ≤ Y.BB) (hLr : Lr ≤ Y.BB) (hx : x ≤ Y.BB) (hA : A ≤ Y.AA)
    (dQ8 : Q ≠ Y.S d 8) (dLr8 : Lr ≠ Y.S d 8) (dLrQ : Lr ≠ Q) (dLrn : Lr ≠ Y.ns n)
    (dxLr : x ≠ Lr) (dxn : x ≠ Y.ns n) (dn8 : Y.ns n ≠ Y.S d 8) (dxQ : x ≠ Q) (dnQ : Y.ns n ≠ Q)
    (hRL : ¬ Rb Lr) (hRn : ¬ Rb (Y.ns n)) (hRQ : ¬ Rb Q)
    (hq : t.reg Q = q) (hl : t.reg L = len) (hqZ : q < 2 ^ G.Z) (hlZ : len < 2 ^ G.Z)
    (hLs : t.reg Lr = acc.length) (hacc : LStore t A 0 acc) (hfit : acc.length + min q len < 2 ^ G.Z)
    (hf : ∀ u < min q len, f u < 2 ^ G.Z)
    (hbody : ∀ u < min q len, ∀ t', Only (fun r => r = Lr ∨ r = Y.ns n ∨ r = x ∨ Rb r ∨ r = Y.S d 8 ∨ r = Q)
      (· = A) t t' → t'.reg (Y.ns n) = u →
      (body.run t').val.reg x = f u ∧ Only (fun r => r = x ∨ Rb r) (fun _ => False) t' (body.run t').val ∧
        (body.run t').cost ≤ cb) :
    LStore ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).val A 0
        (acc ++ (List.range (min q len)).map f) ∧
      ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).val.reg Lr =
        (acc.length + min q len : ℕ) ∧
      ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).val.reg Q =
        (q - min q len : ℕ) ∧
      Only (fun r => r = Lr ∨ r = Y.ns n ∨ r = x ∨ Rb r ∨ r = Y.S d 8 ∨ r = Q) (· = A) t
        ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).val ∧
      ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).cost ≤
        18 * cB G.Z + min q len * (cb + 13 * cB G.Z) := by
  obtain ⟨k1, k2, k3, k4⟩ := takeP_spec H hdD hQ hL dQ8 hq hl hqZ hlZ
  generalize ht1 : ((Y.takeP d Q L).run t).val = t1 at k1 k2 k3
  have hL1 : t1.reg Lr = acc.length := by rw [k3.1 _ (by omega)]; exact hLs
  have hacc1 : LStore t1 A 0 acc := fun i hi => by rw [k3.2.1 A (fun h => h)]; exact hacc i hi
  obtain ⟨p1, p2, p3, p4, p5⟩ := pushLoop (Rb := Rb) H (rc := Y.S d 8) (ru := Y.ns n) (x := x) (A := A) (Lr := Lr)
    (body := body) f cb (s := t1) (cnt := min q len) (acc := acc) (S_lt_BB hdD (by omega)).le
    (ns_lt_BB (by omega)).le hx hLr hA (Ne.symm dn8) dLrn dxLr dxn hRL hRn k1 hfit hL1 hacc1 hf
    (fun u hu t' ho hru => hbody u hu t' ((k3.trans ho).mono (fun r hr => by
      rcases hr with h | h
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · rcases h with h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ h => by revert h; simp)) hru)
  have hrun : ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).val =
      ((forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x))).run t1).val := by rw [← ht1]; rfl
  have hcost : ((Prog.seq (Y.takeP d Q L) (forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x)))).run t).cost =
      ((Y.takeP d Q L).run t).cost + ((forM (Y.S d 8) (Y.ns n) (.seq body (pushA A Lr x))).run t1).cost := by
    rw [← ht1]; rfl
  rw [hrun, hcost]
  refine ⟨p1, p2, by rw [p4.1 _ (fun h => by
      rcases h with h | h | h | h
      · exact dLrQ h.symm
      · exact dnQ h.symm
      · exact dxQ h.symm
      · exact hRQ h)]; exact k2, ?_, by omega⟩
  exact (k3.trans p4).mono (fun r hr => by
    rcases hr with h | h
    · rcases h with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    · rcases h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))) (fun _ h => by revert h; simp)

end GLM

end D11G

end IBC

end LinearQuerySynthesis
