import LinearQuerySynthesis.Consistency.Generation.Camp.W12m.TAE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Bound
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.CbE

set_option autoImplicit false

/-!
* `eS_le4096`: `eS n p l ≤ 4096 (n + p + 1)`;
* `iB_le`, `oc_le`: `iB i ≤ 2^{397 T}`, `oc i ≤ 2^{420 T}` for `i ≤ J n` (`T = n + p + 1`), from the static
  bounds `nB ≤ 2^{387 T}`, `nE ≤ 2^{409 T}`, `iB 0 ≤ 3412 T` (`AE.sound`);
* **`atomsOK_asL`** (`i < J n`), **`atomsOK_asG`**; the expressions below `2^Z` (`cbE_lt`, …).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined





theorem pow_T (n p : ℕ) : n ≤ n + p + 1 := by omega

/-- The prefix of ten atoms. -/
def asP (n p i : ℕ) : List ℕ := (asL n p i).take 10

theorem atomsOK_asP (n p i : ℕ) (hi : i < Prm.J n) : AE.AtomsOK (n + p + 1) (asP n p i) caL := by
  have hr := _root_.LinearQuerySynthesis.IBC.W12m.rCh_le n p
  have hJ := Prm.J_le n
  have hk := _root_.LinearQuerySynthesis.IBC.W12n.kL_le n i (by omega)
  have hk1 := _root_.LinearQuerySynthesis.IBC.W12n.kL_le n (i + 1) (by omega)
  have hs1 := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 1)
  have hs2 := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 1 + 1)
  have he := _root_.LinearQuerySynthesis.IBC.W12n.eS_le4096 n p (i + 1)
  have hn : 2 ^ n ≤ 2 ^ (1 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_one]; omega)
  intro j
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show n ≤ n + p + 1 by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' (n + p + 1))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show p ≤ n + p + 1 by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' (n + p + 1))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · exact hr
    · exact hr.trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show Prm.J n ≤ 180 * (n + p + 1) by omega).trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show i ≤ 180 * (n + p + 1) by omega).trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hk.trans hn
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hs1.trans hn
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hs2.trans hn
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hk1.trans hn
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asL, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · exact he
    · exact he.trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
      simp only [asP, asL, List.take, List.getD_cons_succ, List.getD_nil, zero_le]

set_option maxRecDepth 100000 in
/-- The bound of `nB` and `nE` at a level. -/
theorem nBE_le (n p i : ℕ) (hi : i < Prm.J n) :
    WireC.nB n p i ≤ 2 ^ (387 * (n + p + 1)) ∧ WireC.nE n p (RS.rCh n p) i ≤ 2 ^ (409 * (n + p + 1)) := by
  have hA := atomsOK_asP n p i hi
  have e0 := AE.sound (by omega) hA (ge cnE 0)
  have e1 := AE.sound (by omega) hA (ge cnE 1)
  rw [cn0_st] at e0
  rw [cn1_st] at e1
  have v0 : (ge cnE 0).eval (asP n p i) = WireC.nB n p i := by
    rw [ge_eval _ _ (by decide), show asP n p i = [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i,
      Prm.s n (i + 1 + 1), AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] from rfl, cnE_val]; rfl
  have v1 : (ge cnE 1).eval (asP n p i) = WireC.nE n p (RS.rCh n p) i := by
    rw [ge_eval _ _ (by decide), show asP n p i = [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i,
      Prm.s n (i + 1 + 1), AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] from rfl, cnE_val]; rfl
  rw [v0] at e0
  rw [v1] at e1
  exact ⟨by simpa using e0.2 (by decide), by simpa using e1.2 (by decide)⟩




theorem oc_le_aux (n p : ℕ) : ∀ i, i ≤ Prm.J n →
    WireC.oc n p (RS.rCh n p) i ≤ WireC.iB n p (RS.rCh n p) (Prm.J n) + 2 + i * 2 ^ (409 * (n + p + 1))
  | 0, _ => by show WireC.iB n p (RS.rCh n p) (Prm.J n) + 2 ≤ _; omega
  | i + 1, hi => by
    have ih := oc_le_aux n p i (by omega)
    have hb := (nBE_le n p i (by omega)).2
    show WireC.oc n p (RS.rCh n p) i + WireC.nE n p (RS.rCh n p) i ≤ _
    have e : (i + 1) * 2 ^ (409 * (n + p + 1)) = i * 2 ^ (409 * (n + p + 1)) + 2 ^ (409 * (n + p + 1)) := by
      rw [add_mul, one_mul]
    omega





theorem oc_le (n p i : ℕ) (hi : i ≤ Prm.J n) : WireC.oc n p (RS.rCh n p) i ≤ 2 ^ (420 * (n + p + 1)) :=
  _root_.LinearQuerySynthesis.IBC.W12n.pow_bound2 (n + p + 1) i (Prm.J n) _ _ (by omega) hi (_root_.LinearQuerySynthesis.IBC.W12n.J_pow n p) (_root_.LinearQuerySynthesis.IBC.W12n.iB_le n p (Prm.J n) le_rfl)
    (oc_le_aux n p i hi)

theorem atomsOK_asL (n p i : ℕ) (hi : i < Prm.J n) : AE.AtomsOK (n + p + 1) (asL n p i) caL := by
  have hP := atomsOK_asP n p i hi
  have hb1 := _root_.LinearQuerySynthesis.IBC.W12n.iB_le n p i (by omega)
  have hb2 := oc_le n p i (by omega)
  have hb3 := _root_.LinearQuerySynthesis.IBC.W12n.iB_le n p (Prm.J n) le_rfl
  have p1 : 2 ^ (397 * (n + p + 1)) ≤ 2 ^ (1024 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by
    rw [pow_one]; omega)
  have p2 : 2 ^ (420 * (n + p + 1)) ≤ 2 ^ (2048 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by
    rw [pow_one]; omega)
  intro j
  by_cases hj : j < 10
  · have h := hP j
    have e : (asP n p i).getD j 0 = (asL n p i).getD j 0 := by
      unfold asP; rw [List.getD_eq_getElem _ _ (by simp [asL]; omega),
        List.getD_eq_getElem _ _ (by simp [asL]; omega)]; simp
    rw [e] at h; exact h
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals try omega
    · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asL, caL, List.getD_cons_succ, List.getD_cons_zero] at *
      · simp [AE.dInf] at h
      · exact hb1.trans p1
    · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asL, caL, List.getD_cons_succ, List.getD_cons_zero] at *
      · simp [AE.dInf] at h
      · exact hb2.trans p2
    · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asL, caL, List.getD_cons_succ, List.getD_cons_zero] at *
      · simp [AE.dInf] at h
      · exact hb3.trans p1
    · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        simp only [asL, caL, List.getD_cons_succ, List.getD_nil, AE.nb, AE.dInf] at h ⊢ <;> omega

theorem atomsOK_asG (n p : ℕ) : AE.AtomsOK (n + p + 1) (asG n p) caG := by
  have hb3 := _root_.LinearQuerySynthesis.IBC.W12n.iB_le n p (Prm.J n) le_rfl
  have p1 : 2 ^ (397 * (n + p + 1)) ≤ 2 ^ (1024 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by
    rw [pow_one]; omega)
  have h := AE.atomsOK_append (atomsOK_asT n p) (AE.atomsOK_single (T := n + p + 1)
    (v := WireC.iB n p (RS.rCh n p) (Prm.J n)) (x := (0, AE.dInf, 1024, 1))
    ⟨fun h => by simp [AE.dInf] at h, fun _ => hb3.trans p1⟩) rfl
  exact h


/-- The prefix of nine atoms (before `eS (i+1)`). -/
def asQ (n p i : ℕ) : List ℕ := (asP n p i).take 9

theorem atomsOK_asQ (n p i : ℕ) (hi : i < Prm.J n) : AE.AtomsOK (n + p + 1) (asQ n p i) caL :=
  _root_.LinearQuerySynthesis.IBC.W12n.atomsOK_take (atomsOK_asP n p i hi) 9

/-! ### Below the width -/

theorem cbE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ cbE, e.Lt (asL n p i) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asL n p i hi) (by decide) cbE_wf cbE_mx
theorem czE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ czE, e.Lt (asL n p i) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asL n p i hi) (by decide) czE_wf czE_mx
theorem cpE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ cpE, e.Lt (asQ n p i) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asQ n p i hi) (by decide) cpE_wf cpE_mx
theorem cnE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ cnE, e.Lt (asP n p i) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asP n p i hi) (by decide) cnE_wf cnE_mx
theorem cgE_lt (n p : ℕ) : ∀ e ∈ cgE, e.Lt (asG n p) (ZT n p) :=
  _root_.LinearQuerySynthesis.IBC.W12m.lt_of_staticL (by omega) (atomsOK_asG n p) (by decide) cgE_wf cgE_mx

end W1gc

end IBC

end LinearQuerySynthesis

