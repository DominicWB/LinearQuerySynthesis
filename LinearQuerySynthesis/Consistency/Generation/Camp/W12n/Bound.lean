import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.Expr

set_option autoImplicit false

/-!
# The bounds of the atoms of the column stage

* `eS_le4096`: `eS n p l ≤ 4096 (n + p + 1)`;
* `iB_le`, `ocA_le`: `iB i ≤ 2^{397 T}`, `ocA i ≤ 2^{420 T}` for `i ≤ J n` (`T = n + p + 1`), from the static
 bounds `nB ≤ 2^{387 T}`, `nE ≤ 2^{404 T}`, `iB 0 ≤ 3412 T` (`AE.sound`);
* **`atomsOK_asLA`** (`i < J n`), **`atomsOK_asGA`**; every expression below `2^Z`, `Z = ZT n p`
 (`caE_lt`, `cpE_lt`, `cnE_lt`, `c0E_lt`, `cgE_lt`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12n

open Exec Gen Refined W12m


theorem eS_le4096 (n p l : ℕ) : Bin.PrmB.eS n p l ≤ 4096 * (n + p + 1) := by
  have h1 := Bin.PrmB.eS_le n p l
  have hJ := Prm.J_le n
  have hc : Prm.cJ n ≤ Prm.J n + 1 := _root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self _
  have hl : Prm.lam n p ≤ ellN n p + 1 := _root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self _
  have he : ellN n p ≤ 2 + p + n := by have := _root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self (n + 1); unfold ellN; omega
  unfold Bin.PrmB.eP Bin.PrmB.tP Prm.Dτ Prm.D Prm.inExp at h1
  omega

theorem kL_le (n i : ℕ) (hi : i ≤ Prm.J n) : AddrC.kL n i ≤ 2 ^ n := (Prm.ok n 0).hDmax i hi


/-- The prefix of ten atoms. -/
def asP (n p i : ℕ) : List ℕ := (asLA n p i).take 10

theorem atomsOK_asP (n p i : ℕ) (hi : i < Prm.J n) : AE.AtomsOK (n + p + 1) (asP n p i) caL := by
  have hr := rCh_le n p
  have hJ := Prm.J_le n
  have hk := kL_le n i (by omega)
  have hk1 := kL_le n (i + 1) (by omega)
  have hs1 := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 1)
  have hs2 := _root_.LinearQuerySynthesis.Gen.AsmT.s_le_top n (i + 1 + 1)
  have he := eS_le4096 n p (i + 1)
  have hn : 2 ^ n ≤ 2 ^ (1 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by rw [pow_one]; omega)
  intro j
  rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show n ≤ n + p + 1 by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' (n + p + 1))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show p ≤ n + p + 1 by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' (n + p + 1))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · exact hr
    · exact hr.trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show Prm.J n ≤ 180 * (n + p + 1) by omega).trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · (try simp only [pow_one] at *); omega
    · exact (show i ≤ 180 * (n + p + 1) by omega).trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hk.trans hn
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hs1.trans hn
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hs2.trans hn
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hk1.trans hn
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asP, asLA, caL, List.take, List.getD_cons_succ,
      List.getD_cons_zero, pow_one]
    · exact he
    · exact he.trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;>
      simp only [asP, asLA, List.take, List.getD_cons_succ, List.getD_nil, zero_le]

set_option maxRecDepth 100000 in
/--  The bound of `nB` and of `nE` at a level. -/
theorem nBE_le (n p i : ℕ) (hi : i < Prm.J n) :
    WireC.nB n p i ≤ 2 ^ (387 * (n + p + 1)) ∧ WireCA.nE n p (RS.rCh n p) i ≤ 2 ^ (409 * (n + p + 1)) := by
  have hA := atomsOK_asP n p i hi
  have e0 := AE.sound (by omega) hA (ge cnE 0)
  have e1 := AE.sound (by omega) hA (ge cnE 1)
  rw [cn0_st] at e0
  rw [cn1_st] at e1
  have v0 : (ge cnE 0).eval (asP n p i) = WireC.nB n p i := by
    rw [ge_eval _ _ (by decide), show asP n p i = [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i,
      Prm.s n (i + 1 + 1), AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] from rfl, cnE_val]; rfl
  have v1 : (ge cnE 1).eval (asP n p i) = WireCA.nE n p (RS.rCh n p) i := by
    rw [ge_eval _ _ (by decide), show asP n p i = [n, p, RS.rCh n p, Prm.J n, i, AddrC.kL n i, AddrC.sL n i,
      Prm.s n (i + 1 + 1), AddrC.kL n (i + 1), Bin.PrmB.eS n p (i + 1)] from rfl, cnE_val]; rfl
  rw [v0] at e0
  rw [v1] at e1
  have h404 : 2 ^ (404 * (n + p + 1)) ≤ 2 ^ (409 * (n + p + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have f1 : WireCA.nE n p (RS.rCh n p) i ≤ 2 ^ (404 * (n + p + 1)) := by simpa using e1.2 (by decide)
  exact ⟨by simpa using e0.2 (by decide), f1.trans h404⟩

set_option maxRecDepth 100000 in
theorem iB0_le (n p : ℕ) : WireC.iB n p (RS.rCh n p) 0 ≤ 3412 * (n + p + 1) := by
  have e0 := AE.sound (by omega) (atomsOK_asT n p) (ge c0E 0)
  have hst : (ge c0E 0).st caT = (3412, 1, 749, 1) := by decide
  rw [hst] at e0
  have v0 : (ge c0E 0).eval (asT n p) = WireC.iB n p (RS.rCh n p) 0 := by
    rw [ge_eval _ _ (by decide), show asT n p = [n, p, RS.rCh n p, Prm.J n, Prm.d₀ n, Prm.s n 1] from rfl, c0E_val]
    rfl
  rw [v0] at e0
  simpa using e0.1 (by decide)

theorem two_pow_mul_le {a b c : ℕ} (h : a + b ≤ c) : 2 ^ a * 2 ^ b ≤ 2 ^ c := by
  rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) h

theorem iB_le_aux (n p : ℕ) : ∀ i, i ≤ Prm.J n →
    WireC.iB n p (RS.rCh n p) i ≤ 3412 * (n + p + 1) + i * 2 ^ (387 * (n + p + 1))
  | 0, _ => by simpa using iB0_le n p
  | i + 1, hi => by
    have ih := iB_le_aux n p i (by omega)
    have hb := (nBE_le n p i (by omega)).1
    show WireC.iB n p (RS.rCh n p) i + WireC.nB n p i ≤ _
    have e : (i + 1) * 2 ^ (387 * (n + p + 1)) = i * 2 ^ (387 * (n + p + 1)) + 2 ^ (387 * (n + p + 1)) := by
      rw [add_mul, one_mul]
    omega

theorem ocA_le_aux (n p : ℕ) : ∀ i, i ≤ Prm.J n →
    WireCA.oc n p (RS.rCh n p) i ≤ WireC.iB n p (RS.rCh n p) (Prm.J n) + 2 + i * 2 ^ (409 * (n + p + 1))
  | 0, _ => by show WireC.iB n p (RS.rCh n p) (Prm.J n) + 2 ≤ _; omega
  | i + 1, hi => by
    have ih := ocA_le_aux n p i (by omega)
    have hb := (nBE_le n p i (by omega)).2
    show WireCA.oc n p (RS.rCh n p) i + WireCA.nE n p (RS.rCh n p) i ≤ _
    have e : (i + 1) * 2 ^ (409 * (n + p + 1)) = i * 2 ^ (409 * (n + p + 1)) + 2 ^ (409 * (n + p + 1)) := by
      rw [add_mul, one_mul]
    omega

theorem J_pow (n p : ℕ) : Prm.J n ≤ 2 ^ (9 * (n + p + 1)) := by
  have hJ := Prm.J_le n
  have h1 : n + p + 1 < 2 ^ (n + p + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (8 + (n + p + 1)) ≤ 2 ^ (9 * (n + p + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at h2
  omega

theorem pow_bound1 (T i Jv x : ℕ) (hT : 1 ≤ T) (hi : i ≤ Jv) (hJ : Jv ≤ 2 ^ (9 * T))
    (hx : x ≤ 3412 * T + i * 2 ^ (387 * T)) : x ≤ 2 ^ (397 * T) := by
  have a1 : 3412 * T ≤ 2 ^ (396 * T) := by
    have : T < 2 ^ T := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + T) ≤ 2 ^ (396 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_add] at h2; omega
  have a2 : i * 2 ^ (387 * T) ≤ 2 ^ (396 * T) :=
    calc i * 2 ^ (387 * T) ≤ 2 ^ (9 * T) * 2 ^ (387 * T) := Nat.mul_le_mul_right _ (hi.trans hJ)
      _ ≤ 2 ^ (396 * T) := two_pow_mul_le (by omega)
  have a3 : 2 ^ (396 * T) + 2 ^ (396 * T) ≤ 2 ^ (397 * T) := by
    have : 2 ^ (396 * T + 1) ≤ 2 ^ (397 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this; omega
  omega

theorem pow_bound2 (T i Jv x C : ℕ) (hT : 1 ≤ T) (hi : i ≤ Jv) (hJ : Jv ≤ 2 ^ (9 * T))
    (hC : C ≤ 2 ^ (397 * T)) (hx : x ≤ C + 2 + i * 2 ^ (409 * T)) : x ≤ 2 ^ (420 * T) := by
  have a2 : i * 2 ^ (409 * T) ≤ 2 ^ (418 * T) :=
    calc i * 2 ^ (409 * T) ≤ 2 ^ (9 * T) * 2 ^ (409 * T) := Nat.mul_le_mul_right _ (hi.trans hJ)
      _ ≤ 2 ^ (418 * T) := two_pow_mul_le (by omega)
  have a1 : 2 ^ (397 * T) ≤ 2 ^ (418 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a0 : 2 ≤ 2 ^ (418 * T) := by
    have : 2 ^ 1 ≤ 2 ^ (418 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have a3 : 2 ^ (418 * T) * 2 ^ 2 ≤ 2 ^ (420 * T) := two_pow_mul_le (by omega)
  omega

theorem iB_le (n p i : ℕ) (hi : i ≤ Prm.J n) : WireC.iB n p (RS.rCh n p) i ≤ 2 ^ (397 * (n + p + 1)) :=
  pow_bound1 (n + p + 1) i (Prm.J n) _ (by omega) hi (J_pow n p) (iB_le_aux n p i hi)

theorem ocA_le (n p i : ℕ) (hi : i ≤ Prm.J n) : WireCA.oc n p (RS.rCh n p) i ≤ 2 ^ (420 * (n + p + 1)) :=
  pow_bound2 (n + p + 1) i (Prm.J n) _ _ (by omega) hi (J_pow n p) (iB_le n p (Prm.J n) le_rfl)
    (ocA_le_aux n p i hi)

theorem atomsOK_asLA (n p i : ℕ) (hi : i < Prm.J n) : AE.AtomsOK (n + p + 1) (asLA n p i) caL := by
  have hP := atomsOK_asP n p i hi
  have hb1 := iB_le n p i (by omega)
  have hb2 := ocA_le n p i (by omega)
  have hb3 := iB_le n p (Prm.J n) le_rfl
  have p1 : 2 ^ (397 * (n + p + 1)) ≤ 2 ^ (1024 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by
    rw [pow_one]; omega)
  have p2 : 2 ^ (420 * (n + p + 1)) ≤ 2 ^ (2048 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by
    rw [pow_one]; omega)
  intro j
  by_cases hj : j < 10
  · have h := hP j
    have e : (asP n p i).getD j 0 = (asLA n p i).getD j 0 := by
      unfold asP; rw [List.getD_eq_getElem _ _ (by simp [asLA]; omega),
        List.getD_eq_getElem _ _ (by simp [asLA]; omega)]; simp
    rw [e] at h; exact h
  · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j
    all_goals try omega
    · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asLA, caL, List.getD_cons_succ, List.getD_cons_zero] at *
      · simp [AE.dInf] at h
      · exact hb1.trans p1
    · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asLA, caL, List.getD_cons_succ, List.getD_cons_zero] at *
      · simp [AE.dInf] at h
      · exact hb2.trans p2
    · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asLA, caL, List.getD_cons_succ, List.getD_cons_zero] at *
      · simp [AE.dInf] at h
      · exact hb3.trans p1
    · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
        simp only [asLA, caL, List.getD_cons_succ, List.getD_nil, AE.nb, AE.dInf] at h ⊢ <;> omega

theorem atomsOK_asGA (n p : ℕ) : AE.AtomsOK (n + p + 1) (asGA n p) caG := by
  have hr := rCh_le n p
  have hJ := Prm.J_le n
  have hb3 := iB_le n p (Prm.J n) le_rfl
  have p1 : 2 ^ (397 * (n + p + 1)) ≤ 2 ^ (1024 * (n + p + 1) ^ 1) := Nat.pow_le_pow_right (by norm_num) (by
    rw [pow_one]; omega)
  intro j
  rcases j with _ | _ | _ | _ | _ | j
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asGA, caG, List.getD_cons_zero, pow_one]
    · omega
    · exact (show n ≤ n + p + 1 by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' (n + p + 1))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asGA, caG, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · omega
    · exact (show p ≤ n + p + 1 by omega).trans (by simpa using _root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' (n + p + 1))
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asGA, caG, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · exact hr
    · exact hr.trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun _ => ?_, fun _ => ?_⟩ <;> simp only [asGA, caG, List.getD_cons_succ, List.getD_cons_zero, pow_one]
    · omega
    · exact (show Prm.J n ≤ 180 * (n + p + 1) by omega).trans (_root_.LinearQuerySynthesis.Gen.AE.le_two_pow_self' _)
  · refine ⟨fun h => ?_, fun _ => ?_⟩ <;> simp only [asGA, caG, List.getD_cons_succ, List.getD_cons_zero] at *
    · simp [AE.dInf] at h
    · exact hb3.trans p1
  · refine ⟨fun h => ?_, fun h => ?_⟩ <;>
      simp only [asGA, caG, List.getD_cons_succ, List.getD_nil, AE.nb, AE.dInf] at h ⊢ <;> omega

theorem atomsOK_take {T : ℕ} {as : List ℕ} {ca : List AE.SB} (h : AE.AtomsOK T as ca) (k : ℕ) :
    AE.AtomsOK T (as.take k) ca := by
  intro j
  obtain ⟨h1, h2⟩ := h j
  by_cases hj : j < k ∧ j < as.length
  · have e : (as.take k).getD j 0 = as.getD j 0 := by
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hj.2]; simp
    rw [e]; exact ⟨h1, h2⟩
  · have e : (as.take k).getD j 0 = 0 := List.getD_eq_default _ _ (by simp; omega)
    rw [e]; exact ⟨fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩

/-- The prefix of nine atoms (before `eS (i+1)`). -/
def asQ (n p i : ℕ) : List ℕ := (asP n p i).take 9

theorem atomsOK_asQ (n p i : ℕ) (hi : i < Prm.J n) : AE.AtomsOK (n + p + 1) (asQ n p i) caL :=
  atomsOK_take (atomsOK_asP n p i hi) 9

/-! ### Below the width -/

theorem caE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ caE, e.Lt (asLA n p i) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asLA n p i hi) (by decide) caE_wf caE_mx
theorem cpE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ cpE, e.Lt (asQ n p i) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asQ n p i hi) (by decide) cpE_wf cpE_mx
theorem cnE_lt (n p i : ℕ) (hi : i < Prm.J n) : ∀ e ∈ cnE, e.Lt (asP n p i) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asP n p i hi) (by decide) cnE_wf cnE_mx
theorem c0E_lt (n p : ℕ) : ∀ e ∈ c0E, e.Lt (asT n p) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asT n p) (by decide) c0E_wf c0E_mx
theorem cgE_lt (n p : ℕ) : ∀ e ∈ cgE, e.Lt (asGA n p) (ZT n p) :=
  lt_of_staticL (by omega) (atomsOK_asGA n p) (by decide) cgE_wf cgE_mx

end W12n

end IBC

end LinearQuerySynthesis

