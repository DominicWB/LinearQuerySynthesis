import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gc.Cb8

set_option autoImplicit false

/-! Supporting definitions and lemmas (`tabsW`, `tabW_spec`, `tabsW_spec`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gc

open Exec Gen Refined W1jB W1ga

/-- The tables of a list, one after the other. -/
def tabsW (B a : ℕ) : List (ℕ × TK) → Prog
  | [] => .skip
  | it :: its => .seq (tabW B a it.1 it.2) (tabsW B a its)

/-- **One level table.** -/
theorem tabW_spec (B a Y n p A : ℕ) (tk : TK) (htk : TKok tk) (hY : B + 128 + ScC < 2 ^ Y)
    (ha : a + 8 < 2 ^ Y) (hA : A < 2 ^ Y) (hAa : A < a + 1 ∨ a + 7 < A) (s : St) (hb : LvBase B a n p s)
    (hcnt : s.reg (B + 14) = (Prm.J n : ℤ)) (h0 : ∀ i, s.arr A i = 0) :
    (LvBase B a n p ((tabW B a A tk).run s).val ∧
      (∀ i, ((tabW B a A tk).run s).val.arr A i = if i < Prm.J n then fT n p tk i else 0) ∧
      (∀ A', A' ≠ A → ((tabW B a A tk).run s).val.arr A' = s.arr A') ∧
      (∀ j, KeptB B j → ((tabW B a A tk).run s).val.reg j = s.reg j) ∧
      ((tabW B a A tk).run s).val.out = s.out) ∧ ((tabW B a A tk).run s).cost ≤ cTab n p Y := by
  set Z := ZT n p with hZdef
  have hZe : Z = 1048576 * (n + p + 1) + 2 := by rw [hZdef]; unfold ZT; simp only [pow_one]
  set Yw := Y + Z with hYw
  have hYle : ∀ x, x < 2 ^ Y → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZle : ∀ x, x < 2 ^ Z → x < 2 ^ Yw := fun x hx =>
    lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hZpow : Z < 2 ^ Z := Nat.lt_two_pow_self
  have hJ := Prm.J_le n
  let I : St → Prop := fun t => LvBase B a n p t ∧ (∀ A', A' ≠ A → t.arr A' = s.arr A') ∧
    (∀ j, KeptB B j → t.reg j = s.reg j) ∧ t.out = s.out
  have hIa : ∀ t i x, I t → I (t.setArr A i x) := fun t i x ⟨⟨harr, r1, r2, r3, r4, r5, r6, r7, r8⟩, ta, tr, to'⟩ =>
    ⟨⟨fun i' hi m h1 h2 => by rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ (by omega)]; exact harr i' hi m h1 h2, r1, r2, r3, r4, r5, r6, r7,
      r8⟩, fun A' hA' => by rw [_root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other _ _ _ hA']; exact ta A' hA', tr, to'⟩
  have hIr : ∀ t x, I t → I (t.setReg (B + 12) x) := fun t x ⟨⟨harr, r1, r2, r3, r4, r5, r6, r7, r8⟩, ta, tr, to'⟩ =>
    ⟨⟨harr, by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r1], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r2],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r3], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r4],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r5], by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r6],
      by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r7], fun m h1 h2 => by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), r8 m h1 h2]⟩,
      ta, fun j hj => by unfold KeptB at hj; rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (by omega), tr j (by unfold KeptB; omega)], to'⟩
  have hbody : ∀ k < Prm.J n, Triple (fun t => I t ∧ t.reg (B + 12) = k) (bodyT B a tk)
      (fun t t' => I t' ∧ t'.reg (B + 12) = k ∧ t'.reg (B + 13) = fT n p tk k ∧ t'.arr A = t.arr A) (cBody n p Y) :=
    fun k hk t ⟨⟨tb, ta, tr, to'⟩, tj⟩ => by
      obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, bc⟩ := bodyT_spec B a Y n p k tk htk hY ha hk t tb tj
      exact ⟨⟨⟨b1, fun A' hA' => by rw [b4]; exact ta A' hA', fun j hj => by rw [b5 j hj, tr j hj], by rw [b6, to']⟩,
        b2, b3, by rw [b4]⟩, bc⟩
  obtain ⟨⟨⟨f1, f2, f3, f4⟩, f5⟩, fc⟩ := wrLoop_spec A (B + 12) (B + 13) (B + 14) (bodyT B a tk) (Prm.J n) Yw Z
    (cBody n p Y) (fT n p tk) I (by omega) (hYle _ hA) (hYle _ (by omega)) (hYle _ (by omega)) (hYle _ (by omega))
    (hZle _ (lt_of_le_of_lt (by omega) hZpow)) (by omega) (fun k hk => fT_lt n p tk htk k hk) hIa hIr hbody s
    ⟨⟨hb, fun _ _ => rfl, fun _ _ => rfl, rfl⟩, hcnt, h0⟩
  refine ⟨⟨f1, f5, f2, f3, f4⟩, fc.trans ?_⟩
  unfold cTab; rw [← hZdef, ← hYw]

/-- **A list of level tables.** -/
theorem tabsW_spec (B a Y n p : ℕ) (hY : B + 128 + ScC < 2 ^ Y) (ha : a + 8 < 2 ^ Y) :
    ∀ (its : List (ℕ × TK)) (s : St), (∀ it ∈ its, TKok it.2 ∧ it.1 < 2 ^ Y ∧ (it.1 < a + 1 ∨ a + 7 < it.1)) →
      (its.map Prod.fst).Nodup → (∀ it ∈ its, ∀ i, s.arr it.1 i = 0) → LvBase B a n p s →
      s.reg (B + 14) = (Prm.J n : ℤ) →
      (LvBase B a n p ((tabsW B a its).run s).val ∧
        (∀ it ∈ its, ∀ i, ((tabsW B a its).run s).val.arr it.1 i = if i < Prm.J n then fT n p it.2 i else 0) ∧
        (∀ A, A ∉ its.map Prod.fst → ((tabsW B a its).run s).val.arr A = s.arr A) ∧
        (∀ j, KeptB B j → ((tabsW B a its).run s).val.reg j = s.reg j) ∧
        ((tabsW B a its).run s).val.out = s.out) ∧ ((tabsW B a its).run s).cost ≤ its.length * cTab n p Y
  | [], s, _, _, _, hb, _ => ⟨⟨hb, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl, fun _ _ => rfl, rfl⟩,
      by simp [tabsW]⟩
  | it :: its, s, hok, hnd, h0, hb, hcnt => by
    have hok1 := hok it (List.mem_cons_self ..)
    obtain ⟨⟨t1, t2, t3, t4, t5⟩, tc⟩ := tabW_spec B a Y n p it.1 it.2 hok1.1 hY ha hok1.2.1 hok1.2.2 s hb hcnt
      (h0 it (List.mem_cons_self ..))
    generalize hs1 : ((tabW B a it.1 it.2).run s).val = s1 at t1 t2 t3 t4 t5
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    have hne : ∀ it' ∈ its, it'.1 ≠ it.1 := fun it' h' he => hnot ⟨it', h', he⟩
    obtain ⟨⟨u1, u2, u3, u4, u5⟩, uc⟩ := tabsW_spec B a Y n p hY ha its s1 (fun it' h' => hok it' (List.mem_cons_of_mem _ h'))
      hnd' (fun it' h' i => by rw [t3 _ (hne it' h'), h0 it' (List.mem_cons_of_mem _ h')]) t1
      (by rw [t4 _ (by unfold KeptB; omega), hcnt])
    have hv : ((tabsW B a (it :: its)).run s).val = ((tabsW B a its).run s1).val := by
      show ((Prog.seq (tabW B a it.1 it.2) (tabsW B a its)).run s).val = _
      rw [run_seq_val, hs1]
    have hc : ((tabsW B a (it :: its)).run s).cost = ((tabW B a it.1 it.2).run s).cost + ((tabsW B a its).run s1).cost := by
      show ((Prog.seq (tabW B a it.1 it.2) (tabsW B a its)).run s).cost = _
      rw [run_seq_cost, hs1]
    rw [hv, hc]
    refine ⟨⟨u1, fun it' h' i => ?_, fun A hA => ?_, fun j hj => by rw [u4 j hj, t4 j hj], by rw [u5, t5]⟩, ?_⟩
    · rcases List.mem_cons.1 h' with rfl | h'
      · rw [u3 _ (fun hm => by
          obtain ⟨it'', h'', he⟩ := List.mem_map.1 hm
          exact hnot ⟨it'', h'', he⟩), t2]
      · exact u2 it' h' i
    · simp only [List.map_cons, List.mem_cons, not_or] at hA
      rw [u3 A hA.2, t3 A hA.1]
    · simp only [List.length_cons]; rw [Nat.add_mul, one_mul]; omega

end W1gc

end IBC

end LinearQuerySynthesis

