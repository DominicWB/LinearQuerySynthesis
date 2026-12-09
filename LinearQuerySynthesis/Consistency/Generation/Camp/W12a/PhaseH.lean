import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.LadderH
import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Main

set_option autoImplicit false

/-!  # The phases of the hinted program (setup, the single test, `x = c mod P_T` at any level) -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

theorem U_gen (R X : ℕ) : U R (R + X + 2) ≤ 2 * U R (R + 2) + 32 * X ^ 2 := by
  unfold U; nlinarith [sq_nonneg ((2 * R + 3 : ℤ) - X)]

theorem mon1 (W Z : ℕ) : max ((W : ℤ) - (Z : ℤ)) 0 = ((W - Z : ℕ) : ℤ)  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1x.max_sub_zero, *]
theorem mon3 (W x : ℕ) : W - (W - x) = min W x := by omega
theorem mon2 (W x : ℕ) : max ((W : ℤ) - ((W - x : ℕ) : ℤ)) 0 = ((min W x : ℕ) : ℤ) := by omega

/-- **Phase (0), hinted.** -/
theorem setupH_spec {b a R : ℕ} (hbR : b + 30 < 2 ^ R) (haR : a + 2 < 2 ^ R) {s : St} {c : ℤ} {W Zl : ℕ}
    (hc : s.reg (b + 8) = c) (hW : s.reg (b + 1) = W) (h4 : s.reg 4 = Zl) (hWR : W + 1 < 2 ^ R) :
    ((setupH b a).run s).val.reg (b + 9) = (if c < 0 then 1 else 0) ∧
    ((setupH b a).run s).val.reg (b + 10) = (c.natAbs : ℤ) ∧
    ((setupH b a).run s).val.reg (b + 19) = ((min W Zl : ℕ) : ℤ) ∧
    ((setupH b a).run s).val.reg (b + 11) = 2 ∧ ((setupH b a).run s).val.reg (b + 12) = 1 ∧
    ((setupH b a).run s).val.reg (b + 13) = 0 ∧ ((setupH b a).run s).val.reg (b + 14) = 1 ∧
    ((setupH b a).run s).val.reg (b + 16) = ((W + 1 : ℕ) : ℤ) ∧ ((setupH b a).run s).val.arr a 0 = 2 ∧
    ((setupH b a).run s).cost ≤ 12 * U R (R + (c.natAbs.size + Zl.size) + 2) := by
  have hR2 : 30 < 2 ^ R := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hc, Op.app]
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hc, Op.app]
    exact sgn_abs c
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run, seqs_nil_val,
      _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hW, h4, Op.app, mon1, mon3]
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne]
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_self, sR_ne, hW, Op.app]
    push_cast; ring
  · simp (disch := omega) only [setupH, seqs_val, opI_run, opR_run, opIR_run, mvI_run, wrA_run,
      seqs_nil_val, sR_self, sR_ne]
    simp
  · set V := R + (c.natAbs.size + Zl.size) + 2 with hV
    have hRV : 2 ^ R ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcV : c.natAbs.size ≤ V := by omega
    have hZV : (Zl : ℤ).natAbs.size ≤ V := by rw [sz_nat]; omega
    have hWV : ((W : ℤ)).natAbs.size ≤ V := by rw [sz_nat]; have := nsz (show W < 2 ^ R by omega); omega
    have hWZ : ((W - Zl : ℕ) : ℤ).natAbs.size ≤ V := by
      rw [sz_nat]; have := nsz (show W - Zl < 2 ^ R by omega); omega
    have hg : ∀ p : Prop, [Decidable p] → (if p then (1 : ℤ) else 0).natAbs.size ≤ V := by
      intro p _
      split
      · simp; omega
      · simp
    have hgs : ∀ p : Prop, [Decidable p] →
        ((if p then (1 : ℤ) else 0) + (if p then 1 else 0)).natAbs.size ≤ V := by
      intro p _
      have : ((if p then (1 : ℤ) else 0) + (if p then 1 else 0)).natAbs < 2 ^ 2 := by split <;> simp
      have := Nat.size_le.2 this; omega
    have hz : (Int.natAbs 0).size ≤ V := by simp
    have h2v : (Int.natAbs 2).size ≤ V := by rw [show (Int.natAbs 2).size = 2 by rfl]; omega
    have hg2 : ∀ p : Prop, [Decidable p] →
        (1 - ((if p then (1 : ℤ) else 0) + (if p then 1 else 0))).natAbs.size ≤ V := by
      intro p _; split <;> simp <;> omega
    refine (blk_cost (R := R) (V := V) _ s ?_).trans (by simp)
    simp only [Blk]
    refine ⟨opI_cost ?_ ?_ ?_ ?_, opR_cost ?_ ?_ ?_ ?_ ?_, opIR_cost ?_ ?_ ?_ ?_, opR_cost ?_ ?_ ?_ ?_ ?_,
      opR_cost ?_ ?_ ?_ ?_ ?_, opR_cost ?_ ?_ ?_ ?_ ?_,
      mvI_cost ?_ ?_, mvI_cost ?_ ?_, mvI_cost ?_ ?_, mvI_cost ?_ ?_, opI_cost ?_ ?_ ?_ ?_, wrA_cost ?_ ?_ ?_ ?_ ?_,
      trivial⟩
    all_goals first
      | exact nsz (by omega)
      | (simp (disch := omega) only [opI_run, opR_run, opIR_run, mvI_run, sR_self, sR_ne, hc, hW, h4, Op.app,
          mon1]
         first
           | exact hcV
           | exact hZV
           | exact hWV
           | exact hWZ
           | exact hg _
           | exact hg2 _
           | exact hgs _
           | exact hz
           | exact h2v)

set_option hygiene false in
/-- Closes the name and value bounds of one instruction of `midH`. -/
local macro "mclose" : tactic => `(tactic| first
  | exact nsz (by omega)
  | exact f0
  | (simp (disch := omega) only [sR_self, sR_ne, h1, h10, h11, h12, mon1]
     first | exact fA | exact fP | exact fW | exact fE | exact fg _ | exact fs _ _ | exact f0)
  | (simp (disch := omega) only [sR_self, sR_ne, h1, h5, h10, h11, h12, mon1]
     first | exact fZ | exact fWZ | exact fW | exact f0))

/-- **The single test, done** (`|c| < P_T₁` or `W ≤ 2^T₁`): `go := 0`, nothing else changes. -/
theorem midH_done {b a R T1 W A : ℕ} (hbR : b + 30 < 2 ^ R) (hWR : W + 1 < 2 ^ R) (hT1 : T1 ≤ R) {s : St}
    (h10 : s.reg (b + 10) = (A : ℤ)) (h1 : s.reg (b + 1) = (W : ℤ)) (h11 : s.reg (b + 11) = (2 : ℤ) ^ 2 ^ T1)
    (h12 : s.reg (b + 12) = (2 : ℤ) ^ T1)
    (hd : (A : ℤ) < (2 : ℤ) ^ 2 ^ T1 ∨ (W : ℤ) ≤ (2 : ℤ) ^ T1) :
    ((midH b a).run s).val.reg (b + 14) = 0 ∧
    (∀ r, r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 20 → ((midH b a).run s).val.reg r = s.reg r) ∧
    ((midH b a).run s).val.arr = s.arr ∧
    ((midH b a).run s).cost ≤ 7 * U R (R + (A.size + 2 ^ T1) + 2) := by
  have hnz : (if (A : ℤ) < (2 : ℤ) ^ 2 ^ T1 then (1 : ℤ) else 0) + (if (W : ℤ) ≤ (2 : ℤ) ^ T1 then 1 else 0) ≠ 0 := by
    rcases hd with h | h
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; split <;> omega
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, h10, h11, h12, h1, Op.app, eq_false hnz, ↓reduceIte, ne_eq, not_true_eq_false]
  · intro r h14 h15 h20
    simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, h10, h11, h12, h1, Op.app, eq_false hnz, ↓reduceIte, ne_eq, not_true_eq_false]
  · simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, sR_arr, h10, h11, h12, h1, Op.app, eq_false hnz, ↓reduceIte, ne_eq, not_true_eq_false]
  · set V := R + (A.size + 2 ^ T1) + 2
    have hT2 : T1 < 2 ^ T1 := Nat.lt_two_pow_self
    have fA : ((A : ℤ)).natAbs.size ≤ V := by rw [sz_nat]; omega
    have fP : ((2 : ℤ) ^ 2 ^ T1).natAbs.size ≤ V := by rw [sz_pow2]; omega
    have fE : ((2 : ℤ) ^ T1).natAbs.size ≤ V := by rw [sz_pow2]; omega
    have fW : ((W : ℤ)).natAbs.size ≤ V := by rw [sz_nat]; have := nsz (show W < 2 ^ R by omega); omega
    have fg : ∀ p : Prop, [Decidable p] → (if p then (1 : ℤ) else 0).natAbs.size ≤ V := by
      intro p _
      split
      · simp; omega
      · simp
    have fs : ∀ p q : Prop, [Decidable p] → [Decidable q] →
        ((if p then (1 : ℤ) else 0) + (if q then 1 else 0)).natAbs.size ≤ V := by
      intro p q _ _
      have : ((if p then (1 : ℤ) else 0) + (if q then 1 else 0)).natAbs < 2 ^ 2 := by split <;> split <;> simp
      have := Nat.size_le.2 this; omega
    have f0 : ((0 : ℤ)).natAbs.size ≤ V := by simp
    have heq := eq_false hnz
    have hok : Ok R V (midH b a) s := by
      simp (disch := omega) only [Ok, midH, Prog.seqs, Arg.val, Arg.cost, opR_run, opI_run, sR_self, sR_ne,
        h10, h11, h12, h1, Op.app, heq, ↓reduceIte, ne_eq, not_true_eq_false, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> mclose)
        | (apply ok_opI <;> mclose)
        | exact acc1_le (nsz (by omega)) f0
    have hsz : sz (midH b a) = 7 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- **The single test, not done** (`|c| ≥ P_T₁` and `2^T₁ < W`): `go := 1`, the target becomes
`min (W, Zh)`. -/
theorem midH_nd {b a R T1 W A Zh : ℕ} (hbR : b + 30 < 2 ^ R) (hWR : W + 1 < 2 ^ R) (hT1 : T1 ≤ R) {s : St}
    (h10 : s.reg (b + 10) = (A : ℤ)) (h1 : s.reg (b + 1) = (W : ℤ)) (h11 : s.reg (b + 11) = (2 : ℤ) ^ 2 ^ T1)
    (h12 : s.reg (b + 12) = (2 : ℤ) ^ T1) (h5 : s.reg 5 = (Zh : ℤ))
    (hn1 : ¬ (A : ℤ) < (2 : ℤ) ^ 2 ^ T1) (hn2 : ¬ (W : ℤ) ≤ (2 : ℤ) ^ T1) :
    ((midH b a).run s).val.reg (b + 14) = 1 ∧ ((midH b a).run s).val.reg (b + 19) = ((min W Zh : ℕ) : ℤ) ∧
    (∀ r, r ≠ b + 14 → r ≠ b + 15 → r ≠ b + 19 → r ≠ b + 20 → ((midH b a).run s).val.reg r = s.reg r) ∧
    ((midH b a).run s).val.arr = s.arr ∧
    ((midH b a).run s).cost ≤ 7 * U R (R + (A.size + 2 ^ T1 + Zh.size) + 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, h10, h11, h12, h1, h5, Op.app, hn1, hn2, ↓reduceIte, add_zero, ne_eq, one_ne_zero,
      not_false_eq_true]
  · simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, h10, h11, h12, h1, h5, Op.app, hn1, hn2, ↓reduceIte, add_zero, ne_eq, one_ne_zero, not_false_eq_true, mon1, mon3]
  · intro r r14 r15 r19 r20
    simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, h10, h11, h12, h1, h5, Op.app, hn1, hn2, ↓reduceIte, add_zero, ne_eq, one_ne_zero,
      not_false_eq_true]
  · simp (disch := omega) only [midH, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val, opR_run, opI_run,
      sR_self, sR_ne, sR_arr, h10, h11, h12, h1, h5, Op.app, hn1, hn2, ↓reduceIte, add_zero, ne_eq,
      one_ne_zero, not_false_eq_true]
  · set V := R + (A.size + 2 ^ T1 + Zh.size) + 2
    have hT2 : T1 < 2 ^ T1 := Nat.lt_two_pow_self
    have fA : ((A : ℤ)).natAbs.size ≤ V := by rw [sz_nat]; omega
    have fP : ((2 : ℤ) ^ 2 ^ T1).natAbs.size ≤ V := by rw [sz_pow2]; omega
    have fE : ((2 : ℤ) ^ T1).natAbs.size ≤ V := by rw [sz_pow2]; omega
    have fW : ((W : ℤ)).natAbs.size ≤ V := by rw [sz_nat]; have := nsz (show W < 2 ^ R by omega); omega
    have fZ : ((Zh : ℤ)).natAbs.size ≤ V := by rw [sz_nat]; omega
    have fWZ : ((W - Zh : ℕ) : ℤ).natAbs.size ≤ V := by
      rw [sz_nat]; have := nsz (show W - Zh < 2 ^ R by omega); omega
    have f0 : ((0 : ℤ)).natAbs.size ≤ V := by simp
    have f1 : ((1 : ℤ)).natAbs.size ≤ V := by simp; omega
    have hok : Ok R V (midH b a) s := by
      simp (disch := omega) only [Ok, midH, Prog.seqs, Arg.val, Arg.cost, opR_run, opI_run, sR_self, sR_ne,
        h10, h11, h12, h1, h5, Op.app, hn1, hn2, ↓reduceIte, add_zero, ne_eq, one_ne_zero, not_false_eq_true,
        and_true, mon1]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> mclose)
        | (apply ok_opI <;> mclose)
        | exact acc1_le (nsz (by omega)) f1
    have hsz : sz (midH b a) = 7 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- **Phase (2) at any level `T`.** -/
theorem modG_spec {b a R T : ℕ} (hbR : b + 30 < 2 ^ R) (haR : a + 2 < 2 ^ R) (hTR : T ≤ R) {c : ℤ} {s : St}
    (h8 : s.reg (b + 8) = c) (h11 : s.reg (b + 11) = (2 : ℤ) ^ 2 ^ T)
    (h13 : s.reg (b + 13) = (T : ℤ)) (hLad : ∀ t ≤ T, s.arr a t = (2 : ℤ) ^ 2 ^ t) :
    OI b a (c % (2 : ℤ) ^ 2 ^ T).toNat T 0 ((modPh b a).run s).val ∧
      ((modPh b a).run s).cost ≤ 5 * U R (R + (c.natAbs.size + 2 ^ T) + 2) := by
  have hb := hbR; have ha := haR
  have hP : (0 : ℤ) < (2 : ℤ) ^ 2 ^ T := by positivity
  have hx0 := Int.emod_nonneg c hP.ne'
  have hx1 := Int.emod_lt_of_pos c hP
  have hxc : (((c % (2 : ℤ) ^ 2 ^ T).toNat : ℕ) : ℤ) = c % (2 : ℤ) ^ 2 ^ T := Int.toNat_of_nonneg hx0
  have hxlt : (c % (2 : ℤ) ^ 2 ^ T).toNat < 2 ^ 2 ^ T := by
    have : (((c % (2 : ℤ) ^ 2 ^ T).toNat : ℕ) : ℤ) < ((2 ^ 2 ^ T : ℕ) : ℤ) := by
      rw [hxc]; push_cast; exact hx1
    exact_mod_cast this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h13, Nat.sub_zero]
  · simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr]
    simp
  · intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, sR_arr, Op.app, h8, h11, Nat.sub_zero, chunk_top _ _ hxlt]
    simp only [Int.toNat_zero, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self, hxc]
  · intro t ht
    simp (disch := omega) only [modPh, Prog.seqs, run_seq_val, skip_val, opR_run, mvI_run, wrA_run, mvR_run,
      sR_self, sR_ne, sA_reg, sR_arr, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other]
    exact hLad t ht
  · set V := R + (c.natAbs.size + 2 ^ T) + 2
    have hT2 : T < 2 ^ T := Nat.lt_two_pow_self
    have fc : (c).natAbs.size ≤ V := by omega
    have fP : ((2 : ℤ) ^ 2 ^ T).natAbs.size ≤ V := by rw [sz_pow2]; omega
    have fx : (c % (2 : ℤ) ^ 2 ^ T).natAbs.size ≤ V := by
      rw [← hxc, sz_nat]; have := Nat.size_le.2 hxlt; omega
    have fT : ((T : ℕ) : ℤ).natAbs.size ≤ V := by rw [sz_nat]; have := size_le_self T; omega
    have f0 : ((0 : ℤ)).natAbs.size ≤ V := by simp
    have f1 : ((1 : ℤ)).natAbs.size ≤ V := by simp; omega
    have hok : Ok R V (modPh b a) s := by
      simp (disch := omega) only [Ok, modPh, Prog.seqs, opR_run, mvI_run, wrA_run, mvR_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr,
          h8, h11, h13, Op.app, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [h8, h11]; assumption))
        | (apply ok_mvI <;> first | exact nsz (by omega) | assumption)
        | (apply ok_mvR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h13]; assumption))
        | (apply ok_wrA <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_self, sR_ne]; assumption))
    have hsz : sz (modPh b a) = 5 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

theorem sum_rev_two_pow_lt (n : ℕ) : ∑ j ∈ Finset.range n, 2 ^ (n - 1 - j) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have e : ∑ j ∈ Finset.range n, 2 ^ (n + 1 - 1 - (j + 1)) = ∑ j ∈ Finset.range n, 2 ^ (n - 1 - j) :=
      Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [e, pow_succ, show n + 1 - 1 - 0 = n by omega]
    omega

/-- **The split costs `≤ (7T + 17·2^T) U_s + 1152 · 4^T`** (geometric over the levels). -/
theorem split_sum_geo (R T : ℕ) (hTR : T < 2 ^ (R + 1)) :
    ∑ j ∈ Finset.range T, (cN T 1 + (4 * U R (R + 2) + U R (R + 2 * 2 ^ (T - j - 1) + 2) +
        2 ^ j * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - j - 1) + 2)))) ≤
      (7 * T + 17 * 2 ^ T) * U R (R + 2) + 1152 * 4 ^ T := by
  have hRR : 2 ^ (R + 1) ≤ 2 ^ (R + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : cN T 1 ≤ U R (R + 2) := cN_le_U (Nat.size_le.2 (by omega))
  calc ∑ j ∈ Finset.range T, (cN T 1 + (4 * U R (R + 2) + U R (R + 2 * 2 ^ (T - j - 1) + 2) +
        2 ^ j * (U R (R + 2) + 8 * U R (R + 2 * 2 ^ (T - j - 1) + 2))))
      ≤ ∑ j ∈ Finset.range T, (7 * U R (R + 2) + 17 * U R (R + 2) * 2 ^ j + 1152 * 2 ^ T * 2 ^ (T - 1 - j)) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_range] at hj
        have u1 := U_split R (2 ^ (T - j - 1))
        have p1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        have e1 : 2 ^ j * 2 ^ (T - j - 1) = 2 ^ (T - 1) := by rw [← pow_add]; congr 1; omega
        have e2 : T - j - 1 = T - 1 - j := by omega
        have p2 : 2 ^ (T - 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) (by omega)
        have p3 : 2 ^ (T - j - 1) ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) (by omega)
        have q1 : 2 ^ j * (2 ^ (T - j - 1)) ^ 2 ≤ 2 ^ T * 2 ^ (T - 1 - j) := by
          rw [sq, ← mul_assoc, e1, ← e2]; exact Nat.mul_le_mul_right _ p2
        have q2 : (2 ^ (T - j - 1)) ^ 2 ≤ 2 ^ T * 2 ^ (T - 1 - j) := by
          rw [sq, ← e2]; exact Nat.mul_le_mul_right _ p3
        have q3 : 2 ^ j * U R (R + 2 * 2 ^ (T - j - 1) + 2) ≤
            2 ^ j * (2 * U R (R + 2)) + 128 * (2 ^ j * (2 ^ (T - j - 1)) ^ 2) := by
          have := Nat.mul_le_mul_left (2 ^ j) u1
          nlinarith
        nlinarith
    _ = 7 * T * U R (R + 2) + 17 * U R (R + 2) * ∑ j ∈ Finset.range T, 2 ^ j +
          1152 * 2 ^ T * ∑ j ∈ Finset.range T, 2 ^ (T - 1 - j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.mul_sum, Finset.mul_sum]
        ring
    _ ≤ (7 * T + 17 * 2 ^ T) * U R (R + 2) + 1152 * 4 ^ T := by
        have h1 := sum_two_pow_lt T
        have h2 := sum_rev_two_pow_lt T
        have h3 : 17 * U R (R + 2) * ∑ j ∈ Finset.range T, 2 ^ j ≤ 17 * U R (R + 2) * 2 ^ T :=
          Nat.mul_le_mul_left _ h1.le
        have h4 : 1152 * 2 ^ T * ∑ j ∈ Finset.range T, 2 ^ (T - 1 - j) ≤ 1152 * 2 ^ T * 2 ^ T :=
          Nat.mul_le_mul_left _ h2.le
        have e : 1152 * 2 ^ T * 2 ^ T = 1152 * 4 ^ T := by
          rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        nlinarith

/-- The bits written at level `T`, from `|c| < 2^(2^T) ∨ W ≤ 2^T`. -/
theorem bits_okG (c : ℤ) (W T : ℕ) (hspec : c.natAbs < 2 ^ 2 ^ T ∨ W ≤ 2 ^ T) {j : ℕ} (hj : j < W) :
    (c % ((2 ^ W : ℕ) : ℤ)).toNat / 2 ^ j % 2 =
      if j < 2 ^ T then chunk (c % (2 : ℤ) ^ 2 ^ T).toNat 1 j else (if c < 0 then 1 else 0) := by
  have hcast : ((2 ^ W : ℕ) : ℤ) = (2 : ℤ) ^ W := by push_cast; ring
  rw [hcast]
  have h1 := bit_emod c hj
  split
  · next hjE =>
    rw [chunk_one]
    have h2 := bit_emod c hjE
    exact_mod_cast h1.trans h2.symm
  · next hjE =>
    rcases hspec with h | h
    · have h3 := bit_high c (j := j) h (by omega)
      rw [h3] at h1
      split
      · next hc => rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h1; exact_mod_cast h1
      · next hc => rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at h1; exact_mod_cast h1
    · omega

end CstW12a

end IBC

end LinearQuerySynthesis
