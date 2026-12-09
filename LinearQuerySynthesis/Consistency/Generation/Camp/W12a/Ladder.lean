import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Tool2

set_option autoImplicit false

/-!  # Phase (1), the ladder `P_{t+1} = P_t²` -/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC

/-- **The ladder invariant after `i` rounds** (`T` the stopping level). -/
def LI (b a A W T : ℕ) (i : ℕ) (s : St) : Prop :=
  s.reg (b + 13) = ((min i T : ℕ) : ℤ) ∧ s.reg (b + 11) = (2 : ℤ) ^ 2 ^ min i T ∧
    s.reg (b + 12) = (2 : ℤ) ^ min i T ∧ s.reg (b + 14) = (if i ≤ T then 1 else 0) ∧
    (∀ t ≤ min i T, s.arr a t = (2 : ℤ) ^ 2 ^ t) ∧ s.reg (b + 10) = (A : ℤ) ∧ s.reg (b + 1) = (W : ℤ)

theorem toNat_add_one (i : ℕ) : ((i : ℤ) + 1).toNat = i + 1 := by omega

theorem pow_sq (i : ℕ) : (2 : ℤ) ^ 2 ^ i * 2 ^ 2 ^ i = 2 ^ 2 ^ (i + 1) := by
  rw [← pow_add, pow_succ, mul_two]

theorem pow_dbl (i : ℕ) : (2 : ℤ) ^ i + 2 ^ i = 2 ^ (i + 1) := by rw [pow_succ, mul_two]

/-- The bounds used by every round. -/
structure LF (b a R V A W : ℕ) : Prop where
  hb : b + 30 < 2 ^ R
  ha : a + 2 < 2 ^ R
  hW : W + 1 < 2 ^ R
  hV : R + 2 * A.size + 2 ≤ V

theorem LF.T_le {b a R V A W : ℕ} (F : LF b a R V A W) : Tst A W ≤ R :=
  (tst_le_sizeW A W).trans (Nat.size_le.2 (by have := F.hW; omega))

theorem LF.pT {b a R V A W : ℕ} (F : LF b a R V A W) : 2 ^ Tst A W + 1 ≤ V := by
  have := pow_tst_le_B A W; have := F.hV; omega

theorem LF.small {b a R V A W : ℕ} (F : LF b a R V A W) {n : ℕ} (h : n ≤ R) : ((n : ℤ)).natAbs.size ≤ V := by
  rw [sz_nat]; have := size_le_self n; have := F.hV; omega

theorem LF.pw {b a R V A W : ℕ} (F : LF b a R V A W) {t : ℕ} (h : t ≤ Tst A W) :
    ((2 : ℤ) ^ 2 ^ t).natAbs.size ≤ V := by
  rw [sz_pow2]
  have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) h
  have := F.pT; omega

theorem LF.pe {b a R V A W : ℕ} (F : LF b a R V A W) {t : ℕ} (h : t ≤ Tst A W) :
    ((2 : ℤ) ^ t).natAbs.size ≤ V := by
  rw [sz_pow2]; have := F.T_le; have := F.hV; omega

theorem LF.fA {b a R V A W : ℕ} (F : LF b a R V A W) : ((A : ℤ)).natAbs.size ≤ V := by
  rw [sz_nat]; have := F.hV; omega

theorem LF.fW {b a R V A W : ℕ} (F : LF b a R V A W) : ((W : ℤ)).natAbs.size ≤ V := by
  rw [sz_nat]; have := Nat.size_le.2 (show W < 2 ^ R by have := F.hW; omega); have := F.hV; omega

theorem LF.f0 {b a R V A W : ℕ} (_F : LF b a R V A W) : ((0 : ℤ)).natAbs.size ≤ V := by simp

theorem LF.f1 {b a R V A W : ℕ} (F : LF b a R V A W) : ((1 : ℤ)).natAbs.size ≤ V := by
  have := F.hV; simp; omega

/-- A squaring round (`i < T`). -/
theorem lad_sq {b a R V A W : ℕ} (F : LF b a R V A W) {i : ℕ} (hi : i < Tst A W) {s : St}
    (hI : LI b a A W (Tst A W) i s) :
    LI b a A W (Tst A W) (i + 1) ((ladBody b a).run s).val ∧ ((ladBody b a).run s).cost ≤ 9 * U R V := by
  obtain ⟨h13, h11, h12, h14, hL, h10, h1⟩ := hI
  have hm : min i (Tst A W) = i := by omega
  have hm1 : min (i + 1) (Tst A W) = i + 1 := by omega
  rw [hm] at h13 h11 h12 hL
  have hiT : i ≤ Tst A W := by omega
  have hi1 : i + 1 ≤ Tst A W := by omega
  simp only [hiT, ↓reduceIte] at h14
  obtain ⟨hA, hWt⟩ := tst_min hi
  have c1 : ¬ ((A : ℤ) < (2 : ℤ) ^ 2 ^ i) := by
    rw [not_lt]; exact_mod_cast hA
  have c2 : ¬ ((W : ℤ) ≤ (2 : ℤ) ^ i) := by
    rw [not_le]; exact_mod_cast hWt
  have hb := F.hb; have ha := F.ha; have hTR := F.T_le
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    push_cast; ring
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    exact pow_sq i
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    exact pow_dbl i
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, hi1]
  · rw [hm1]
    intro t ht
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, opI_run, wrA_run, sR_self, sR_ne, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, toNat_add_one]
    rcases Nat.lt_or_ge t (i + 1) with h | h
    · rw [sA_self_ne _ _ _ (by omega)]; exact hL t (by omega)
    · rw [show t = i + 1 by omega, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_self]; exact pow_sq i
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, opI_run, wrA_run, sR_self, sR_ne, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · have fP := F.pw hiT
    have fP1 : ((2 : ℤ) ^ 2 ^ i * 2 ^ 2 ^ i).natAbs.size ≤ V := by rw [pow_sq]; exact F.pw hi1
    have fE := F.pe hiT
    have fA := F.fA; have fW := F.fW; have f0 := F.f0; have f1 := F.f1
    have fi : ((i : ℤ)).natAbs.size ≤ V := F.small (by omega)
    have fi1 : ((i : ℤ) + 1).natAbs.size ≤ V := by
      have := F.small (n := i + 1) (by omega); push_cast at this; exact this
    have hok : Ok R V (ladBody b a) s := by
      simp (disch := omega) only [Ok, ladBody, ladAct, ladSq, Prog.seqs, Arg.val, Arg.cost, opR_run, opI_run,
          sR_self, sR_ne, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, h10, h11, h12, h1]; assumption))
        | (apply ok_opI <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, h13]; assumption) | assumption)
        | (apply ok_wrA <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_self, sR_ne]; assumption))
        | exact acc1_le (nsz (by omega)) (by assumption)
    have hsz : sz (ladBody b a) = 9 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- A stopping round, first test (`i = T`, `A < P_T`). -/
theorem lad_stop1 {b a R V A W : ℕ} (F : LF b a R V A W) {s : St}
    (hI : LI b a A W (Tst A W) (Tst A W) s) (hlt : (A : ℤ) < (2 : ℤ) ^ 2 ^ Tst A W) :
    LI b a A W (Tst A W) (Tst A W + 1) ((ladBody b a).run s).val ∧
      ((ladBody b a).run s).cost ≤ 9 * U R V := by
  obtain ⟨h13, h11, h12, h14, hL, h10, h1⟩ := hI
  have hm : min (Tst A W) (Tst A W) = Tst A W := by omega
  have hm1 : min (Tst A W + 1) (Tst A W) = Tst A W := by omega
  rw [hm] at h13 h11 h12 hL
  simp only [le_refl, ↓reduceIte] at h14
  have c1 := hlt
  have c2 : True := trivial
  have hb := F.hb; have ha := F.ha; have hTR := F.T_le
  have hn : ¬ (Tst A W + 1 ≤ Tst A W) := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, h10, h11, h13, h14, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, h10, h11, h14, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h14, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, h10, h11, h14, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, hn]
  · rw [hm1]
    intro t ht
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_arr, h10, h11, h14, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
    exact hL t ht
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h10, h11, h14, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h10, h11, h14, h1, Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true]
  · have fP := F.pw (le_refl (Tst A W))
    have fA := F.fA; have f0 := F.f0; have f1 := F.f1
    have hok : Ok R V (ladBody b a) s := by
      simp (disch := omega) only [Ok, ladBody, ladAct, ladSq, Prog.seqs, Arg.val, opR_run, sR_self, h10, h11, h14,
          Op.app, c1, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, Arg.cost, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [h10, h11]; assumption))
        | (apply ok_mvI <;> first | exact nsz (by omega) | assumption)
        | exact acc1_le (nsz (by omega)) (by assumption)
    have hsz : sz (ladBody b a) = 9 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- A stopping round, second test (`i = T`, `A ≥ P_T`, so `W ≤ 2^T`). -/
theorem lad_stop2 {b a R V A W : ℕ} (F : LF b a R V A W) {s : St}
    (hI : LI b a A W (Tst A W) (Tst A W) s) (hlt : ¬ (A : ℤ) < (2 : ℤ) ^ 2 ^ Tst A W) :
    LI b a A W (Tst A W) (Tst A W + 1) ((ladBody b a).run s).val ∧
      ((ladBody b a).run s).cost ≤ 9 * U R V := by
  obtain ⟨h13, h11, h12, h14, hL, h10, h1⟩ := hI
  have hm : min (Tst A W) (Tst A W) = Tst A W := by omega
  have hm1 : min (Tst A W + 1) (Tst A W) = Tst A W := by omega
  rw [hm] at h13 h11 h12 hL
  simp only [le_refl, ↓reduceIte] at h14
  have c1 := hlt
  have c2 : (W : ℤ) ≤ (2 : ℤ) ^ Tst A W := by
    rcases tst_spec A W with h | h
    · exact absurd (by exact_mod_cast h) hlt
    · exact_mod_cast h
  have hb := F.hb; have ha := F.ha; have hTR := F.T_le
  have hn : ¬ (Tst A W + 1 ≤ Tst A W) := by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h13, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · rw [hm1]
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, hn]
  · rw [hm1]
    intro t ht
    simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
        opR_run, mvI_run, sR_self, sR_ne, sR_arr, h10, h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
    exact hL t ht
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · simp (disch := omega) only [ladBody, ladAct, ladSq, Prog.seqs, run_seq_val, ite_val, skip_val, Arg.val,
      opR_run, mvI_run, sR_self, sR_ne, h10, h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false]
  · have fP := F.pw (le_refl (Tst A W))
    have fE := F.pe (le_refl (Tst A W))
    have fA := F.fA; have fW := F.fW; have f0 := F.f0; have f1 := F.f1
    have hok : Ok R V (ladBody b a) s := by
      simp (disch := omega) only [Ok, ladBody, ladAct, ladSq, Prog.seqs, Arg.val, opR_run, sR_self, sR_ne, h10,
          h11, h12, h14, h1, Op.app, c1, c2, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, Arg.cost, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply ok_opR <;> first | exact nsz (by omega) |
            (simp (disch := omega) only [sR_ne, h10, h11, h12, h1]; assumption))
        | (apply ok_mvI <;> first | exact nsz (by omega) | assumption)
        | exact acc1_le (nsz (by omega)) (by assumption)
    have hsz : sz (ladBody b a) = 9 := rfl
    exact (ok_cost _ s hok).trans (by rw [hsz])

/-- An idle round (`i > T`). -/
theorem lad_idle {b a R V A W : ℕ} (F : LF b a R V A W) {i : ℕ} (hi : Tst A W < i) {s : St}
    (hI : LI b a A W (Tst A W) i s) :
    LI b a A W (Tst A W) (i + 1) ((ladBody b a).run s).val ∧ ((ladBody b a).run s).cost ≤ 9 * U R R := by
  have h14 := hI.2.2.2.1
  have hn : ¬ (i ≤ Tst A W) := by omega
  simp only [hn, ↓reduceIte] at h14
  have hv : ((ladBody b a).run s).val = s := by
    simp only [ladBody, ite_val, Arg.val, h14, ne_eq, not_true_eq_false, ↓reduceIte, skip_val]
  rw [hv]
  obtain ⟨h13, h11, h12, _, hL, h10, h1⟩ := hI
  have hm : min (i + 1) (Tst A W) = min i (Tst A W) := by omega
  have hn1 : ¬ (i + 1 ≤ Tst A W) := by omega
  refine ⟨⟨by rw [hm]; exact h13, by rw [hm]; exact h11, by rw [hm]; exact h12, by simp [hn1, h14],
    by rw [hm]; exact hL, h10, h1⟩, ?_⟩
  have hb := F.hb
  have hok : Ok R R (ladBody b a) s := by
    simp only [Ok, ladBody, Arg.val, Arg.cost, h14, ne_eq, not_true_eq_false, ↓reduceIte, and_true]
    exact acc1_le (nsz (by omega)) (by simp)
  have hsz : sz (ladBody b a) = 9 := rfl
  exact (ok_cost _ s hok).trans (by rw [hsz])

/-- **One round of the ladder.** -/
theorem lad_step {b a R V A W : ℕ} (F : LF b a R V A W) {i : ℕ} {s : St}
    (hI : LI b a A W (Tst A W) i s) :
    LI b a A W (Tst A W) (i + 1) ((ladBody b a).run s).val ∧
      ((ladBody b a).run s).cost ≤ (if i ≤ Tst A W then 9 * U R V else 9 * U R R) := by
  rcases Nat.lt_trichotomy i (Tst A W) with h | h | h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.le)]; exact lad_sq F h hI
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_true le_rfl)]
    by_cases hlt : (A : ℤ) < (2 : ℤ) ^ 2 ^ Tst A W
    · exact lad_stop1 F hI hlt
    · exact lad_stop2 F hI hlt
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact lad_idle F h hI

theorem sum_lad (m c T X Y : ℕ) :
    ∑ j ∈ Finset.range m, (c + (if 0 + j ≤ T then X else Y)) ≤ m * (c + Y) + (T + 1) * X := by
  calc ∑ j ∈ Finset.range m, (c + (if 0 + j ≤ T then X else Y))
      ≤ ∑ j ∈ Finset.range m, ((c + Y) + (if j ≤ T then X else 0)) :=
        Finset.sum_le_sum fun j _ => by rw [zero_add]; split <;> omega
    _ = ∑ j ∈ Finset.range m, (c + Y) + ∑ j ∈ Finset.range m, (if j ≤ T then X else 0) :=
        Finset.sum_add_distrib
    _ ≤ m * (c + Y) + (T + 1) * X := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        have := sum_ite_le m T X
        omega

/-- **Phase (1)**: after `W + 1` rounds the ladder stands at `T`, at most `9 (T + 1)` big charges. -/
theorem ladder_spec {b a R V A W : ℕ} (F : LF b a R V A W) {s : St} (h0 : LI b a A W (Tst A W) 0 s)
    (h16 : s.reg (b + 16) = ((W + 1 : ℕ) : ℤ)) :
    LI b a A W (Tst A W) (W + 1) ((ladder b a).run s).val ∧
      ((ladder b a).run s).cost ≤ U R R + (W + 1) * (U R R + 9 * U R R) + (Tst A W + 1) * (9 * U R V) := by
  rw [ladder, rep_val, rep_cost, h16, Int.toNat_natCast]
  obtain ⟨i1, i2⟩ := iter_idx (ladBody b a).run (cN (W + 1) 1) (LI b a A W (Tst A W))
    (fun j => if j ≤ Tst A W then 9 * U R V else 9 * U R R) (W + 1) 0 s h0
    (fun j t _ _ ht => lad_step F ht)
  rw [zero_add] at i1
  refine ⟨i1, ?_⟩
  have hb := F.hb; have hW := F.hW
  have e1 : acc (b + 16) ((W + 1 : ℕ) : ℤ) + 1 ≤ U R R := acc1_le (nsz (by omega)) (by rw [sz_nat]; exact nsz hW)
  have e2 : cN (W + 1) 1 ≤ U R R := cN_le_U (nsz hW)
  have e3 := sum_lad (W + 1) (cN (W + 1) 1) (Tst A W) (9 * U R V) (9 * U R R)
  have e4 : (W + 1) * (cN (W + 1) 1 + 9 * U R R) ≤ (W + 1) * (U R R + 9 * U R R) := by gcongr
  omega

end CstW12a

end IBC

end LinearQuerySynthesis
