import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbTop3

set_option autoImplicit false

/-! Supporting definitions and lemmas (`abTail1b`, `abTail_eq`, `abT_eq`, `W1b`, `W1`, `W0`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen Refined.RS

/-- The part of `abTail` after `J`. -/
def abTail1b : LProg :=
  .bind .add (.var 8) (.lit 1) <| .bind .add (.var 3) (.lit 20) <|
    .seq (clogP 11 (.var 9) (.var 10) (.var 2)) <| withLast 11 abTail2

theorem abTail_eq : abTail = .seq (schedP 6 (.var 0) (.var 2)) (withLast 6 abTail1b) := rfl

theorem abT_eq : abT = .hlen (.bind .add (.var 0) (.var 1) (.bind .mul (.var 3) (.lit 3)
    (.bind .add (.var 4) (.lit 200) (.seq (powTabP 6 (.var 5)) abTail)))) := rfl

def W1b (n p : ℕ) : ℕ := 14 + 13 * (n + p + 20) + W2 n p

def W1 (n p : ℕ) : ℕ := 17 + 4500 * n + W1b n p

def W0 (n p : ℕ) : ℕ := 8 + 9 * (3 * (n + p) + 200) + W1 n p

section Tails

variable (n p h0 l1 : ℕ)

theorem tail1b_spec (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap) :
    (abTail1b.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ)] m).buf = m.buf ++ encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))) ∧ abTail1b.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ)] m ≤ W1b n p ∧
    ∀ Z, 6 * (n + p) + 300 ≤ Z → m.buf.length + W1b n p < 2 ^ Z → m.heap.length + W1b n p < 2 ^ Z →
      abTail1b.Fits Z [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ)] m := by
  have hx : (Atom.var 9).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20] = ((Prm.J n + 1 : ℕ) : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hK : (Atom.var 10).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20] = ((n + p + 20 : ℕ) : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hT : (Atom.var 2).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20] = (h0 : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨c1, c2, c3⟩ := clog_spec (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20]) (ax := .var 9) (aK := .var 10) (aT := .var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    hx hK hT (by omega) (J1_le n p) hq
  obtain ⟨m', l, s1, s2, s3, s4, s5, s6, s7⟩ := stage (E := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20]) (d := 11) rfl
    (P := clogP 11 (.var 9) (.var 10) (.var 2)) (body := abTail2) (powTab_mono _ _) hq c1 c2 c3
  simp only [List.cons_append, List.nil_append] at s5 s6 s7
  obtain ⟨t1, t2, t3⟩ := tail2_spec n p h0 l1 l m' s2
  have er : abTail1b.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ)] m =
      (LProg.seq (clogP 11 (.var 9) (.var 10) (.var 2)) (withLast 11 abTail2)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20] m := by
    simp only [abTail1b, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have ew : abTail1b.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ)] m =
      2 + (LProg.seq (clogP 11 (.var 9) (.var 10) (.var 2)) (withLast 11 abTail2)).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20] m := by
    simp only [abTail1b, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    omega
  refine ⟨by rw [er, s5, t1, s1], by rw [ew]; unfold W1b; omega, ?_⟩
  intro Z hZ h1 h2
  have hcf := clog_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20]) (ax := .var 9) (aK := .var 10) (aT := .var 2) (Z := Z) (by simp [Atom.WS]) (by simp [Atom.WS])
    hx hK hT (by omega) (by unfold W1b at h2; omega) hq (by unfold W1b at h2; omega)
  have hf := s7 Z hcf (by unfold W1b at h2; omega)
    (t3 Z hZ (by rw [s1]; unfold W1b at h1; omega) (by rw [s3]; unfold W1b at h2; omega))
  have hv : ((Prm.J n + 1 : ℕ) : ℤ) < 2 ^ Z := by
    have : Prm.J n + 1 < 2 ^ Z :=
      lt_of_le_of_lt (J1_le n p) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  push_cast at hv
  have hZ2 := nat_lt_two_pow Z
  have hZc : (6 * ((n : ℤ) + p) + 300) ≤ Z := by exact_mod_cast hZ
  simp only [abTail1b, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by positivity) (by linarith), nab (by positivity) (by linarith), hf⟩

theorem tail1_spec (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap) :
    (abTail.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m).buf = m.buf ++ encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))) ∧ abTail.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m ≤ W1 n p ∧
    ∀ Z, 6 * (n + p) + 300 ≤ Z → m.buf.length + W1 n p < 2 ^ Z → m.heap.length + W1 n p < 2 ^ Z →
      abTail.Fits Z [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m := by
  have hn : (Atom.var 0).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] = (n : ℤ) := by simp only [ev_var, List.getD_cons_zero]
  have hT : (Atom.var 2).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] = (h0 : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨c1, c2, c3⟩ := sched_spec (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) (an := .var 0) (aT := .var 2) (by simp [Atom.WS]) hn hT (by omega) hq
  obtain ⟨m', l, s1, s2, s3, s4, s5, s6, s7⟩ := stage (E := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) (d := 6) rfl
    (P := schedP 6 (.var 0) (.var 2)) (body := abTail1b) (powTab_mono _ _) hq c1 c2 c3
  simp only [List.cons_append, List.nil_append] at s5 s6 s7
  obtain ⟨t1, t2, t3⟩ := tail1b_spec n p h0 l m' s2
  refine ⟨by rw [abTail_eq, s5, t1, s1], by rw [abTail_eq]; unfold W1; omega, ?_⟩
  intro Z hZ h1 h2
  have hsf := sched_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) (an := .var 0) (aT := .var 2) (Z := Z) (by simp [Atom.WS]) hn hT (by omega)
    (by omega) hq (by unfold W1 at h2; omega)
  rw [abTail_eq]
  exact s7 Z hsf (by unfold W1 at h2; omega)
    (t3 Z hZ (by rw [s1]; unfold W1 at h1; omega) (by rw [s3]; unfold W1 at h2; omega))

end Tails

/-! ### The whole twin -/

section Top

variable (n p : ℕ)

theorem top_spec (m : Mem) :
    (abT.run [(n : ℤ), (p : ℤ)] m).buf = m.buf ++ encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))) ∧ abT.work [(n : ℤ), (p : ℤ)] m ≤ W0 n p ∧
    ∀ Z, 6 * (n + p) + 300 ≤ Z → m.buf.length + W0 n p < 2 ^ Z → m.heap.length + W0 n p < 2 ^ Z →
      abT.Fits Z [(n : ℤ), (p : ℤ)] m := by
  obtain ⟨h0, hh0⟩ : ∃ h0, h0 = m.heap.length := ⟨_, rfl⟩
  have hK : (Atom.var 5).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] = ((3 * (n + p) + 200 : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hq : PowTab h0 (3 * (n + p) + 200) ((powTabP 6 (.var 5)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m).heap := by
    rw [hh0]; exact powTab_tab (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) hK m
  have hb : ((powTabP 6 (.var 5)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m).buf = m.buf := powTab_buf (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) hK m
  have hw : (powTabP 6 (.var 5)).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m ≤ 4 + (3 * (n + p) + 200) * 9 := powTab_work (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) hK m
  have hl := run_hlen_work (powTabP 6 (.var 5)) [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m
  obtain ⟨t1, t2, t3⟩ := tail1_spec n p h0 _ hq
  have er : abT.run [(n : ℤ), (p : ℤ)] m = abTail.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] ((powTabP 6 (.var 5)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m) := by
    rw [hh0]; simp only [abT_eq, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have ew : abT.work [(n : ℤ), (p : ℤ)] m =
      4 + (powTabP 6 (.var 5)).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m + abTail.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] ((powTabP 6 (.var 5)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200] m) := by
    rw [hh0]; simp only [abT_eq, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    omega
  refine ⟨by rw [er, t1, hb], by rw [ew]; unfold W0; omega, ?_⟩
  intro Z hZ h1 h2
  have hpf := powTab_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200]) (Z := Z) hK (by omega) m (by unfold W0 at h2; omega)
  have hf := t3 Z hZ (by rw [hb]; unfold W0 at h1; omega) (by unfold W0 at h2; omega)
  have hZ2 := nat_lt_two_pow Z
  have hZc : (6 * ((n : ℤ) + p) + 300) ≤ Z := by exact_mod_cast hZ
  rw [hh0] at hpf hf
  simp only [abT_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by positivity) (by omega), nab (by positivity) (by omega), nab (by positivity) (by omega), hpf, hf⟩

theorem W0_le : W0 n p ≤ 1000000 * (n + p + 1) ^ 3 := by
  have hE : Refined.estar (Prm.L n p) ≤ n + p + 20 := E_le n p
  have hr := rCh_le n p
  obtain ⟨N, hN⟩ : ∃ N, N = n + p + 1 := ⟨_, rfl⟩
  have e1 : Refined.estar (Prm.L n p) ≤ 20 * N := by omega
  have e2 : 43 + 17 * (rCh n p + 6) ≤ 2304 * N := by omega
  have e3 : Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6)) ≤ 20 * N * (2304 * N) := Nat.mul_le_mul e1 e2
  have e5 : Refined.estar (Prm.L n p) * (34 + Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6))) ≤ 20 * N * (34 + 20 * N * (2304 * N)) :=
    Nat.mul_le_mul e1 (by omega)
  have e6 : 20 * N * (34 + 20 * N * (2304 * N)) = 680 * N + 921600 * (N * N * N) := by ring
  have e7 : (n + p + 1) ^ 3 = N * N * N := by rw [hN]; ring
  have e8 : N ≤ N * N * N := by
    have h1 : 1 ≤ N := by omega
    calc N = N * 1 * 1 := by ring
      _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h1
  unfold W0 W1 W1b W2 W2b W3
  rw [e7]
  omega

end Top

end TW6

end LP

end IBC

end LinearQuerySynthesis
