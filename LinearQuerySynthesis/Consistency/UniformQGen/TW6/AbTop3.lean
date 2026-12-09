import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbTop2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`abTail2b`, `abTail2_eq`, `W2b`, `W2`, `tail2b_spec`, `tail2_spec`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen Refined.RS

/-- The part of `abTail2` after `E`. -/
def abTail2b : LProg :=
  .bind .add (.var 3) (.lit 1) <| .bind .mul (.var 22) (.lit 16384) <|
    .seq (clogP 24 (.var 23) (.var 10) (.var 2)) <| withLast 24 abTail3

theorem abTail2_eq : abTail2 =
    .bind .add (.var 1) (.lit 10) (.bind .add (.var 14) (.var 13) (.bind .div (.var 15) (.lit 2)
      (.bind .mul (.var 16) (.lit 2) (.bind .add (.var 17) (.lit 1)
        (.seq (clogP 19 (.var 18) (.var 10) (.var 2)) (withLast 19 abTail2b)))))) := rfl

def W2b (n p : ℕ) : ℕ := 10 + 13 * (n + p + 20) + W3 n p

def W2 (n p : ℕ) : ℕ := 13 + 13 * (n + p + 20) + W2b n p

section Tails

variable (n p h0 l1 l2 l3 : ℕ)

theorem tail2b_spec (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap) :
    (abTail2b.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ)] m).buf = m.buf ++ encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))) ∧ abTail2b.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ)] m ≤ W2b n p ∧
    ∀ Z, 6 * (n + p) + 300 ≤ Z → m.buf.length + W2b n p < 2 ^ Z → m.heap.length + W2b n p < 2 ^ Z →
      abTail2b.Fits Z [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ)] m := by
  have hx : (Atom.var 23).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384] = ((16384 * (n + p + 1) : ℕ) : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hK : (Atom.var 10).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384] = ((n + p + 20 : ℕ) : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hT : (Atom.var 2).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384] = (h0 : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨c1, c2, c3⟩ := clog_spec (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384]) (ax := .var 23) (aK := .var 10) (aT := .var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    hx hK hT (by omega) (g1_le n p) hq
  obtain ⟨m', l, s1, s2, s3, s4, s5, s6, s7⟩ := stage (E := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384]) (d := 24) rfl
    (P := clogP 24 (.var 23) (.var 10) (.var 2)) (body := abTail3) (powTab_mono _ _) hq c1 c2 c3
  simp only [List.cons_append, List.nil_append] at s5 s6 s7
  obtain ⟨t1, t2, t3⟩ := tail3_spec n p h0 l1 l2 l3 l m' s2
  have er : abTail2b.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ)] m =
      (LProg.seq (clogP 24 (.var 23) (.var 10) (.var 2)) (withLast 24 abTail3)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384] m := by
    simp only [abTail2b, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have ew : abTail2b.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ)] m =
      2 + (LProg.seq (clogP 24 (.var 23) (.var 10) (.var 2)) (withLast 24 abTail3)).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384] m := by
    simp only [abTail2b, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    omega
  refine ⟨by rw [er, s5, t1, s1], by rw [ew]; unfold W2b; omega, ?_⟩
  intro Z hZ h1 h2
  have hcf := clog_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384]) (ax := .var 23) (aK := .var 10) (aT := .var 2) (Z := Z) (by simp [Atom.WS]) (by simp [Atom.WS])
    hx hK hT (by omega) (by unfold W2b at h2; omega) hq (by unfold W2b at h2; omega)
  have hf := s7 Z hcf (by unfold W2b at h2; omega)
    (t3 Z hZ (by rw [s1]; unfold W2b at h1; omega) (by rw [s3]; unfold W2b at h2; omega))
  have hv2 : ((16384 * (n + p + 1) : ℕ) : ℤ) < 2 ^ Z := by
    have : 16384 * (n + p + 1) < 2 ^ Z :=
      lt_of_le_of_lt (g1_le n p) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    exact_mod_cast this
  push_cast at hv2
  simp only [abTail2b, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by positivity) (by linarith), nab (by positivity) (by linarith), hf⟩

theorem tail2_spec (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap) :
    (abTail2.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ)] m).buf = m.buf ++ encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))) ∧ abTail2.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ)] m ≤ W2 n p ∧
    ∀ Z, 6 * (n + p) + 300 ≤ Z → m.buf.length + W2 n p < 2 ^ Z → m.heap.length + W2 n p < 2 ^ Z →
      abTail2.Fits Z [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ)] m := by
  have hx : (Atom.var 18).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1] = ((2 * Prm.L n p + 1 : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero, Prm.L, Prm.cJ]; push_cast; ring
  have hK : (Atom.var 10).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1] = ((n + p + 20 : ℕ) : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
  have hT : (Atom.var 2).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1] = (h0 : ℤ) := by simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨c1, c2, c3⟩ := clog_spec (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1]) (ax := .var 18) (aK := .var 10) (aT := .var 2) (by simp [Atom.WS]) (by simp [Atom.WS])
    hx hK hT (by omega) (L1_le n p) hq
  obtain ⟨m', l, s1, s2, s3, s4, s5, s6, s7⟩ := stage (E := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1]) (d := 19) rfl
    (P := clogP 19 (.var 18) (.var 10) (.var 2)) (body := abTail2b) (powTab_mono _ _) hq c1 c2 c3
  simp only [List.cons_append, List.nil_append] at s5 s6 s7
  obtain ⟨t1, t2, t3⟩ := tail2b_spec n p h0 l1 l2 l m' s2
  have er : abTail2.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ)] m =
      (LProg.seq (clogP 19 (.var 18) (.var 10) (.var 2)) (withLast 19 abTail2b)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1] m := by
    simp only [abTail2_eq, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have ew : abTail2.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ)] m =
      5 + (LProg.seq (clogP 19 (.var 18) (.var 10) (.var 2)) (withLast 19 abTail2b)).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1] m := by
    simp only [abTail2_eq, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    omega
  refine ⟨by rw [er, s5, t1, s1], by rw [ew]; unfold W2; omega, ?_⟩
  intro Z hZ h1 h2
  have hcf := clog_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1]) (ax := .var 18) (aK := .var 10) (aT := .var 2) (Z := Z) (by simp [Atom.WS]) (by simp [Atom.WS])
    hx hK hT (by omega) (by unfold W2 W2b at h2; omega) hq (by unfold W2 W2b at h2; omega)
  have hf := s7 Z hcf (by unfold W2 W2b at h2; omega)
    (t3 Z hZ (by rw [s1]; unfold W2 at h1; omega) (by rw [s3]; unfold W2 at h2; omega))
  have hcJ : (Nat.clog 2 (Prm.J n + 1) : ℤ) ≤ (n : ℤ) + p + 20 := by exact_mod_cast cJ_le n p
  have hZ2 := nat_lt_two_pow Z
  have hZc : (6 * ((n : ℤ) + p) + 300) ≤ Z := by exact_mod_cast hZ
  have hc0 : (0 : ℤ) ≤ (Nat.clog 2 (Prm.J n + 1) : ℤ) := by positivity
  simp only [abTail2_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by omega) (by omega), nab (by omega) (by omega), nab (by omega) (by omega), nab (by omega) (by omega),
    nab (by omega) (by omega), hf⟩

end Tails

end TW6

end LP

end IBC

end LinearQuerySynthesis
