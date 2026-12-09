import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbTop1

set_option autoImplicit false

/-! Supporting definitions and lemmas (`stage`, `out_fits`, `tail3_spec`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen Refined.RS

/-- **A stage**: a gadget `P` that keeps the output and ends the heap in `v`, followed by `withLast`. -/
theorem stage {E : List ℤ} {d : ℕ} (hd : E.length = d) {P body : LProg} {m : Mem} {Q : List ℤ → Prop}
    (hQ : HMono Q) (hq : Q m.heap) {v : ℤ} {W : ℕ} (h1 : (P.run E m).buf = m.buf)
    (h2 : ∃ h', (P.run E m).heap = h' ++ [v]) (h3 : P.work E m ≤ W) :
    ∃ (m' : Mem) (l : ℕ), m'.buf = m.buf ∧ Q m'.heap ∧ m'.heap.length = l + 1 ∧ l + 1 ≤ m.heap.length + W ∧
      (LProg.seq P (withLast d body)).run E m = body.run (E ++ [(l : ℤ) + 1, (l : ℤ), v]) m' ∧
      (LProg.seq P (withLast d body)).work E m ≤ W + 4 + body.work (E ++ [(l : ℤ) + 1, (l : ℤ), v]) m' ∧
      ∀ Z, P.Fits Z E m → m.heap.length + W < 2 ^ Z → body.Fits Z (E ++ [(l : ℤ) + 1, (l : ℤ), v]) m' →
        (LProg.seq P (withLast d body)).Fits Z E m := by
  obtain ⟨h', hh⟩ := h2
  have hl := run_hlen_work P E m
  rw [hh] at hl
  simp only [List.length_append, List.length_singleton] at hl
  refine ⟨P.run E m, h'.length, h1, ?_, by rw [hh]; simp, by omega, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := run_hprefix P E m
    rw [ht]; exact hQ _ _ hq
  · show (withLast d body).run E (P.run E m) = _
    exact withLast_run_d hd hh
  · show P.work E m + (withLast d body).work E (P.run E m) ≤ _
    rw [withLast_work_d hd hh]
    omega
  · intro Z hf hZ hb
    exact ⟨hf, withLast_fits_d hd hh (by omega) hb⟩

section Tails

variable (n p h0 l1 l2 l3 l4 : ℕ)

theorem out_fits {Z : ℕ} (j : ℕ) (hj : j < Refined.estar (Prm.L n p)) (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap)
    (hZ : 6 * (n + p) + 300 ≤ Z)
    (hb1 : m.buf.length + (32 + Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6))) < 2 ^ Z)
    (hb2 : m.heap.length + (32 + Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6))) < 2 ^ Z) :
    abOutB.Fits Z [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ)] m := by
  have hE : Refined.estar (Prm.L n p) = Nat.clog 2 (2 * Prm.L n p + 1) := rfl
  have hr := rCh_le n p
  have hE1 : Refined.estar (Prm.L n p) ≤ Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6)) := Nat.le_mul_of_pos_right _ (by omega)
  have hkle : (Refined.estar (Prm.L n p) - 1 - j) * (43 + 17 * (rCh n p + 6)) ≤ Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6)) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [hE] at hj hE1 hkle hb1 hb2
  have hEZ := cast_lt_two_pow (show Nat.clog 2 (2 * Prm.L n p + 1) < 2 ^ Z by omega)
  have hk : (Atom.var 33).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] = ((Nat.clog 2 (2 * Prm.L n p + 1) - 1 - j : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; omega
  have hb : (Atom.var 30).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] = ((rCh n p + 6 : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero, rCh]; push_cast; ring
  have hT : (Atom.var 2).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] = (h0 : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]
  have f := haOut_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)]) (ak := .var 33) (ab := .var 30) (aT := .var 2) (Z := Z)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.WS]) hk hb hT (by omega) (by omega) hq (by omega)
    (by omega) (by omega)
  simp only [abOutB_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by omega) (by omega), nab (by omega) (by omega), f⟩

theorem tail3_spec (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap) :
    (abTail3.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ)] m).buf = m.buf ++ encAB (Refined.RS.GenA2.abE (rCh n p) (Refined.estar (Prm.L n p))) ∧
    abTail3.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ)] m ≤ W3 n p ∧
    ∀ Z, 6 * (n + p) + 300 ≤ Z → m.buf.length + W3 n p < 2 ^ Z → m.heap.length + W3 n p < 2 ^ Z →
      abTail3.Fits Z [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ)] m := by
  have hc : ((Atom.var 21).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6]).toNat = Refined.estar (Prm.L n p) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]; rfl
  have hb := fun j hj m' hq' => (out_spec n p h0 l1 l2 l3 l4 j hj m' hq')
  obtain ⟨c1, c2⟩ := loopOut_spec (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6]) (c := .var 21) (body := abOutB) hc (powTab_mono _ _)
    (fun j hj m' hq' => hb j hj m' hq') hq
  have er : abTail3.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ)] m = (LProg.loop (.var 21) abOutB).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6] m := by
    simp only [abTail3_eq, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have ew : abTail3.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ)] m = 4 + (LProg.loop (.var 21) abOutB).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6] m := by
    simp only [abTail3_eq, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    omega
  have hr := rCh_le n p
  have hW : Refined.estar (Prm.L n p) * (32 + Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6)) + 2) + 6 = W3 n p := by unfold W3; ring
  refine ⟨by rw [er, c1, encAB_abE], by rw [ew]; omega, ?_⟩
  intro Z hZ h1 h2
  have hf := loopOut_fits (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6]) (c := .var 21) (body := abOutB) (Z := Z) hc (powTab_mono _ _)
    (fun j hj m' hq' => hb j hj m' hq')
    (fun j hj m' hq' hb1 hb2 => out_fits n p h0 l1 l2 l3 l4 j hj m' hq' hZ hb1 hb2) hq (by omega) (by omega)
  have hZ2 := nat_lt_two_pow Z
  have hrr : (rCh n p : ℤ) = (p : ℤ) + 97 + 2 * (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) := by unfold rCh; push_cast; ring
  have hrZ : (rCh n p : ℤ) + 6 ≤ Z := by
    have : rCh n p + 6 ≤ Z := by omega
    exact_mod_cast this
  have hlg0 : (0 : ℤ) ≤ (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) := by positivity
  simp only [abTail3_eq, LProg.Fits, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  exact ⟨nab (by positivity) (by linarith), nab (by positivity) (by linarith), nab (by positivity) (by linarith),
    nab (by positivity) (by linarith), hf⟩

end Tails

end TW6

end LP

end IBC

end LinearQuerySynthesis
