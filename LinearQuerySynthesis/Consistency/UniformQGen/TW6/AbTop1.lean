import LinearQuerySynthesis.Consistency.UniformQGen.TW6.AbGad4

set_option autoImplicit false

/-! Supporting definitions and lemmas (`withLast_run_d`, `withLast_work_d`, `withLast_fits_d`, `pw20`, `tpow`, `J1_le`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW6

open Exec Gen Refined.RS

/-! ### Gadgets at a given depth -/

section Depth

variable {env : List ℤ} {d : ℕ}

theorem withLast_run_d {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ} (hd : env.length = d) (hm : m.heap = h ++ [x]) :
    (withLast d body).run env m = body.run (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  subst hd; exact withLast_run hm

theorem withLast_work_d {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ} (hd : env.length = d) (hm : m.heap = h ++ [x]) :
    (withLast d body).work env m = 4 + body.work (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m := by
  subst hd; exact withLast_work hm

theorem withLast_fits_d {Z : ℕ} {body : LProg} {m : Mem} {h : List ℤ} {x : ℤ} (hd : env.length = d)
    (hm : m.heap = h ++ [x]) (hZ : h.length < 2 ^ Z)
    (hb : body.Fits Z (env ++ [(h.length : ℤ) + 1, (h.length : ℤ), x]) m) : (withLast d body).Fits Z env m := by
  subst hd; exact withLast_fits hm hZ hb

end Depth

/-! ### The parameters -/

theorem pw20 (n p : ℕ) : 2 ^ (n + p + 20) = 2 ^ (n + p + 1) * 524288 := by
  rw [show n + p + 20 = (n + p + 1) + 19 by omega, pow_add]
  norm_num

theorem tpow (n p : ℕ) : n + p + 1 < 2 ^ (n + p + 1) := Nat.lt_two_pow_self

theorem J1_le (n p : ℕ) : Prm.J n + 1 ≤ 2 ^ (n + p + 20) := by
  have := J_le n; have := tpow n p; rw [pw20]; omega

theorem cJ_le (n p : ℕ) : Nat.clog 2 (Prm.J n + 1) ≤ n + p + 20 := Nat.clog_le_of_le_pow (J1_le n p)

theorem L1_le (n p : ℕ) : 2 * Prm.L n p + 1 ≤ 2 ^ (n + p + 20) := by
  have h1 : 2 * Prm.L n p ≤ p + 10 + Nat.clog 2 (Prm.J n + 1) := by
    unfold Prm.L Prm.cJ; omega
  have := cJ_le n p; have := tpow n p; rw [pw20]; omega

theorem E_le (n p : ℕ) : Nat.clog 2 (2 * Prm.L n p + 1) ≤ n + p + 20 := Nat.clog_le_of_le_pow (L1_le n p)

theorem g1_le (n p : ℕ) : 16384 * (n + p + 1) ≤ 2 ^ (n + p + 20) := by
  have := tpow n p; rw [pw20]; omega

theorem lg_le (n p : ℕ) : Nat.clog 2 (16384 * (n + p + 1)) ≤ n + p + 15 := by
  apply Nat.clog_le_of_le_pow
  have := tpow n p
  rw [show n + p + 15 = (n + p + 1) + 14 by omega, pow_add]
  omega

theorem rCh_le (n p : ℕ) : rCh n p ≤ 2 * n + 3 * p + 127 := by
  have := lg_le n p; unfold rCh; omega

/-! ### The output loop -/

theorem abOutB_eq : abOutB =
    .bind .sub (.var 21) (.lit 1) (.bind .sub (.var 32) (.var 31) (haOutP 34 (.var 33) (.var 30) (.var 2))) := rfl

theorem abTail3_eq : abTail3 =
    .bind .mul (.var 26) (.lit 2) (.bind .add (.var 1) (.lit 97) (.bind .add (.var 28) (.var 27)
      (.bind .add (.var 29) (.lit 6) (.loop (.var 21) abOutB)))) := rfl

/-- The work bound of the output loop. -/
def W3 (n p : ℕ) : ℕ :=
  6 + Refined.estar (Prm.L n p) * (34 + Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6)))

section Tail3

variable (n p h0 l1 l2 l3 l4 : ℕ)

theorem out_spec (j : ℕ) (hj : j < Refined.estar (Prm.L n p)) (m : Mem) (hq : PowTab h0 (3 * (n + p) + 200) m.heap) :
    (abOutB.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ)] m).buf = m.buf ++ abPair (rCh n p) (Refined.estar (Prm.L n p) - 1 - j) ∧
    abOutB.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ)] m ≤ 32 + Refined.estar (Prm.L n p) * (43 + 17 * (rCh n p + 6)) := by
  have hE : Refined.estar (Prm.L n p) = Nat.clog 2 (2 * Prm.L n p + 1) := rfl
  have hr := rCh_le n p
  rw [hE] at hj ⊢
  have hk : (Atom.var 33).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] = ((Nat.clog 2 (2 * Prm.L n p + 1) - 1 - j : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]; omega
  have hb : (Atom.var 30).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] = ((rCh n p + 6 : ℕ) : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero, rCh]; push_cast; ring
  have hT : (Atom.var 2).ev [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] = (h0 : ℤ) := by
    simp only [ev_var, List.getD_cons_succ, List.getD_cons_zero]
  obtain ⟨o1, o2⟩ := haOut_spec (env := [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)]) (ak := .var 33) (ab := .var 30) (aT := .var 2)
    (by simp [Atom.WS]) (by simp [Atom.WS]) (by simp [Atom.WS]) hk hb hT (by omega) (by omega) hq
  have er : abOutB.run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ)] m = (haOutP 34 (.var 33) (.var 30) (.var 2)).run [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] m := by
    simp only [abOutB_eq, LProg.run, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  have ew : abOutB.work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ)] m = 2 + (haOutP 34 (.var 33) (.var 30) (.var 2)).work [(n : ℤ), (p : ℤ), (h0 : ℤ), (n : ℤ) + (p : ℤ), ((n : ℤ) + (p : ℤ)) * 3, ((n : ℤ) + (p : ℤ)) * 3 + 200, (l1 : ℤ) + 1, (l1 : ℤ), (Prm.J n : ℤ), (Prm.J n : ℤ) + 1, (n : ℤ) + (p : ℤ) + 20, (l2 : ℤ) + 1, (l2 : ℤ), (Nat.clog 2 (Prm.J n + 1) : ℤ), (p : ℤ) + 10, (p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ), ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2, ((p : ℤ) + 10 + (Nat.clog 2 (Prm.J n + 1) : ℤ)) / 2 * 2 + 1, (l3 : ℤ) + 1, (l3 : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ), (n : ℤ) + (p : ℤ) + 1, ((n : ℤ) + (p : ℤ) + 1) * 16384, (l4 : ℤ) + 1, (l4 : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ), (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2, (p : ℤ) + 97 + (Nat.clog 2 (16384 * (n + p + 1)) : ℤ) * 2 + 6, (j : ℤ), (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1, (Nat.clog 2 (2 * Prm.L n p + 1) : ℤ) - 1 - (j : ℤ)] m := by
    simp only [abOutB_eq, LProg.work, ev_var, ev_lit, Op.app, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
    omega
  rw [er, ew]
  refine ⟨o1, ?_⟩
  have : (Nat.clog 2 (2 * Prm.L n p + 1) - 1 - j) * (43 + 17 * (rCh n p + 6)) ≤
      Nat.clog 2 (2 * Prm.L n p + 1) * (43 + 17 * (rCh n p + 6)) := Nat.mul_le_mul_right _ (by omega)
  exact le_trans (Nat.add_le_add_left o2 2) (by omega)

end Tail3

end TW6

end LP

end IBC

end LinearQuerySynthesis
