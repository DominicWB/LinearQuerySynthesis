/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.Bounds

/-!
# Static bounds by combinators

`MO B W e N`: the expression `e` passes the static check `MagOK B W` and its static bound is at
most `N`. The combinators build it node by node; with `B u = |G u|` the check gives the range
condition `AllIn W G` of the circuit (`allIn_of_MO`).
-/

namespace LinearQuerySynthesis

namespace SLC

namespace WExp

theorem abs_eval_le' {B : ℕ → ℕ} {v : ℕ → ℤ} (hv : ∀ u, |v u| ≤ B u) :
    ∀ e : WExp, |e.eval v| ≤ e.mag B
  | var u => hv u
  | cst c => by
    simp only [eval, mag]
    rw [Int.abs_eq_natAbs]
  | add a b => by
    simp only [eval, mag]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add (abs_eval_le' hv a) (abs_eval_le' hv b))
  | sub a b => by
    simp only [eval, mag]
    push_cast
    exact (abs_sub _ _).trans (add_le_add (abs_eval_le' hv a) (abs_eval_le' hv b))
  | mul a b => by
    simp only [eval, mag]
    push_cast
    rw [abs_mul]
    exact mul_le_mul (abs_eval_le' hv a) (abs_eval_le' hv b) (abs_nonneg _) (by positivity)
  | sar a c => by
    simp only [eval, mag]
    exact (Int.abs_ediv_le_abs _ _).trans (abs_eval_le' hv a)

theorem allIn_of_magOK' {W : ℕ} {B : ℕ → ℕ} {v : ℕ → ℤ} (hv : ∀ u, |v u| ≤ B u) :
    ∀ {e : WExp}, e.MagOK B W → e.AllIn W v
  | var u, hm => inRange_of_abs (hv u) hm
  | cst c, hm => inRange_of_abs (by rw [Int.abs_eq_natAbs]) hm
  | add a b, hm => ⟨allIn_of_magOK' hv hm.1, allIn_of_magOK' hv hm.2.1,
      inRange_of_abs (abs_eval_le' hv (add a b)) hm.2.2⟩
  | sub a b, hm => ⟨allIn_of_magOK' hv hm.1, allIn_of_magOK' hv hm.2.1,
      inRange_of_abs (abs_eval_le' hv (sub a b)) hm.2.2⟩
  | mul a b, hm => ⟨allIn_of_magOK' hv hm.1, allIn_of_magOK' hv hm.2.1,
      inRange_of_abs (abs_eval_le' hv (mul a b)) hm.2.2⟩
  | sar a c, hm => ⟨allIn_of_magOK' (e := a) hv hm,
      inRange_of_abs (abs_eval_le' hv (sar a c)) (mag_lt_of_magOK (e := a) hm)⟩

/-- The static check passes and the static bound is at most `N`. -/
def MO (B : ℕ → ℕ) (W : ℕ) (e : WExp) (N : ℕ) : Prop := e.MagOK B W ∧ e.mag B ≤ N

namespace MO

variable {B : ℕ → ℕ} {W : ℕ}

theorem mono {e : WExp} {N N' : ℕ} (h : MO B W e N) (hN : N ≤ N') : MO B W e N' :=
  ⟨h.1, h.2.trans hN⟩

theorem var' {u N : ℕ} (h : B u ≤ N) (hN : N < 2 ^ (W - 1)) : MO B W (var u) N :=
  ⟨show B u < 2 ^ (W - 1) by omega, h⟩

theorem cst' {c : ℤ} {N : ℕ} (h : c.natAbs ≤ N) (hN : N < 2 ^ (W - 1)) : MO B W (cst c) N :=
  ⟨show c.natAbs < 2 ^ (W - 1) by omega, h⟩

theorem add' {a b : WExp} {Na Nb : ℕ} (ha : MO B W a Na) (hb : MO B W b Nb)
    (h : Na + Nb < 2 ^ (W - 1)) : MO B W (add a b) (Na + Nb) :=
  ⟨⟨ha.1, hb.1, by have := ha.2; have := hb.2; omega⟩, by
    show a.mag B + b.mag B ≤ Na + Nb; have := ha.2; have := hb.2; omega⟩

theorem sub' {a b : WExp} {Na Nb : ℕ} (ha : MO B W a Na) (hb : MO B W b Nb)
    (h : Na + Nb < 2 ^ (W - 1)) : MO B W (sub a b) (Na + Nb) :=
  ⟨⟨ha.1, hb.1, by have := ha.2; have := hb.2; omega⟩, by
    show a.mag B + b.mag B ≤ Na + Nb; have := ha.2; have := hb.2; omega⟩

theorem mul' {a b : WExp} {Na Nb : ℕ} (ha : MO B W a Na) (hb : MO B W b Nb)
    (h : Na * Nb < 2 ^ (W - 1)) : MO B W (mul a b) (Na * Nb) := by
  have hm : a.mag B * b.mag B ≤ Na * Nb := Nat.mul_le_mul ha.2 hb.2
  exact ⟨⟨ha.1, hb.1, by omega⟩, hm⟩

theorem sar' {a : WExp} {Na : ℕ} (ha : MO B W a Na) (c : ℕ) : MO B W (sar a c) Na :=
  ⟨ha.1, ha.2⟩

theorem sumE_range {n N : ℕ} {f : ℕ → WExp} (hf : ∀ l < n, MO B W (f l) N)
    (h : n * N < 2 ^ (W - 1)) : MO B W (sumE ((List.range n).map f)) (n * N) := by
  have hsum : (((List.range n).map f).map fun e => e.mag B).sum ≤ n * N := by
    rw [List.map_map, SelC.listSum_range]
    calc ∑ l ∈ Finset.range n, (fun e => e.mag B) (f l) ≤ ∑ _l ∈ Finset.range n, N :=
          Finset.sum_le_sum fun l hl => (hf l (Finset.mem_range.1 hl)).2
      _ = n * N := by simp
  refine ⟨magOK_sumE _ (fun e he => ?_) (lt_of_le_of_lt hsum h), by rw [mag_sumE]; exact hsum⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  exact (hf l (List.mem_range.1 hl)).1

end MO

/-- **The static check gives the range condition** on the values bounding the variables. -/
theorem allIn_of_MO {W N : ℕ} {G : ℕ → ℤ} {e : WExp} (h : MO (fun u => (G u).natAbs) W e N) :
    e.AllIn W G :=
  allIn_of_magOK' (fun u => by rw [Int.abs_eq_natAbs]) h.1

end WExp

end SLC

end LinearQuerySynthesis
