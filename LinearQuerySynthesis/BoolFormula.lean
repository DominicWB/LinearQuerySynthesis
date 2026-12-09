/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# Boolean formulas

A small Boolean circuit model for the classical oracle: formulas over the input bits
`x 0, x 1, …` with the gates `NOT`, `AND`, `XOR` and the constants, evaluated in `ZMod 2`
(`BF.eval`). `BF.size` is the number of nodes (gates, inputs and constants) and `BF.VarsLt n f`
says that `f` reads only the inputs below `n`, so that `f` is a circuit on `n` input bits
(`BF.eval_congr`). A formula is a Boolean circuit of fan-out one: its size bounds the size of a
circuit with the same gates computing the same function.

* `xorL`: the exclusive or of a list (`eval_xorL`, `size_xorL`).
* `ltF b c k`: the comparison `[t mod 2^k < c mod 2^k]` of the number `t` with bit `j` at the input
  `b + j` with a constant `c` (`eval_ltF`), at most `4k + 1` nodes.
* `eqF b c k`: the equality of the inputs `b, …, b + k - 1` with the bits of a constant `c`
  (`eval_eqF`), at most `3k + 1` nodes.
* `parF b w`: the parity `∑ w_i x_{b+i}` of the inputs with a constant word `w` (`eval_parF`),
  `2K + 1` nodes.
-/

namespace LinearQuerySynthesis

/-- Boolean formulas over the input bits `x 0, x 1, …`. -/
inductive BF where
  | var : ℕ → BF
  | const : ZMod 2 → BF
  | not : BF → BF
  | and : BF → BF → BF
  | xor : BF → BF → BF

namespace BF

/-- The value of a formula on the input bits `x`. -/
def eval (x : ℕ → ZMod 2) : BF → ZMod 2
  | var i => x i
  | const b => b
  | not f => 1 + eval x f
  | and f g => eval x f * eval x g
  | xor f g => eval x f + eval x g

/-- The size: the number of nodes (gates, inputs and constants). -/
def size : BF → ℕ
  | var _ => 1
  | const _ => 1
  | not f => size f + 1
  | and f g => size f + size g + 1
  | xor f g => size f + size g + 1

/-- The formula reads only the inputs below `n`. -/
def VarsLt (n : ℕ) : BF → Prop
  | var i => i < n
  | const _ => True
  | not f => VarsLt n f
  | and f g => VarsLt n f ∧ VarsLt n g
  | xor f g => VarsLt n f ∧ VarsLt n g

/-- A formula that reads only the inputs below `n` depends only on them. -/
theorem eval_congr {n : ℕ} {x x' : ℕ → ZMod 2} (h : ∀ i < n, x i = x' i) :
    ∀ {f : BF}, VarsLt n f → eval x f = eval x' f
  | var i, hf => h i hf
  | const _, _ => rfl
  | not f, hf => by
    show 1 + eval x f = 1 + eval x' f
    rw [eval_congr h (f := f) hf]
  | and f g, hf => by
    show eval x f * eval x g = eval x' f * eval x' g
    rw [eval_congr h (f := f) hf.1, eval_congr h (f := g) hf.2]
  | xor f g, hf => by
    show eval x f + eval x g = eval x' f + eval x' g
    rw [eval_congr h (f := f) hf.1, eval_congr h (f := g) hf.2]

theorem VarsLt.mono {n n' : ℕ} (hn : n ≤ n') (f : BF) (hf : VarsLt n f) : VarsLt n' f := by
  induction f with
  | var i => exact lt_of_lt_of_le hf hn
  | const _ => trivial
  | not f ih => exact ih hf
  | and f g ihf ihg => exact ⟨ihf hf.1, ihg hf.2⟩
  | xor f g ihf ihg => exact ⟨ihf hf.1, ihg hf.2⟩

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

/-! ### Lists -/

/-- The exclusive or of a list of formulas. -/
def xorL : List BF → BF
  | [] => const 0
  | f :: fs => xor f (xorL fs)

theorem eval_xorL (x : ℕ → ZMod 2) : ∀ fs : List BF, eval x (xorL fs) = (fs.map (eval x)).sum
  | [] => rfl
  | f :: fs => by simp only [xorL, eval, eval_xorL x fs, List.map_cons, List.sum_cons]

theorem size_xorL : ∀ fs : List BF, size (xorL fs) = (fs.map size).sum + fs.length + 1
  | [] => rfl
  | f :: fs => by
    simp only [xorL, size, size_xorL fs, List.map_cons, List.sum_cons, List.length_cons]; ring

theorem varsLt_xorL {n : ℕ} : ∀ {fs : List BF}, (∀ f ∈ fs, VarsLt n f) → VarsLt n (xorL fs)
  | [], _ => trivial
  | f :: _, h =>
    ⟨h f List.mem_cons_self, varsLt_xorL fun g hg => h g (List.mem_cons_of_mem _ hg)⟩

/-! ### Comparison with a constant -/

/-- **The comparison with a constant**: `[t mod 2^k < c mod 2^k]` for the number `t` whose bit `j`
is the input `b + j`, from the least significant bit up: at bit `k` the comparison is decided if
the bits differ and is the comparison of the lower bits otherwise. -/
def ltF (b c : ℕ) : ℕ → BF
  | 0 => const 0
  | k + 1 =>
    if c / 2 ^ k % 2 = 1 then not (and (var (b + k)) (not (ltF b c k)))
    else and (not (var (b + k))) (ltF b c k)

theorem eval_ltF (b c t : ℕ) (x : ℕ → ZMod 2) :
    ∀ k : ℕ, (∀ j < k, x (b + j) = ((t / 2 ^ j % 2 : ℕ) : ZMod 2)) →
      eval x (ltF b c k) = if t % 2 ^ k < c % 2 ^ k then 1 else 0
  | 0, _ => by simp [ltF, eval, Nat.mod_one]
  | k + 1, hx => by
    have ih := eval_ltF b c t x k fun j hj => hx j (by omega)
    have hk := hx k (by omega)
    have hpos : 0 < 2 ^ k := by positivity
    have ht := Nat.mod_lt t hpos
    have hc := Nat.mod_lt c hpos
    rw [Nat.mod_pow_succ (x := t), Nat.mod_pow_succ (x := c)]
    rcases Nat.mod_two_eq_zero_or_one (t / 2 ^ k) with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h2 | h2 <;>
      rw [h1] at hk <;>
      simp only [ltF, h2, eval, ih, hk, h1, ↓reduceIte, Nat.cast_zero, Nat.cast_one, mul_zero,
        mul_one, add_zero, zero_mul, one_mul, zero_ne_one] <;>
      split_ifs <;> first | decide | omega

theorem size_ltF (b c : ℕ) : ∀ k : ℕ, size (ltF b c k) ≤ 4 * k + 1
  | 0 => by simp [ltF, size]
  | k + 1 => by
    have ih := size_ltF b c k
    unfold ltF
    split_ifs <;> simp only [size] <;> omega

theorem varsLt_ltF {n b : ℕ} (c : ℕ) : ∀ {k : ℕ}, b + k ≤ n → VarsLt n (ltF b c k)
  | 0, _ => trivial
  | k + 1, h => by
    have ih := varsLt_ltF (n := n) (b := b) c (k := k) (by omega)
    unfold ltF
    split_ifs
    · exact ⟨by show b + k < n; omega, ih⟩
    · exact ⟨by show b + k < n; omega, ih⟩

/-! ### Equality with a constant -/

/-- **The equality with a constant**: `AND` over `j < k` of `[x_{b+j} = bit j of c]`. -/
def eqF (b c : ℕ) : ℕ → BF
  | 0 => const 1
  | k + 1 => and (eqF b c k) (if c / 2 ^ k % 2 = 1 then var (b + k) else not (var (b + k)))

theorem eval_eqF (b c : ℕ) (x : ℕ → ZMod 2) : ∀ k : ℕ,
    eval x (eqF b c k) = if ∀ j < k, x (b + j) = ((c / 2 ^ j % 2 : ℕ) : ZMod 2) then 1 else 0
  | 0 => by simp [eqF, eval]
  | k + 1 => by
    have ih := eval_eqF b c x k
    have hall : (∀ j < k + 1, x (b + j) = ((c / 2 ^ j % 2 : ℕ) : ZMod 2)) ↔
        (∀ j < k, x (b + j) = ((c / 2 ^ j % 2 : ℕ) : ZMod 2)) ∧
          x (b + k) = ((c / 2 ^ k % 2 : ℕ) : ZMod 2) := by
      constructor
      · intro h; exact ⟨fun j hj => h j (by omega), h k (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact h1 j hj
        · exact h2
    simp only [hall]
    simp only [eqF, eval, ih]
    rcases Nat.mod_two_eq_zero_or_one (c / 2 ^ k) with h2 | h2 <;>
      rcases zmod2_cases (x (b + k)) with h3 | h3 <;>
      simp only [h2, h3, ↓reduceIte, Nat.cast_zero, Nat.cast_one, zero_ne_one, one_ne_zero,
        and_true, and_false, eval] <;>
      split_ifs <;> decide

theorem size_eqF (b c : ℕ) : ∀ k : ℕ, size (eqF b c k) ≤ 3 * k + 1
  | 0 => by simp [eqF, size]
  | k + 1 => by
    have ih := size_eqF b c k
    unfold eqF
    split_ifs <;> simp only [size] <;> omega

theorem varsLt_eqF {n b : ℕ} (c : ℕ) : ∀ {k : ℕ}, b + k ≤ n → VarsLt n (eqF b c k)
  | 0, _ => trivial
  | k + 1, h => by
    have ih := varsLt_eqF (n := n) (b := b) c (k := k) (by omega)
    unfold eqF
    split_ifs
    · exact ⟨ih, by show b + k < n; omega⟩
    · exact ⟨ih, by show b + k < n; omega⟩

/-! ### Parity with a constant word -/

/-- **The parity with a constant word**: `∑_i w_i x_{b+i}`. -/
def parF (b : ℕ) {K : ℕ} (w : Fin K → ZMod 2) : BF :=
  xorL ((List.finRange K).map fun i => if w i = 1 then var (b + i) else const 0)

theorem eval_parF (b : ℕ) {K : ℕ} (w : Fin K → ZMod 2) (x : ℕ → ZMod 2) :
    eval x (parF b w) = ∑ i, w i * x (b + i) := by
  rw [parF, eval_xorL, List.map_map, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro i _
  rcases zmod2_cases (w i) with h | h <;> simp [h, eval]

theorem size_parF (b : ℕ) {K : ℕ} (w : Fin K → ZMod 2) : size (parF b w) = 2 * K + 1 := by
  rw [parF, size_xorL, List.map_map, List.length_map, List.length_finRange]
  have : ((List.finRange K).map (size ∘ fun i => if w i = 1 then var (b + i) else const 0)) =
      (List.finRange K).map fun _ => 1 := by
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    split_ifs <;> rfl
  rw [this, List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul, mul_one]
  omega

theorem varsLt_parF {n b : ℕ} {K : ℕ} (w : Fin K → ZMod 2) (h : b + K ≤ n) :
    VarsLt n (parF b w) := by
  refine varsLt_xorL fun f hf => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hf
  split_ifs
  · show b + i < n; have := i.2; omega
  · trivial

end BF

end LinearQuerySynthesis
