/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrChain

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

/-!
# Tools for let-programs: their run, comparisons, sums and bits

* `fix_xletsEval`: the run `xletsEval` of a well-formed let-program is a fixed point of it;
  **`fix_unique`**: two fixed points that agree on the inputs agree on every variable.
* `eqE x y`: the indicator `[x = y]` with one multiplication and one sign test (`eqE_spec`);
  `orE`, `orL`: the disjunction of bits; `sumF`: sums; `bitE x b`: bit `b` of `x ≥ 0`.
* `matIn_abs`: the words of a matrix of norm at most `17/16` at scale `2^e` lie within `2^{e+1}`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC

section Fix

/-- **The run of a let-program is a fixed point of it.** -/
theorem fix_xletsEval : ∀ (xs : List XE) (v : ℕ → ℤ) (t : ℕ), XLetsOK xs t →
    XIsFix xs (xletsEval xs v t) t
  | [], _, _, _ => fun j hj => absurd hj (by simp)
  | x :: xs, v, t, hok => by
    obtain ⟨hx, hxs⟩ := hok.cons
    have ih := fix_xletsEval xs (Function.update v t (x.eval v)) (t + 1) hxs
    intro j hj
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero, xletsEval]
      rw [xletsEval_lt _ _ _ (by omega), Function.update_self]
      refine XE.eval_congr hx fun u hu => ?_
      rw [xletsEval_lt _ _ _ (by omega), Function.update_of_ne (by omega)]
    | succ j =>
      simp only [List.getElem_cons_succ, xletsEval]
      have := ih j (by simpa using hj)
      rwa [show t + 1 + j = t + (j + 1) by omega] at this

/-- **Fixed points are unique**: two fixed points of a well-formed let-program that agree below its
first variable agree on every variable. -/
theorem fix_unique {xs : List XE} {t : ℕ} (hok : XLetsOK xs t) {F G : ℕ → ℤ}
    (hF : XIsFix xs F t) (hG : XIsFix xs G t) (h : ∀ u < t, F u = G u) :
    ∀ u < t + xs.length, F u = G u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    by_cases hut : u < t
    · exact h u hut
    · obtain ⟨j, rfl⟩ : ∃ j, u = t + j := ⟨u - t, by omega⟩
      have hj : j < xs.length := by omega
      rw [hF j hj, hG j hj]
      exact XE.eval_congr (hok j hj) fun w hw => ih w hw (by omega)

end Fix

section Exprs

open WExp

/-- The indicator `[x = y]`: `1 + ⌊(x - y)(y - x) / 2^{W-1}⌋`. -/
def eqE (W : ℕ) (x y : WExp) : WExp :=
  .add (.cst 1) (.sar (.mul (.sub x y) (.sub y x)) (W - 1))

theorem eqE_varsLt {W t : ℕ} {x y : WExp} (hx : x.VarsLt t) (hy : y.VarsLt t) :
    (eqE W x y).VarsLt t :=
  ⟨trivial, ⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩⟩

theorem eqE_size (W : ℕ) (x y : WExp) : (eqE W x y).size = 2 * x.size + 2 * y.size + 6 := by
  simp only [eqE, WExp.size]; ring

/-- **The indicator of equality**: for values `0 ≤ x, y ≤ X` with `X² < 2^{W-1}`, the value of
`eqE` is `[x = y]` and every subexpression lies in range. -/
theorem eqE_spec {W : ℕ} {x y : WExp} {v : ℕ → ℤ} {X : ℤ} (hx : x.AllIn W v) (hy : y.AllIn W v)
    (hx0 : 0 ≤ x.eval v) (hxX : x.eval v ≤ X) (hy0 : 0 ≤ y.eval v) (hyX : y.eval v ≤ X)
    (hX1 : 1 ≤ X) (hXW : X * X < 2 ^ (W - 1)) :
    (eqE W x y).eval v = (if x.eval v = y.eval v then 1 else 0) ∧ (eqE W x y).AllIn W v := by
  have hW1 : (1 : ℤ) < 2 ^ (W - 1) := by nlinarith
  have hd : (x.eval v - y.eval v) * (y.eval v - x.eval v) = -((x.eval v - y.eval v) ^ 2) := by ring
  have hsq : (x.eval v - y.eval v) ^ 2 ≤ X * X := by nlinarith
  have hsar : (x.eval v - y.eval v) * (y.eval v - x.eval v) / 2 ^ (W - 1) =
      if x.eval v = y.eval v then 0 else -1 := by
    rw [SelC.sign_div (by rw [hd]; nlinarith) (by rw [hd]; nlinarith), hd]
    by_cases h : x.eval v = y.eval v
    · rw [ite_eq_left h, ite_eq_left (by rw [h]; simp)]
    · have h1 : 0 < (x.eval v - y.eval v) ^ 2 := by
        have : x.eval v - y.eval v ≠ 0 := sub_ne_zero.2 h
        positivity
      rw [ite_eq_right h, ite_eq_right (by linarith)]
  have hval : (eqE W x y).eval v = if x.eval v = y.eval v then 1 else 0 := by
    simp only [eqE, WExp.eval]
    rw [hsar]; split_ifs <;> ring
  refine ⟨hval, ?_⟩
  simp only [eqE, WExp.AllIn, WExp.eval]
  refine ⟨⟨by linarith, by linarith⟩, ⟨⟨⟨hx, hy, ⟨by nlinarith, by nlinarith⟩⟩,
    ⟨hy, hx, ⟨by nlinarith, by nlinarith⟩⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩, ?_⟩
  · rw [hsar]; split_ifs <;> constructor <;> linarith
  · rw [hsar]; split_ifs <;> constructor <;> linarith


/-- The sum `f 0 + ⋯ + f (n - 1)` (and `0` for `n = 0`). -/
def sumF : ℕ → (ℕ → WExp) → WExp
  | 0, _ => .cst 0
  | n + 1, f => .add (sumF n f) (f n)

theorem sumF_eval (v : ℕ → ℤ) : ∀ (n : ℕ) (f : ℕ → WExp),
    (sumF n f).eval v = ∑ i ∈ Finset.range n, (f i).eval v
  | 0, _ => rfl
  | n + 1, f => by
    rw [Finset.sum_range_succ, ← sumF_eval v n f]
    rfl

theorem sumF_varsLt {t : ℕ} : ∀ (n : ℕ) (f : ℕ → WExp), (∀ i < n, (f i).VarsLt t) →
    (sumF n f).VarsLt t
  | 0, _, _ => trivial
  | n + 1, f, h => ⟨sumF_varsLt n f fun i hi => h i (by omega), h n (by omega)⟩

theorem sumF_size : ∀ (n : ℕ) (f : ℕ → WExp),
    (sumF n f).size = 1 + ∑ i ∈ Finset.range n, ((f i).size + 1)
  | 0, _ => rfl
  | n + 1, f => by
    rw [Finset.sum_range_succ, ← Nat.add_assoc, ← sumF_size n f]
    simp only [sumF, WExp.size]; ring

theorem inRange_zero {W : ℕ} : InRange W 0 := ⟨by simp, by positivity⟩

theorem sumF_allIn {W : ℕ} {v : ℕ → ℤ} : ∀ (n : ℕ) (f : ℕ → WExp),
    (∀ i < n, (f i).AllIn W v) →
    (∀ j ≤ n, InRange W (∑ i ∈ Finset.range j, (f i).eval v)) → (sumF n f).AllIn W v
  | 0, _, _, _ => inRange_zero
  | n + 1, f, h, hr => by
    refine ⟨sumF_allIn n f (fun i hi => h i (by omega)) (fun j hj => hr j (by omega)),
      h n (by omega), ?_⟩
    rw [sumF_eval]
    have := hr (n + 1) le_rfl
    rwa [Finset.sum_range_succ] at this

/-- The disjunction `x ∨ y = x + y - x y` of two bits held by the variables `a`, `b`. -/
def orV (a b : ℕ) : WExp := .sub (.add (.var a) (.var b)) (.mul (.var a) (.var b))

theorem orV_size (a b : ℕ) : (orV a b).size = 3 := rfl

/-- **The disjunction of two bits**, with every subexpression in range for `2 < 2^{W-1}`. -/
theorem orV_spec {W : ℕ} {v : ℕ → ℤ} (hW : (2 : ℤ) < 2 ^ (W - 1)) {a b : ℕ}
    (ha : v a = 0 ∨ v a = 1) (hb : v b = 0 ∨ v b = 1) :
    (orV a b).eval v = (if v a = 0 ∧ v b = 0 then 0 else 1) ∧ (orV a b).AllIn W v := by
  simp only [orV, WExp.eval, WExp.AllIn, InRange]
  generalize (2 : ℤ) ^ (W - 1) = P at hW ⊢
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> rw [h1, h2] <;> simp <;> omega

/-- Bit `b` of `x ≥ 0`: `⌊x / 2^b⌋ - 2 ⌊x / 2^{b+1}⌋`. -/
def bitE (x : WExp) (b : ℕ) : WExp := .sub (.sar x b) (.mul (.cst 2) (.sar x (b + 1)))

theorem bitE_varsLt {t : ℕ} {x : WExp} (hx : x.VarsLt t) (b : ℕ) : (bitE x b).VarsLt t :=
  ⟨hx, trivial, hx⟩

theorem bitE_size (x : WExp) (b : ℕ) : (bitE x b).size = 2 * x.size + 5 := by
  simp only [bitE, WExp.size]; ring

/-- **A bit of a non-negative value**: `x / 2^b mod 2`, with every subexpression in range for
`0 ≤ x < 2^{W-1}` and `2 < 2^{W-1}`. -/
theorem bitE_spec {W : ℕ} {x : WExp} {v : ℕ → ℤ} (hx : x.AllIn W v) (hx0 : 0 ≤ x.eval v)
    (hxW : x.eval v < 2 ^ (W - 1)) (hW : (2 : ℤ) < 2 ^ (W - 1)) (b : ℕ) :
    (bitE x b).eval v = x.eval v / 2 ^ b % 2 ∧ (bitE x b).AllIn W v := by
  have h2b : (0 : ℤ) < 2 ^ b := by positivity
  have hdiv : x.eval v / 2 ^ (b + 1) = x.eval v / 2 ^ b / 2 := by
    rw [pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]
  have hq0 : 0 ≤ x.eval v / 2 ^ b := Int.ediv_nonneg hx0 h2b.le
  have hq1 : x.eval v / 2 ^ b ≤ x.eval v := Int.ediv_le_self _ hx0
  have hval : (bitE x b).eval v = x.eval v / 2 ^ b % 2 := by
    simp only [bitE, WExp.eval]
    rw [hdiv]
    have := Int.emod_add_ediv_mul (x.eval v / 2 ^ b) 2
    linarith
  have hm0 : 0 ≤ x.eval v / 2 ^ b % 2 := Int.emod_nonneg _ (by norm_num)
  have hm1 : x.eval v / 2 ^ b % 2 < 2 := Int.emod_lt_of_pos _ (by norm_num)
  have hr0 : 0 ≤ x.eval v / 2 ^ (b + 1) := Int.ediv_nonneg hx0 (by positivity)
  have hr1 : 2 * (x.eval v / 2 ^ (b + 1)) ≤ x.eval v / 2 ^ b := by
    rw [hdiv]; have := Int.emod_add_ediv_mul (x.eval v / 2 ^ b) 2; linarith
  refine ⟨hval, ?_⟩
  simp only [bitE, WExp.AllIn, WExp.eval]
  refine ⟨⟨hx, ⟨by linarith, by linarith⟩⟩, ⟨⟨by linarith, by linarith⟩, ⟨hx, ⟨by linarith, by linarith⟩⟩,
    ⟨by linarith, by linarith⟩⟩, ?_⟩
  have := hval
  simp only [bitE, WExp.eval] at this
  rw [this]; constructor <;> linarith

end Exprs

section Words

open Exec Matrix

/-- **The words of a matrix of norm at most `17/16`** at scale `2^e` lie within `2^{e+1}`. -/
theorem matIn_abs {d e : ℕ} (M : Matrix (Fin d) (Fin d) QC) (hden : ∀ x y, DenC (2 ^ e) (M x y))
    (hM : ‖cm M‖ ≤ 17 / 16) (q : ℕ) : |ChainC.matIn d e M q| ≤ 2 ^ (e + 1) := by
  have hp : (2 : ℚ) ^ e ≠ 0 := by positivity
  have key : ∀ x y : Fin d, |numQ e (M x y).re| ≤ 2 ^ (e + 1) ∧ |numQ e (M x y).im| ≤ 2 ^ (e + 1) := by
    intro x y
    have hn : ‖QC.toC (M x y)‖ ≤ 17 / 16 := (norm_apply_le_norm (cm M) x y).trans hM
    have h1 : (M x y).re = ((numQ e (M x y).re : ℤ) : ℚ) / 2 ^ e := by
      rw [numQ_eq (hden x y).1, mul_div_cancel_right₀ _ hp]
    have h2 : (M x y).im = ((numQ e (M x y).im : ℤ) : ℚ) / 2 ^ e := by
      rw [numQ_eq (hden x y).2, mul_div_cancel_right₀ _ hp]
    exact ⟨ChildC.num_abs_le (Or.inl h1) hn, ChildC.num_abs_le (Or.inr h2) hn⟩
  unfold ChainC.matIn
  split_ifs with h1 h2
  · exact (key _ _).1
  · exact (key _ _).2
  · simp only [abs_zero]; positivity

end Words

end XC

end Refined

end LinearQuerySynthesis
