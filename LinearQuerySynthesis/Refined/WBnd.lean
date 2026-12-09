/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LetTools

set_option autoImplicit false

/-!
# Bounds on the subexpressions of word expressions

* `WExp.VarsP P e`: every variable of `e` satisfies `P` (`VarsLt t` is `VarsP (· < t)`);
* `vbd B e`, `rbd B e`: bounds on the absolute value of `e` and of every subexpression of `e` when
  every variable `u` is at most `B u` in absolute value (`abs_eval_le`), so that `e` stays in the
  range of `W`-bit words as soon as `rbd B e < 2^{W-1}` (**`allIn_of_rbd`**);
* `bitE_val`: `bitE x b` is bit `b` of `x` for every sign of `x`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace XC

open SLC SLC.WExp

/-- Every variable of an expression satisfies `P`. -/
def VarsP (P : ℕ → Prop) : WExp → Prop
  | .var u => P u
  | .cst _ => True
  | .add a b => VarsP P a ∧ VarsP P b
  | .sub a b => VarsP P a ∧ VarsP P b
  | .mul a b => VarsP P a ∧ VarsP P b
  | .sar a _ => VarsP P a

theorem varsP_mono {P Q : ℕ → Prop} (h : ∀ u, P u → Q u) : ∀ {e : WExp}, VarsP P e → VarsP Q e
  | .var u, hp => h u hp
  | .cst _, _ => trivial
  | .add _ _, hp => ⟨varsP_mono h hp.1, varsP_mono h hp.2⟩
  | .sub _ _, hp => ⟨varsP_mono h hp.1, varsP_mono h hp.2⟩
  | .mul _ _, hp => ⟨varsP_mono h hp.1, varsP_mono h hp.2⟩
  | .sar a _, hp => varsP_mono (e := a) h hp

theorem varsLt_of_varsP {t : ℕ} : ∀ {e : WExp}, VarsP (· < t) e → e.VarsLt t
  | .var _, hp => hp
  | .cst _, _ => trivial
  | .add _ _, hp => ⟨varsLt_of_varsP hp.1, varsLt_of_varsP hp.2⟩
  | .sub _ _, hp => ⟨varsLt_of_varsP hp.1, varsLt_of_varsP hp.2⟩
  | .mul _ _, hp => ⟨varsLt_of_varsP hp.1, varsLt_of_varsP hp.2⟩
  | .sar a _, hp => varsLt_of_varsP (e := a) hp

theorem varsP_and {P Q : ℕ → Prop} : ∀ {e : WExp}, VarsP P e → VarsP Q e →
    VarsP (fun u => P u ∧ Q u) e
  | .var _, hp, hq => ⟨hp, hq⟩
  | .cst _, _, _ => trivial
  | .add _ _, hp, hq => ⟨varsP_and hp.1 hq.1, varsP_and hp.2 hq.2⟩
  | .sub _ _, hp, hq => ⟨varsP_and hp.1 hq.1, varsP_and hp.2 hq.2⟩
  | .mul _ _, hp, hq => ⟨varsP_and hp.1 hq.1, varsP_and hp.2 hq.2⟩
  | .sar a _, hp, hq => varsP_and (e := a) hp hq

theorem sumF_varsP {P : ℕ → Prop} : ∀ (n : ℕ) (f : ℕ → WExp), (∀ i < n, VarsP P (f i)) →
    VarsP P (sumF n f)
  | 0, _, _ => trivial
  | n + 1, f, h => ⟨sumF_varsP n f fun i hi => h i (by omega), h n (by omega)⟩

/-- A bound on the absolute value of an expression, given bounds on the variables. -/
def vbd (B : ℕ → ℕ) : WExp → ℕ
  | .var u => B u
  | .cst c => c.natAbs
  | .add a b => vbd B a + vbd B b
  | .sub a b => vbd B a + vbd B b
  | .mul a b => vbd B a * vbd B b
  | .sar a c => vbd B a / 2 ^ c + 1

/-- A bound on the absolute values of all subexpressions, given bounds on the variables. -/
def rbd (B : ℕ → ℕ) : WExp → ℕ
  | .var u => B u
  | .cst c => c.natAbs
  | .add a b => max (max (rbd B a) (rbd B b)) (vbd B a + vbd B b)
  | .sub a b => max (max (rbd B a) (rbd B b)) (vbd B a + vbd B b)
  | .mul a b => max (max (rbd B a) (rbd B b)) (vbd B a * vbd B b)
  | .sar a c => max (rbd B a) (vbd B a / 2 ^ c + 1)

theorem abs_ediv_le (x : ℤ) (b : ℕ) : |x / 2 ^ b| ≤ (x.natAbs / 2 ^ b : ℕ) + 1 := by
  have hp : (0 : ℤ) < 2 ^ b := by positivity
  have hq := Int.emod_add_ediv_mul x (2 ^ b)
  have hr0 := Int.emod_nonneg x hp.ne'
  have hr1 := Int.emod_lt_of_pos x hp
  have hN : ((x.natAbs / 2 ^ b : ℕ) : ℤ) = |x| / 2 ^ b := by
    rw [Int.natCast_div, Int.natCast_natAbs]; push_cast; rfl
  rw [hN]
  have hq2 := Int.emod_add_ediv_mul |x| (2 ^ b)
  have hs0 := Int.emod_nonneg |x| hp.ne'
  have hs1 := Int.emod_lt_of_pos |x| hp
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hq2 hs0 hs1 ⊢
    rw [abs_of_nonneg (Int.ediv_nonneg hx hp.le)]
    linarith
  · have hneg : x / 2 ^ b < 0 := Int.ediv_neg_of_neg_of_pos hx hp
    rw [abs_of_neg hneg, abs_of_neg hx]
    have h1 : -(x / 2 ^ b) - 1 ≤ -x / 2 ^ b :=
      (Int.le_ediv_iff_mul_le hp).2 (by nlinarith [hq, hr1])
    linarith

theorem vbd_le_rbd (B : ℕ → ℕ) : ∀ e : WExp, vbd B e ≤ rbd B e
  | .var _ => le_rfl
  | .cst _ => le_rfl
  | .add _ _ => le_max_right _ _
  | .sub _ _ => le_max_right _ _
  | .mul _ _ => le_max_right _ _
  | .sar _ _ => le_max_right _ _

/-- **The value bound holds.** -/
theorem abs_eval_le {B : ℕ → ℕ} {v : ℕ → ℤ} :
    ∀ {e : WExp}, VarsP (fun u => |v u| ≤ B u) e → |e.eval v| ≤ vbd B e
  | .var _, h => h
  | .cst c, _ => by simp [WExp.eval, vbd]
  | .add a b, h => by
    simp only [WExp.eval, vbd, Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (abs_eval_le h.1) (abs_eval_le h.2))
  | .sub a b, h => by
    simp only [WExp.eval, vbd, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (abs_eval_le h.1) (abs_eval_le h.2))
  | .mul a b, h => by
    simp only [WExp.eval, vbd, Nat.cast_mul, abs_mul]
    exact mul_le_mul (abs_eval_le h.1) (abs_eval_le h.2) (abs_nonneg _) (by positivity)
  | .sar a c, h => by
    simp only [WExp.eval, vbd]
    have h1 := abs_ediv_le (a.eval v) c
    have h2 : (a.eval v).natAbs ≤ vbd B a := by
      have := abs_eval_le (e := a) h
      rw [Int.abs_eq_natAbs] at this
      exact_mod_cast this
    have h3 : (a.eval v).natAbs / 2 ^ c ≤ vbd B a / 2 ^ c := Nat.div_le_div_right h2
    push_cast at h1 ⊢
    have h4 : (((a.eval v).natAbs / 2 ^ c : ℕ) : ℤ) ≤ ((vbd B a / 2 ^ c : ℕ) : ℤ) := by
      exact_mod_cast h3
    push_cast at h4
    linarith

theorem inRange_of_abs {W : ℕ} {x : ℤ} {X : ℕ} (hx : |x| ≤ X) (hX : (X : ℤ) < 2 ^ (W - 1)) :
    InRange W x := by
  constructor
  · have := neg_abs_le x; linarith
  · have := le_abs_self x; linarith

/-- **Range from the bound.** -/
theorem allIn_of_rbd {W : ℕ} {B : ℕ → ℕ} {v : ℕ → ℤ} :
    ∀ {e : WExp}, VarsP (fun u => |v u| ≤ B u) e → ((rbd B e : ℕ) : ℤ) < 2 ^ (W - 1) → e.AllIn W v
  | .var u, h, hb => inRange_of_abs (abs_eval_le (e := .var u) h) hb
  | .cst c, h, hb => inRange_of_abs (abs_eval_le (e := .cst c) h) hb
  | .add a b, h, hb => by
    simp only [rbd] at hb
    refine ⟨allIn_of_rbd h.1 (lt_of_le_of_lt ?_ hb), allIn_of_rbd h.2 (lt_of_le_of_lt ?_ hb),
      inRange_of_abs (abs_eval_le (e := .add a b) h) (lt_of_le_of_lt ?_ hb)⟩ <;>
      exact_mod_cast (by simp [vbd])
  | .sub a b, h, hb => by
    simp only [rbd] at hb
    refine ⟨allIn_of_rbd h.1 (lt_of_le_of_lt ?_ hb), allIn_of_rbd h.2 (lt_of_le_of_lt ?_ hb),
      inRange_of_abs (abs_eval_le (e := .sub a b) h) (lt_of_le_of_lt ?_ hb)⟩ <;>
      exact_mod_cast (by simp [vbd])
  | .mul a b, h, hb => by
    simp only [rbd] at hb
    refine ⟨allIn_of_rbd h.1 (lt_of_le_of_lt ?_ hb), allIn_of_rbd h.2 (lt_of_le_of_lt ?_ hb),
      inRange_of_abs (abs_eval_le (e := .mul a b) h) (lt_of_le_of_lt ?_ hb)⟩ <;>
      exact_mod_cast (by simp [vbd])
  | .sar a c, h, hb => by
    simp only [rbd] at hb
    refine ⟨allIn_of_rbd (e := a) h (lt_of_le_of_lt ?_ hb),
      inRange_of_abs (abs_eval_le (e := .sar a c) h) (lt_of_le_of_lt ?_ hb)⟩ <;>
      exact_mod_cast (by simp [vbd])

/-- **Monotonicity in the variable bounds.** -/
theorem vbd_mono {B B' : ℕ → ℕ} : ∀ {e : WExp}, VarsP (fun u => B u ≤ B' u) e → vbd B e ≤ vbd B' e
  | .var _, h => h
  | .cst _, _ => le_rfl
  | .add _ _, h => Nat.add_le_add (vbd_mono h.1) (vbd_mono h.2)
  | .sub _ _, h => Nat.add_le_add (vbd_mono h.1) (vbd_mono h.2)
  | .mul _ _, h => Nat.mul_le_mul (vbd_mono h.1) (vbd_mono h.2)
  | .sar a _, h => Nat.add_le_add_right (Nat.div_le_div_right (vbd_mono (e := a) h)) 1

theorem rbd_mono {B B' : ℕ → ℕ} : ∀ {e : WExp}, VarsP (fun u => B u ≤ B' u) e → rbd B e ≤ rbd B' e
  | .var _, h => h
  | .cst _, _ => le_rfl
  | .add _ _, h => max_le_max (max_le_max (rbd_mono h.1) (rbd_mono h.2))
      (Nat.add_le_add (vbd_mono h.1) (vbd_mono h.2))
  | .sub _ _, h => max_le_max (max_le_max (rbd_mono h.1) (rbd_mono h.2))
      (Nat.add_le_add (vbd_mono h.1) (vbd_mono h.2))
  | .mul _ _, h => max_le_max (max_le_max (rbd_mono h.1) (rbd_mono h.2))
      (Nat.mul_le_mul (vbd_mono h.1) (vbd_mono h.2))
  | .sar a _, h => max_le_max (rbd_mono (e := a) h)
      (Nat.add_le_add_right (Nat.div_le_div_right (vbd_mono (e := a) h)) 1)

theorem vbd_sumF (B : ℕ → ℕ) : ∀ (n : ℕ) (f : ℕ → WExp),
    vbd B (sumF n f) = ∑ i ∈ Finset.range n, vbd B (f i)
  | 0, _ => rfl
  | n + 1, f => by
    rw [Finset.sum_range_succ, ← vbd_sumF B n f]
    rfl

theorem rbd_sumF (B : ℕ → ℕ) : ∀ (n : ℕ) (f : ℕ → WExp),
    rbd B (sumF n f) ≤ ∑ i ∈ Finset.range n, rbd B (f i)
  | 0, _ => le_rfl
  | n + 1, f => by
    rw [Finset.sum_range_succ]
    show max (max (rbd B (sumF n f)) (rbd B (f n))) (vbd B (sumF n f) + vbd B (f n)) ≤ _
    have h1 := rbd_sumF B n f
    have h2 : vbd B (sumF n f) ≤ ∑ i ∈ Finset.range n, rbd B (f i) := by
      rw [vbd_sumF]; exact Finset.sum_le_sum fun i _ => vbd_le_rbd B _
    have h3 := vbd_le_rbd B (f n)
    refine max_le (max_le ?_ ?_) ?_ <;> omega

/-- The bound of the variables of an expression is a uniform bound on its variables. -/
theorem allIn_const {W C : ℕ} {v : ℕ → ℤ} {e : WExp} (hv : VarsP (fun u => |v u| ≤ C) e)
    (hb : ((rbd (fun _ => C) e : ℕ) : ℤ) < 2 ^ (W - 1)) : e.AllIn W v :=
  allIn_of_rbd hv hb

theorem bitE_varsP {P : ℕ → Prop} {x : WExp} (hx : VarsP P x) (b : ℕ) : VarsP P (bitE x b) :=
  ⟨hx, trivial, hx⟩

/-- **Bit `b` of an integer of any sign.** -/
theorem bitE_val (x : WExp) (v : ℕ → ℤ) (b : ℕ) : (bitE x b).eval v = x.eval v / 2 ^ b % 2 := by
  simp only [bitE, WExp.eval]
  have hdiv : x.eval v / 2 ^ (b + 1) = x.eval v / 2 ^ b / 2 := by
    rw [pow_succ, Int.ediv_ediv_of_nonneg (by positivity)]
  rw [hdiv]
  have := Int.emod_add_ediv_mul (x.eval v / 2 ^ b) 2
  linarith

theorem bitE_01 (x : WExp) (v : ℕ → ℤ) (b : ℕ) :
    (bitE x b).eval v = 0 ∨ (bitE x b).eval v = 1 := by
  rw [bitE_val]
  have h1 := Int.emod_nonneg (x.eval v / 2 ^ b) (by norm_num : (2 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos (x.eval v / 2 ^ b) (by norm_num : (0 : ℤ) < 2)
  omega

theorem eqE_varsP {P : ℕ → Prop} {W : ℕ} {x y : WExp} (hx : VarsP P x) (hy : VarsP P y) :
    VarsP P (eqE W x y) :=
  ⟨trivial, ⟨⟨hx, hy⟩, ⟨hy, hx⟩⟩⟩

end XC

end Refined

end LinearQuerySynthesis
