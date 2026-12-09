/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Lift

/-!
# One-qubit gates on distinct wires

* `prodWires l g`: the one-qubit gates `g i` on the wires of the list `l`, the head applied first;
  **`prodWires_apply`**: on distinct wires its entries are the products `∏ g i (x i) (y i)` when
  `x` and `y` agree off the list.
* `hLayer l`: Hadamards on the wires `l`; `eval_hLayer`.
* `hadamard_apply_prod`: the entries of `H^{⊗k}` are products of one-qubit entries.
* Combining `eval_hLayer` with `hadamard_apply_prod` identifies Hadamards on `k` distinct wires with `H^{⊗k}`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- The one-qubit gates `g i` on the wires of `l`, the head applied first. -/
noncomputable def prodWires (g : W → Matrix (ZMod 2) (ZMod 2) ℂ) : List W → Matrix (St W) (St W) ℂ
  | [] => 1
  | i :: l => prodWires g l * onWire i (g i)

/-- **One-qubit gates on distinct wires** act as the tensor product. -/
theorem prodWires_apply (g : W → Matrix (ZMod 2) (ZMod 2) ℂ) :
    ∀ (l : List W), l.Nodup → ∀ x y : St W,
      prodWires g l x y = if ∀ w, w ∉ l → x w = y w then (l.map fun i => g i (x i) (y i)).prod else 0
  | [], _, x, y => by
    simp only [prodWires, List.not_mem_nil, not_false_eq_true, forall_const, List.map_nil,
      List.prod_nil, one_apply]
    by_cases h : x = y
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (funext h'))]
  | i :: l, hl, x, y => by
    have hi : i ∉ l := (List.nodup_cons.1 hl).1
    have hl' : l.Nodup := (List.nodup_cons.1 hl).2
    rw [prodWires, mul_apply, Finset.sum_eq_single (Function.update y i (x i))]
    · rw [prodWires_apply g l hl', onWire_apply]
      simp only [Function.update_self]
      have h1 : (∀ w, w ≠ i → Function.update y i (x i) w = y w) := fun w hw =>
        Function.update_of_ne hw _ _
      rw [ite_eq_left h1]
      have hprod : (l.map fun j => g j (x j) (Function.update y i (x i) j)) =
          l.map fun j => g j (x j) (y j) := by
        refine List.map_congr_left fun j hj => ?_
        rw [Function.update_of_ne (fun e => hi (by rw [← e]; exact hj))]
      rw [hprod]
      by_cases h : ∀ w, w ∉ i :: l → x w = y w
      · have h2 : ∀ w, w ∉ l → x w = Function.update y i (x i) w := by
          intro w hw
          by_cases hwi : w = i
          · subst hwi; simp
          · rw [Function.update_of_ne hwi]; exact h w (by simp [hwi, hw])
        rw [ite_eq_left h2, ite_eq_left h, List.map_cons, List.prod_cons, mul_comm]
      · have h2 : ¬ ∀ w, w ∉ l → x w = Function.update y i (x i) w := by
          intro h2; apply h; intro w hw
          have hwi : w ≠ i := fun e => hw (by simp [e])
          have := h2 w (fun hm => hw (List.mem_cons_of_mem _ hm))
          rwa [Function.update_of_ne hwi] at this
        rw [ite_eq_right h2, ite_eq_right h, zero_mul]
    · intro z _ hz
      rw [onWire_apply]
      by_cases hzy : ∀ w, w ≠ i → z w = y w
      · rw [ite_eq_left hzy, prodWires_apply g l hl']
        have hzi : z i ≠ x i := by
          intro e; apply hz; funext w
          by_cases hwi : w = i
          · subst hwi; simp [e]
          · rw [Function.update_of_ne hwi]; exact hzy w hwi
        have : ¬ ∀ w, w ∉ l → x w = z w := fun h => hzi (h i hi).symm
        rw [ite_eq_right this, zero_mul]
      · rw [ite_eq_right hzy, mul_zero]
    · simp

/-- Hadamards on the wires `l`. -/
def hLayer (l : List W) : ECirc W := l.map EG.H

theorem eval_hLayer (l : List W) : (hLayer l).eval = prodWires (fun _ => matH) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [hLayer] at ih ⊢
    simp only [List.map_cons, ECirc.eval_cons, ih, prodWires, EG.mat]

@[simp] theorem length_hLayer (l : List W) : (hLayer l).length = l.length := List.length_map _

/-- **The entries of `H^{⊗k}`** are products of one-qubit entries. -/
theorem sqrt_two_pow (k : ℕ) : Real.sqrt (2 ^ k) = Real.sqrt 2 ^ k := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
    Real.mul_self_sqrt (by norm_num)]

theorem hadamard_apply_prod {k : ℕ} (u v : Fin k → ZMod 2) :
    hadamard k u v = ∏ j, matH (u j) (v j) := by
  simp only [hadamard, Matrix.of_apply, matH, dot, sgn_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [sqrt_two_pow]; push_cast; rw [inv_pow]

end Elem

end LinearQuerySynthesis
