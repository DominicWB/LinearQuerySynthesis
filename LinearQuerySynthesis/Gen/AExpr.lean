/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Tmpl

/-!
# Counted generation: arithmetic expressions for the parameters

The parameters of the blocks of the oracle program are closed-form numbers of `n` and `p`: sums, differences,
products, quotients, remainders, minima, maxima and comparisons of a few basic numbers, powers of two, logarithms and
bit lengths. This file gives them a counted evaluation.

* `AE`: the expressions over a list of *atoms* (`atom i` is the `i`-th atom), with `eval` and the counted `evalC`
  (`evalC_val`). The counted primitives: `pw2C` (`2^e` by `e` doublings), `sizeC` (the bit length by halving),
  `clogC` (`⌈log₂ v⌉ = size (v - 1)`, `clog_eq_size`).
* `AE.Lt as Z e`: every intermediate number of `e` is below `2^Z` and every exponent below `Z`; then
  **`evalC_cost_le`**: the counted evaluation costs at most `ops e · opC Z`, `opC Z = 4 (Z + 2) cB (Z + 1)`.
* A static analysis with `T ≥ 1`: from bounds `c T^d` and `2^{c' T^{d'}}` on the atoms (`AtomsOK`), `st` gives the
  same kind of bounds on the value (**`sound`**); **`lt_of_static`**: if the expression is well formed at degree `D`
  (every exponent has a polynomial bound, every number an exponential one, of degree at most `D`) and its largest
  coefficient `mx` is at most `K`, then `Lt as (K T^D + 2) e`. The checks are computations on the expression, closed by
  `decide`. For lists: `evalLC`, `evalLC_cost_le`; the values of a list meet their bounds and are the atoms of a next
  stage (`atomsOK_map`, `atomsOK_append`).
* `ae% [a₀, …] t` (`aeL%` for a list): an elaborator that reflects a term `t : ℕ` over the atoms `aᵢ` into an `AE`,
  unfolding the definitions of the derived numbers; the reflected expression evaluates to `t` by definition.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec

/-! ### Counted primitives -/

/-- A maximum. -/
def maxN (a b : ℕ) : Cnt ℕ := ⟨max a b, cN a b⟩

/-- `2^k`, by `k` doublings. -/
def pw2C : ℕ → Cnt ℕ
  | 0 => pure 1
  | k + 1 => do
    let x ← pw2C k
    addN x x

theorem pw2C_val : ∀ k, (pw2C k).val = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp only [pw2C, val_bind, addN_val, pw2C_val k, pow_succ]; ring

theorem pw2C_cost_le : ∀ k, (pw2C k).cost ≤ k * cB (k + 1)
  | 0 => by simp [pw2C]
  | k + 1 => by
    simp only [pw2C, cost_bind, addN_cost, pw2C_val]
    have ih := pw2C_cost_le k
    have h1 : 2 ^ k < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have h2 : cN (2 ^ k) (2 ^ k) ≤ cB (k + 2) := cN_le_cB h1 h1
    have h3 : cB (k + 1) ≤ cB (k + 2) := cB_mono (by omega)
    calc (pw2C k).cost + cN (2 ^ k) (2 ^ k) ≤ k * cB (k + 2) + cB (k + 2) :=
          Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ h3)) h2
      _ = (k + 1) * cB (k + 1 + 1) := by ring

/-- `a^k`, by `k` multiplications. -/
def powC (a : ℕ) : ℕ → Cnt ℕ
  | 0 => pure 1
  | k + 1 => do
    let x ← powC a k
    mulN x a

theorem powC_val (a : ℕ) : ∀ k, (powC a k).val = a ^ k
  | 0 => rfl
  | k + 1 => by simp only [powC, val_bind, mulN_val, powC_val a k, pow_succ]

theorem powC_cost_le {a Z : ℕ} (hZ : 1 ≤ Z) (ha : a < 2 ^ Z) :
    ∀ k, a ^ k < 2 ^ Z → (powC a k).cost ≤ k * cB Z
  | 0, _ => by simp [powC]
  | k + 1, h => by
    simp only [powC, cost_bind, mulN_cost, powC_val]
    have hk : a ^ k < 2 ^ Z := by
      rcases Nat.eq_zero_or_pos a with h0 | h0
      · subst h0; rcases k with _ | k
        · simpa using Nat.one_lt_two_pow (by omega)
        · simp
      · exact lt_of_le_of_lt (Nat.pow_le_pow_right h0 (by omega)) h
    have ih := powC_cost_le hZ ha k hk
    have h2 : cN (a ^ k) a ≤ cB Z := cN_le_cB hk ha
    rw [Nat.succ_mul]; omega

theorem size_eq_div_two {w : ℕ} (hw : w ≠ 0) : w.size = (w / 2).size + 1 := by
  have key : ∀ k, w.size ≤ k ↔ (w / 2).size + 1 ≤ k := by
    intro k
    rcases k with _ | j
    · simp only [Nat.size_le, pow_zero, Nat.lt_one_iff, hw, false_iff]; omega
    · rw [Nat.size_le, Nat.add_le_add_iff_right, Nat.size_le, Nat.div_lt_iff_lt_mul (by norm_num), pow_succ]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- The bit length by halving, with `f` steps of fuel. -/
def sizeL : ℕ → ℕ → Cnt ℕ
  | 0, _ => pure 0
  | f + 1, w => do
    let z ← eqN w 0
    if z then pure 0 else do
      let h ← divN w 2
      let r ← sizeL f h
      addN r 1

/-- **The bit length**. -/
def sizeC (w : ℕ) : Cnt ℕ := sizeL (w + 1) w

theorem sizeL_val : ∀ f w, w.size ≤ f → (sizeL f w).val = w.size
  | 0, w, h => by simp only [sizeL, val_pure]; omega
  | f + 1, w, h => by
    by_cases hw : w = 0
    · subst hw; simp [sizeL]
    · have e := size_eq_div_two hw
      simp only [sizeL, val_bind, eqN_val, hw, decide_false, Bool.false_eq_true, ↓reduceIte, divN_val,
        addN_val]
      rw [sizeL_val f (w / 2) (by omega), e]

theorem sizeC_val (w : ℕ) : (sizeC w).val = w.size :=
  sizeL_val _ _ (le_trans (Nat.size_le.2 Nat.lt_two_pow_self) le_rfl |>.trans (by omega))

theorem sizeL_val_le : ∀ f u, (sizeL f u).val ≤ u.size
  | 0, u => by simp [sizeL]
  | f + 1, u => by
    by_cases hu : u = 0
    · subst hu; simp [sizeL]
    · simp only [sizeL, val_bind, eqN_val, hu, decide_false, Bool.false_eq_true, ↓reduceIte, divN_val,
        addN_val]
      have := sizeL_val_le f (u / 2)
      rw [size_eq_div_two hu]; omega

theorem sizeL_cost_le {Z : ℕ} (hZ : 2 ≤ Z) : ∀ f w, w < 2 ^ Z → (sizeL f w).cost ≤ (3 * w.size + 1) * cB Z
  | 0, w, _ => by simp [sizeL]
  | f + 1, w, hw => by
    by_cases h0 : w = 0
    · subst h0
      simp only [sizeL, cost_bind, eqN_cost, eqN_val, decide_true, ↓reduceIte, cost_pure, Nat.size_zero]
      have := cN_le_cB (Z := Z) (Nat.two_pow_pos Z) (Nat.two_pow_pos Z)
      simpa using this
    · have e := size_eq_div_two h0
      have hlt : w / 2 < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) hw
      have ih := sizeL_cost_le hZ f (w / 2) hlt
      have h2 : (2 : ℕ) < 2 ^ Z := lt_of_lt_of_le (by norm_num : (2 : ℕ) < 4)
        (le_trans (by norm_num : (4 : ℕ) ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hZ))
      have hsz : (w / 2).size < 2 ^ Z := lt_of_le_of_lt (Nat.size_le.2 hlt) Nat.lt_two_pow_self
      have hr : (sizeL f (w / 2)).val ≤ (w / 2).size := sizeL_val_le f _
      have c1 : cN w 0 ≤ cB Z := cN_le_cB hw (Nat.two_pow_pos Z)
      have c2 : cN w 2 ≤ cB Z := cN_le_cB hw h2
      have c3 : cN (sizeL f (w / 2)).val 1 ≤ cB Z :=
        cN_le_cB (lt_of_le_of_lt hr hsz) (Nat.one_lt_two_pow (by omega))
      simp only [sizeL, cost_bind, eqN_cost, eqN_val, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
        divN_cost, divN_val, addN_cost]
      rw [e]
      nlinarith

theorem sizeC_cost_le {Z w : ℕ} (hZ : 2 ≤ Z) (hw : w < 2 ^ Z) : (sizeC w).cost ≤ (3 * Z + 1) * cB Z := by
  have h := sizeL_cost_le hZ (w + 1) w hw
  have hs : w.size ≤ Z := Nat.size_le.2 hw
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

/-- `⌈log₂ v⌉` is the bit length of `v - 1`. -/
theorem clog_eq_size (v : ℕ) : Nat.clog 2 v = (v - 1).size := by
  have key : ∀ k, Nat.clog 2 v ≤ k ↔ (v - 1).size ≤ k := by
    intro k
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := k)
    omega
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- **`⌈log₂ v⌉`**: the bit length of `v - 1`. -/
def clogC (v : ℕ) : Cnt ℕ := do
  let w ← subN v 1
  sizeC w

theorem clogC_val (v : ℕ) : (clogC v).val = Nat.clog 2 v := by
  simp only [clogC, val_bind, subN_val, sizeC_val, clog_eq_size]

theorem clogC_cost_le {Z v : ℕ} (hZ : 2 ≤ Z) (hv : v < 2 ^ Z) : (clogC v).cost ≤ (3 * Z + 2) * cB Z := by
  simp only [clogC, cost_bind, subN_cost, subN_val]
  have h1 : cN v 1 ≤ cB Z := cN_le_cB hv (Nat.one_lt_two_pow (by omega))
  have h2 := sizeC_cost_le (w := v - 1) hZ (lt_of_le_of_lt (Nat.sub_le _ _) hv)
  nlinarith

/-! ### The expressions -/

/-- **Arithmetic expressions over a list of atoms.** -/
inductive AE where
  | lit : ℕ → AE
  | atom : ℕ → AE
  | add : AE → AE → AE
  | sub : AE → AE → AE
  | mul : AE → AE → AE
  | div : AE → AE → AE
  | mod : AE → AE → AE
  | min : AE → AE → AE
  | max : AE → AE → AE
  | pw2 : AE → AE
  | pw4 : AE → AE
  | pow : AE → AE → AE
  | size : AE → AE
  | clog : AE → AE
  | ite : Cmp → AE → AE → AE → AE → AE

namespace AE

/-- The conditional on a comparison of natural numbers, with the decidability instances of the comparisons (so that a
conditional of the parameters is the value of its expression by definition). -/
def selN (c : Cmp) (x y a b : ℕ) : ℕ :=
  match c with
  | .lt => if x < y then a else b
  | .le => if x ≤ y then a else b
  | .eq => if x = y then a else b

theorem selN_eq (c : Cmp) (x y a b : ℕ) : selN c x y a b = c.sel x y a b := by
  cases c <;> simp [selN, Cmp.sel, Cmp.test]

theorem selN_cases (c : Cmp) (x y a b : ℕ) : selN c x y a b = a ∨ selN c x y a b = b := by
  rw [selN_eq]; unfold Cmp.sel; split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The value. -/
def eval (as : List ℕ) : AE → ℕ
  | lit k => k
  | atom i => as.getD i 0
  | add a b => a.eval as + b.eval as
  | sub a b => a.eval as - b.eval as
  | mul a b => a.eval as * b.eval as
  | div a b => a.eval as / b.eval as
  | mod a b => a.eval as % b.eval as
  | min a b => Min.min (a.eval as) (b.eval as)
  | max a b => Max.max (a.eval as) (b.eval as)
  | pw2 e => 2 ^ e.eval as
  | pw4 e => 4 ^ e.eval as
  | pow a b => a.eval as ^ b.eval as
  | size e => (e.eval as).size
  | clog e => Nat.clog 2 (e.eval as)
  | ite c x y a b => selN c (x.eval as) (y.eval as) (a.eval as) (b.eval as)

/-- **The counted value.** -/
def evalC (as : List ℕ) : AE → Cnt ℕ
  | lit k => pure k
  | atom i => pure (as.getD i 0)
  | add a b => do let x ← a.evalC as; let y ← b.evalC as; addN x y
  | sub a b => do let x ← a.evalC as; let y ← b.evalC as; subN x y
  | mul a b => do let x ← a.evalC as; let y ← b.evalC as; mulN x y
  | div a b => do let x ← a.evalC as; let y ← b.evalC as; divN x y
  | mod a b => do let x ← a.evalC as; let y ← b.evalC as; modN x y
  | min a b => do let x ← a.evalC as; let y ← b.evalC as; minN x y
  | max a b => do let x ← a.evalC as; let y ← b.evalC as; maxN x y
  | pw2 e => do let x ← e.evalC as; pw2C x
  | pw4 e => do let x ← e.evalC as; let y ← addN x x; pw2C y
  | pow a b => do let x ← a.evalC as; let y ← b.evalC as; powC x y
  | size e => do let x ← e.evalC as; sizeC x
  | clog e => do let x ← e.evalC as; clogC x
  | ite c x y a b => do
    let u ← x.evalC as
    let v ← y.evalC as
    let t ← c.testC u v
    cond t (a.evalC as) (b.evalC as)

theorem evalC_val (as : List ℕ) : ∀ e : AE, (e.evalC as).val = e.eval as
  | lit _ => rfl
  | atom _ => rfl
  | add a b => by simp only [evalC, val_bind, addN_val, evalC_val as a, evalC_val as b, eval]
  | sub a b => by simp only [evalC, val_bind, subN_val, evalC_val as a, evalC_val as b, eval]
  | mul a b => by simp only [evalC, val_bind, mulN_val, evalC_val as a, evalC_val as b, eval]
  | div a b => by simp only [evalC, val_bind, divN_val, evalC_val as a, evalC_val as b, eval]
  | mod a b => by simp only [evalC, val_bind, modN_val, evalC_val as a, evalC_val as b, eval]
  | min a b => by simp only [evalC, val_bind, evalC_val as a, evalC_val as b, eval]; rfl
  | max a b => by simp only [evalC, val_bind, evalC_val as a, evalC_val as b, eval]; rfl
  | pw2 e => by simp only [evalC, val_bind, evalC_val as e, pw2C_val, eval]
  | pw4 e => by
    simp only [evalC, val_bind, evalC_val as e, addN_val, pw2C_val, eval]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring
  | pow a b => by simp only [evalC, val_bind, evalC_val as a, evalC_val as b, powC_val, eval]
  | size e => by simp only [evalC, val_bind, evalC_val as e, sizeC_val, eval]
  | clog e => by simp only [evalC, val_bind, evalC_val as e, clogC_val, eval]
  | ite c x y a b => by
    simp only [evalC, val_bind, evalC_val as x, evalC_val as y, Cmp.testC_val, eval, selN_eq, Cmp.sel]
    cases h : c.test (x.eval as) (y.eval as) <;> simp [evalC_val]

/-- The number of operations. -/
def ops : AE → ℕ
  | lit _ => 0
  | atom _ => 0
  | add a b => a.ops + b.ops + 1
  | sub a b => a.ops + b.ops + 1
  | mul a b => a.ops + b.ops + 1
  | div a b => a.ops + b.ops + 1
  | mod a b => a.ops + b.ops + 1
  | min a b => a.ops + b.ops + 1
  | max a b => a.ops + b.ops + 1
  | pw2 e => e.ops + 1
  | pw4 e => e.ops + 1
  | pow a b => a.ops + b.ops + 1
  | size e => e.ops + 1
  | clog e => e.ops + 1
  | ite _ x y a b => x.ops + y.ops + a.ops + b.ops + 1

/-- Every intermediate number is below `2^Z`, every exponent below `Z`. -/
def Lt (as : List ℕ) (Z : ℕ) : AE → Prop
  | lit k => k < 2 ^ Z
  | atom i => as.getD i 0 < 2 ^ Z
  | add a b => a.Lt as Z ∧ b.Lt as Z ∧ a.eval as + b.eval as < 2 ^ Z
  | sub a b => a.Lt as Z ∧ b.Lt as Z
  | mul a b => a.Lt as Z ∧ b.Lt as Z ∧ a.eval as * b.eval as < 2 ^ Z
  | div a b => a.Lt as Z ∧ b.Lt as Z
  | mod a b => a.Lt as Z ∧ b.Lt as Z
  | min a b => a.Lt as Z ∧ b.Lt as Z
  | max a b => a.Lt as Z ∧ b.Lt as Z
  | pw2 e => e.Lt as Z ∧ e.eval as + 1 < Z
  | pw4 e => e.Lt as Z ∧ 2 * e.eval as + 1 < Z
  | pow a b => a.Lt as Z ∧ b.Lt as Z ∧ b.eval as + 1 < Z ∧ a.eval as ^ b.eval as < 2 ^ Z
  | size e => e.Lt as Z
  | clog e => e.Lt as Z
  | ite _ x y a b => x.Lt as Z ∧ y.Lt as Z ∧ a.Lt as Z ∧ b.Lt as Z

theorem lt_of_Lt {as : List ℕ} {Z : ℕ} (hZ : 2 ≤ Z) : ∀ e : AE, e.Lt as Z → e.eval as < 2 ^ Z
  | lit _, h => h
  | atom _, h => h
  | add _ _, h => h.2.2
  | sub a _, h => lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_Lt hZ a h.1)
  | mul _ _, h => h.2.2
  | div a _, h => lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_Lt hZ a h.1)
  | mod a _, h => lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_Lt hZ a h.1)
  | min a _, h => lt_of_le_of_lt (Nat.min_le_left _ _) (lt_of_Lt hZ a h.1)
  | max a b, h => by
    show Max.max _ _ < _; exact max_lt (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2)
  | pw2 e, h => Nat.pow_lt_pow_right (by norm_num) (by have := h.2; omega)
  | pw4 e, h => by
    show 4 ^ e.eval as < 2 ^ Z
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact Nat.pow_lt_pow_right (by norm_num) (by have := h.2; omega)
  | pow _ _, h => h.2.2.2
  | size e, h => by
    show (e.eval as).size < _
    exact lt_of_le_of_lt (Nat.size_le.2 (lt_of_Lt hZ e h)) Nat.lt_two_pow_self
  | clog e, h => by
    show Nat.clog 2 (e.eval as) < _
    rw [clog_eq_size]
    exact lt_of_le_of_lt (Nat.size_le.2 (lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_Lt hZ e h)))
      Nat.lt_two_pow_self
  | ite c x y a b, h => by
    show selN c _ _ _ _ < _
    rcases selN_cases c (x.eval as) (y.eval as) (a.eval as) (b.eval as) with e | e <;> rw [e]
    · exact lt_of_Lt hZ a h.2.2.1
    · exact lt_of_Lt hZ b h.2.2.2

/-- The cost of one operation on numbers below `2^Z`. -/
def opC (Z : ℕ) : ℕ := 4 * (Z + 2) * cB (Z + 1)

theorem cN_le_opC {a b Z : ℕ} (ha : a < 2 ^ Z) (hb : b < 2 ^ Z) : cN a b ≤ opC Z := by
  have h1 := cN_le_cB ha hb
  have h2 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
  unfold opC; nlinarith

/-- **The cost of the counted value.** -/
theorem evalC_cost_le {as : List ℕ} {Z : ℕ} (hZ : 2 ≤ Z) :
    ∀ e : AE, e.Lt as Z → (e.evalC as).cost ≤ e.ops * opC Z
  | lit _, _ => by simp [evalC, ops]
  | atom _, _ => by simp [evalC, ops]
  | add a b, h => by
    simp only [evalC, cost_bind, addN_cost, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2.1
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2.1); nlinarith
  | sub a b, h => by
    simp only [evalC, cost_bind, subN_cost, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2); nlinarith
  | mul a b, h => by
    simp only [evalC, cost_bind, mulN_cost, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2.1
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2.1); nlinarith
  | div a b, h => by
    simp only [evalC, cost_bind, divN_cost, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2); nlinarith
  | mod a b, h => by
    simp only [evalC, cost_bind, modN_cost, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2); nlinarith
  | min a b, h => by
    simp only [evalC, cost_bind, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2)
    show _ + (_ + cN _ _) ≤ _; nlinarith
  | max a b, h => by
    simp only [evalC, cost_bind, evalC_val, ops]
    have := evalC_cost_le hZ a h.1; have := evalC_cost_le hZ b h.2
    have := cN_le_opC (lt_of_Lt hZ a h.1) (lt_of_Lt hZ b h.2)
    show _ + (_ + cN _ _) ≤ _; nlinarith
  | pw2 e, h => by
    simp only [evalC, cost_bind, evalC_val, ops]
    have := evalC_cost_le hZ e h.1
    have h2 := pw2C_cost_le (e.eval as)
    have h3 : (e.eval as) * cB (e.eval as + 1) ≤ opC Z := by
      unfold opC
      have h4 := h.2
      have : cB (e.eval as + 1) ≤ cB (Z + 1) := cB_mono (by omega)
      have h5 : e.eval as ≤ Z + 2 := by omega
      nlinarith
    nlinarith
  | pw4 e, h => by
    simp only [evalC, cost_bind, evalC_val, addN_cost, addN_val, ops]
    have := evalC_cost_le hZ e h.1
    have h4 := h.2
    have hx : e.eval as < 2 ^ Z := lt_of_Lt hZ e h.1
    have h1 := cN_le_cB hx hx
    have h2 := pw2C_cost_le (e.eval as + e.eval as)
    have h3 : cB (e.eval as + e.eval as + 1) ≤ cB (Z + 1) := cB_mono (by omega)
    have h5 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
    have h6 : e.eval as + e.eval as ≤ Z := by omega
    have h7 : (e.eval as + e.eval as) * cB (e.eval as + e.eval as + 1) ≤ Z * cB (Z + 1) :=
      Nat.mul_le_mul h6 h3
    have h8 : cN (e.eval as) (e.eval as) + (pw2C (e.eval as + e.eval as)).cost ≤ opC Z := by
      unfold opC; nlinarith
    have h9 : (e.ops + 1) * opC Z = e.ops * opC Z + opC Z := by ring
    omega
  | pow a b, h => by
    simp only [evalC, cost_bind, evalC_val, ops]
    have ha := evalC_cost_le hZ a h.1
    have hb := evalC_cost_le hZ b h.2.1
    have hx : a.eval as < 2 ^ Z := lt_of_Lt hZ a h.1
    have h1 := powC_cost_le (by omega) hx (b.eval as) h.2.2.2
    have h2 : b.eval as * cB Z ≤ opC Z := by
      have h3 : b.eval as ≤ Z := by have := h.2.2.1; omega
      have h4 : cB Z ≤ cB (Z + 1) := cB_mono (by omega)
      unfold opC
      calc b.eval as * cB Z ≤ Z * cB (Z + 1) := Nat.mul_le_mul h3 h4
        _ ≤ 4 * (Z + 2) * cB (Z + 1) := Nat.mul_le_mul_right _ (by omega)
    have h5 : (a.ops + b.ops + 1) * opC Z = a.ops * opC Z + b.ops * opC Z + opC Z := by ring
    omega
  | size e, h => by
    simp only [evalC, cost_bind, evalC_val, ops]
    have := evalC_cost_le hZ e h
    have h2 := sizeC_cost_le hZ (lt_of_Lt hZ e h)
    have h3 : (3 * Z + 1) * cB Z ≤ opC Z := by
      unfold opC; have : cB Z ≤ cB (Z + 1) := cB_mono (by omega); nlinarith
    nlinarith
  | clog e, h => by
    simp only [evalC, cost_bind, evalC_val, ops]
    have := evalC_cost_le hZ e h
    have h2 := clogC_cost_le hZ (lt_of_Lt hZ e h)
    have h3 : (3 * Z + 2) * cB Z ≤ opC Z := by
      unfold opC; have : cB Z ≤ cB (Z + 1) := cB_mono (by omega); nlinarith
    nlinarith
  | ite c x y a b, h => by
    simp only [evalC, cost_bind, evalC_val, Cmp.testC_cost, Cmp.testC_val, ops]
    have hx := evalC_cost_le hZ x h.1; have hy := evalC_cost_le hZ y h.2.1
    have ha := evalC_cost_le hZ a h.2.2.1; have hb := evalC_cost_le hZ b h.2.2.2
    have := cN_le_opC (lt_of_Lt hZ x h.1) (lt_of_Lt hZ y h.2.1)
    cases c.test (x.eval as) (y.eval as) <;> simp only [Bool.cond_true, Bool.cond_false] <;> nlinarith

/-! ### The static bounds -/

/-- The degree standing for "no bound". -/
def dInf : ℕ := 1000

/-- **A static bound** `(c, d, c', d')`: the value is at most `c T^d` when `d < dInf`, and at most `2^{c' T^{d'}}`
when `d' < dInf`. -/
abbrev SB := ℕ × ℕ × ℕ × ℕ

/-- No bound. -/
def nb : SB := (0, dInf, 0, dInf)

/-- The bound of a sum. -/
def addB (x y : SB) : SB :=
  (x.1 + y.1, Max.max x.2.1 y.2.1, Max.max x.2.2.1 y.2.2.1 + 1, Max.max x.2.2.2 y.2.2.2)

/-- The bound of a product. -/
def mulB (x y : SB) : SB := (x.1 * y.1, x.2.1 + y.2.1, x.2.2.1 + y.2.2.1, Max.max x.2.2.2 y.2.2.2)

/-- The bound of a maximum. -/
def mxB (x y : SB) : SB :=
  (Max.max x.1 y.1, Max.max x.2.1 y.2.1, Max.max x.2.2.1 y.2.2.1, Max.max x.2.2.2 y.2.2.2)

/-- The bound of a bit length (or a logarithm) of a number with the bound `x`: the polynomial bound of the number,
or one more than the exponent of its exponential bound, whichever has the smaller degree. -/
def szB (x : SB) : SB :=
  if x.2.2.2 < x.2.1 then (x.2.2.1 + 1, x.2.2.2, x.2.2.1 + 1, x.2.2.2) else (x.1, x.2.1, x.1, x.2.1)

/-- **The static bounds** of the value from the bounds `ca` of the atoms. -/
def st (ca : List SB) : AE → SB
  | lit k => (k, 0, k.size, 0)
  | atom i => ca.getD i nb
  | add a b => addB (a.st ca) (b.st ca)
  | sub a _ => a.st ca
  | mul a b => mulB (a.st ca) (b.st ca)
  | div a _ => a.st ca
  | mod a _ => a.st ca
  | min a _ => a.st ca
  | max a b => mxB (a.st ca) (b.st ca)
  | pw2 e => (0, dInf, (e.st ca).1, (e.st ca).2.1)
  | pw4 e => (0, dInf, 2 * (e.st ca).1, (e.st ca).2.1)
  | pow a b => (0, dInf, (a.st ca).2.2.1 * (b.st ca).1, (a.st ca).2.2.2 + (b.st ca).2.1)
  | size e => szB (e.st ca)
  | clog e => szB (e.st ca)
  | ite _ _ _ a b => mxB (a.st ca) (b.st ca)

/-- **Well formed at degree `D`**: every atom has an exponential bound of degree at most `D`, and every exponent a
polynomial bound of degree at most `D`. -/
def wf (D : ℕ) (ca : List SB) : AE → Bool
  | lit _ => true
  | atom i => decide ((ca.getD i nb).2.2.2 ≤ D)
  | add a b => a.wf D ca && b.wf D ca
  | sub a b => a.wf D ca && b.wf D ca
  | mul a b => a.wf D ca && b.wf D ca
  | div a b => a.wf D ca && b.wf D ca
  | mod a b => a.wf D ca && b.wf D ca
  | min a b => a.wf D ca && b.wf D ca
  | max a b => a.wf D ca && b.wf D ca
  | pw2 e => e.wf D ca && decide ((e.st ca).2.1 ≤ D)
  | pw4 e => e.wf D ca && decide ((e.st ca).2.1 ≤ D)
  | pow a b => a.wf D ca && b.wf D ca && decide ((b.st ca).2.1 ≤ D) &&
      decide ((a.st ca).2.2.2 + (b.st ca).2.1 ≤ D)
  | size e => e.wf D ca
  | clog e => e.wf D ca
  | ite _ x y a b => x.wf D ca && y.wf D ca && a.wf D ca && b.wf D ca

/-- The largest coefficient that an intermediate number needs: of the exponential bounds of the atoms, literals,
sums and products, and of the polynomial bounds of the exponents (twice for `4^e`). -/
def mx (ca : List SB) : AE → ℕ
  | lit k => k.size
  | atom i => (ca.getD i nb).2.2.1
  | add a b => Max.max (Max.max (a.mx ca) (b.mx ca)) (addB (a.st ca) (b.st ca)).2.2.1
  | sub a b => Max.max (a.mx ca) (b.mx ca)
  | mul a b => Max.max (Max.max (a.mx ca) (b.mx ca)) (mulB (a.st ca) (b.st ca)).2.2.1
  | div a b => Max.max (a.mx ca) (b.mx ca)
  | mod a b => Max.max (a.mx ca) (b.mx ca)
  | min a b => Max.max (a.mx ca) (b.mx ca)
  | max a b => Max.max (a.mx ca) (b.mx ca)
  | pw2 e => Max.max (e.mx ca) (e.st ca).1
  | pw4 e => Max.max (e.mx ca) (2 * (e.st ca).1)
  | pow a b => Max.max (Max.max (a.mx ca) (b.mx ca)) (Max.max (b.st ca).1 ((a.st ca).2.2.1 * (b.st ca).1))
  | size e => e.mx ca
  | clog e => e.mx ca
  | ite _ x y a b => Max.max (Max.max (x.mx ca) (y.mx ca)) (Max.max (a.mx ca) (b.mx ca))

/-- The atoms meet their bounds. -/
def AtomsOK (T : ℕ) (as : List ℕ) (ca : List SB) : Prop :=
  ∀ i, ((ca.getD i nb).2.1 < dInf → as.getD i 0 ≤ (ca.getD i nb).1 * T ^ (ca.getD i nb).2.1) ∧
    ((ca.getD i nb).2.2.2 < dInf → as.getD i 0 ≤ 2 ^ ((ca.getD i nb).2.2.1 * T ^ (ca.getD i nb).2.2.2))

/-- The value meets the bound. -/
def Meets (T v : ℕ) (x : SB) : Prop :=
  (x.2.1 < dInf → v ≤ x.1 * T ^ x.2.1) ∧ (x.2.2.2 < dInf → v ≤ 2 ^ (x.2.2.1 * T ^ x.2.2.2))

section Sound

variable {T : ℕ} {as : List ℕ} {ca : List SB}

theorem le_two_pow_self' (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

theorem size_le_self' (x : ℕ) : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

theorem clog_le_size (x : ℕ) : Nat.clog 2 x ≤ x.size := by
  rw [clog_eq_size]; exact Nat.size_le_size (Nat.sub_le _ _)

theorem tpow_mono (hT : 1 ≤ T) {a b : ℕ} (h : a ≤ b) : T ^ a ≤ T ^ b := Nat.pow_le_pow_right hT h

theorem meets_addB (hT : 1 ≤ T) {u v : ℕ} {x y : SB} (hu : Meets T u x) (hv : Meets T v y) :
    Meets T (u + v) (addB x y) := by
  obtain ⟨u1, u2⟩ := hu; obtain ⟨v1, v2⟩ := hv
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [addB] at hd ⊢
    have ha := u1 (lt_of_le_of_lt (le_max_left _ _) hd)
    have hb := v1 (lt_of_le_of_lt (le_max_right _ _) hd)
    rw [Nat.add_mul]
    exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ (tpow_mono hT (le_max_left _ _))))
      (hb.trans (Nat.mul_le_mul_left _ (tpow_mono hT (le_max_right _ _))))
  · simp only [addB] at hd ⊢
    have ha := u2 (lt_of_le_of_lt (le_max_left _ _) hd)
    have hb := v2 (lt_of_le_of_lt (le_max_right _ _) hd)
    set m := Max.max x.2.2.2 y.2.2.2
    set c := Max.max x.2.2.1 y.2.2.1
    have h1 : 2 ^ (x.2.2.1 * T ^ x.2.2.2) ≤ 2 ^ (c * T ^ m) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (le_max_left _ _) (tpow_mono hT (le_max_left _ _)))
    have h2 : 2 ^ (y.2.2.1 * T ^ y.2.2.2) ≤ 2 ^ (c * T ^ m) :=
      Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (le_max_right _ _) (tpow_mono hT (le_max_right _ _)))
    have h3 : 2 ^ (c * T ^ m + 1) ≤ 2 ^ ((c + 1) * T ^ m) := by
      apply Nat.pow_le_pow_right (by norm_num)
      have : 1 ≤ T ^ m := Nat.one_le_pow _ _ (by omega)
      have e : (c + 1) * T ^ m = c * T ^ m + T ^ m := by ring
      rw [e]; omega
    rw [pow_succ] at h3
    omega

theorem meets_mulB (hT : 1 ≤ T) {u v : ℕ} {x y : SB} (hu : Meets T u x) (hv : Meets T v y) :
    Meets T (u * v) (mulB x y) := by
  obtain ⟨u1, u2⟩ := hu; obtain ⟨v1, v2⟩ := hv
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [mulB] at hd ⊢
    have ha := u1 (by omega)
    have hb := v1 (by omega)
    calc u * v ≤ (x.1 * T ^ x.2.1) * (y.1 * T ^ y.2.1) := Nat.mul_le_mul ha hb
      _ = _ := by rw [pow_add]; ring
  · simp only [mulB] at hd ⊢
    have ha := u2 (lt_of_le_of_lt (le_max_left _ _) hd)
    have hb := v2 (lt_of_le_of_lt (le_max_right _ _) hd)
    calc u * v ≤ 2 ^ (x.2.2.1 * T ^ x.2.2.2) * 2 ^ (y.2.2.1 * T ^ y.2.2.2) := Nat.mul_le_mul ha hb
      _ = 2 ^ (x.2.2.1 * T ^ x.2.2.2 + y.2.2.1 * T ^ y.2.2.2) := (pow_add _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
          rw [Nat.add_mul]
          exact Nat.add_le_add (Nat.mul_le_mul_left _ (tpow_mono hT (le_max_left _ _)))
            (Nat.mul_le_mul_left _ (tpow_mono hT (le_max_right _ _))))

theorem meets_mxB (hT : 1 ≤ T) {u v w : ℕ} {x y : SB} (hu : Meets T u x) (hv : Meets T v y)
    (hw : w = u ∨ w = v) : Meets T w (mxB x y) := by
  obtain ⟨u1, u2⟩ := hu; obtain ⟨v1, v2⟩ := hv
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · simp only [mxB] at hd ⊢
    rcases hw with rfl | rfl
    · exact (u1 (lt_of_le_of_lt (le_max_left _ _) hd)).trans
        (Nat.mul_le_mul (le_max_left _ _) (tpow_mono hT (le_max_left _ _)))
    · exact (v1 (lt_of_le_of_lt (le_max_right _ _) hd)).trans
        (Nat.mul_le_mul (le_max_right _ _) (tpow_mono hT (le_max_right _ _)))
  · simp only [mxB] at hd ⊢
    rcases hw with rfl | rfl
    · exact (u2 (lt_of_le_of_lt (le_max_left _ _) hd)).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (le_max_left _ _) (tpow_mono hT (le_max_left _ _))))
    · exact (v2 (lt_of_le_of_lt (le_max_right _ _) hd)).trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (le_max_right _ _) (tpow_mono hT (le_max_right _ _))))

theorem meets_le {u v : ℕ} {x : SB} (h : Meets T u x) (hv : v ≤ u) : Meets T v x :=
  ⟨fun hd => hv.trans (h.1 hd), fun hd => hv.trans (h.2 hd)⟩

theorem meets_szB (hT : 1 ≤ T) {u v : ℕ} {x : SB} (hu : Meets T u x) (hv : v ≤ u.size) :
    Meets T v (szB x) := by
  obtain ⟨u1, u2⟩ := hu
  unfold szB
  split_ifs with hc
  · have hs : x.2.2.2 < dInf → v ≤ (x.2.2.1 + 1) * T ^ x.2.2.2 := fun hd => by
      have h1 := u2 hd
      have h2 : u.size ≤ x.2.2.1 * T ^ x.2.2.2 + 1 :=
        Nat.size_le.2 (lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      have h3 : 1 ≤ T ^ x.2.2.2 := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, one_mul]; omega
    exact ⟨hs, fun hd => (hs hd).trans (le_two_pow_self' _)⟩
  · have hs : x.2.1 < dInf → v ≤ x.1 * T ^ x.2.1 := fun hd => hv.trans ((size_le_self' u).trans (u1 hd))
    exact ⟨hs, fun hd => (hs hd).trans (le_two_pow_self' _)⟩

/-- **Soundness of the static bounds.** -/
theorem sound (hT : 1 ≤ T) (hA : AtomsOK T as ca) : ∀ e : AE, Meets T (e.eval as) (e.st ca)
  | lit k => ⟨fun _ => by simp [eval, st], fun _ => by simpa [eval, st] using (Nat.lt_size_self k).le⟩
  | atom i => hA i
  | add a b => meets_addB hT (sound hT hA a) (sound hT hA b)
  | sub a _ => meets_le (sound hT hA a) (Nat.sub_le _ _)
  | mul a b => meets_mulB hT (sound hT hA a) (sound hT hA b)
  | div a _ => meets_le (sound hT hA a) (Nat.div_le_self _ _)
  | mod a _ => meets_le (sound hT hA a) (Nat.mod_le _ _)
  | min a _ => meets_le (sound hT hA a) (Nat.min_le_left _ _)
  | max a b => meets_mxB hT (sound hT hA a) (sound hT hA b) (by
      show Max.max _ _ = _ ∨ Max.max _ _ = _
      rcases le_total (a.eval as) (b.eval as) with h | h
      · exact Or.inr (max_eq_right h)
      · exact Or.inl (max_eq_left h))
  | pw2 e => by
    obtain ⟨e1, -⟩ := sound hT hA e
    refine ⟨fun hd => by simp [st] at hd, fun hd => ?_⟩
    exact Nat.pow_le_pow_right (by norm_num) (e1 hd)
  | pw4 e => by
    obtain ⟨e1, -⟩ := sound hT hA e
    refine ⟨fun hd => by simp [st] at hd, fun hd => ?_⟩
    show 4 ^ e.eval as ≤ 2 ^ (2 * (e.st ca).1 * T ^ (e.st ca).2.1)
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    apply Nat.pow_le_pow_right (by norm_num)
    have := e1 hd
    rw [Nat.mul_assoc]; omega
  | pow a b => by
    obtain ⟨-, a2⟩ := sound hT hA a
    obtain ⟨b1, -⟩ := sound hT hA b
    refine ⟨fun hd => by simp [st] at hd, fun hd => ?_⟩
    simp only [st] at hd
    have ha := a2 (by omega)
    have hb := b1 (by omega)
    show a.eval as ^ b.eval as ≤ 2 ^ ((a.st ca).2.2.1 * (b.st ca).1 * T ^ ((a.st ca).2.2.2 + (b.st ca).2.1))
    calc a.eval as ^ b.eval as ≤ (2 ^ ((a.st ca).2.2.1 * T ^ (a.st ca).2.2.2)) ^ b.eval as :=
          Nat.pow_le_pow_left ha _
      _ = 2 ^ ((a.st ca).2.2.1 * T ^ (a.st ca).2.2.2 * b.eval as) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ ((a.st ca).2.2.1 * T ^ (a.st ca).2.2.2 * ((b.st ca).1 * T ^ (b.st ca).2.1)) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hb)
      _ = _ := by rw [pow_add]; ring_nf
  | size e => meets_szB hT (sound hT hA e) le_rfl
  | clog e => meets_szB hT (sound hT hA e) (clog_le_size _)
  | ite c x y a b => meets_mxB hT (sound hT hA a) (sound hT hA b)
      (selN_cases c (x.eval as) (y.eval as) (a.eval as) (b.eval as))

/-- A well-formed expression has an exponential bound of degree at most `D`. -/
theorem deg_le {D : ℕ} : ∀ e : AE, e.wf D ca = true → (e.st ca).2.2.2 ≤ D
  | lit _, _ => Nat.zero_le _
  | atom _, h => by simp only [wf, decide_eq_true_eq] at h; exact h
  | add a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    exact max_le (deg_le a h.1) (deg_le b h.2)
  | sub a _, h => by simp only [wf, Bool.and_eq_true] at h; exact deg_le a h.1
  | mul a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    exact max_le (deg_le a h.1) (deg_le b h.2)
  | div a _, h => by simp only [wf, Bool.and_eq_true] at h; exact deg_le a h.1
  | mod a _, h => by simp only [wf, Bool.and_eq_true] at h; exact deg_le a h.1
  | min a _, h => by simp only [wf, Bool.and_eq_true] at h; exact deg_le a h.1
  | max a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    exact max_le (deg_le a h.1) (deg_le b h.2)
  | pw2 e, h => by simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  | pw4 e, h => by simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  | pow a b, h => by simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
  | size e, h => by
    have := deg_le e h
    show (szB _).2.2.2 ≤ D
    unfold szB; split_ifs with hc
    · exact this
    · show (e.st ca).2.1 ≤ D; omega
  | clog e, h => by
    have := deg_le e h
    show (szB _).2.2.2 ≤ D
    unfold szB; split_ifs with hc
    · exact this
    · show (e.st ca).2.1 ≤ D; omega
  | ite _ x y a b, h => by
    simp only [wf, Bool.and_eq_true] at h
    exact max_le (deg_le a h.1.2) (deg_le b h.2)

/-- **The static check gives the bounds of the cost lemma**: a well-formed expression of degree `D < dInf` whose
coefficients are at most `K` has every intermediate number below `2^{K T^D + 2}` and every exponent below
`K T^D + 1`. -/
theorem lt_of_static (hT : 1 ≤ T) (hA : AtomsOK T as ca) {D K : ℕ} (hD : D < dInf) :
    ∀ e : AE, e.wf D ca = true → e.mx ca ≤ K → e.Lt as (K * T ^ D + 2) := by
  have hZ : ∀ {x c d : ℕ}, x ≤ 2 ^ (c * T ^ d) → c ≤ K → d ≤ D → x < 2 ^ (K * T ^ D + 2) := by
    intro x c d hx hc hd
    calc x ≤ 2 ^ (c * T ^ d) := hx
      _ ≤ 2 ^ (K * T ^ D) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hc (tpow_mono hT hd))
      _ < 2 ^ (K * T ^ D + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hP : ∀ {x c d : ℕ}, x ≤ c * T ^ d → c ≤ K → d ≤ D → x ≤ K * T ^ D := fun hx hc hd =>
    hx.trans (Nat.mul_le_mul hc (tpow_mono hT hd))
  intro e
  induction e with
  | lit k =>
    intro _ hm
    simp only [mx] at hm
    exact hZ (c := k.size) (d := 0) (by simpa using (Nat.lt_size_self k).le) hm (Nat.zero_le _)
  | atom i =>
    intro hw hm
    simp only [wf, decide_eq_true_eq] at hw
    simp only [mx] at hm
    exact hZ ((hA i).2 (lt_of_le_of_lt hw hD)) hm hw
  | add a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    refine ⟨iha hw.1 hm.1.1, ihb hw.2 hm.1.2, ?_⟩
    have hd : (addB (a.st ca) (b.st ca)).2.2.2 ≤ D := max_le (deg_le a hw.1) (deg_le b hw.2)
    exact hZ ((sound hT hA (add a b)).2 (lt_of_le_of_lt hd hD)) hm.2 hd
  | sub a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    exact ⟨iha hw.1 hm.1, ihb hw.2 hm.2⟩
  | mul a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    refine ⟨iha hw.1 hm.1.1, ihb hw.2 hm.1.2, ?_⟩
    have hd : (mulB (a.st ca) (b.st ca)).2.2.2 ≤ D := max_le (deg_le a hw.1) (deg_le b hw.2)
    exact hZ ((sound hT hA (mul a b)).2 (lt_of_le_of_lt hd hD)) hm.2 hd
  | div a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    exact ⟨iha hw.1 hm.1, ihb hw.2 hm.2⟩
  | mod a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    exact ⟨iha hw.1 hm.1, ihb hw.2 hm.2⟩
  | min a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    exact ⟨iha hw.1 hm.1, ihb hw.2 hm.2⟩
  | max a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    exact ⟨iha hw.1 hm.1, ihb hw.2 hm.2⟩
  | pw2 e ih =>
    intro hw hm
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [mx, max_le_iff] at hm
    refine ⟨ih hw.1 hm.1, ?_⟩
    have := hP ((sound hT hA e).1 (lt_of_le_of_lt hw.2 hD)) hm.2 hw.2
    omega
  | pw4 e ih =>
    intro hw hm
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [mx, max_le_iff] at hm
    refine ⟨ih hw.1 hm.1, ?_⟩
    have h1 := (sound hT hA e).1 (lt_of_le_of_lt hw.2 hD)
    have h2 : 2 * e.eval as ≤ 2 * (e.st ca).1 * T ^ (e.st ca).2.1 := by rw [Nat.mul_assoc]; omega
    have := hP h2 hm.2 hw.2
    omega
  | pow a b iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    simp only [mx, max_le_iff] at hm
    refine ⟨iha hw.1.1.1 hm.1.1, ihb hw.1.1.2 hm.1.2, ?_, ?_⟩
    · have := hP ((sound hT hA b).1 (lt_of_le_of_lt hw.1.2 hD)) hm.2.1 hw.1.2
      omega
    · exact hZ ((sound hT hA (pow a b)).2 (lt_of_le_of_lt hw.2 hD)) hm.2.2 hw.2
  | size e ih => intro hw hm; exact ih hw hm
  | clog e ih => intro hw hm; exact ih hw hm
  | ite c x y a b ihx ihy iha ihb =>
    intro hw hm
    simp only [wf, Bool.and_eq_true] at hw
    simp only [mx, max_le_iff] at hm
    exact ⟨ihx hw.1.1.1 hm.1.1, ihy hw.1.1.2 hm.1.2, iha hw.1.2 hm.2.1, ihb hw.2 hm.2.2⟩

/-- **The cost of a statically checked expression**: at most `ops e · opC (K T^D + 2)`. -/
theorem cost_le_of_static (hT : 1 ≤ T) (hA : AtomsOK T as ca) {D K : ℕ} (hD : D < dInf) (e : AE)
    (hw : e.wf D ca = true) (hm : e.mx ca ≤ K) : (e.evalC as).cost ≤ e.ops * opC (K * T ^ D + 2) :=
  evalC_cost_le (by omega) e (lt_of_static hT hA hD e hw hm)

end Sound

/-! ### Lists of expressions -/

/-- The counted values of a list of expressions. -/
def evalLC (as : List ℕ) : List AE → Cnt (List ℕ)
  | [] => pure []
  | e :: es => do
    let x ← e.evalC as
    let xs ← evalLC as es
    pure (x :: xs)

theorem evalLC_val (as : List ℕ) : ∀ es : List AE, (evalLC as es).val = es.map (eval as)
  | [] => rfl
  | e :: es => by simp only [evalLC, val_bind, val_pure, evalC_val, evalLC_val as es, List.map_cons]

/-- The operations of a list. -/
def opsL (es : List AE) : ℕ := (es.map ops).sum

/-- A well-formed list. -/
def wfL (D : ℕ) (ca : List SB) (es : List AE) : Bool := es.all (wf D ca)

/-- The largest coefficient of a list. -/
def mxL (ca : List SB) (es : List AE) : ℕ := (es.map (mx ca)).foldr Max.max 0

/-- **The cost of a statically checked list.** -/
theorem evalLC_cost_le {T : ℕ} {as : List ℕ} {ca : List SB} (hT : 1 ≤ T) (hA : AtomsOK T as ca) {D K : ℕ}
    (hD : D < dInf) : ∀ es : List AE, wfL D ca es = true → mxL ca es ≤ K →
      (evalLC as es).cost ≤ opsL es * opC (K * T ^ D + 2)
  | [], _, _ => by simp [evalLC, opsL]
  | e :: es, hw, hm => by
    simp only [wfL, List.all_cons, Bool.and_eq_true] at hw
    simp only [mxL, List.map_cons, List.foldr_cons, max_le_iff] at hm
    have h1 := cost_le_of_static hT hA hD e hw.1 hm.1
    have h2 := evalLC_cost_le hT hA hD es hw.2 hm.2
    simp only [opsL] at h2
    simp only [evalLC, cost_bind, cost_pure, opsL, List.map_cons, List.sum_cons]
    nlinarith

/-- The bounds of the values of a list, the atoms of a next stage. -/
def stL (ca : List SB) (es : List AE) : List SB := es.map (st ca)

/-- **The values of a list meet their static bounds**: the atoms of a next stage. -/
theorem atomsOK_map {T : ℕ} {as : List ℕ} {ca : List SB} (hT : 1 ≤ T) (hA : AtomsOK T as ca)
    (es : List AE) : AtomsOK T (es.map (eval as)) (stL ca es) := by
  intro i
  by_cases hi : i < es.length
  · have e1 : (es.map (eval as)).getD i 0 = (es[i]'hi).eval as := by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    have e2 : (stL ca es).getD i nb = (es[i]'hi).st ca := by
      rw [stL, List.getD_eq_getElem _ _ (by simpa using hi)]; simp
    rw [e1, e2]
    exact sound hT hA _
  · have e2 : (stL ca es).getD i nb = nb := List.getD_eq_default _ _ (by simp [stL]; omega)
    rw [e2]
    exact ⟨fun h => by simp [nb] at h, fun h => by simp [nb] at h⟩

/-- The atoms of two lists. -/
theorem atomsOK_append {T : ℕ} {as₁ as₂ : List ℕ} {ca₁ ca₂ : List SB} (h₁ : AtomsOK T as₁ ca₁)
    (h₂ : AtomsOK T as₂ ca₂) (hl : as₁.length = ca₁.length) : AtomsOK T (as₁ ++ as₂) (ca₁ ++ ca₂) := by
  intro i
  by_cases hi : i < as₁.length
  · rw [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ (by omega)]
    exact h₁ i
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega), hl]
    exact h₂ (i - ca₁.length)

/-- The atoms of a single number. -/
theorem atomsOK_single {T v : ℕ} {x : SB} (h : Meets T v x) : AtomsOK T [v] [x] := by
  intro i
  cases i with
  | zero => exact h
  | succ i => exact ⟨fun hd => by simp [nb] at hd, fun hd => by simp [nb] at hd⟩

end AE

end Gen

end LinearQuerySynthesis
