/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Basic

/-!
# Reversible classical gates from `H`, `T`, `T†` and CNOT

* `xW i`: `X = H T⁴ H` (six gates), `eval_xW`.
* `cczW a b t`: the doubly controlled `Z` from seven phase gadgets on the parities of the three bits
  (`4abc = a + b + c - (a ⊕ b) - (a ⊕ c) - (b ⊕ c) + (a ⊕ b ⊕ c)`), seventeen gates; `eval_cczW`.
* `ccxW a b t`: the Toffoli gate `H_t · CCZ · H_t`, nineteen gates; **`eval_ccxW`**: it is the
  permutation `x ↦ x[t ↦ x_t + x_a x_b]` exactly (no phase).
* `RG W`: the reversible gates `X`, CNOT and Toffoli, with their permutations `RG.perm` and their
  elementary circuits `RG.lower`; **`RG.eval_lower`**: `eval (lower g) = permMat (perm g)`.
* `RCirc W`: lists of reversible gates; `RCirc.perm`, `RCirc.lower`, **`RCirc.eval_lower`**, and
  `RCirc.length_lower_le`: at most nineteen elementary gates per reversible gate.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### Phases as powers of `ω` -/

theorem zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

theorem sgn_eq_ω_pow (c : ZMod 2) : sgn c = ω ^ (4 * c.val) := by
  rcases zmod2_cases c with rfl | rfl
  · simp [sgn]
  · rw [show (1 : ZMod 2).val = 1 from rfl, mul_one, ω_pow_four]; simp [sgn]

theorem star_tph (c : ZMod 2) : star (tph c) = ω ^ (7 * c.val) := by
  rw [tph, star_pow, star_ω, ← pow_mul]

/-- `T⁴ = Z`. -/
theorem tph_pow_four (c : ZMod 2) : tph c * tph c * tph c * tph c = sgn c := by
  rw [sgn_eq_ω_pow, tph, ← pow_add, ← pow_add, ← pow_add]
  congr 1; ring

/-- **The phase identity of the doubly controlled `Z`.** -/
theorem ccz_phase (p q r : ZMod 2) :
    tph p * tph q * tph r * star (tph (q + p)) * star (tph (r + p)) * star (tph (r + q)) *
      tph (r + p + q) = sgn (p * q * r) := by
  rw [star_tph, star_tph, star_tph, sgn_eq_ω_pow]
  simp only [tph, ← pow_add]
  rw [ω_pow_mod, ω_pow_mod (4 * _)]
  congr 1
  revert p q r; decide

variable {W : Type*} [DecidableEq W] [Fintype W]

/-! ### Diagonal gates and their conjugation by permutations -/

theorem EG.mat_T (i : W) : (EG.T i).mat = diagonal fun x => tph (x i) := onWire_diagonal i tph

theorem EG.mat_Tdg (i : W) : (EG.Tdg i).mat = diagonal fun x => star (tph (x i)) :=
  onWire_diagonal i _

theorem permMat_mul_diagonal {S : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S)
    (d : S → ℂ) : permMat σ * diagonal d = diagonal (fun x => d (σ.symm x)) * permMat σ := by
  ext p q
  simp only [permMat, mul_apply, Matrix.of_apply, diagonal_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : p = σ q
  · subst h; simp
  · simp [h]

/-- **Conjugating a diagonal matrix by an involution.** -/
theorem permMat_diagonal_permMat {S : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S)
    (hσ : σ * σ = 1) (d : S → ℂ) :
    permMat σ * diagonal d * permMat σ = diagonal fun x => d (σ x) := by
  have hs : σ.symm = σ := inv_eq_of_mul_eq_one_right hσ
  rw [permMat_mul_diagonal, Matrix.mul_assoc, permMat_mul, hσ, permMat_one, Matrix.mul_one, hs]

theorem permMat_diagonal_permMat' {S : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S)
    (hσ : σ * σ = 1) (d : S → ℂ) :
    permMat σ * (diagonal d * permMat σ) = diagonal fun x => d (σ x) := by
  rw [← Matrix.mul_assoc, permMat_diagonal_permMat σ hσ]

theorem permMat_diagonal_permMat_mul {S : Type*} [Fintype S] [DecidableEq S] (σ : Equiv.Perm S)
    (hσ : σ * σ = 1) (d : S → ℂ) (M : Matrix S S ℂ) :
    permMat σ * (diagonal d * (permMat σ * M)) = (diagonal fun x => d (σ x)) * M := by
  rw [← permMat_diagonal_permMat' σ hσ d]
  simp only [Matrix.mul_assoc]

/-! ### `X` -/

/-- `H diag((-1)^{q c}) H` is `X^q`. -/
theorem matH_sgn_matH (q : ZMod 2) :
    matH * diagonal (fun c => sgn (q * c)) * matH = if q = 0 then 1 else matX := by
  have key : ∀ a b : ZMod 2, (matH * diagonal (fun c => sgn (q * c)) * matH) a b =
      1 / 2 * ∑ c : ZMod 2, sgn ((a + q + b) * c) := by
    intro a b
    rw [mul_apply]
    simp only [mul_diagonal, matH, Matrix.of_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [add_mul, add_mul, sgn_add, sgn_add, mul_comm c b, ← sqrt_two_inv_sq]; ring
  rcases zmod2_cases q with rfl | rfl
  · rw [ite_eq_left rfl]
    ext a b
    rw [key, sum_sgn_mul, add_zero, one_apply]
    have hab := zmod2_add_eq_zero_iff a b
    by_cases e : a = b
    · rw [ite_eq_left (hab.2 e), ite_eq_left e]; norm_num
    · rw [ite_eq_right (fun h => e (hab.1 h)), ite_eq_right e]; norm_num
  · rw [ite_eq_right one_ne_zero]
    ext a b
    rw [key, sum_sgn_mul]
    simp only [matX, Matrix.of_apply]
    have hab : a + 1 + b = 0 ↔ a = b + 1 := by revert a b; decide
    by_cases e : a = b + 1
    · rw [ite_eq_left (hab.2 e), ite_eq_left e]; norm_num
    · rw [ite_eq_right (fun h => e (hab.1 h)), ite_eq_right e]; norm_num

/-- **`X = H T⁴ H`**. -/
def xW (i : W) : ECirc W := [EG.H i, EG.T i, EG.T i, EG.T i, EG.T i, EG.H i]

/-- The bit flip of wire `i`. -/
def xPerm (i : W) : Equiv.Perm (St W) := flipW i fun _ => 1

theorem xPerm_apply (i : W) (x : St W) : xPerm i x = Function.update x i (x i + 1) := by
  rw [xPerm, flipW_apply]

theorem matX_eq_HT4H : matX = matH * (matT * matT * matT * matT) * matH := by
  have h := matH_sgn_matH 1
  rw [ite_eq_right one_ne_zero] at h
  have e : matT * matT * matT * matT = diagonal (fun c => sgn (1 * c)) := by
    rw [matT, diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1; funext c; rw [one_mul, tph_pow_four]
  rw [e, h]

theorem eval_xW (i : W) : ECirc.eval (xW i) = permMat (xPerm i) := by
  rw [xPerm, permMat_flipW]
  simp only [one_ne_zero, ite_false]
  change _ = onWire i matX
  rw [matX_eq_HT4H]
  simp only [xW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat, onWire_mul]
  congr 1
  simp only [Matrix.mul_assoc]

theorem length_xW (i : W) : (xW i).length = 6 := rfl

/-! ### The doubly controlled `Z` and the Toffoli gate -/

/-- The phase `ω̄^{x_i ⊕ x_j}` (CNOT, `T†`, CNOT). -/
def pairW (i j : W) : ECirc W := [EG.CNOT i j, EG.Tdg j, EG.CNOT i j]

/-- The phase `ω^{x_i ⊕ x_j ⊕ x_k}`. -/
def tripW (i j k : W) : ECirc W :=
  [EG.CNOT i k, EG.CNOT j k, EG.T k, EG.CNOT j k, EG.CNOT i k]

theorem eval_pairW {i j : W} (h : i ≠ j) :
    ECirc.eval (pairW i j) = diagonal fun x => star (tph (x j + x i)) := by
  simp only [pairW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat]
  rw [show onWire j matTdg = (EG.Tdg j).mat from rfl, EG.mat_Tdg,
    permMat_diagonal_permMat _ (EG.cnotPerm_mul_self i j)]
  congr 1; funext x
  rw [cnotPerm_apply h, Function.update_self]

theorem eval_tripW {i j k : W} (hik : i ≠ k) (hjk : j ≠ k) :
    ECirc.eval (tripW i j k) = diagonal fun x => tph (x k + x i + x j) := by
  simp only [tripW, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat]
  rw [show onWire k matT = (EG.T k).mat from rfl, EG.mat_T]
  simp only [Matrix.mul_assoc]
  rw [permMat_diagonal_permMat_mul _ (EG.cnotPerm_mul_self j k),
    permMat_diagonal_permMat' _ (EG.cnotPerm_mul_self i k)]
  congr 1; funext x
  rw [cnotPerm_apply hjk, cnotPerm_apply hik, Function.update_self, Function.update_self,
    Function.update_of_ne hjk]

/-- **The doubly controlled `Z`**: seven phase gadgets, seventeen gates. -/
def cczW (a b t : W) : ECirc W :=
  [EG.T a, EG.T b, EG.T t] ++ pairW a b ++ pairW a t ++ pairW b t ++ tripW a b t

theorem eval_cczW {a b t : W} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ECirc.eval (cczW a b t) = diagonal fun x => sgn (x a * x b * x t) := by
  simp only [cczW, ECirc.eval_append, eval_pairW hab, eval_pairW hat, eval_pairW hbt,
    eval_tripW hat hbt, ECirc.eval_cons, ECirc.eval_nil, Matrix.one_mul, EG.mat]
  simp only [show ∀ i : W, onWire i matT = (EG.T i).mat from fun _ => rfl, EG.mat_T,
    diagonal_mul_diagonal]
  congr 1; funext x
  rw [← ccz_phase (x a) (x b) (x t)]; ring

theorem length_cczW (a b t : W) : (cczW a b t).length = 17 := rfl

/-- The Toffoli permutation: flip `t` by `x_a x_b` (the identity unless the wires are distinct). -/
def ccxPerm (a b t : W) : Equiv.Perm (St W) :=
  if h : a ≠ t ∧ b ≠ t ∧ a ≠ b then flipW t fun r => r ⟨a, h.1⟩ * r ⟨b, h.2.1⟩ else 1

theorem ccxPerm_apply {a b t : W} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : St W) :
    ccxPerm a b t x = Function.update x t (x t + x a * x b) := by
  rw [ccxPerm, dite_eq_left ⟨hat, hbt, hab⟩, flipW_apply]

/-- **The Toffoli gate**: `H_t · CCZ · H_t`, nineteen gates. -/
def ccxW (a b t : W) : ECirc W := [EG.H t] ++ cczW a b t ++ [EG.H t]

/-- **The Toffoli gate is exact.** -/
theorem eval_ccxW {a b t : W} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    ECirc.eval (ccxW a b t) = permMat (ccxPerm a b t) := by
  simp only [ccxW, ECirc.eval_append, eval_cczW hab hat hbt, ECirc.eval_cons, ECirc.eval_nil,
    Matrix.one_mul, EG.mat]
  rw [ccxPerm, dite_eq_left ⟨hat, hbt, hab⟩, permMat_flipW, diagonal_eq_ctrlW t]
  simp only [split_symm_apply_ne hat, split_symm_apply_ne hbt, split_symm_apply_self]
  simp only [onWire, ctrlW_mul]
  congr 1; funext r
  rw [← Matrix.mul_assoc, ← matH_sgn_matH]

theorem length_ccxW (a b t : W) : (ccxW a b t).length = 19 := rfl

/-! ### Reversible circuits -/

/-- **The reversible gates**: `X`, CNOT and Toffoli. -/
inductive RG (W : Type*) where
  /-- Bit flip. -/
  | X (i : W)
  /-- CNOT with control `c` and target `t`. -/
  | CNOT (c t : W)
  /-- Toffoli with controls `a`, `b` and target `t`. -/
  | CCX (a b t : W)

namespace RG

/-- The permutation of a reversible gate. -/
def perm : RG W → Equiv.Perm (St W)
  | X i => xPerm i
  | CNOT c t => cnotPerm c t
  | CCX a b t => ccxPerm a b t

/-- The elementary circuit of a reversible gate. -/
def lower : RG W → ECirc W
  | X i => xW i
  | CNOT c t => [EG.CNOT c t]
  | CCX a b t => if a ≠ t ∧ b ≠ t ∧ a ≠ b then ccxW a b t else []

/-- **A reversible gate is its elementary circuit.** -/
theorem eval_lower (g : RG W) : ECirc.eval g.lower = permMat g.perm := by
  cases g with
  | X i => exact eval_xW i
  | CNOT c t => simp [lower, perm, EG.mat]
  | CCX a b t =>
    simp only [lower, perm]
    by_cases h : a ≠ t ∧ b ≠ t ∧ a ≠ b
    · rw [ite_eq_left h, eval_ccxW h.2.2 h.1 h.2.1]
    · rw [ite_eq_right h, ccxPerm, dite_eq_right h, permMat_one, ECirc.eval_nil]

theorem length_lower_le (g : RG W) : g.lower.length ≤ 19 := by
  cases g with
  | X i => simp [lower, length_xW]
  | CNOT c t => simp [lower]
  | CCX a b t =>
    simp only [lower]
    split_ifs <;> simp [length_ccxW]

theorem perm_X (i : W) (x : St W) : (X i).perm x = Function.update x i (x i + 1) := xPerm_apply i x

theorem perm_CNOT {c t : W} (h : c ≠ t) (x : St W) :
    (CNOT c t).perm x = Function.update x t (x t + x c) := cnotPerm_apply h x

theorem perm_CCX {a b t : W} (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : St W) :
    (CCX a b t).perm x = Function.update x t (x t + x a * x b) := ccxPerm_apply hab hat hbt x

end RG

/-- **A reversible circuit**: a list of reversible gates, the first applied first. -/
abbrev RCirc (W : Type*) := List (RG W)

namespace RCirc

/-- The permutation of a reversible circuit. -/
def perm : RCirc W → Equiv.Perm (St W)
  | [] => 1
  | g :: c => perm c * g.perm

@[simp] theorem perm_nil : perm ([] : RCirc W) = 1 := rfl

theorem perm_cons (g : RG W) (c : RCirc W) : perm (g :: c) = perm c * g.perm := rfl

theorem perm_append (c₁ c₂ : RCirc W) : perm (c₁ ++ c₂) = perm c₂ * perm c₁ := by
  induction c₁ with
  | nil => simp
  | cons g c ih => simp only [List.cons_append, perm_cons, ih, mul_assoc]

/-- The elementary circuit of a reversible circuit. -/
def lower (c : RCirc W) : ECirc W := c.flatMap RG.lower

/-- **A reversible circuit is its elementary circuit.** -/
theorem eval_lower (c : RCirc W) : ECirc.eval (lower c) = permMat (perm c) := by
  induction c with
  | nil => simp [lower, permMat_one]
  | cons g c ih =>
    rw [lower, List.flatMap_cons, ECirc.eval_append, ← lower, ih, RG.eval_lower, perm_cons,
      permMat_mul]

theorem length_lower_le (c : RCirc W) : (lower c).length ≤ 19 * c.length := by
  induction c with
  | nil => simp [lower]
  | cons g c ih =>
    rw [lower, List.flatMap_cons, List.length_append, ← lower, List.length_cons]
    have := g.length_lower_le
    omega

/-- The reversed circuit (every reversible gate is an involution). -/
def rev (c : RCirc W) : RCirc W := c.reverse

theorem RG.perm_mul_self (g : RG W) : g.perm * g.perm = 1 := by
  have h : ∀ (i : W) (h : Rest i → ZMod 2), flipW i h * flipW i h = 1 := by
    intro i h; ext x w
    simp only [Equiv.Perm.mul_apply, flipW_apply, Equiv.Perm.one_apply, Function.update_idem,
      Function.update_self]
    have e : (fun w : {w // w ≠ i} => Function.update x i (x i + h fun w => x w.1) w.1) =
        fun w => x w.1 := by
      funext w; rw [Function.update_of_ne w.2]
    rw [e, zmod2_add_add_self, Function.update_eq_self]
  cases g with
  | X i => exact h i _
  | CNOT c t => exact EG.cnotPerm_mul_self c t
  | CCX a b t =>
    simp only [RG.perm, ccxPerm]
    split_ifs with hd
    · exact h t _
    · rfl

theorem perm_rev (c : RCirc W) : perm (rev c) = (perm c)⁻¹ := by
  induction c with
  | nil => simp [rev]
  | cons g c ih =>
    have hg : g.perm⁻¹ = g.perm := inv_eq_of_mul_eq_one_right (RG.perm_mul_self g)
    rw [rev, List.reverse_cons, perm_append, ← rev, ih]
    show perm [g] * (perm c)⁻¹ = (perm c * g.perm)⁻¹
    rw [_root_.mul_inv_rev, hg, perm_cons, perm_nil, one_mul]

end RCirc

end Elem

end LinearQuerySynthesis
