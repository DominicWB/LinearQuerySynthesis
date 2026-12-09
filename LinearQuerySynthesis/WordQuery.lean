/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Basic

/-!
# One Boolean query loads a whole string (eq. (A.1), Bernstein–Vazirani)

For a desired string `g(x) ∈ 𝔽₂^k` encode `f(x, y) = g(x)·y mod 2`.

* `bitOracle_kickback`: with the response qubit in `|−⟩`, the bit oracle
  `O_f |u, b⟩ = |u, b ⊕ f(u)⟩` acts as the phase `(-1)^{f(u)}`.
* `hadamard_phase_hadamard`: Hadamards on the string register before and after the phase
  `(-1)^{g·y}` implement `|y⟩ ↦ |y ⊕ g⟩`.
* `word_query`: with the address register `x` preserved, `|y, x⟩ ↦ |y ⊕ g(x), x⟩`
  (registers are ordered `(string, address)` so that the address labels the diagonal blocks).
-/

open scoped Matrix

namespace LinearQuerySynthesis

open Matrix

/-- The sign `(-1)^a` of `a ∈ 𝔽₂`. -/
def sgn (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  have h : (a + b = 0 ↔ (a = 0 ↔ b = 0)) := by revert a b; decide
  unfold sgn
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ite_eq_left (h.2 (iff_of_true ha hb)), ite_eq_left ha, ite_eq_left hb]; ring
  · rw [ite_eq_right (fun hab => hb ((h.1 hab).1 ha)), ite_eq_left ha, ite_eq_right hb]; ring
  · rw [ite_eq_right (fun hab => ha ((h.1 hab).2 hb)), ite_eq_right ha, ite_eq_left hb]; ring
  · rw [ite_eq_left (h.2 (iff_of_false ha hb)), ite_eq_right ha, ite_eq_right hb]; ring

theorem sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

theorem sum_sgn_mul (a : ZMod 2) : ∑ t : ZMod 2, sgn (a * t) = if a = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), mul_zero, mul_one]
  unfold sgn
  by_cases ha : a = 0
  · subst ha; norm_num
  · simp [ha]

variable {k : ℕ}

/-- The dot product `u·y` over `𝔽₂`. -/
def dot (u y : Fin k → ZMod 2) : ZMod 2 := ∑ i, u i * y i

theorem dot_comm (u y : Fin k → ZMod 2) : dot u y = dot y u := by
  simp only [dot, mul_comm]

theorem dot_add_left (u v y : Fin k → ZMod 2) : dot (u + v) y = dot u y + dot v y := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Character orthogonality on `𝔽₂^k`: `∑_y (-1)^{u·y} = 2^k [u = 0]`. -/
theorem sum_sgn_dot (u : Fin k → ZMod 2) :
    ∑ y : Fin k → ZMod 2, sgn (dot u y) = if u = 0 then 2 ^ k else 0 := by
  simp only [dot, sgn_sum]
  rw [← Fintype.prod_sum (fun i t => sgn (u i * t))]
  simp only [sum_sgn_mul]
  split_ifs with hu
  · subst hu; simp
  · obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The normalised Hadamard transform `H^{⊗k}`. -/
noncomputable def hadamard (k : ℕ) : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  Matrix.of fun y y' => ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ * sgn (dot y y')

/-- The phase oracle `(-1)^{g·y}`. -/
def phaseDiag (g : Fin k → ZMod 2) : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  diagonal fun y => sgn (dot g y)

/-- The permutation `|y⟩ ↦ |y ⊕ g⟩`. -/
def xorPerm (g : Fin k → ZMod 2) : Matrix (Fin k → ZMod 2) (Fin k → ZMod 2) ℂ :=
  Matrix.of fun y y' => if y = y' + g then 1 else 0

theorem char_two_eq_iff (a b c : Fin k → ZMod 2) : a + b + c = 0 ↔ a = c + b := by
  constructor
  · intro h; funext i
    have := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
    generalize a i = x at this ⊢; generalize b i = y at this ⊢; generalize c i = z at this ⊢
    revert x y z; decide
  · intro h; subst h; funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize b i = y; generalize c i = z
    revert y z; decide

/-- **Bernstein–Vazirani**: `H (-1)^{g·y} H = (|y⟩ ↦ |y ⊕ g⟩)`. -/
theorem hadamard_phase_hadamard (g : Fin k → ZMod 2) :
    hadamard k * phaseDiag g * hadamard k = xorPerm g := by
  have hc : ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ *
      (2 ^ k : ℂ) = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  ext y y''
  simp only [hadamard, phaseDiag, xorPerm, Matrix.mul_apply, Matrix.of_apply, diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsum : ∀ y' : Fin k → ZMod 2,
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ * sgn (dot y y') * sgn (dot g y') *
        (((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ * sgn (dot y' y'')) =
      ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ k) : ℝ) : ℂ)⁻¹ *
        sgn (dot (y + g + y'') y') := by
    intro y'
    rw [dot_add_left, dot_add_left, sgn_add, sgn_add, dot_comm y y', dot_comm g y',
      dot_comm y'' y']
    ring
  rw [Finset.sum_congr rfl fun y' _ => hsum y', ← Finset.mul_sum, sum_sgn_dot]
  by_cases h : y + g + y'' = 0
  · rw [ite_eq_left h, ite_eq_left ((char_two_eq_iff _ _ _).1 h), hc]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((char_two_eq_iff _ _ _).2 h')), mul_zero]

theorem xorPerm_mulVec_single (g y : Fin k → ZMod 2) :
    xorPerm g *ᵥ Pi.single y 1 = Pi.single (y + g) 1 := by
  ext y'
  simp only [xorPerm, mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single y]
  · by_cases h : y' = y + g
    · subst h; simp
    · simp [h]
  · intro b _ hb; simp [hb]
  · simp

/-- **One query loads a string**: with the address `x` preserved, Hadamards on the string
register around the phase `(-1)^{g(x)·y}` give `|y, x⟩ ↦ |y ⊕ g(x), x⟩` (eq. (A.1)). -/
theorem word_query {X : Type*} [Fintype X] [DecidableEq X] (g : X → Fin k → ZMod 2) :
    blockDiagonal (fun _ : X => hadamard k) * blockDiagonal (fun x => phaseDiag (g x)) *
      blockDiagonal (fun _ : X => hadamard k) = blockDiagonal (fun x => xorPerm (g x)) := by
  rw [← blockDiagonal_mul, ← blockDiagonal_mul]
  congr 1
  funext x
  exact hadamard_phase_hadamard (g x)

/-! ### The bit oracle and phase kickback -/

/-- The bit oracle `O_f |u, b⟩ = |u, b ⊕ f(u)⟩`. -/
def bitOracle {ι : Type*} [DecidableEq ι] (f : ι → ZMod 2) : Matrix (ι × ZMod 2) (ι × ZMod 2) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 ∧ p.2 = q.2 + f q.1 then 1 else 0

/-- **Phase kickback**: on a response in `|−⟩ ∝ (1, -1)`, the bit oracle acts as `(-1)^{f(u)}`. -/
theorem bitOracle_kickback {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ZMod 2)
    (ψ : ι → ℂ) :
    bitOracle f *ᵥ (fun q => ψ q.1 * sgn q.2) = fun p => sgn (f p.1) * (ψ p.1 * sgn p.2) := by
  ext ⟨u, b'⟩
  simp only [bitOracle, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type, ite_and,
    ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single u]
  · simp only [ite_true]
    have hb : ∀ b : ZMod 2, (b' = b + f u) ↔ (b = b' + f u) := by
      intro b; generalize f u = c; revert b b' c; decide
    simp only [hb, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sgn_add]; ring
  · intro u' _ hu'; simp [Ne.symm hu']
  · simp
end LinearQuerySynthesis
