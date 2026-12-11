/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.GateModel
import LinearQuerySynthesis.PaperRoute.Machine
import LinearQuerySynthesis.PaperRoute.Proposal
import LinearQuerySynthesis.Amplification
import LinearQuerySynthesis.IntervalLookup
import LinearQuerySynthesis.ScalarReduction
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Labelled-column preparation: definitions and lemmas

Defines the numerical input and circuit hypotheses, the signed Walsh transform, fixed-point records, interval probability tables, and the exact amplification step. The compound theorems use these results to prepare columns of a fixed feedback family.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Sec6

open Matrix Gates
open LinearQuerySynthesis.Machine (LinProg LinOp)

/-! ### Binary codes and fixed-point words -/

/-- The `n`-bit little-endian code of a natural number (higher bits dropped); injective on
`v < 2^n` (`binCode_injective`). The row code of Theorem F.1. -/
def binCode (n v : ℕ) : Fin n → Bool := fun i => v.testBit i

/-- The `n`-bit most-significant-bit-first code of a natural number (higher bits dropped):
position `0` holds bit `n - 1`. The row code of the interval variant: the depth-`j` prefix of
`msbCode n v` determines `v / 2^(n-j)`, so the nodes of the prefix tree are contiguous dyadic
intervals of rows (`msbCode_mem_prefixInterval_iff`). -/
def msbCode (n v : ℕ) : Fin n → Bool := fun i => v.testBit (n - 1 - i)

/-- The two's complement value of an `n`-bit word: bit `i < n - 1` has weight `2^i`, the top bit
has weight `-2^(n-1)`. -/
def twos {n : ℕ} (v : Fin n → Bool) : ℤ :=
  ∑ i : Fin n, if v i then (if (i : ℕ) + 1 = n then -(2 : ℤ) ^ (i : ℕ) else 2 ^ (i : ℕ)) else 0

/-- The `n`-bit two's complement word of `z` modulo `2^n`; `twos (intWord n z) = z` for
`-2^(n-1) ≤ z < 2^(n-1)` (`twos_intWord`). -/
def intWord (n : ℕ) (z : ℤ) : Fin n → Bool := fun i => (z % (2 ^ n : ℤ)).toNat.testBit i

/-- A complex fixed-point word of `n` bits per component: `(false, i)` is bit `i` of the real part
and `(true, i)` bit `i` of the imaginary part. -/
abbrev CWord (n : ℕ) := Bool × Fin n

/-- The two integer components of a complex word. -/
def cwInt {n : ℕ} (x : CWord n → Bool) : ℤ × ℤ :=
  (twos fun i => x (false, i), twos fun i => x (true, i))

/-- The value of a complex word with `P` fractional bits. -/
noncomputable def cwVal (n P : ℕ) (x : CWord n → Bool) : ℂ :=
  ⟨((cwInt x).1 : ℝ) / 2 ^ P, ((cwInt x).2 : ℝ) / 2 ^ P⟩

/-- `acc ⊞ u`: componentwise addition of the integer pair `u`, modulo `2^n`. -/
def cwAdd (n : ℕ) (acc : CWord n → Bool) (u : ℤ × ℤ) : CWord n → Bool := fun p =>
  if p.1 then intWord n ((cwInt acc).2 + u.2) p.2 else intWord n ((cwInt acc).1 + u.1) p.2

/-- The nearest `P`-fractional-bit word (`P + 2` bits per component) of a complex number:
each component rounded to the nearest multiple of `2^{-P}` and stored in two's complement
(modulo `2^{P+2}`). Within `2^{-P}` of `c` when both components lie in `[-1, 1]`
(`cwVal_roundWord_sub_le`). -/
noncomputable def roundWord (P : ℕ) (c : ℂ) : CWord (P + 2) → Bool := fun p =>
  if p.1 then intWord (P + 2) (round ((2 : ℝ) ^ P * c.im)) p.2
  else intWord (P + 2) (round ((2 : ℝ) ^ P * c.re)) p.2

section Codes

theorem binCode_injective {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (h : binCode n u = binCode n v) : u = v := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · exact congrFun h ⟨i, hi⟩
  · have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu h2), Nat.testBit_lt_two_pow (lt_of_lt_of_le hv h2)]

/-- **Decoding of a prefix.** For `u, v < 2^n` and `j ≤ n`, the code `msbCode n u`
lies in the depth-`j` node of the prefix tree above `msbCode n v` exactly when
`u / 2^(n-j) = v / 2^(n-j)`. -/
theorem msbCode_mem_prefixInterval_iff {n u v j : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hj : j ≤ n) :
    msbCode n u ∈ prefixInterval j (msbCode n v) ↔ u / 2 ^ (n - j) = v / 2 ^ (n - j) := by
  rw [mem_prefixInterval]
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun q => ?_
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hq : q + (n - j) < n
    · have := h ⟨n - 1 - (q + (n - j)), by omega⟩ (by simp; omega)
      simp only [msbCode] at this
      have e : n - 1 - (n - 1 - (q + (n - j))) = q + (n - j) := by omega
      rwa [e] at this
    · have h2 : 2 ^ n ≤ 2 ^ (q + (n - j)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hu h2),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv h2)]
  · intro h i hi
    have := congrArg (fun w => Nat.testBit w (j - 1 - i)) h
    simp only [Nat.testBit_div_two_pow] at this
    simp only [msbCode]
    have e : j - 1 - i + (n - j) = n - 1 - i := by omega
    rwa [e] at this

/-- The depth-`j` node above row `v` is the contiguous dyadic interval of rows
`[c 2^(n-j), (c+1) 2^(n-j))` with `c = v / 2^(n-j)`. -/
theorem msbCode_mem_prefixInterval_iff' {n u v j : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (hj : j ≤ n) :
    msbCode n u ∈ prefixInterval j (msbCode n v) ↔
      v / 2 ^ (n - j) * 2 ^ (n - j) ≤ u ∧ u < (v / 2 ^ (n - j) + 1) * 2 ^ (n - j) := by
  rw [msbCode_mem_prefixInterval_iff hu hv hj]
  have hp : 0 < 2 ^ (n - j) := by positivity
  constructor
  · intro h
    rw [← h]
    exact ⟨Nat.div_mul_le_self _ _, by rw [Nat.add_mul, one_mul]; exact Nat.lt_div_mul_add hp⟩
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 h2

theorem msbCode_injective {n u v : ℕ} (hu : u < 2 ^ n) (hv : v < 2 ^ n)
    (h : msbCode n u = msbCode n v) : u = v := by
  have := (msbCode_mem_prefixInterval_iff hu hv le_rfl).1
    (by rw [h]; exact self_mem_prefixInterval _ _)
  simpa using this

/-- The unsigned value of the low `n` bits of `N < 2^n`. -/
theorem sum_testBit {n N : ℕ} (h : N < 2 ^ n) :
    ∑ i : Fin n, (if N.testBit i then (2 : ℤ) ^ (i : ℕ) else 0) = N := by
  induction n generalizing N with
  | zero => simp at h; simp [h]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, pow_zero, Nat.testBit_add_one]
    have h2 : N / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    have : ∑ i : Fin n, (if (N / 2).testBit i then (2 : ℤ) ^ ((i : ℕ) + 1) else 0) =
        2 * ((N / 2 : ℕ) : ℤ) := by
      rw [← ih h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    rw [this, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one N with h0 | h1
    · simp only [h0]; simp; omega
    · simp only [h1]; simp; omega

/-- Two's complement value as the unsigned value minus `2^n` times the top bit. -/
theorem twos_eq {n : ℕ} (v : Fin (n + 1) → Bool) :
    twos v = (∑ i : Fin (n + 1), if v i then (2 : ℤ) ^ (i : ℕ) else 0) -
      if v (Fin.last n) then 2 ^ (n + 1) else 0 := by
  rw [twos, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hc : ∀ i : Fin n, ((Fin.castSucc i : ℕ) + 1 = n + 1) = False := fun i => by
    simp only [Fin.val_castSucc, eq_iff_iff, iff_false]; omega
  simp only [hc, ite_false, Fin.val_last, ite_true]
  split_ifs <;> ring

/-- Two's complement decoding inverts `intWord` on its range. -/
theorem twos_intWord {n : ℕ} {z : ℤ} (hn : 1 ≤ n) (hz0 : -(2 : ℤ) ^ (n - 1) ≤ z)
    (hz1 : z < 2 ^ (n - 1)) : twos (intWord n z) = z := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hz0 hz1
  rw [twos_eq]
  have hpos : (0 : ℤ) < 2 ^ (n + 1) := by positivity
  set N := (z % (2 ^ (n + 1) : ℤ)).toNat with hN
  have hN0 : (0 : ℤ) ≤ z % 2 ^ (n + 1) := Int.emod_nonneg _ hpos.ne'
  have hN1 : z % 2 ^ (n + 1) < 2 ^ (n + 1) := Int.emod_lt_of_pos _ hpos
  have hNz : (N : ℤ) = z % 2 ^ (n + 1) := Int.toNat_of_nonneg hN0
  have hNlt : N < 2 ^ (n + 1) := by
    have : (N : ℤ) < 2 ^ (n + 1) := by rw [hNz]; exact hN1
    exact_mod_cast this
  have hsum : (∑ i : Fin (n + 1), if intWord (n + 1) z i then (2 : ℤ) ^ (i : ℕ) else 0) = N := by
    simp only [intWord, ← hN]; exact sum_testBit hNlt
  rw [hsum]
  have htop : intWord (n + 1) z (Fin.last n) = decide (2 ^ n ≤ N) := by
    simp only [intWord, ← hN, Fin.val_last, Nat.testBit_eq_decide_div_mod_eq]
    have hlt : N / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hNlt; omega
    by_cases h : 2 ^ n ≤ N
    · have : N / 2 ^ n = 1 := by
        have := Nat.div_pos h (by positivity); omega
      simp [this, h]
    · have : N / 2 ^ n = 0 := Nat.div_eq_of_lt (by omega)
      simp [this, h]
  rw [htop]
  rcases le_or_gt 0 z with hz | hz
  · have hzm : z % 2 ^ (n + 1) = z := Int.emod_eq_of_lt hz (by rw [pow_succ]; linarith)
    have : ¬ 2 ^ n ≤ N := by
      intro h; have : ((2 ^ n : ℕ) : ℤ) ≤ N := by exact_mod_cast h
      push_cast at this; rw [hNz, hzm] at this; linarith
    simp [this, hNz, hzm]
  · have hzm : z % 2 ^ (n + 1) = z + 2 ^ (n + 1) := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by rw [pow_succ]; linarith) (by linarith)
    have : 2 ^ n ≤ N := by
      have : ((2 ^ n : ℕ) : ℤ) ≤ N := by push_cast; rw [hNz, hzm]; rw [pow_succ]; linarith
      exact_mod_cast this
    simp [this, hNz, hzm]

/-- **Rounding existence**: the nearest word is within `2^{-P}` of a complex number whose
components lie in `[-1, 1]`. -/
theorem cwVal_roundWord_sub_le (P : ℕ) {c : ℂ} (hre : |c.re| ≤ 1) (him : |c.im| ≤ 1) :
    ‖cwVal (P + 2) P (roundWord P c) - c‖ ≤ 1 / 2 ^ P := by
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have key : ∀ x : ℝ, |x| ≤ 1 →
      twos (intWord (P + 2) (round ((2 : ℝ) ^ P * x))) = round ((2 : ℝ) ^ P * x) ∧
      |(round ((2 : ℝ) ^ P * x) : ℝ) / 2 ^ P - x| ≤ 1 / 2 ^ (P + 1) := by
    intro x hx
    have hr := abs_sub_round ((2 : ℝ) ^ P * x)
    have hx' := abs_le.1 hx
    have hr' := abs_le.1 hr
    have h1 : (2 : ℝ) ^ P * x ≤ 2 ^ P := by nlinarith
    have h2 : -(2 : ℝ) ^ P ≤ 2 ^ P * x := by nlinarith
    have hP1 : (1 : ℝ) ≤ 2 ^ P := one_le_pow₀ (by norm_num)
    refine ⟨twos_intWord (by omega) ?_ ?_, ?_⟩
    · have : (-(2 : ℝ) ^ (P + 1) : ℝ) ≤ (round ((2 : ℝ) ^ P * x) : ℝ) := by
        rw [pow_succ]; linarith
      rw [show P + 2 - 1 = P + 1 by omega]
      exact_mod_cast this
    · have : (round ((2 : ℝ) ^ P * x) : ℝ) < (2 : ℝ) ^ (P + 1) := by rw [pow_succ]; linarith
      rw [show P + 2 - 1 = P + 1 by omega]
      exact_mod_cast this
    · have e : (round ((2 : ℝ) ^ P * x) : ℝ) / 2 ^ P - x =
          -((2 : ℝ) ^ P * x - round ((2 : ℝ) ^ P * x)) / 2 ^ P := by
        field_simp; ring
      rw [e, abs_div, abs_neg, abs_of_pos hp, pow_succ]
      calc _ ≤ (1 / 2) / (2 : ℝ) ^ P := div_le_div_of_nonneg_right hr hp.le
        _ = 1 / (2 ^ P * 2) := by ring
  obtain ⟨hre1, hre2⟩ := key c.re hre
  obtain ⟨him1, him2⟩ := key c.im him
  have e1 : (cwInt (roundWord P c)).1 = round ((2 : ℝ) ^ P * c.re) := by
    simpa [cwInt, roundWord] using hre1
  have e2 : (cwInt (roundWord P c)).2 = round ((2 : ℝ) ^ P * c.im) := by
    simpa [cwInt, roundWord] using him1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, cwVal, e1, e2]
  calc _ ≤ 1 / 2 ^ (P + 1) + 1 / 2 ^ (P + 1) := add_le_add hre2 him2
    _ = 1 / 2 ^ P := by rw [pow_succ]; field_simp; ring

/-- Rounding existence for an entry of norm at most one. -/
theorem cwVal_roundWord_sub_le_of_norm (P : ℕ) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    ‖cwVal (P + 2) P (roundWord P c) - c‖ ≤ 1 / 2 ^ P :=
  cwVal_roundWord_sub_le P ((Complex.abs_re_le_norm c).trans hc)
    ((Complex.abs_im_le_norm c).trans hc)

end Codes

/-! ### Standard constructions -/

/-- **Reversible complex fixed-point multiply–accumulate** (the manuscript's own step, proved:
`Sec6.mulAddCircuits`, `c = 1000`, `e = 2`; the adders are those of [hrs]
(Häner–Roetteler–Svore, arXiv:1805.12445), whose gate counts cover only a pre-truncated
multiplier).

Statement: there are `c, e` such that for every word length `n` and every number `P` of
fractional bits there is a well-formed circuit on the registers `x, y, acc` (`n`-bit complex words)
and `w` work qubits, with at most `c (n+1)^e` non-Clifford gates and `w ≤ c (n+1)^e`, and an
integer pair `g x y` within `2` units of `2^P · val x · val y`, such that
`|x, y, acc, 0⟩ ↦ |x, y, acc ⊞ g(x,y), 0⟩` on every basis input with clean work. The output is
**modular**: `⊞` adds each component modulo `2^n`, while the error bound is on the unreduced
`g`; guard bits and the range bounds of partial sums are obligations of the proofs that use it.
Witness: form the two signed integer components of the exact complex product with Toffoli gates
in fresh work, divide by `2^P` and round each, add the low `n` bits into `acc`, uncompute the
product; translation modulo `2^n` is a bijection of basis states, the size and work are polynomial
in `n + 1`, and for `P` beyond the full product length the signed floor division yields `0` for a nonnegative component and `-1` for a negative one (sign extension) without allocating
`P` wires. -/
def MulAddCircuits : Prop :=
  ∃ (c : ℝ) (e : ℕ), ∀ n P : ℕ, ∃ (w : ℕ) (C : Circ (CWord n ⊕ CWord n ⊕ CWord n ⊕ Fin w))
      (g : (CWord n → Bool) → (CWord n → Bool) → ℤ × ℤ),
    C.WF ∧ (C.nonClifford : ℝ) ≤ c * ((n : ℝ) + 1) ^ e ∧ (w : ℝ) ≤ c * ((n : ℝ) + 1) ^ e ∧
    (∀ x y, ‖(⟨((g x y).1 : ℝ) / 2 ^ P, ((g x y).2 : ℝ) / 2 ^ P⟩ : ℂ) -
        cwVal n P x * cwVal n P y‖ ≤ 2 / 2 ^ P) ∧
    ∀ x y acc : CWord n → Bool,
      C.eval * ket (Sum.elim x (Sum.elim y (Sum.elim acc (zeros (Fin w))))) =
        ket (Sum.elim x (Sum.elim y (Sum.elim (cwAdd n acc (g x y)) (zeros (Fin w)))))

/-- The rotation with first column `(√(1-|a|²), a)ᵀ` and second column `(-ā, √(1-|a|²))ᵀ`
(`false` is flag value zero). Unitary for `‖a‖ ≤ 1` (`rotMat_mem_unitaryGroup`). -/
noncomputable def rotMat (a : ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun u v =>
    if u = v then ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) else if u then a else -(starRingEnd ℂ a)

/-- The requested amplitude clipped to the disk of radius `3/4` ("For labels or
numerical values outside the promised range, clip the requested amplitude to the disk of
radius `3/4`"): radial projection onto the disk. -/
noncomputable def clipAmp (a : ℂ) : ℂ :=
  if ‖a‖ ≤ 3 / 4 then a else ((3 / 4 / ‖a‖ : ℝ) : ℂ) * a

/-- **The flag rotation** on every complex amplitude: `rotMat` of the clipped
amplitude. Unitary for every `a` (`flagRot_mem_unitaryGroup`); equal to `rotMat a` on the disk
`‖a‖ ≤ 3/4` (`flagRot_of_norm_le`), which contains the amplitudes of both roots (`‖a‖ ≤ 1/2` on
the success event of Theorem F.1, `‖a‖² ≤ 17/32 < 9/16` in the interval variant under its
hypotheses). -/
noncomputable def flagRot (a : ℂ) : Matrix Bool Bool ℂ := rotMat (clipAmp a)

/-- Clean inputs of a flag-rotation circuit: `|x, f, 0⟩` for every value word `x` and flag `f`. -/
def rotIn (P w : ℕ) :
    Matrix ((CWord (P + 2) ⊕ Unit ⊕ Fin w) → Bool) ((CWord (P + 2) → Bool) × Bool) ℂ :=
  Matrix.of fun z p => if z = Sum.elim p.1 (Sum.elim (fun _ => p.2) (zeros (Fin w))) then 1 else 0

/-- The ideal output: `|x⟩ ⊗ R(val x)|f⟩ ⊗ |0⟩` with `R = flagRot`, for every value word `x`. -/
noncomputable def rotOut (P w : ℕ) :
    Matrix ((CWord (P + 2) ⊕ Unit ⊕ Fin w) → Bool) ((CWord (P + 2) → Bool) × Bool) ℂ :=
  Matrix.of fun z p =>
    if (fun c => z (Sum.inl c)) = p.1 ∧ (fun i => z (Sum.inr (Sum.inr i))) = zeros (Fin w)
    then flagRot (cwVal (P + 2) P p.1) (z (Sum.inr (Sum.inl ()))) p.2 else 0

/-- **Standard construction: the data-controlled flag rotation.** clip
the requested amplitude to the disk of radius `3/4`, "compute the complex rotation as a smooth
two-dimensional unitary on `|γ√k' y_a| < 3/4` … It can be approximated by fixed-precision
rotations, with an arbitrary phase chosen at a zero entry." See Häner–Roetteler–Svore (arXiv:1805.12445) for reversible angle evaluation and Ross–Selinger (arXiv:1403.2975) for synthesis of a fixed rotation.

Statement: there are `c, e` such that for every `P` and every tolerance `0 < ξ ≤ 1` there is a
well-formed circuit on a complex value word (`P` fractional bits), the flag and `w` work qubits,
with non-Clifford count and `w` at most `c (P + log₂(1/ξ) + 1)^e`, whose action on the clean
inputs of **every** value word is within `ξ` in operator norm of `|x⟩ ⊗ flagRot(val x)|f⟩ ⊗ |0⟩`.
Witness: compute the clipped modulus and the phase, `θ = arcsin min(|a|, 3/4)` and `φ = arg a`,
reversibly to `O(P + log₂(1/ξ))` bits (zero handled explicitly), apply
`R(e^{iφ} sin θ) = R_z(φ) R_y(2θ) R_z(-φ)` with binary-controlled rotations synthesised with
phase-sensitive operator accuracy (each controlled rotation as `W, CNOT, W†, CNOT`, so the global
phases of the synthesised `W` cancel), and uncompute; the error is block diagonal in the word, so
the operator-norm error is the worst word's. An exact construction is not claimed (it does not
exist over Clifford+T). -/
def FlagRotCircuits : Prop :=
  ∃ (c : ℝ) (e : ℕ), ∀ (P : ℕ) (ξ : ℝ), 0 < ξ → ξ ≤ 1 →
    ∃ (w : ℕ) (C : Circ (CWord (P + 2) ⊕ Unit ⊕ Fin w)),
      C.WF ∧ (C.nonClifford : ℝ) ≤ c * ((P : ℝ) + Real.logb 2 (1 / ξ) + 1) ^ e ∧
      (w : ℝ) ≤ c * ((P : ℝ) + Real.logb 2 (1 / ξ) + 1) ^ e ∧
      ‖C.eval * rotIn P w - rotOut P w‖ ≤ ξ

section Rotation

theorem rotMat_mem_unitaryGroup {a : ℂ} (ha : ‖a‖ ≤ 1) : rotMat a ∈ unitaryGroup Bool ℂ := by
  have hc : ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) * ((Real.sqrt (1 - ‖a‖ ^ 2) : ℝ) : ℂ) =
      1 - ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by nlinarith [norm_nonneg a])]; push_cast; ring
  have ha2 : a * (starRingEnd ℂ) a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext u v
  cases u <;> cases v <;>
    simp [rotMat, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofReal] <;>
    first | ring1 | linear_combination hc + ha2

theorem norm_clipAmp_le (a : ℂ) : ‖clipAmp a‖ ≤ 3 / 4 := by
  unfold clipAmp
  split_ifs with h
  · exact h
  · push Not at h
    have hpos : 0 < ‖a‖ := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_mul_cancel₀ _ hpos.ne']

theorem clipAmp_of_norm_le {a : ℂ} (ha : ‖a‖ ≤ 3 / 4) : clipAmp a = a := by
  rw [clipAmp, ite_eq_left ha]

/-- The flag rotation is unitary for every amplitude. -/
theorem flagRot_mem_unitaryGroup (a : ℂ) : flagRot a ∈ unitaryGroup Bool ℂ :=
  rotMat_mem_unitaryGroup ((norm_clipAmp_le a).trans (by norm_num))

theorem flagRot_of_norm_le {a : ℂ} (ha : ‖a‖ ≤ 3 / 4) : flagRot a = rotMat a := by
  rw [flagRot, clipAmp_of_norm_le ha]

end Rotation

/-! ### Premise: the phase circuits -/

/-- **Premise of Theorem F.1**: "each phase is computable with a reversible circuit
of size polynomial in `b_λ`, `log d` and the number of precision bits", with the polynomial
`KZ (1 + b + ⌈log₂(d+1)⌉ + P)^cZ`. For every number `P` of fractional bits and every internal
index `i < s` (one circuit per index, as the proof evaluates the `s` phases one at a time),
`circ P i` is a well-formed circuit on the label `λ` (`b` bits), a complex output word (`P`
fractional bits, `P + 2` bits per component) and `work P i` work qubits, with at most
`KZ (1 + b + ⌈log₂(d+1)⌉ + P)^cZ` gates, mapping `|λ, 0, 0⟩` to `|λ, ẑ, 0⟩` with `ẑ` within
`2^{-P}` of the phase `(Z_λ)_{ii} = z λ i`, coherently in the label `λ`. The work qubits are not
bounded separately: a circuit of `g` gates is compacted to at most `3g` of them
(`PhaseCircuits.exists_compact`). `C_Z` ("bounds the cost of evaluating one phase at
working precision") is `PhaseCircuits.cost P`, the largest non-Clifford count of the `s` circuits.

For one fixed `z` the premise always holds with `KZ` of order `2^b` (a reversible lookup table
writing the rounded entries). It restricts the family for fixed `KZ, cZ`, uniformly in `b`: a
table of arbitrary phases over `2^b` labels needs a lookup of order `2^b` gates. The root's
constants depend on `KZ, cZ` only in the regime clause (`Kreg c KZ cZ`, `ereg c KZ cZ`). Witness
for a uniform family: `z = 1`, with `circ P i` the single gate `X` on bit `P` of the real word
(the word of `2^P`), one gate, for every `KZ ≥ 1`. -/
structure PhaseCircuits (KZ cZ b s d : ℕ) (z : (Fin b → Bool) → Fin s → ℂ) where
  /-- The number of work qubits of the circuit for index `i` at precision `P`. -/
  work : ℕ → Fin s → ℕ
  /-- The circuit for index `i` at precision `P`. -/
  circ : (P : ℕ) → (i : Fin s) → Circ ((Fin b ⊕ CWord (P + 2)) ⊕ Fin (work P i))
  /-- Distinct wires in every gate. -/
  wf : ∀ P i, (circ P i).WF
  /-- The size premise. -/
  size : ∀ P i, (circ P i).length ≤ KZ * (1 + b + Nat.clog 2 (d + 1) + P) ^ cZ
  /-- The circuit computes a `P`-bit approximation of the phase into a clean word. -/
  spec : ∀ (P : ℕ) (i : Fin s) (l : Fin b → Bool), ∃ y : CWord (P + 2) → Bool,
    ‖cwVal (P + 2) P y - z l i‖ ≤ 1 / 2 ^ P ∧
    (circ P i).eval * ket (Sum.elim (Sum.elim l (zeros _)) (zeros (Fin (work P i)))) =
      ket (Sum.elim (Sum.elim l y) (zeros (Fin (work P i))))

namespace PhaseCircuits

variable {KZ cZ b s d : ℕ} {z : (Fin b → Bool) → Fin s → ℂ}

/-- `C_Z` at precision `P`: the largest non-Clifford count of the phase circuits. -/
def cost (ph : PhaseCircuits KZ cZ b s d z) (P : ℕ) : ℕ :=
  Finset.univ.sup fun i => (ph.circ P i).nonClifford

/-- **Compaction**: the phase circuits can be replaced by circuits with at most three
work qubits per gate and the same non-Clifford counts. -/
theorem exists_compact (ph : PhaseCircuits KZ cZ b s d z) :
    ∃ ph' : PhaseCircuits KZ cZ b s d z,
      (∀ P i, ph'.work P i ≤ 3 * (ph.circ P i).length) ∧
      (∀ P i, (ph'.circ P i).nonClifford = (ph.circ P i).nonClifford) ∧ ∀ P, ph'.cost P = ph.cost P := by
  classical
  have H := fun P i => Circ.compact (ph.circ P i)
  choose w' _ c' hw hlen hnc hwf _ hsem using H
  refine ⟨⟨w', c', fun P i => hwf P i (ph.wf P i), fun P i => (hlen P i).trans_le (ph.size P i),
      fun P i l => ?_⟩, hw, hnc, fun P => ?_⟩
  · obtain ⟨y, hy, he⟩ := ph.spec P i l
    exact ⟨y, hy, hsem P i _ _ he⟩
  · exact Finset.sup_congr rfl fun i _ => hnc P i

end PhaseCircuits

/-! ### The objects of Theorem F.1 -/

/-- `B_λ = 1 + b_λ + log₂(k+1) + log₂(1/δ)`. -/
noncomputable def Blam (b k : ℕ) (δ : ℝ) : ℝ :=
  1 + b + Real.logb 2 (k + 1) + Real.logb 2 (1 / δ)

/-- The signed Walsh matrix `W = H_{k'} S_σ` on `k' = 2^m` labels:
`W_{ab} = (-1)^{a·b} σ_b / √k'`, the sign `σ_b` being `-1` when `σ b` is true. -/
noncomputable def walshSigned {m : ℕ} (σ : (Fin m → Bool) → Bool) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Matrix.of fun a c => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
    (-1) ^ (Finset.univ.filter fun i => a i && c i).card * (if σ c then -1 else 1)

/-- Padding the `k` output rows to `k' = 2^m` with zeros: row `i` goes to the label
with binary code `i`. An isometry for `k ≤ 2^m` (`padRows_isometry`). -/
def padRows (m k : ℕ) : Matrix (Fin m → Bool) (Fin k) ℂ :=
  Matrix.of fun a i => if binCode m i = a then 1 else 0

/-- The unnormalised transformed arrays `√k' W A` and `√k' W B` computed by the preprocessing
("Precompute `Ā = WA` and `B̄ = WB` on the padded arrays with the fast Walsh transform"),
as a function of the entries `x` of `A` (`k × k`) and `B` (`k × s`). -/
noncomputable def walshOut {k s m : ℕ} (σ : (Fin m → Bool) → Bool)
    (x : (Fin k × Fin k) ⊕ (Fin k × Fin s) → ℂ) :
    ((Fin m → Bool) × Fin k) ⊕ ((Fin m → Bool) × Fin s) → ℂ :=
  Sum.elim
    (fun q => ((Real.sqrt (2 ^ m) : ℝ) : ℂ) *
      (walshSigned σ * padRows m k * Matrix.of fun i j => x (Sum.inl (i, j))) q.1 q.2)
    (fun q => ((Real.sqrt (2 ^ m) : ℝ) : ℂ) *
      (walshSigned σ * padRows m k * Matrix.of fun i j => x (Sum.inr (i, j))) q.1 q.2)

/-- The wires of the circuit of Theorem F.1: the label `λ` (`b` bits), the column index `j` and
the output index `a` (`m` bits each), and `w` work qubits (including the flag). -/
abbrev ColWire (b m w : ℕ) := Fin b ⊕ Fin m ⊕ Fin m ⊕ Fin w

/-- The basis state `|λ, j, a, 0⟩`. -/
def colState (b m w : ℕ) (l : Fin b → Bool) (jc ac : Fin m → Bool) : ColWire b m w → Bool :=
  Sum.elim l (Sum.elim jc (Sum.elim ac (zeros (Fin w))))

/-- The clean inputs of (F.1): `|λ, j⟩ ↦ |λ, j, 0, 0⟩` for every label `λ` and column `j < k`. -/
def colIn (b m w k : ℕ) : Matrix (ColWire b m w → Bool) ((Fin b → Bool) × Fin k) ℂ :=
  Matrix.of fun x p => if x = colState b m w p.1 (binCode m p.2) (zeros (Fin m)) then 1 else 0

/-- **The labelled column isometry (F.1)**, with padded output and every work
qubit, the flag included, at zero: `|λ, j⟩ ↦ |λ, j⟩ ⊗ F(Z_λ)|j⟩ ⊗ |0⟩`, `Z_λ = diag(z λ)`, `F` the
feedback map (eq. (C.2), `feedback`). -/
noncomputable def colTarget (b m w : ℕ) {k s : ℕ} (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) :
    Matrix (ColWire b m w → Bool) ((Fin b → Bool) × Fin k) ℂ :=
  Matrix.of fun x p => ∑ i : Fin k,
    if x = colState b m w p.1 (binCode m p.2) (binCode m i) then
      feedback V (diagonal (z p.1)) i p.2 else 0

/-- The stored arrays of Theorem F.1, one entry each: `Ā = WA` (`k' × k`), `B̄ = WB` (`k' × s`),
`C` (`s × k`), `X` (`s × h`), `Yᴴ` (`h × s`). -/
abbrev ColEntry (k s h m : ℕ) :=
  ((Fin m → Bool) × Fin k) ⊕ ((Fin m → Bool) × Fin s) ⊕ (Fin s × Fin k) ⊕ (Fin s × Fin h) ⊕
    (Fin h × Fin s)

/-- **The classical memory of Theorem F.1**: a complex word (`P` fractional bits, `P + 2` bits per
component) for each stored entry, and one bit per sign of `σ`. Its cardinality is the stored
matrix and sign data in bits ("classical storage"); the circuit description is
not counted. -/
abbrev ColMem (k s h m P : ℕ) := (ColEntry k s h m × CWord (P + 2)) ⊕ (Fin m → Bool)

/-- The word stored for an entry. -/
def memWord {k s h m P : ℕ} (mem : ColMem k s h m P → Bool) (e : ColEntry k s h m) :
    CWord (P + 2) → Bool :=
  fun c => mem (Sum.inl (e, c))

/-- The memory holds the stored arrays to `P` bits ("apart from … numerical precision"): every word is within `2^{-P}` of its entry and the sign bits are `σ`. -/
def MemWithin {k s h m : ℕ} (P : ℕ) (Abar : Matrix (Fin m → Bool) (Fin k) ℂ)
    (Bbar : Matrix (Fin m → Bool) (Fin s) ℂ) (C : Matrix (Fin s) (Fin k) ℂ)
    (X : Matrix (Fin s) (Fin h) ℂ) (Yh : Matrix (Fin h) (Fin s) ℂ) (σ : (Fin m → Bool) → Bool)
    (mem : ColMem k s h m P → Bool) : Prop :=
  (∀ a j, ‖cwVal (P + 2) P (memWord mem (Sum.inl (a, j))) - Abar a j‖ ≤ 1 / 2 ^ P) ∧
  (∀ a i, ‖cwVal (P + 2) P (memWord mem (Sum.inr (Sum.inl (a, i)))) - Bbar a i‖ ≤ 1 / 2 ^ P) ∧
  (∀ i j, ‖cwVal (P + 2) P (memWord mem (Sum.inr (Sum.inr (Sum.inl (i, j))))) - C i j‖ ≤
    1 / 2 ^ P) ∧
  (∀ i l, ‖cwVal (P + 2) P (memWord mem (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l)))))) -
    X i l‖ ≤ 1 / 2 ^ P) ∧
  (∀ l i, ‖cwVal (P + 2) P (memWord mem (Sum.inr (Sum.inr (Sum.inr (Sum.inr (l, i)))))) -
    Yh l i‖ ≤ 1 / 2 ^ P) ∧
  ∀ a, mem (Sum.inr a) = σ a

/-- The stored value of an entry: `Ā`, `B̄`, `C`, `X` or `Yᴴ` at that index. -/
def colEntryVal {k s h m : ℕ} (Abar : Matrix (Fin m → Bool) (Fin k) ℂ)
    (Bbar : Matrix (Fin m → Bool) (Fin s) ℂ) (C : Matrix (Fin s) (Fin k) ℂ)
    (X : Matrix (Fin s) (Fin h) ℂ) (Yh : Matrix (Fin h) (Fin s) ℂ) : ColEntry k s h m → ℂ
  | Sum.inl (a, j) => Abar a j
  | Sum.inr (Sum.inl (a, i)) => Bbar a i
  | Sum.inr (Sum.inr (Sum.inl (i, j))) => C i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, l)))) => X i l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (l, i)))) => Yh l i

/-- The memory obtained by rounding every stored entry to the nearest word and storing the
signs: applied to the normalised preprocessing output `(√k')⁻¹ · walshOut`, it is
the memory of the construction. -/
noncomputable def roundMem {k s h m : ℕ} (P : ℕ) (Abar : Matrix (Fin m → Bool) (Fin k) ℂ)
    (Bbar : Matrix (Fin m → Bool) (Fin s) ℂ) (C : Matrix (Fin s) (Fin k) ℂ)
    (X : Matrix (Fin s) (Fin h) ℂ) (Yh : Matrix (Fin h) (Fin s) ℂ) (σ : (Fin m → Bool) → Bool) :
    ColMem k s h m P → Bool :=
  Sum.elim (fun p => roundWord P (colEntryVal Abar Bbar C X Yh p.1) p.2) σ

section Memory

variable {k s h m : ℕ}

theorem padRows_isometry (hk : k ≤ 2 ^ m) : (padRows m k)ᴴ * padRows m k = 1 := by
  ext i j
  simp only [padRows, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (binCode m i)]
  · simp only [ite_true, star_one, one_mul]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right, ite_eq_right h]
      intro hij
      exact h (Fin.ext (binCode_injective (lt_of_lt_of_le i.2 hk) (lt_of_lt_of_le j.2 hk) hij.symm))
  · intro a _ ha; simp [Ne.symm ha]
  · simp

/-- The clean inputs of (F.1) form an isometry for `k ≤ 2^m` (the padded column code
is injective, so distinct labelled columns are orthonormal). -/
theorem colIn_isometry {b w : ℕ} (hk : k ≤ 2 ^ m) : (colIn b m w k)ᴴ * colIn b m w k = 1 := by
  have hinj : ∀ p p' : (Fin b → Bool) × Fin k,
      colState b m w p.1 (binCode m p.2) (zeros (Fin m)) =
        colState b m w p'.1 (binCode m p'.2) (zeros (Fin m)) → p = p' := by
    intro p p' h
    have h1 : p.1 = p'.1 := funext fun i => by simpa [colState] using congrFun h (Sum.inl i)
    have h2 : binCode m p.2 = binCode m p'.2 := funext fun i => by
      simpa [colState] using congrFun h (Sum.inr (Sum.inl i))
    exact Prod.ext h1 (Fin.ext (binCode_injective (p.2.2.trans_le hk) (p'.2.2.trans_le hk) h2))
  ext p p'
  simp only [colIn, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (colState b m w p.1 (binCode m p.2) (zeros (Fin m)))]
  · simp only [ite_true, star_one, one_mul]
    by_cases h : p = p'
    · subst h; simp
    · rw [ite_eq_right, ite_eq_right h]
      intro e
      exact h (hinj _ _ e)
  · intro x _ hx; simp [hx]
  · simp

/-- `B_λ ≥ 1` on the domain `0 < δ ≤ 1` (the logarithms of the roots are taken on
their positive domain). -/
theorem one_le_Blam (b : ℕ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 ≤ Blam b k δ := by
  have h1 : 0 ≤ Real.logb 2 ((k : ℝ) + 1) :=
    Real.logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have h2 : 0 ≤ Real.logb 2 (1 / δ) := Real.logb_nonneg one_lt_two (one_le_one_div hδ0 hδ1)
  unfold Blam
  have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  linarith

/-- The signed Walsh matrix is unitary: `H_{k'}` is, and `S_σ` is a diagonal sign matrix. -/
theorem walshSigned_mem_unitaryGroup (σ : (Fin m → Bool) → Bool) :
    walshSigned σ ∈ unitaryGroup (Fin m → Bool) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hpow : ∀ a c : Fin m → Bool, ((-1 : ℂ) ^ (Finset.univ.filter fun i => a i && c i).card) =
      ∏ i, (if (a i && c i) = true then (-1 : ℂ) else 1) := fun a c => by
    rw [← Finset.prod_const, Finset.prod_filter]
  have hsum : ∀ b c : Fin m → Bool, ∑ a : Fin m → Bool,
      (∏ i, (if (a i && b i) = true then (-1 : ℂ) else 1)) *
        ∏ i, (if (a i && c i) = true then (-1 : ℂ) else 1) = if b = c then 2 ^ m else 0 := by
    intro b c
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (t : Bool) =>
      (if (t && b i) = true then (-1 : ℂ) else 1) * (if (t && c i) = true then -1 else 1))]
    have hf : ∀ i, ∑ t : Bool, (if (t && b i) = true then (-1 : ℂ) else 1) *
        (if (t && c i) = true then -1 else 1) = if b i = c i then 2 else 0 := by
      intro i; cases b i <;> cases c i <;> norm_num
    simp_rw [hf]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  have hr : (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * 2 ^ m = 1 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)
  have hss : ∀ t : Bool, (if t = true then (-1 : ℂ) else 1) * (if t = true then -1 else 1) = 1 :=
    fun t => by cases t <;> norm_num
  ext b c
  simp only [Matrix.mul_apply, conjTranspose_apply, walshSigned, Matrix.of_apply, Matrix.one_apply]
  have hstar : ∀ a d : Fin m → Bool, star (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
      (-1) ^ (Finset.univ.filter fun i => a i && d i).card * (if σ d = true then -1 else 1)) =
      ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
      (-1) ^ (Finset.univ.filter fun i => a i && d i).card * (if σ d = true then -1 else 1) := by
    intro a d
    rw [Complex.star_def, map_mul, map_mul, map_inv₀, Complex.conj_ofReal, map_pow, map_neg,
      map_one, apply_ite (starRingEnd ℂ), map_neg, map_one]
  simp_rw [hstar]
  have e : ∀ a : Fin m → Bool, ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
      (-1) ^ (Finset.univ.filter fun i => a i && b i).card * (if σ b = true then -1 else 1) *
      (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
      (-1) ^ (Finset.univ.filter fun i => a i && c i).card * (if σ c = true then -1 else 1)) =
      (((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
        ((if σ b = true then -1 else 1) * (if σ c = true then -1 else 1))) *
      ((∏ i, (if (a i && b i) = true then (-1 : ℂ) else 1)) *
        ∏ i, (if (a i && c i) = true then (-1 : ℂ) else 1)) := by
    intro a; rw [hpow, hpow]; ring
  simp_rw [e]
  rw [← Finset.mul_sum, hsum]
  by_cases h : b = c
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl, hss]; linear_combination hr
  · rw [ite_eq_right h, ite_eq_right h]; simp

open scoped MatrixOrder ComplexOrder in
/-- The retained block of a unitary has norm at most one. -/
theorem norm_blkA_le_one {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) : ‖blkA V‖ ≤ 1 := by
  rw [norm_le_iff_conjTranspose_mul_self_le _ zero_le_one, one_pow, one_smul]
  have h := (conjTranspose_mul_self_blocks hV).1
  rw [← h]
  exact le_add_of_nonneg_right (conjTranspose_mul_self_nonneg _)

/-- Rounding the stored arrays gives a memory within `P` bits when every entry has norm at
most one. -/
theorem memWithin_roundMem (P : ℕ) {Abar : Matrix (Fin m → Bool) (Fin k) ℂ}
    {Bbar : Matrix (Fin m → Bool) (Fin s) ℂ} {C : Matrix (Fin s) (Fin k) ℂ}
    {X : Matrix (Fin s) (Fin h) ℂ} {Yh : Matrix (Fin h) (Fin s) ℂ} (σ : (Fin m → Bool) → Bool)
    (hA : ∀ a j, ‖Abar a j‖ ≤ 1) (hB : ∀ a i, ‖Bbar a i‖ ≤ 1) (hC : ∀ i j, ‖C i j‖ ≤ 1)
    (hX : ∀ i l, ‖X i l‖ ≤ 1) (hY : ∀ l i, ‖Yh l i‖ ≤ 1) :
    MemWithin P Abar Bbar C X Yh σ (roundMem P Abar Bbar C X Yh σ) := by
  exact ⟨fun a j => cwVal_roundWord_sub_le_of_norm P (hA a j),
    fun a i => cwVal_roundWord_sub_le_of_norm P (hB a i),
    fun i j => cwVal_roundWord_sub_le_of_norm P (hC i j),
    fun i l => cwVal_roundWord_sub_le_of_norm P (hX i l),
    fun l i => cwVal_roundWord_sub_le_of_norm P (hY l i), fun _ => rfl⟩

/-- Rounding the stored arrays of Theorem F.1 gives a memory within `P` bits: every stored entry
has norm at most one (`W` unitary, `padRows` an isometry, blocks of a unitary, `‖X‖, ‖Y‖ ≤ 1`). -/
theorem memWithin_roundMem_blocks (P : ℕ) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool)
    {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    {X Y : Matrix (Fin s) (Fin h) ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    MemWithin P (walshSigned σ * padRows m k * blkA V) (walshSigned σ * padRows m k * blkB V)
      (blkC V) X Yᴴ σ
      (roundMem P (walshSigned σ * padRows m k * blkA V) (walshSigned σ * padRows m k * blkB V)
        (blkC V) X Yᴴ σ) := by
  have hWP : ‖walshSigned σ * padRows m k‖ ≤ 1 := by
    rw [norm_unitary_mul (walshSigned_mem_unitaryGroup σ)]
    exact norm_le_one_of_isometry (padRows_isometry hk)
  have hprod : ∀ {n : Type} [Fintype n] [DecidableEq n] (M : Matrix (Fin k) n ℂ), ‖M‖ ≤ 1 →
      ∀ a j, ‖(walshSigned σ * padRows m k * M) a j‖ ≤ 1 := by
    intro n _ _ M hM a j
    refine (norm_apply_le_norm _ a j).trans ?_
    calc _ ≤ ‖walshSigned σ * padRows m k‖ * ‖M‖ := norm_mul_le' _ _
      _ ≤ 1 * 1 := mul_le_mul hWP hM (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  refine memWithin_roundMem P σ (hprod _ (norm_blkA_le_one hV))
    (hprod _ (norm_blkB_le hV)) (fun i j => (norm_apply_le_norm _ i j).trans (norm_blkC_le hV))
    (fun i l => (norm_apply_le_norm _ i l).trans hX) (fun l i => ?_)
  refine (norm_apply_le_norm _ l i).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]; exact hY

/-- **Non-vacuity of the accuracy clause**: for every sign vector and every
unitary `V` with factors of norm at most one, some memory holds the stored arrays of Theorem F.1
to `P` bits. -/
theorem exists_memWithin (P : ℕ) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool)
    {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    {X Y : Matrix (Fin s) (Fin h) ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ∃ mem : ColMem k s h m P → Bool,
      MemWithin P (walshSigned σ * padRows m k * blkA V) (walshSigned σ * padRows m k * blkB V)
        (blkC V) X Yᴴ σ mem :=
  ⟨_, memWithin_roundMem_blocks P hk σ hV hX hY⟩

/-- The entries of `A` and `B`, the input of the preprocessing of Theorem F.1. -/
def abEntries (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) :
    (Fin k × Fin k) ⊕ (Fin k × Fin s) → ℂ :=
  Sum.elim (fun q => blkA V q.1 q.2) (fun q => blkB V q.1 q.2)

/-- The normalised preprocessing output is `Ā = WA` and `B̄ = WB` on the padded arrays. -/
theorem normalised_walshOut (σ : (Fin m → Bool) → Bool)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) :
    (Matrix.of fun a j => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
        walshOut σ (abEntries V) (Sum.inl (a, j))) = walshSigned σ * padRows m k * blkA V ∧
      (Matrix.of fun a i => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
        walshOut σ (abEntries V) (Sum.inr (a, i))) = walshSigned σ * padRows m k * blkB V := by
  have h0 : ((Real.sqrt (2 ^ m) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 ^ m)).ne'
  constructor <;> ext a j <;>
    simp only [walshOut, abEntries, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr] <;>
    rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul] <;> rfl

/-- **The rounding lemma connects the preprocessing to the memory**: rounding the
normalised output `(√k')⁻¹ · walshOut σ` of the preprocessing on the entries of `A` and `B`,
together with `C`, `X`, `Yᴴ` and the signs, gives a memory holding the stored arrays to `P`
bits. -/
theorem memWithin_roundMem_walshOut (P : ℕ) (hk : k ≤ 2 ^ m) (σ : (Fin m → Bool) → Bool)
    {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    {X Y : Matrix (Fin s) (Fin h) ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    MemWithin P (walshSigned σ * padRows m k * blkA V) (walshSigned σ * padRows m k * blkB V)
      (blkC V) X Yᴴ σ
      (roundMem P
        (Matrix.of fun a j => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
          walshOut σ (abEntries V) (Sum.inl (a, j)))
        (Matrix.of fun a i => ((Real.sqrt (2 ^ m) : ℝ) : ℂ)⁻¹ *
          walshOut σ (abEntries V) (Sum.inr (a, i)))
        (blkC V) X Yᴴ σ) := by
  obtain ⟨hA, hB⟩ := normalised_walshOut (k := k) (s := s) σ V
  rw [hA, hB]
  exact memWithin_roundMem_blocks P hk σ hV hX hY

/-- Balanced factors bound the eliminated block: `‖XYᴴ‖ ≤ r` for
`‖X‖, ‖Y‖ ≤ √r`. -/
theorem norm_mul_conjTranspose_le {r : ℝ} (hr : 0 ≤ r) {X Y : Matrix (Fin s) (Fin h) ℂ}
    (hX : ‖X‖ ≤ Real.sqrt r) (hY : ‖Y‖ ≤ Real.sqrt r) : ‖X * Yᴴ‖ ≤ r := by
  calc ‖X * Yᴴ‖ ≤ ‖X‖ * ‖Yᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ = ‖X‖ * ‖Y‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ Real.sqrt r * Real.sqrt r := mul_le_mul hX hY (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = r := Real.mul_self_sqrt hr

/-- `‖DZ‖ < 1` for `‖D‖ ≤ r < 1` and unit phases (the inverses of `feedback` and
`internalVec` are genuine). -/
theorem norm_mul_diagonal_lt_one {D : Matrix (Fin s) (Fin s) ℂ} {r : ℝ} (hD : ‖D‖ ≤ r)
    (hr : r < 1) {z : Fin s → ℂ} (hz : ∀ i, ‖z i‖ = 1) : ‖D * diagonal z‖ < 1 := by
  have hu : diagonal z ∈ unitaryGroup (Fin s) ℂ := diagonal_mem_unitaryGroup fun i => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i]; simp
  rw [norm_mul_unitary hu]; linarith

end Memory

/-! ### Probability and classical operation counts -/

/-- The uniform probability of an event on a finite sample space (the random signs
and the sign matrices are independent and uniform). The sample spaces of the roots
are inhabited (`unifProb_true`). -/
noncomputable def unifProb (Ω : Type*) [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

section Prob

variable {Ω : Type*} [Fintype Ω]

theorem unifProb_nonneg (E : Ω → Prop) : 0 ≤ unifProb Ω E := by
  unfold unifProb; positivity

theorem unifProb_le_one (E : Ω → Prop) : unifProb Ω E ≤ 1 := by
  unfold unifProb
  classical
  exact div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) (by positivity)

theorem unifProb_true [Nonempty Ω] : unifProb Ω (fun _ => True) = 1 := by
  unfold unifProb
  classical
  rw [div_eq_one_iff_eq (by exact_mod_cast Fintype.card_ne_zero), ← Finset.card_univ]
  congr 1
  convert congrArg Finset.card (Finset.filter_true_of_mem (s := (Finset.univ : Finset Ω))
    (p := fun _ : Ω => True) fun _ _ => trivial)


/-- The sign space of Theorem F.1 is inhabited, so its probabilities are genuine. -/
theorem unifProb_signs_true (m : ℕ) : unifProb ((Fin m → Bool) → Bool) (fun _ => True) = 1 :=
  unifProb_true

end Prob

/-! ### Cited input: the random-sign Johnson–Lindenstrauss tail [jl] -/

/-- **Cited result: [jl]**, D. Achlioptas, *Database-friendly random projections:
Johnson–Lindenstrauss with binary coins*, J. Comput. Syst. Sci. **66**, 671–687 (2003),
used for "The random-sign Johnson–Lindenstrauss estimate [jl],
applied to the real and imaginary parts of each fixed vector, gives all these bounds at once with
probability at least `1-δ` for `t` a sufficiently large multiple of `ζ^{-2}B_λ`".

The source, Lemma 5.1 (pp. 679-680): "Let `r_ij` have any one of the two distributions in
Theorem 1.1. Then, for any `ε > 0` and any unit vector `α ∈ R^d`,
`Pr[S(α) > (1+ε)k/d] < exp(−(k/2)(ε²/2 − ε³/3))`,
`Pr[S(α) < (1−ε)k/d] < exp(−(k/2)(ε²/2 − ε³/3))`." One of the two distributions is the uniform
`±1` sign. With `k = t` projections of the unit vector `x ∈ ℝⁿ` (`d = n`), the statistic
`S(α)` divided by its mean `k/d` is `t⁻¹‖Gx‖²` for the `t × n` sign matrix `G`; for
`0 < ζ ≤ 1`, `ζ²/2 − ζ³/3 ≥ ζ²/6`, so the two tails sum to at most `2 exp(−ζ² t/12)`: the form
below holds with `c_J = 1/12`. The citation covers `t > 0`; at `t = 0` the statistic is
`0⁻¹ · 0 = 0` and the right side is `2`, so the bound is trivial. The union bound, the
real/imaginary split, the zero vector and the choice of `t` are the paper's steps and are proof
obligations, not assumed. Derived from the verbatim Lemma 5.1 in
`Cited.rademacherJLWith_twelve_of_published` (`c_J = 1/12`). -/
def RademacherJL : Prop :=
  ∃ cJ : ℝ, 0 < cJ ∧ ∀ (n t : ℕ) (x : Fin n → ℝ), ∑ i, x i ^ 2 = 1 → ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 →
    unifProb (Fin t → Fin n → Bool)
        (fun G => ζ < |(t : ℝ)⁻¹ * ∑ r, (∑ i, (if G r i then (-1 : ℝ) else 1) * x i) ^ 2 - 1|) ≤
      2 * Real.exp (-(cJ * ζ ^ 2 * t))

/-! ### The ideal signed rounds -/

section SignedRounds

variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq B]

/-- **The ideal signed rounds** (proof of Theorem F.1): if the selected block of the
preparation `U` is `sin(π/(4q+2)) U₀` for an isometry `U₀`, then `q` signed rounds
`-𝒫 S₀ 𝒫† S_Π = -groverIterate` after the preparation give exactly `υ U₀`, "with no sign
`(-1)^q`". This is a statement about the ideal construction; the finite circuit of Theorem F.1 is
only claimed to be within `ε` of the target. -/
theorem signed_rounds_exact {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U₀ : Matrix B A ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) {q : ℕ} (hq : 1 ≤ q)
    (hblock : υᴴ * U * ι = (Real.sin (Real.pi / (4 * q + 2)) : ℂ) • U₀) :
    (-groverIterate U ι υ) ^ q * (U * ι) = υ * U₀ := by
  rw [neg_pow, Matrix.mul_assoc, oaa_exact_at hU hι hυ hU₀ hq hblock]
  rcases Nat.even_or_odd q with he | ho
  · rw [he.neg_one_pow, he.neg_one_pow, one_smul, Matrix.one_mul]
  · rw [ho.neg_one_pow, ho.neg_one_pow, neg_one_smul, Matrix.neg_mul, Matrix.one_mul, neg_neg]

/-- The ideal flag flip ("On it the flag is one; flip it back to zero"): a map `F`
carrying the success port `υ` to the flag-zero port `ι₀` carries the result of the `q` signed
rounds to `ι₀ U₀` exactly. -/
theorem signed_rounds_flip {U : Matrix X X ℂ} (hU : U ∈ unitaryGroup X ℂ) {ι : Matrix X A ℂ}
    {υ ι₀ : Matrix X B ℂ} (hι : ιᴴ * ι = 1) (hυ : υᴴ * υ = 1) {U₀ : Matrix B A ℂ}
    (hU₀ : U₀ᴴ * U₀ = 1) {q : ℕ} (hq : 1 ≤ q)
    (hblock : υᴴ * U * ι = (Real.sin (Real.pi / (4 * q + 2)) : ℂ) • U₀) {F : Matrix X X ℂ}
    (hF : F * υ = ι₀) :
    F * ((-groverIterate U ι υ) ^ q * (U * ι)) = ι₀ * U₀ := by
  rw [signed_rounds_exact hU hι hυ hU₀ hq hblock, ← Matrix.mul_assoc, hF]

end SignedRounds

/-! ### The interval variant (Appendix F.2) -/

section Interval

/-- The intervals of the binary tree of prefixes of the `m`-bit output labels: the nodes
`prefixInterval j x` of depth `j ≤ m` (`prefixInterval` of `PaperRoute/Proposal.lean`,
bit `0` the first split). -/
def treeNodes (m : ℕ) : Finset (Finset (Fin m → Bool)) :=
  (Finset.univ : Finset (Fin (m + 1) × (Fin m → Bool))).image fun p => prefixInterval p.1 p.2

/-- Every prefix interval is a node of the tree (depths beyond `m` give the leaf). -/
theorem prefixInterval_mem_treeNodes {m : ℕ} (j : ℕ) (x : Fin m → Bool) :
    prefixInterval j x ∈ treeNodes m := by
  refine Finset.mem_image.2 ⟨(⟨min j m, by omega⟩, x), Finset.mem_univ _, ?_⟩
  ext y
  simp only [mem_prefixInterval]
  refine ⟨fun h i hi => h i (by simp; omega), fun h i hi => h i (by simp at hi ⊢; omega)⟩

/-- One `t`-row sign matrix `G_I` for every interval `I` of the tree, with one sign for each row
and each member of `I` ("For each interval in the tree choose a matrix `G_I` with `t`
rows of independent random signs"). -/
abbrev Sketch (m t : ℕ) := (I : treeNodes m) → Fin t → {a : Fin m → Bool // a ∈ I.1} → Bool

/-- `G_I P_I` as a `t × k'` matrix: the signs of `G_I` on the members of `I`, zero elsewhere
("Let `P_I` restrict a padded output vector to `I`"). -/
def sketchMat {m t : ℕ} (G : Sketch m t) (I : treeNodes m) : Matrix (Fin t) (Fin m → Bool) ℂ :=
  Matrix.of fun r a => if h : a ∈ I.1 then (if G I r ⟨a, h⟩ then -1 else 1) else 0

/-- The node of depth `j` above the leaf `x`, as an element of the tree. -/
def nodeAt {m : ℕ} (j : ℕ) (x : Fin m → Bool) : treeNodes m :=
  ⟨prefixInterval j x, prefixInterval_mem_treeNodes j x⟩

/-- Padding the `k` output rows to `k' = 2^m` with zeros in the interval variant: row `i` goes to
the label `msbCode m i`, so the depth-`j` nodes are contiguous intervals of rows. An
isometry for `k ≤ 2^m` (`padRowsMSB_isometry`). -/
def padRowsMSB (m k : ℕ) : Matrix (Fin m → Bool) (Fin k) ℂ :=
  Matrix.of fun a i => if msbCode m i = a then 1 else 0

variable {k s : ℕ}

/-- The internal vector `w = Z(I - DZ)⁻¹C_j`, as the matrix whose column `j` is
`w` for the column `j`. For `‖DZ‖ < 1` it solves `(I - ZD) w = ZC` (`internalVec_spec`). -/
noncomputable def internalVec (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) : Matrix (Fin s) (Fin k) ℂ :=
  Z * ((1 - blkD V * Z)⁻¹ * blkC V)

/-- The estimate of (F.25) at a node `I` of the tree, from the two stored arrays
`G_I P_I A`, `G_I P_I B` and the internal vector: `t⁻¹ ‖(G_I P_I A)_{:,j} + (G_I P_I B) w‖²`. -/
noncomputable def intervalEst {m t : ℕ} (G : Sketch m t)
    (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ) (Z : Matrix (Fin s) (Fin s) ℂ) (j : Fin k)
    (I : treeNodes m) : ℝ :=
  (t : ℝ)⁻¹ * ∑ r : Fin t,
    ‖(sketchMat G I * padRowsMSB m k * blkA V) r j +
      (sketchMat G I * padRowsMSB m k * blkB V * internalVec V Z) r j‖ ^ 2

/-- The leaf probabilities `p_i = |F(Z)_{ij}|²` of the padded column, on the `k'`
output labels. Their interval masses (`intervalMass`) are `‖P_I F(Z) e_j‖²`. -/
noncomputable def leafProb (m : ℕ) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) (j : Fin k) : (Fin m → Bool) → ℝ :=
  fun x => ‖(padRowsMSB m k * feedback V Z) x j‖ ^ 2

/-- The stored arrays of the interval variant, `G_I P_I A` and `G_I P_I B` for every
interval `I` of the tree, as a function of the entries `x` of `A` and `B`. -/
noncomputable def sketchOut {m t : ℕ} (G : Sketch m t) (x : (Fin k × Fin k) ⊕ (Fin k × Fin s) → ℂ) :
    ((treeNodes m × Fin t) × (Fin k ⊕ Fin s)) → ℂ := fun q =>
  (sketchMat G q.1.1 * padRowsMSB m k *
      Matrix.of (fun i c => Sum.elim (fun j => x (Sum.inl (i, j))) (fun j => x (Sum.inr (i, j))) c))
    q.1.2 q.2

/-! #### The branch probabilities and the dyadic table -/

/-- The augmented estimate `est I + |I|/(16k')` of a node, `k' = 2^m`. -/
noncomputable def nodeAug {m : ℕ} (est : treeNodes m → ℝ) (I : treeNodes m) : ℝ :=
  est I + ((I : Finset (Fin m → Bool)).card : ℝ) / (16 * 2 ^ m)

/-- The branch probability at the split of depth `i` above the leaf `x` ("at each split
choose a subinterval in proportion to its augmented estimate"): the augmented estimate of the child
containing `x` over the sum for the two children. This is `branchProb` of `PaperRoute/Proposal.lean`
for estimates given on the nodes of the tree (`branchProb_eq_nodeBranch`). -/
noncomputable def nodeBranch {m : ℕ} (est : treeNodes m → ℝ) (i : Fin m) (x : Fin m → Bool) : ℝ :=
  nodeAug est (nodeAt (i + 1) x) /
    (nodeAug est (nodeAt (i + 1) x) + nodeAug est (nodeAt (i + 1) (flipBit i x)))

/-- The internal nodes of the tree: a depth `i < m` and the prefix of length `i`. -/
abbrev IntNode (m : ℕ) := Σ i : Fin m, (Fin i → Bool)

/-- The internal node of depth `i` above the leaf `x`. -/
def nodeOf {m : ℕ} (i : Fin m) (x : Fin m → Bool) : IntNode m :=
  ⟨i, fun j => x ⟨j, j.2.trans i.2⟩⟩

/-- The leftmost leaf below the `false` child of an internal node: its prefix, then zeros. -/
def IntNode.leaf {m : ℕ} (n : IntNode m) : Fin m → Bool :=
  fun j => if h : (j : ℕ) < n.1 then n.2 ⟨j, h⟩ else false

/-- The nearest point of the grid `{a / 2^u : 0 ≤ a ≤ 2^u}` to a real number (ties rounded up),
as its numerator. -/
noncomputable def roundFrac (u : ℕ) (p : ℝ) : Fin (2 ^ u + 1) :=
  ⟨min ⌊(2 : ℝ) ^ u * p + 1 / 2⌋₊ (2 ^ u), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The value `a / 2^u ∈ [0, 1]` of a numerator. -/
noncomputable def tableVal {u : ℕ} (a : Fin (2 ^ u + 1)) : ℝ := (a : ℝ) / 2 ^ u

/-- The denominator exponent of the stored branch probabilities:
`u = ⌈log₂(1024 k' max(1, h₀))⌉` with `h₀ = m`, so that rounding to the nearest `2^{-u}` has
error at most `1/[1024 k' max(1, h₀)]`. -/
def dyadicBits (m : ℕ) : ℕ := Nat.clog 2 (1024 * 2 ^ m * max 1 m)

/-- **The dyadic branch table** ("round the branch probabilities to binary fractions …
Round one probability … and use its complement for the other"): one numerator over `2^u` for every
internal node, the rounded probability of its `false` child. -/
noncomputable def dyadicTable {m : ℕ} (u : ℕ) (est : treeNodes m → ℝ) :
    IntNode m → Fin (2 ^ u + 1) :=
  fun n => roundFrac u (nodeBranch est n.1 n.leaf)

/-- The proposal probability `qᵢ` of a leaf: the exact product of the stored binary
branch probabilities along its path, the `false` child taking the stored value and the `true`
child its complement. -/
noncomputable def tableProposal {m u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) (x : Fin m → Bool) :
    ℝ :=
  ∏ i : Fin m, if x i then 1 - tableVal (tbl (nodeOf i x)) else tableVal (tbl (nodeOf i x))

/-- The real rotation of a split: `|0⟩ ↦ √p|0⟩ + √(1-p)|1⟩`. -/
noncomputable def splitMat (p : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a c =>
    if a = c then ((Real.sqrt p : ℝ) : ℂ)
    else if a then ((Real.sqrt (1 - p) : ℝ) : ℂ) else -((Real.sqrt (1 - p) : ℝ) : ℂ)

/-- The prefix-controlled split rotation at depth `i`: on bit `i`, controlled by the bits before
it, `splitMat` of the stored probability of the node above. -/
noncomputable def splitRot {m u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) (i : Fin m) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  Gate.ctrlOnWire i fun y => splitMat (tableVal (tbl (nodeOf i y)))

/-- The split rotations of the depths below `n`, the depth `0` first. -/
noncomputable def prepUpTo {m u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) :
    ℕ → Matrix (Fin m → Bool) (Fin m → Bool) ℂ
  | 0 => 1
  | n + 1 => (if h : n < m then splitRot tbl ⟨n, h⟩ else 1) * prepUpTo tbl n

/-- **The tree preparation**: the product of the prefix-controlled split rotations
from the stored table, depth `0` first. It prepares `∑ᵢ √qᵢ |i⟩` from `|0⟩`
(`treePrep_mul_ket_zero`) and is unitary (`treePrep_mem_unitaryGroup`). -/
noncomputable def treePrep {m u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) :
    Matrix (Fin m → Bool) (Fin m → Bool) ℂ :=
  prepUpTo tbl m

/-- The proposal state `∑ᵢ √qᵢ |i⟩`. A unit vector for a probability distribution
`q` (`proposalState_isometry`). -/
noncomputable def proposalState {m : ℕ} (q : (Fin m → Bool) → ℝ) :
    Matrix (Fin m → Bool) Unit ℂ :=
  Matrix.of fun x _ => ((Real.sqrt (q x) : ℝ) : ℂ)

variable {b m : ℕ}

/-- The preparation `𝒫` of the interval variant, controlled on the label `(λ, j)`: the proposal
unitary `Q(λ,j)` on the output index, then the acceptance rotation `R(α(λ,j,i))` of the flag
controlled on the index `i`. -/
noncomputable def intervalPrep (Q : (Fin b → Bool) × Fin k → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (α : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℂ) :
    Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool))
      (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) ℂ :=
  ctrl fun g => ctrl (fun x => flagRot (α g x)) * (Q g ⊗ₖ (1 : Matrix Bool Bool ℂ))

/-- Clean inputs `|λ, j⟩ ↦ |λ, j, 0, flag 0⟩`. -/
def intervalIn :
    Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) ((Fin b → Bool) × Fin k) ℂ :=
  Matrix.of fun p g => if p = (g, (zeros (Fin m), false)) then 1 else 0

/-- The success subspace (flag one): `|λ, j, i⟩ ↦ |λ, j, i, flag 1⟩`. -/
def intervalSucc :
    Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool))
      (((Fin b → Bool) × Fin k) × (Fin m → Bool)) ℂ :=
  Matrix.of fun p q => if p = (q.1, (q.2, true)) then 1 else 0

/-- The flag flip ("followed by the flag flip as above"). -/
def flagFlipE : Equiv.Perm (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) where
  toFun p := (p.1, (p.2.1, !p.2.2))
  invFun p := (p.1, (p.2.1, !p.2.2))
  left_inv p := by simp
  right_inv p := by simp

/-- The ideal labelled column with flag zero: `|λ, j⟩ ↦ |λ, j⟩ ⊗ F(Z_λ)|j⟩ ⊗ |0⟩` on the padded
output index. -/
noncomputable def intervalTarget (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) :
    Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) ((Fin b → Bool) × Fin k) ℂ :=
  Matrix.of fun p g =>
    if p.1 = g ∧ p.2.2 = false then (padRowsMSB m k * feedback V (diagonal (z g.1))) p.2.1 g.2
    else 0

/-- The dyadic table of the interval root for the label `(λ, j)`: the table of `dyadicTable`
with `u = dyadicBits m`, built from the estimates of the sketch `G`. -/
noncomputable def intervalTable {t : ℕ} (G : Sketch m t) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (z : (Fin b → Bool) → Fin s → ℂ) (g : (Fin b → Bool) × Fin k) :
    IntNode m → Fin (2 ^ dyadicBits m + 1) :=
  dyadicTable (dyadicBits m) (intervalEst G V (diagonal (z g.1)) g.2)

end Interval

/-! #### Lemmas of the interval variant -/

section IntervalLemmas

variable {k s b m : ℕ}

theorem padRowsMSB_isometry (hk : k ≤ 2 ^ m) : (padRowsMSB m k)ᴴ * padRowsMSB m k = 1 := by
  ext i j
  simp only [padRowsMSB, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (msbCode m i)]
  · simp only [ite_true, star_one, one_mul]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right, ite_eq_right h]
      intro hij
      exact h (Fin.ext (msbCode_injective (lt_of_lt_of_le i.2 hk) (lt_of_lt_of_le j.2 hk) hij.symm))
  · intro a _ ha; simp [Ne.symm ha]
  · simp

/-- The inverse specification of the internal vector. -/
theorem internalVec_spec {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    {Z : Matrix (Fin s) (Fin s) ℂ} (h : ‖blkD V * Z‖ < 1) :
    (1 - Z * blkD V) * internalVec V Z = Z * blkC V := by
  unfold internalVec
  have e : (1 - Z * blkD V) * Z = Z * (1 - blkD V * Z) := by noncomm_ring
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - _), one_sub_mul_inv h,
    Matrix.one_mul]

theorem intervalEst_nonneg {t : ℕ} (G : Sketch m t) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (Z : Matrix (Fin s) (Fin s) ℂ) (j : Fin k) (I : treeNodes m) : 0 ≤ intervalEst G V Z j I := by
  unfold intervalEst; positivity

/-- The sketch space of the interval variant is inhabited. -/
theorem unifProb_sketch_true (t : ℕ) : unifProb (Sketch m t) (fun _ => True) = 1 :=
  unifProb_true

/-- For nonnegative estimates the branch probabilities lie in `[0, 1]`. -/
theorem nodeBranch_mem_Icc {est : treeNodes m → ℝ} (hest : ∀ I, 0 ≤ est I) (i : Fin m)
    (x : Fin m → Bool) : 0 ≤ nodeBranch est i x ∧ nodeBranch est i x ≤ 1 := by
  have hA : ∀ I, 0 ≤ nodeAug est I := fun I => add_nonneg (hest I) (by positivity)
  unfold nodeBranch
  exact ⟨div_nonneg (hA _) (add_nonneg (hA _) (hA _)),
    div_le_one_of_le₀ (le_add_of_nonneg_right (hA _)) (add_nonneg (hA _) (hA _))⟩

/-- Rounding to the grid has error at most `2^{-(u+1)}` on `[0, 1]`. -/
theorem roundFrac_error (u : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |tableVal (roundFrac u p) - p| ≤ 1 / 2 ^ (u + 1) := by
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have hx0 : 0 ≤ (2 : ℝ) ^ u * p := by positivity
  have hx1 : (2 : ℝ) ^ u * p ≤ 2 ^ u := mul_le_of_le_one_right hu.le hp1
  have hfl := Nat.floor_le (show 0 ≤ (2 : ℝ) ^ u * p + 1 / 2 by linarith)
  have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ u * p + 1 / 2)
  have key : |((min ⌊(2 : ℝ) ^ u * p + 1 / 2⌋₊ (2 ^ u) : ℕ) : ℝ) - 2 ^ u * p| ≤ 1 / 2 := by
    rcases le_total ⌊(2 : ℝ) ^ u * p + 1 / 2⌋₊ (2 ^ u) with h | h
    · rw [min_eq_left h, abs_le]; constructor <;> linarith
    · have h' : ((2 ^ u : ℕ) : ℝ) ≤ ⌊(2 : ℝ) ^ u * p + 1 / 2⌋₊ := by exact_mod_cast h
      rw [min_eq_right h]; push_cast at h' ⊢; rw [abs_le]; constructor <;> linarith
  have e : tableVal (roundFrac u p) - p =
      (((min ⌊(2 : ℝ) ^ u * p + 1 / 2⌋₊ (2 ^ u) : ℕ) : ℝ) - 2 ^ u * p) / 2 ^ u := by
    simp only [tableVal, roundFrac]; field_simp
  rw [e, abs_div, abs_of_pos hu, pow_succ, div_le_div_iff₀ hu (by positivity)]
  nlinarith

/-- The table bound of rounding with `u = dyadicBits m` has error at most
`1/[1024 k' max(1, h₀)]`. -/
theorem dyadicTable_error {est : treeNodes m → ℝ} (hest : ∀ I, 0 ≤ est I) (n : IntNode m) :
    |tableVal (dyadicTable (dyadicBits m) est n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)) := by
  have hb := nodeBranch_mem_Icc hest n.1 n.leaf
  refine (roundFrac_error _ hb.1 hb.2).trans ?_
  have hpow : 1024 * 2 ^ m * max 1 m ≤ 2 ^ dyadicBits m := Nat.le_pow_clog (by norm_num) _
  have hpos : (0 : ℝ) < 1024 * 2 ^ m * max 1 (m : ℝ) := by positivity
  have h' : ((1024 * 2 ^ m * max 1 m : ℕ) : ℝ) ≤ 2 ^ dyadicBits m := by exact_mod_cast hpow
  push_cast at h'
  rw [div_le_div_iff₀ (by positivity) hpos, one_mul, one_mul]
  exact h'.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- **Bridge to `PaperRoute/Proposal.lean`**: the proposal of a table is `roundedProposal` of any
function of the nodes agreeing with it. -/
theorem tableProposal_eq_roundedProposal {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1))
    {ρ : Finset (Fin m → Bool) → ℝ} (hρ : ∀ (i : Fin m) x, ρ (prefixInterval i x) = tableVal (tbl (nodeOf i x)))
    (x : Fin m → Bool) : tableProposal tbl x = roundedProposal ρ x := by
  simp only [tableProposal, roundedProposal, roundedBranchProb, hρ]

/-- **Bridge to `PaperRoute/Proposal.lean`**: `branchProb` of any extension of the node estimates
to all sets of leaves is `nodeBranch`. -/
theorem branchProb_eq_nodeBranch {est : treeNodes m → ℝ} {est' : Finset (Fin m → Bool) → ℝ}
    (h : ∀ I : treeNodes m, est' I = est I) (i : Fin m) (x : Fin m → Bool) :
    branchProb est' i x = nodeBranch est i x := by
  simp only [branchProb, nodeBranch, augmentedMass, nodeAug]
  rw [← h, ← h]
  rfl

/-- A stored numerator gives a value in `[0, 1]`. -/
theorem tableVal_mem_Icc {u : ℕ} (a : Fin (2 ^ u + 1)) : 0 ≤ tableVal a ∧ tableVal a ≤ 1 := by
  have hu : (0 : ℝ) < 2 ^ u := by positivity
  have ha : (a : ℕ) ≤ 2 ^ u := Nat.lt_succ_iff.1 a.2
  have ha' : ((a : ℕ) : ℝ) ≤ 2 ^ u := by exact_mod_cast ha
  exact ⟨by unfold tableVal; positivity, by unfold tableVal; rw [div_le_one hu]; exact ha'⟩

/-- The node of depth `i` above a leaf does not see bits at depth `≥ i`. -/
theorem nodeOf_update_of_le {i j : Fin m} (hij : (i : ℕ) ≤ j) (y : Fin m → Bool) (b : Bool) :
    nodeOf i (Function.update y j b) = nodeOf i y := by
  simp only [nodeOf]
  congr 1
  funext l
  rw [Function.update_of_ne]
  exact fun hl => absurd (congrArg Fin.val hl) (by simp; omega)

/-- Path products of binary branch probabilities (`false` child `v`, `true` child `1 - v`) sum
to one over the leaves. -/
theorem sum_prod_branch : ∀ (m : ℕ) (v : IntNode m → ℝ),
    ∑ x : Fin m → Bool, ∏ i : Fin m, (if x i = true then 1 - v (nodeOf i x) else v (nodeOf i x)) = 1
  | 0, v => by simp
  | m + 1, v => by
    have hcs : ∀ (x' : Fin m → Bool) (b : Bool) (j : Fin m),
        nodeOf (Fin.castSucc j) (Fin.snoc x' b : Fin (m + 1) → Bool) =
          ⟨Fin.castSucc j, (nodeOf j x').2⟩ := by
      intro x' b j
      simp only [nodeOf]
      congr 1
      funext l
      have hl : (l : ℕ) < m := by have := l.2; have := j.2; simp at *; omega
      simp [Fin.snoc, hl]
    have hlast : ∀ (x' : Fin m → Bool) (b : Bool),
        nodeOf (Fin.last m) (Fin.snoc x' b : Fin (m + 1) → Bool) =
          nodeOf (Fin.last m) (Fin.snoc x' false : Fin (m + 1) → Bool) := by
      intro x' b
      simp only [nodeOf]
      congr 1
      funext l
      have hl : (l : ℕ) < m := by have := l.2; simp at this; omega
      simp [Fin.snoc, hl]
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun x' _ => ?_)
      (sum_prod_branch m fun n => v ⟨Fin.castSucc n.1, n.2⟩)
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, hcs, hlast, Fintype.sum_bool]
    simp only [ite_true, Bool.false_eq_true, ite_false]
    have e1 : ∀ a b : ℝ, a * (1 - b) + a * b = a := fun a b => by ring
    exact e1 _ _

/-- Two prefix intervals agreeing on the bits below `j` coincide. -/
theorem prefixInterval_congr {j : ℕ} {x y : Fin m → Bool}
    (h : ∀ i : Fin m, (i : ℕ) < j → y i = x i) : prefixInterval j y = prefixInterval j x := by
  ext w
  simp only [mem_prefixInterval]
  exact ⟨fun H i hi => (H i hi).trans (h i hi), fun H i hi => (H i hi).trans (h i hi).symm⟩

/-- An internal node is determined by its interval: equal intervals of depths `i, j < m` have the
same depth and the same prefix. -/
theorem nodeOf_eq_of_prefixInterval_eq {i j : Fin m} {x y : Fin m → Bool}
    (h : prefixInterval i x = prefixInterval j y) : nodeOf i x = nodeOf j y := by
  have key : ∀ {i j : Fin m} {x y : Fin m → Bool}, prefixInterval i x = prefixInterval j y →
      (i : ℕ) < j → False := by
    intro i j x y h hlt
    have hmem : flipBit i x ∈ prefixInterval j y := by
      rw [← h, mem_prefixInterval]
      intro l hl
      exact flipBit_apply_of_ne (Fin.ne_of_val_ne hl.ne) x
    have hx' : x ∈ prefixInterval j y := by rw [← h]; exact self_mem_prefixInterval _ _
    have h1 := mem_prefixInterval.1 hmem i hlt
    have h2 := mem_prefixInterval.1 hx' i hlt
    rw [flipBit_apply_self, ← h2] at h1
    cases x i <;> simp at h1
  have hij : i = j := by
    rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
    · exact (key h hlt).elim
    · exact Fin.ext heq
    · exact (key h.symm hgt).elim
  subst hij
  have hy : y ∈ prefixInterval i x := by rw [h]; exact self_mem_prefixInterval _ _
  simp only [nodeOf]
  congr 1
  funext l
  exact (mem_prefixInterval.1 hy ⟨l, l.2.trans i.2⟩ l.2).symm

/-- The branch probability at depth `i` depends only on the bits up to `i`. -/
theorem nodeBranch_congr (est : treeNodes m → ℝ) (i : Fin m) {y z : Fin m → Bool}
    (h : ∀ l : Fin m, (l : ℕ) ≤ i → z l = y l) : nodeBranch est i z = nodeBranch est i y := by
  have h1 : nodeAt (i + 1) z = nodeAt (i + 1) y :=
    Subtype.ext (prefixInterval_congr fun l hl => h l (by omega))
  have h2 : nodeAt (i + 1) (flipBit i z) = nodeAt (i + 1) (flipBit i y) :=
    Subtype.ext (prefixInterval_congr fun l hl => by
      by_cases e : l = i
      · subst e; simp [flipBit_apply_self, h l le_rfl]
      · rw [flipBit_apply_of_ne e, flipBit_apply_of_ne e]; exact h l (by omega))
  simp only [nodeBranch, h1, h2]

/-- The leftmost leaf below the `false` child of the node above `y` has the branch probability
of `y` when `y` takes the `false` child. -/
theorem nodeBranch_leaf (est : treeNodes m → ℝ) (i : Fin m) {y : Fin m → Bool}
    (hy : y i = false) : nodeBranch est (nodeOf i y).1 (nodeOf i y).leaf = nodeBranch est i y := by
  refine nodeBranch_congr est i fun l hl => ?_
  by_cases hlt : (l : ℕ) < i
  · simp [IntNode.leaf, nodeOf, hlt]
  · have e : l = i := Fin.ext (by omega)
    subst e
    simp [IntNode.leaf, nodeOf, hy]

/-- The proposal of a table is a probability distribution. -/
theorem sum_tableProposal {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) :
    ∑ x, tableProposal tbl x = 1 := by
  exact sum_prod_branch m fun n => tableVal (tbl n)

theorem tableProposal_nonneg {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) (x : Fin m → Bool) :
    0 ≤ tableProposal tbl x := by
  refine Finset.prod_nonneg fun i _ => ?_
  have := tableVal_mem_Icc (tbl (nodeOf i x))
  split_ifs <;> linarith

/-- **Eq. (F.29) for a stored table** (instantiating `proposal_ge_of_estimates`): estimates of all
tree nodes within relative error `ζ ≤ 1/[16 max(1,m)]` and a table within
`1/[1024 k' max(1,m)]` of the computed branch probabilities give
`qᵢ ≥ (8/17) pᵢ + 1/(34k')`. -/
theorem tableProposal_ge {u : ℕ} {p : (Fin m → Bool) → ℝ} {est : treeNodes m → ℝ}
    {tbl : IntNode m → Fin (2 ^ u + 1)} {ζ : ℝ} (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (hζ0 : 0 ≤ ζ) (hζ : ζ * (16 * max 1 (m : ℝ)) ≤ 1)
    (hest : ∀ I : treeNodes m, |est I - intervalMass p I| ≤ ζ * intervalMass p I)
    (htbl : ∀ n : IntNode m, |tableVal (tbl n) - nodeBranch est n.1 n.leaf| ≤
      1 / (1024 * 2 ^ m * max 1 (m : ℝ)))
    (x : Fin m → Bool) : 8 / 17 * p x + 1 / (34 * 2 ^ m) ≤ tableProposal tbl x := by
  classical
  let est' : Finset (Fin m → Bool) → ℝ := fun I =>
    if h : I ∈ treeNodes m then est ⟨I, h⟩ else 0
  have hest' : ∀ I : treeNodes m, est' I = est I := fun I => by
    simp only [est', dite_eq_left I.2]
  let ρ : Finset (Fin m → Bool) → ℝ := fun I =>
    if h : ∃ q : Fin m × (Fin m → Bool), prefixInterval q.1 q.2 = I then
      tableVal (tbl (nodeOf h.choose.1 h.choose.2)) else 0
  have hρ : ∀ (i : Fin m) (y : Fin m → Bool),
      ρ (prefixInterval i y) = tableVal (tbl (nodeOf i y)) := by
    intro i y
    have hex : ∃ q : Fin m × (Fin m → Bool), prefixInterval q.1 q.2 = prefixInterval i y :=
      ⟨(i, y), rfl⟩
    simp only [ρ, dite_eq_left hex]
    rw [nodeOf_eq_of_prefixInterval_eq hex.choose_spec]
  rw [tableProposal_eq_roundedProposal tbl hρ]
  refine proposal_ge_of_estimates (est := est') hp0 hp1 hζ0 hζ (fun j y => ?_)
    (fun i y hy => ?_) x
  · have hm := prefixInterval_mem_treeNodes j y
    have := hest ⟨_, hm⟩
    simp only [est', dite_eq_left hm]
    exact this
  · rw [hρ, branchProb_eq_nodeBranch hest']
    have := htbl (nodeOf i y)
    rwa [nodeBranch_leaf est i hy] at this

/-- The split rotation is unitary for `p ∈ [0, 1]`. -/
theorem splitMat_mem_unitaryGroup {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    splitMat p ∈ unitaryGroup Bool ℂ := by
  have hc : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) +
      ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt hp0,
      Real.mul_self_sqrt (by linarith)]
    push_cast; ring
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext u v
  cases u <;> cases v <;>
    simp [splitMat, Matrix.mul_apply, conjTranspose_apply, Complex.conj_ofReal] <;>
    first | ring1 | linear_combination hc

theorem splitRot_mem_unitaryGroup {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) (i : Fin m) :
    splitRot tbl i ∈ unitaryGroup (Fin m → Bool) ℂ := by
  exact Gate.ctrlOnWire_mem_unitaryGroup (fun y b => by simp only [nodeOf_update_of_le le_rfl])
    fun y => splitMat_mem_unitaryGroup (tableVal_mem_Icc _).1 (tableVal_mem_Icc _).2

theorem treePrep_mem_unitaryGroup {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) :
    treePrep tbl ∈ unitaryGroup (Fin m → Bool) ℂ := by
  have : ∀ n, prepUpTo tbl n ∈ unitaryGroup (Fin m → Bool) ℂ := by
    intro n
    induction n with
    | zero => exact one_mem _
    | succ n ih =>
      refine mul_mem ?_ ih
      split_ifs with h
      · exact splitRot_mem_unitaryGroup tbl _
      · exact one_mem _
  exact this m

/-- **The tree preparation prepares the proposal state**. -/
theorem treePrep_mul_ket_zero {u : ℕ} (tbl : IntNode m → Fin (2 ^ u + 1)) :
    treePrep tbl * ket (zeros (Fin m)) = proposalState (tableProposal tbl) := by
  let amp : Fin m → (Fin m → Bool) → ℂ := fun i x =>
    if x i = true then ((Real.sqrt (1 - tableVal (tbl (nodeOf i x))) : ℝ) : ℂ)
    else ((Real.sqrt (tableVal (tbl (nodeOf i x))) : ℝ) : ℂ)
  let ψ : ℕ → Matrix (Fin m → Bool) Unit ℂ := fun n => Matrix.of fun x _ =>
    if ∀ j : Fin m, n ≤ (j : ℕ) → x j = false then
      ∏ i : Fin m, (if (i : ℕ) < n then amp i x else 1) else 0
  have hstep : ∀ n, n ≤ m → prepUpTo tbl n * ket (zeros (Fin m)) = ψ n := by
    intro n
    induction n with
    | zero =>
      intro _
      ext x ⟨⟩
      simp only [prepUpTo, Matrix.one_mul, ket, Matrix.of_apply, ψ, Nat.not_lt_zero, ite_false,
        Finset.prod_const_one]
      by_cases hx : x = zeros (Fin m)
      · rw [ite_eq_left hx, ite_eq_left fun j _ => by rw [hx]; rfl]
      · rw [ite_eq_right hx, ite_eq_right fun H => hx (funext fun j => H j (Nat.zero_le _))]
    | succ n ih =>
      intro hn
      have h : n < m := by omega
      set i : Fin m := ⟨n, h⟩ with hi_def
      rw [prepUpTo, dite_eq_left h, Matrix.mul_assoc, ih (by omega)]
      ext x ⟨⟩
      simp only [splitRot, Gate.ctrlOnWire, Matrix.mul_apply, Matrix.of_apply, ψ]
      have hcond : (∀ j : Fin m, n ≤ (j : ℕ) → Function.update x i false j = false) ↔
          ∀ j : Fin m, n + 1 ≤ (j : ℕ) → x j = false := by
        constructor
        · intro H j hj
          have := H j (by omega)
          rwa [Function.update_of_ne (fun e => by rw [e] at hj; simp [hi_def] at hj)] at this
        · intro H j hj
          by_cases e : j = i
          · rw [e]; simp
          · rw [Function.update_of_ne e]
            exact H j (by
              have : (j : ℕ) ≠ n := fun h' => e (Fin.ext h')
              omega)
      have hamp : ∀ i' : Fin m, (i' : ℕ) < n →
          amp i' (Function.update x i false) = amp i' x := by
        intro i' hi'
        have hne : i' ≠ i := fun e => by rw [e] at hi'; simp [hi_def] at hi'
        simp only [amp, nodeOf_update_of_le (show (i' : ℕ) ≤ i by simp [hi_def]; omega),
          Function.update_of_ne hne]
      have hprod : ∏ i' : Fin m, (if (i' : ℕ) < n + 1 then amp i' x else 1) =
          (∏ i' : Fin m, (if (i' : ℕ) < n then amp i' x else 1)) * amp i x := by
        have hpt : ∀ i' : Fin m, (if (i' : ℕ) < n + 1 then amp i' x else 1) =
            (if (i' : ℕ) < n then amp i' x else 1) * (if i = i' then amp i' x else 1) := by
          intro i'
          by_cases h1 : (i' : ℕ) < n
          · have : i ≠ i' := fun e => by rw [← e] at h1; simp [hi_def] at h1
            rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right this, mul_one]
          · by_cases h2 : (i' : ℕ) = n
            · have : i = i' := Fin.ext (by simp [hi_def, h2])
              rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left this, one_mul]
            · have : i ≠ i' := fun e => h2 (by rw [← e])
              rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right this, mul_one]
        simp_rw [hpt]
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq]
        simp
      have hsplit : splitMat (tableVal (tbl (nodeOf i (Function.update x i false)))) (x i) false =
          amp i x := by
        rw [nodeOf_update_of_le le_rfl]
        cases hx : x i <;> simp [splitMat, amp, hx]
      rw [Finset.sum_eq_single (Function.update x i false)]
      · rw [ite_eq_left (fun w hw => (Function.update_of_ne hw _ _).symm), Function.update_self,
          hsplit]
        by_cases hc : ∀ j : Fin m, n + 1 ≤ (j : ℕ) → x j = false
        · rw [ite_eq_left (hcond.2 hc), ite_eq_left hc, hprod, mul_comm]
          congr 1
          exact Finset.prod_congr rfl fun i' _ => by
            by_cases hlt : (i' : ℕ) < n
            · rw [ite_eq_left hlt, ite_eq_left hlt, hamp i' hlt]
            · rw [ite_eq_right hlt, ite_eq_right hlt]
        · rw [ite_eq_right (fun h' => hc (hcond.1 h')), ite_eq_right hc, mul_zero]
      · intro y _ hy
        by_cases hagree : ∀ w, w ≠ i → x w = y w
        · have hyi : y i = true := by
            by_contra hf
            apply hy
            funext w
            by_cases e : w = i
            · rw [e, Function.update_self]; simpa using hf
            · rw [Function.update_of_ne e]; exact (hagree w e).symm
          have hnot : ¬ ∀ j : Fin m, n ≤ (j : ℕ) → y j = false := fun H => by
            have := H i (by simp [hi_def])
            rw [hyi] at this
            exact Bool.noConfusion this
          rw [ite_eq_right hnot, mul_zero]
        · rw [ite_eq_right hagree, zero_mul]
      · simp
  rw [treePrep, hstep m le_rfl]
  ext x ⟨⟩
  have hnn : ∀ i : Fin m, 0 ≤ (if x i = true then 1 - tableVal (tbl (nodeOf i x))
      else tableVal (tbl (nodeOf i x))) := fun i => by
    have := tableVal_mem_Icc (tbl (nodeOf i x)); split_ifs <;> linarith
  simp only [ψ, proposalState, tableProposal, Matrix.of_apply]
  rw [ite_eq_left (fun j hj => absurd j.2 (by omega)), Real.sqrt_prod _ fun i _ => hnn i,
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ite_eq_left i.2]
  simp only [amp]
  split_ifs <;> rfl

theorem proposalState_isometry {q : (Fin m → Bool) → ℝ} (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∑ x, q x = 1) :
    (proposalState q)ᴴ * proposalState q = 1 := by
  have h : ∀ x, star (((Real.sqrt (q x) : ℝ) : ℂ)) * ((Real.sqrt (q x) : ℝ) : ℂ) =
      ((q x : ℝ) : ℂ) :=
    fun x => by rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hq0 x)]
  ext ⟨⟩ ⟨⟩
  simp only [proposalState, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, h,
    Matrix.one_apply_eq]
  rw [← Complex.ofReal_sum, hq1, Complex.ofReal_one]

/-- **One signed round prepares the ideal column exactly** (the `∀ Q` identity): for every family of proposal unitaries `Q` preparing `∑ᵢ √qᵢ|i⟩` from a proposal obeying
(F.29), one signed amplification round of the preparation with acceptance amplitude
`fᵢ/(2√qᵢ)`, followed by the flag flip, prepares the ideal column. -/
theorem interval_round_exact {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} {r : ℝ}
    {z : (Fin b → Bool) → Fin s → ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r)
    (hr : r < 1) (hz : ∀ l i, ‖z l i‖ = 1) (hk : k ≤ 2 ^ m)
    {q : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℝ}
    (hq : ∀ g x, 8 / 17 * leafProb m V (diagonal (z g.1)) g.2 x + 1 / (34 * 2 ^ m) ≤ q g x)
    (Q : (Fin b → Bool) × Fin k → Matrix (Fin m → Bool) (Fin m → Bool) ℂ)
    (hQ : ∀ g, Q g ∈ unitaryGroup (Fin m → Bool) ℂ ∧
      Q g * ket (zeros (Fin m)) = proposalState (q g)) :
    permMat flagFlipE *
        oaaRound
          (intervalPrep Q fun g x =>
            (padRowsMSB m k * feedback V (diagonal (z g.1))) x g.2 /
              (2 * ((Real.sqrt (q g x) : ℝ) : ℂ)))
          intervalIn intervalSucc * intervalIn =
      intervalTarget V z := by
  classical
  set F : (Fin b → Bool) × Fin k → Matrix (Fin m → Bool) (Fin k) ℂ :=
    fun g => padRowsMSB m k * feedback V (diagonal (z g.1)) with hFdef
  set α : (Fin b → Bool) × Fin k → (Fin m → Bool) → ℂ :=
    fun g x => F g x g.2 / (2 * ((Real.sqrt (q g x) : ℝ) : ℂ)) with hαdef
  set U := intervalPrep Q α with hUdef
  -- the padded columns are isometries
  have hF : ∀ g, (F g)ᴴ * F g = 1 := by
    intro g
    have hZ : diagonal (z g.1) ∈ unitaryGroup (Fin s) ℂ := diagonal_mem_unitaryGroup fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz g.1 i]; simp
    have hFu := feedback_mem_unitaryGroup hV hZ hD hr
    have hFu' : (feedback V (diagonal (z g.1)))ᴴ * feedback V (diagonal (z g.1)) = 1 := by
      simpa [star_eq_conjTranspose] using hFu.1
    simp only [hFdef, conjTranspose_mul]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (padRowsMSB m k)ᴴ, padRowsMSB_isometry hk,
      Matrix.one_mul, hFu']
  -- the proposal is positive
  have hqpos : ∀ g x, 0 < q g x := fun g x => by
    have h0 : 0 ≤ leafProb m V (diagonal (z g.1)) g.2 x := by unfold leafProb; positivity
    have h1 : (0 : ℝ) < 1 / (34 * 2 ^ m) := by positivity
    linarith [hq g x]
  -- the acceptance amplitudes lie in the disk of radius 3/4
  have hα : ∀ g x, ‖α g x‖ ≤ 3 / 4 := by
    intro g x
    have hs := Real.sqrt_pos.2 (hqpos g x)
    have hsq := Real.sq_sqrt (hqpos g x).le
    have hlp : leafProb m V (diagonal (z g.1)) g.2 x = ‖F g x g.2‖ ^ 2 := rfl
    have hq' := hq g x
    rw [hlp] at hq'
    have h1 : (0 : ℝ) < 1 / (34 * 2 ^ m) := by positivity
    have key : ‖F g x g.2‖ ≤ 3 / 2 * Real.sqrt (q g x) := by
      nlinarith [norm_nonneg (F g x g.2), sq_nonneg (‖F g x g.2‖ - 3 / 2 * Real.sqrt (q g x))]
    have hn : ‖α g x‖ = ‖F g x g.2‖ / (2 * Real.sqrt (q g x)) := by
      simp only [hαdef]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
      norm_num
    rw [hn, div_le_iff₀ (by positivity)]
    linarith
  -- unitarity of the preparation and isometry of the ports
  have hU : U ∈ unitaryGroup _ ℂ := by
    refine ctrl_mem_unitaryGroup fun g => mul_mem ?_ ?_
    · exact ctrl_mem_unitaryGroup fun x => flagRot_mem_unitaryGroup _
    · exact Matrix.kronecker_mem_unitary (hQ g).1 (one_mem _)
  have hι : (intervalIn (k := k) (b := b) (m := m))ᴴ * intervalIn (k := k) (b := b) (m := m) = 1 := by
    ext g g'
    simp only [intervalIn, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : g = g'
    · subst h; simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : p = (g, (zeros (Fin m), false))
      · subst h1; simp [h]
      · simp [h1]
  have hυ : (intervalSucc (k := k) (b := b) (m := m))ᴴ * intervalSucc (k := k) (b := b) (m := m) = 1 := by
    ext g g'
    simp only [intervalSucc, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h : g = g'
    · subst h; simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : p = (g.1, (g.2, true))
      · subst h1
        have : ¬ ((g.1, (g.2, true)) : ((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) =
            (g'.1, (g'.2, true)) := fun e => h (by
              simp only [Prod.mk.injEq] at e; exact Prod.ext e.1 e.2.1)
        rw [ite_eq_right this, mul_zero]
      · simp [h1]
  let U₀ : Matrix (((Fin b → Bool) × Fin k) × (Fin m → Bool)) ((Fin b → Bool) × Fin k) ℂ :=
    Matrix.of fun p g => if p.1 = g then F g p.2 g.2 else 0
  have hU₀ : U₀ᴴ * U₀ = 1 := by
    ext g g'
    simp only [U₀, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    by_cases h : g = g'
    · subst h
      have := congrFun (congrFun (hF g) g.2) g.2
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at this
      rw [Finset.sum_eq_single g]
      · simpa using this
      · intro g'' _ hg''; simp [hg'']
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun g'' _ => Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : g'' = g
      · subst h1; simp [h]
      · simp [h1]
  have hQ0 : ∀ g x, Q g x (zeros (Fin m)) = ((Real.sqrt (q g x) : ℝ) : ℂ) := by
    intro g x
    have := congrFun (congrFun (hQ g).2 x) ()
    simpa [ket, proposalState, Matrix.mul_apply] using this
  have hR : ∀ (M : Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool))
      (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool)) ℂ) y g,
      (M * intervalIn (k := k) (b := b) (m := m)) y g = M y (g, (zeros (Fin m), false)) := by
    intro M y g; simp [Matrix.mul_apply, intervalIn]
  have hL : ∀ (M : Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool))
      ((Fin b → Bool) × Fin k) ℂ) p g,
      ((intervalSucc (k := k) (b := b) (m := m))ᴴ * M) p g = M (p.1, (p.2, true)) g := by
    intro M p g; simp [Matrix.mul_apply, intervalSucc, conjTranspose_apply, apply_ite star]
  have hblock' : (intervalSucc (k := k) (b := b) (m := m))ᴴ * U *
      intervalIn (k := k) (b := b) (m := m) = (1 / 2 : ℂ) • U₀ := by
    ext p g
    rw [Matrix.mul_assoc, hL, hR, Matrix.smul_apply, smul_eq_mul]
    simp only [hUdef, intervalPrep, ctrl_apply, U₀, Matrix.of_apply]
    by_cases hpg : p.1 = g
    · subst hpg
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [ctrl_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single p.2]
      · rw [Fintype.sum_bool]
        simp only [ite_true, Bool.true_eq_false, ite_false, mul_one, mul_zero]
        rw [flagRot_of_norm_le (hα p.1 p.2), hQ0]
        have hs : ((Real.sqrt (q p.1 p.2) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.2 (hqpos p.1 p.2)).ne'
        simp only [rotMat, Matrix.of_apply, hαdef]
        simp
        field_simp
      · intro x _ hx
        refine Finset.sum_eq_zero fun f _ => ?_
        rw [ite_eq_right (Ne.symm hx), zero_mul]
      · simp
    · rw [ite_eq_right hpg, ite_eq_right hpg, mul_zero]
  have hblock : (intervalSucc (k := k) (b := b) (m := m))ᴴ * U *
      intervalIn (k := k) (b := b) (m := m) =
      (Real.sin (Real.pi / (4 * ((1 : ℕ) : ℝ) + 2)) : ℂ) • U₀ := by
    rw [hblock', show (4 * ((1 : ℕ) : ℝ) + 2) = 4 * 1 + 2 by norm_num, interval_one_round]
    push_cast; ring_nf
  have hround := signed_rounds_exact hU hι hυ hU₀ le_rfl hblock
  rw [pow_one] at hround
  have hP : ∀ (M : Matrix (((Fin b → Bool) × Fin k) × ((Fin m → Bool) × Bool))
      ((Fin b → Bool) × Fin k) ℂ) p g,
      (permMat (flagFlipE (k := k) (b := b) (m := m)) * M) p g = M (p.1, (p.2.1, !p.2.2)) g := by
    intro M p g
    rw [Matrix.mul_apply, Finset.sum_eq_single (p.1, (p.2.1, !p.2.2))]
    · simp [permMat, flagFlipE]
    · intro y _ hy
      have : ¬ p = flagFlipE y := fun e => hy (by rw [e]; simp [flagFlipE])
      simp only [permMat, Matrix.of_apply, ite_eq_right this, zero_mul]
    · simp
  have hS : ∀ (M : Matrix (((Fin b → Bool) × Fin k) × (Fin m → Bool)) ((Fin b → Bool) × Fin k) ℂ)
      y g, (intervalSucc (k := k) (b := b) (m := m) * M) y g =
        if y.2.2 = true then M (y.1, y.2.1) g else 0 := by
    intro M y g
    rcases y with ⟨y1, y2, f⟩
    cases f
    · simp [intervalSucc, Matrix.mul_apply]
    · simp only [intervalSucc, Matrix.mul_apply, Matrix.of_apply, Prod.mk.injEq, and_true,
        ite_mul, one_mul, zero_mul, ite_true]
      rw [Finset.sum_eq_single (y1, y2)]
      · simp
      · intro x _ hx
        rw [ite_eq_right]
        rintro ⟨h1, h2⟩; exact hx (Prod.ext h1.symm h2.symm)
      · simp
  have hfin : permMat flagFlipE * (intervalSucc (k := k) (b := b) (m := m) * U₀) =
      intervalTarget V z := by
    ext p g
    rw [hP, hS]
    rcases p with ⟨p1, p2, f⟩
    cases f <;> simp [U₀, intervalTarget, hFdef]
  have hO : oaaRound U intervalIn intervalSucc = -groverIterate U intervalIn intervalSucc * U := by
    rw [oaaRound, groverIterate_eq hU, Matrix.neg_mul]
  calc permMat flagFlipE * oaaRound U intervalIn intervalSucc * intervalIn
      = permMat flagFlipE * (-groverIterate U intervalIn intervalSucc * (U * intervalIn)) := by
        rw [hO, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = permMat flagFlipE * (intervalSucc * U₀) := congrArg _ hround
    _ = intervalTarget V z := hfin

/-- **The acceptance amplitudes are well conditioned** (last sentence: "The added
uniform probability keeps these ratios computable to the required accuracy with logarithmically
many precision bits"). For `qᵢ ≥ 1/(34k')` and `|fᵢ| ≤ 1`, inputs within `η` of
`fᵢ` and `qᵢ`, with `η ≤ 1/(68k')` (so that the approximate `q` stays at least `1/(68k')`), give
`fᵢ/(2√qᵢ)` within `200 k'^{3/2} η`. -/
theorem acceptance_conditioning {k' q q' η : ℝ} {f f' : ℂ} (hk : 1 ≤ k')
    (hq : 1 / (34 * k') ≤ q) (hf : ‖f‖ ≤ 1) (hη : η ≤ 1 / (68 * k')) (hff : ‖f' - f‖ ≤ η)
    (hqq : |q' - q| ≤ η) :
    ‖f' / (2 * ((Real.sqrt q' : ℝ) : ℂ)) - f / (2 * ((Real.sqrt q : ℝ) : ℂ))‖ ≤
      200 * k' * Real.sqrt k' * η := by
  set t := Real.sqrt k' with ht
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_sqrt.2 hk
  have htt : t * t = k' := Real.mul_self_sqrt (by linarith)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hff
  have hqq' := abs_le.1 hqq
  have hk0 : 0 < k' := by linarith
  have h68 : 1 / (68 * k') ≤ q' := by
    have : 1 / (34 * k') = 2 * (1 / (68 * k')) := by field_simp; norm_num
    linarith
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hq'0 : 0 < q' := lt_of_lt_of_le (by positivity) h68
  set a := Real.sqrt q with ha
  set a' := Real.sqrt q' with ha'
  have hapos : 0 < a := Real.sqrt_pos.2 hq0
  have ha'pos : 0 < a' := Real.sqrt_pos.2 hq'0
  have haa : a * a = q := Real.mul_self_sqrt hq0.le
  have ha'a' : a' * a' = q' := Real.mul_self_sqrt hq'0.le
  -- `1 / a ≤ 9 t` and `1 / a' ≤ 9 t`, since `√68 < 9`
  have hlow : ∀ b : ℝ, 0 < b → 1 / (68 * k') ≤ b * b → 1 ≤ 9 * t * b := by
    intro b hb hbb
    have h1 : 1 ≤ 68 * k' * (b * b) := by
      rw [div_le_iff₀ (by positivity)] at hbb; linarith
    nlinarith [sq_nonneg (9 * t * b - 1), mul_pos hb (by linarith : (0 : ℝ) < t)]
  have h6834 : 1 / (68 * k') ≤ 1 / (34 * k') :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hA : 1 ≤ 9 * t * a := hlow a hapos (by rw [haa]; linarith)
  have hA' : 1 ≤ 9 * t * a' := hlow a' ha'pos (by rw [ha'a']; exact h68)
  have hdiff : |a - a'| * (a + a') ≤ η := by
    have : (a - a') * (a + a') = q - q' := by rw [← haa, ← ha'a']; ring
    rw [← abs_of_pos (by linarith : 0 < a + a'), ← abs_mul, this, abs_sub_comm]; exact hqq
  have e : f' / (2 * ((a' : ℝ) : ℂ)) - f / (2 * ((a : ℝ) : ℂ)) =
      (f' - f) * ((1 / (2 * a') : ℝ) : ℂ) + f * (((a - a') / (2 * a * a') : ℝ) : ℂ) := by
    have h1 : ((a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
    have h2 : ((a' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha'pos.ne'
    push_cast
    field_simp
    ring
  rw [e]
  have hn1 : ‖(f' - f) * ((1 / (2 * a') : ℝ) : ℂ)‖ ≤ η * (1 / (2 * a')) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_right hff (by positivity)
  have hn2 : ‖f * (((a - a') / (2 * a * a') : ℝ) : ℂ)‖ ≤ |a - a'| / (2 * a * a') := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (show (0 : ℝ) < 2 * a * a' by positivity)]
    calc ‖f‖ * (|a - a'| / (2 * a * a')) ≤ 1 * (|a - a'| / (2 * a * a')) :=
          mul_le_mul_of_nonneg_right hf (by positivity)
      _ = _ := one_mul _
  have hb1 : η * (1 / (2 * a')) ≤ η * (9 * t / 2) := by
    apply mul_le_mul_of_nonneg_left _ hη0
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb2 : |a - a'| / (2 * a * a') ≤ η * (729 * t ^ 3 / 4) := by
    rw [div_le_iff₀ (by positivity)]
    have hs : 0 < a + a' := by linarith
    have key : 2 ≤ (9 * t) ^ 3 * (a * a' * (a + a')) := by
      have h1 : 1 ≤ (9 * t * a) * (9 * t * a') := by nlinarith
      have h2 : 2 ≤ 9 * t * (a + a') := by linarith
      nlinarith [mul_le_mul h1 h2 zero_le_two (by positivity)]
    have hd' : |a - a'| ≤ η / (a + a') := by rw [le_div_iff₀ hs]; exact hdiff
    calc |a - a'| ≤ η / (a + a') := hd'
      _ ≤ η * (729 * t ^ 3 / 4) * (2 * a * a') := by
        rw [div_le_iff₀ hs]
        nlinarith [mul_le_mul_of_nonneg_left key hη0]
  have ht3 : t ≤ t ^ 3 := by nlinarith
  calc _ ≤ ‖(f' - f) * ((1 / (2 * a') : ℝ) : ℂ)‖ + ‖f * (((a - a') / (2 * a * a') : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ η * (9 * t / 2) + η * (729 * t ^ 3 / 4) := add_le_add (hn1.trans hb1) (hn2.trans hb2)
    _ ≤ 200 * k' * t * η := by rw [← htt]; nlinarith [mul_le_mul_of_nonneg_left ht3 hη0]

/-- The precision count of `P` fractional bits with `2^P ≥ 200 k'^{3/2}/τ` and
`2^P ≥ 68 k'`, i.e. `P = O(log k' + log(1/τ))`, compute the acceptance amplitude to `τ`. -/
theorem acceptance_precision {k' q q' τ : ℝ} {f f' : ℂ} {P : ℕ} (hk : 1 ≤ k') (hτ : 0 < τ)
    (hq : 1 / (34 * k') ≤ q) (hf : ‖f‖ ≤ 1) (hP1 : 200 * k' * Real.sqrt k' / τ ≤ 2 ^ P)
    (hP2 : 68 * k' ≤ 2 ^ P) (hff : ‖f' - f‖ ≤ 1 / 2 ^ P) (hqq : |q' - q| ≤ 1 / 2 ^ P) :
    ‖f' / (2 * ((Real.sqrt q' : ℝ) : ℂ)) - f / (2 * ((Real.sqrt q : ℝ) : ℂ))‖ ≤ τ := by
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  refine (acceptance_conditioning hk hq hf
    (one_div_le_one_div_of_le (by positivity) hP2) hff hqq).trans ?_
  rw [div_le_iff₀ hτ] at hP1
  rw [mul_one_div, div_le_iff₀ hP]
  linarith

/-- **An explicit precision for the interval estimates**: with `τ₀ = min(1, τ)`, the
witness `P = ⌈log₂(200 k'^{3/2}/τ₀)⌉` meets both thresholds of `acceptance_precision`, and
`P = O(1 + log k' + log(1/τ₀))`. This is sufficient *input* fractional precision: inputs within
`2^{-P}` of `fᵢ` and `qᵢ` give the quotient `fᵢ/(2√qᵢ)` to `τ` when it is evaluated in exact
arithmetic. If a rounded output word is promised, half the tolerance goes to input error and half
to evaluation and rounding. -/
theorem acceptance_precision_witness {k' τ : ℝ} (hk : 1 ≤ k') (hτ : 0 < τ) :
    200 * k' * Real.sqrt k' / τ ≤ 2 ^ ⌈Real.logb 2 (200 * k' * Real.sqrt k' / min 1 τ)⌉₊ ∧
      68 * k' ≤ 2 ^ ⌈Real.logb 2 (200 * k' * Real.sqrt k' / min 1 τ)⌉₊ := by
  set X := 200 * k' * Real.sqrt k' / min 1 τ with hX
  have hs : 1 ≤ Real.sqrt k' := Real.one_le_sqrt.2 hk
  have hm0 : 0 < min 1 τ := lt_min one_pos hτ
  have hnum : 0 ≤ 200 * k' * Real.sqrt k' := by positivity
  have hX0 : 0 < X := by positivity
  have hpow : X ≤ 2 ^ ⌈Real.logb 2 X⌉₊ := by
    calc X = (2 : ℝ) ^ Real.logb 2 X := (Real.rpow_logb (by norm_num) (by norm_num) hX0).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 X⌉₊ : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = 2 ^ ⌈Real.logb 2 X⌉₊ := Real.rpow_natCast 2 _
  refine ⟨le_trans ?_ hpow, le_trans ?_ hpow⟩
  · exact div_le_div_of_nonneg_left hnum hm0 (min_le_right 1 τ)
  · calc 68 * k' ≤ 200 * k' * Real.sqrt k' / 1 := by
          rw [div_one]; nlinarith
      _ ≤ X := div_le_div_of_nonneg_left hnum hm0 (min_le_left 1 τ)

end IntervalLemmas

/-- **The deterministic part of the interval variant**: on the event
that every node satisfies (F.25) for every label, and for `0 < ζ ≤ 1/[16 max(1, h₀)]`, the dyadic
table, the proposal bound (F.29), the normalisation of the proposal, the tree preparation and the
exact one-round preparation all hold, for every sketch `G`. This is the conditional deterministic
conjunct of `interval_columns`, proved from the table, proposal and tree-preparation lemmas and
`interval_round_exact`, without `RademacherJL` and without further assumptions. -/
theorem interval_columns_det {k s b t : ℕ} (hk1 : 1 ≤ k) (V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ)
    (r : ℝ) (z : (Fin b → Bool) → Fin s → ℂ)
    (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) (hD : ‖blkD V‖ ≤ r) (hr : r < 1)
    (hz : ∀ l i, ‖z l i‖ = 1) (ζ : ℝ) (hζ0 : 0 < ζ) (G : Sketch (Nat.clog 2 k) t)
    (hest : ∀ (l : Fin b → Bool) (j : Fin k) (I : treeNodes (Nat.clog 2 k)),
                |intervalEst G V (diagonal (z l)) j I -
                    intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I| ≤
                  ζ * intervalMass (leafProb (Nat.clog 2 k) V (diagonal (z l)) j) I)
    (hζ : ζ * (16 * max 1 (Nat.clog 2 k : ℝ)) ≤ 1) :
                (∀ (g : (Fin b → Bool) × Fin k) (n : IntNode (Nat.clog 2 k)),
                  |tableVal (intervalTable G V z g n) -
                      nodeBranch (intervalEst G V (diagonal (z g.1)) g.2) n.1 n.leaf| ≤
                    1 / (1024 * 2 ^ Nat.clog 2 k * max 1 (Nat.clog 2 k : ℝ))) ∧
                (∀ g x, 8 / 17 * leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 x +
                    1 / (34 * 2 ^ Nat.clog 2 k) ≤ tableProposal (intervalTable G V z g) x) ∧
                (∀ g, ∑ x, tableProposal (intervalTable G V z g) x = 1) ∧
                (∀ g, treePrep (intervalTable G V z g) ∈
                    unitaryGroup (Fin (Nat.clog 2 k) → Bool) ℂ ∧
                  treePrep (intervalTable G V z g) * ket (zeros (Fin (Nat.clog 2 k))) =
                    proposalState (tableProposal (intervalTable G V z g))) ∧
                permMat flagFlipE *
                    oaaRound
                      (intervalPrep (fun g => treePrep (intervalTable G V z g)) fun g x =>
                        (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1))) x g.2 /
                          (2 * ((Real.sqrt (tableProposal (intervalTable G V z g) x) : ℝ) : ℂ)))
                      intervalIn intervalSucc * intervalIn =
                  intervalTarget V z := by
  have _ := hk1  -- not needed by this proof; kept in the statement
  have hk : k ≤ 2 ^ Nat.clog 2 k := Nat.le_pow_clog (by norm_num) k
  have htbl : ∀ (g : (Fin b → Bool) × Fin k) (n : IntNode (Nat.clog 2 k)),
      |tableVal (intervalTable G V z g n) -
          nodeBranch (intervalEst G V (diagonal (z g.1)) g.2) n.1 n.leaf| ≤
        1 / (1024 * 2 ^ Nat.clog 2 k * max 1 (Nat.clog 2 k : ℝ)) := fun g n =>
    dyadicTable_error (fun I => intervalEst_nonneg G V _ g.2 I) n
  have hp1 : ∀ g : (Fin b → Bool) × Fin k,
      ∑ y, leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 y = 1 := by
    intro g
    have hZ : diagonal (z g.1) ∈ unitaryGroup (Fin s) ℂ := diagonal_mem_unitaryGroup fun i => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz g.1 i]; simp
    have hFu := feedback_mem_unitaryGroup hV hZ hD hr
    have hFu' : (feedback V (diagonal (z g.1)))ᴴ * feedback V (diagonal (z g.1)) = 1 := by
      simpa [star_eq_conjTranspose] using hFu.1
    have hF : (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1)))ᴴ *
        (padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1))) = 1 := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (padRowsMSB _ k)ᴴ,
        padRowsMSB_isometry hk, Matrix.one_mul, hFu']
    set M := padRowsMSB (Nat.clog 2 k) k * feedback V (diagonal (z g.1)) with hMdef
    have e := congrFun (congrFun hF g.2) g.2
    rw [Matrix.mul_apply] at e
    simp only [conjTranspose_apply, Matrix.one_apply_eq] at e
    have e' : ((∑ y, ‖M y g.2‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← e]; push_cast
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Complex.star_def, Complex.conj_mul']
    show ∑ y, ‖M y g.2‖ ^ 2 = 1
    exact_mod_cast e'
  have hq : ∀ g x, 8 / 17 * leafProb (Nat.clog 2 k) V (diagonal (z g.1)) g.2 x +
      1 / (34 * 2 ^ Nat.clog 2 k) ≤ tableProposal (intervalTable G V z g) x := by
    intro g x
    exact tableProposal_ge (fun y => by unfold leafProb; positivity) (hp1 g) hζ0.le hζ
      (hest g.1 g.2) (htbl g) x
  refine ⟨htbl, hq, fun g => sum_tableProposal _, fun g =>
    ⟨treePrep_mem_unitaryGroup _, treePrep_mul_ket_zero _⟩, ?_⟩
  exact interval_round_exact hV hD hr hz hk hq _ fun g =>
    ⟨treePrep_mem_unitaryGroup _, treePrep_mul_ket_zero _⟩

end Sec6

end LinearQuerySynthesis
