import LinearQuerySynthesis.PaperRoute.Section6
import LinearQuerySynthesis.SLLen
import LinearQuerySynthesis.SLBlock

/-!
# Theorem F.1: arithmetic of the multiply–accumulate circuit
-/

/-!
## Construction overview

The reversible complex fixed-point multiply–accumulate of `Sec6.MulAddCircuits` is built from the
package's own arithmetic: a let-program of integer expressions (`SLExpr.lean`), compiled to a
straight-line Boolean circuit of at most `2 + 6 W² · size` gates (`SLC.letCirc_spec`,
`SLC.length_letsCirc_le`), run reversibly by Bennett's construction (`Elem.bennett_spec`).

Main propositions proved here:

* `MulAddProof.fwdProg`, `bwdProg`: the two let-programs (`acc + g` and `t - g`), on the six input
  words `x_re, x_im, y_re, y_im, acc_re, acc_im`;
* `fwd_eval`, `bwd_eval`: their values;
* `g_err`: the rounded product `g` is within `2 / 2^P` of the exact complex product
  (fourth conjunct of `MulAddCircuits`), for EVERY `P` (no wire is allocated for `P`: the shift
  is a rewiring);
* `fwd_in`, `bwd_in`: every subexpression is in the range of `2n + 2`-bit words;
* `fwd_gates`, `bwd_gates`: at most `2 + 240 (n + 1)²` straight-line gates each, uniformly in `P`.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace MulAddProof

open SLC SLC.WExp

/-- The real part of the rounded product: `⌊(x_re y_re - x_im y_im) / 2^P⌋`. -/
def reE (P : ℕ) : WExp := sar (sub (mul (var 0) (var 2)) (mul (var 1) (var 3))) P

/-- The imaginary part of the rounded product: `⌊(x_re y_im + x_im y_re) / 2^P⌋`. -/
def imE (P : ℕ) : WExp := sar (add (mul (var 0) (var 3)) (mul (var 1) (var 2))) P

/-- First pass: `acc + g` (variables `6`, `7`). -/
def fwdProg (P : ℕ) : List WExp := [add (var 4) (reE P), add (var 5) (imE P)]

/-- Second pass: `t - g` (variables `6`, `7`), which returns the old accumulator. -/
def bwdProg (P : ℕ) : List WExp := [sub (var 4) (reE P), sub (var 5) (imE P)]

/-- **The rounded product** of two complex words with `P` fractional bits: each component of the
exact integer product divided by `2^P` and rounded down. -/
def gInt (P : ℕ) (a b c d : ℤ) : ℤ × ℤ := ((a * c - b * d) / 2 ^ P, (a * d + b * c) / 2 ^ P)

/-- The integer pair `g x y` of `MulAddCircuits`. -/
def g (n P : ℕ) (x y : CWord n → Bool) : ℤ × ℤ :=
  gInt P (cwInt x).1 (cwInt x).2 (cwInt y).1 (cwInt y).2

theorem fwd_ok (P : ℕ) : LetsOK (fwdProg P) 6 := by
  intro j hj
  simp only [fwdProg, List.length_cons, List.length_nil] at hj
  match j, hj with
  | 0, _ => simp [fwdProg, reE, VarsLt]
  | 1, _ => simp [fwdProg, imE, VarsLt]

theorem bwd_ok (P : ℕ) : LetsOK (bwdProg P) 6 := by
  intro j hj
  simp only [bwdProg, List.length_cons, List.length_nil] at hj
  match j, hj with
  | 0, _ => simp [bwdProg, reE, VarsLt]
  | 1, _ => simp [bwdProg, imE, VarsLt]

theorem fwd_eval (P : ℕ) (v : ℕ → ℤ) :
    letsEval (fwdProg P) v 6 6 = v 4 + (gInt P (v 0) (v 1) (v 2) (v 3)).1 ∧
      letsEval (fwdProg P) v 6 7 = v 5 + (gInt P (v 0) (v 1) (v 2) (v 3)).2 := by
  simp [fwdProg, letsEval, reE, imE, eval, gInt, Function.update]

theorem bwd_eval (P : ℕ) (v : ℕ → ℤ) :
    letsEval (bwdProg P) v 6 6 = v 4 - (gInt P (v 0) (v 1) (v 2) (v 3)).1 ∧
      letsEval (bwdProg P) v 6 7 = v 5 - (gInt P (v 0) (v 1) (v 2) (v 3)).2 := by
  simp [bwdProg, letsEval, reE, imE, eval, gInt, Function.update]

/-- Rounding down an integer quotient by `2^P` loses less than one unit. -/
theorem floor_err (z : ℤ) (P : ℕ) :
    |((z / 2 ^ P : ℤ) : ℝ) / 2 ^ P - (z : ℝ) / 2 ^ P / 2 ^ P| ≤ 1 / 2 ^ P := by
  have hp : (0 : ℤ) < 2 ^ P := by positivity
  have hpr : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : (z / 2 ^ P) * 2 ^ P ≤ z := Int.ediv_mul_le z hp.ne'
  have h2 : z < (z / 2 ^ P + 1) * 2 ^ P := Int.lt_ediv_add_one_mul_self z hp
  have h1r : ((z / 2 ^ P : ℤ) : ℝ) * 2 ^ P ≤ z := by exact_mod_cast h1
  have h2r : (z : ℝ) < (((z / 2 ^ P : ℤ) : ℝ) + 1) * 2 ^ P := by exact_mod_cast h2
  have hz1 : ((z / 2 ^ P : ℤ) : ℝ) ≤ (z : ℝ) / 2 ^ P := (le_div_iff₀ hpr).2 h1r
  have hz2 : (z : ℝ) / 2 ^ P < ((z / 2 ^ P : ℤ) : ℝ) + 1 := (div_lt_iff₀ hpr).2 h2r
  rw [← sub_div, abs_div, abs_of_pos hpr, div_le_div_iff_of_pos_right hpr, abs_le]
  constructor <;> linarith

/-- **The rounding error of the product** (fourth conjunct of `MulAddCircuits`): for every word
length `n` and every `P`, `g x y / 2^P` is within `2 / 2^P` of `val x · val y`. -/
theorem g_err (n P : ℕ) (x y : CWord n → Bool) :
    ‖(⟨((g n P x y).1 : ℝ) / 2 ^ P, ((g n P x y).2 : ℝ) / 2 ^ P⟩ : ℂ) -
        cwVal n P x * cwVal n P y‖ ≤ 2 / 2 ^ P := by
  set a := (cwInt x).1
  set b := (cwInt x).2
  set c := (cwInt y).1
  set d := (cwInt y).2
  have hre := floor_err (a * c - b * d) P
  have him := floor_err (a * d + b * c) P
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : ((⟨((g n P x y).1 : ℝ) / 2 ^ P, ((g n P x y).2 : ℝ) / 2 ^ P⟩ : ℂ) -
      cwVal n P x * cwVal n P y).re =
      (((a * c - b * d) / 2 ^ P : ℤ) : ℝ) / 2 ^ P - ((a * c - b * d : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by
    simp only [Complex.sub_re, Complex.mul_re, cwVal, g, gInt]
    push_cast
    ring
  have e2 : ((⟨((g n P x y).1 : ℝ) / 2 ^ P, ((g n P x y).2 : ℝ) / 2 ^ P⟩ : ℂ) -
      cwVal n P x * cwVal n P y).im =
      (((a * d + b * c) / 2 ^ P : ℤ) : ℝ) / 2 ^ P - ((a * d + b * c : ℤ) : ℝ) / 2 ^ P / 2 ^ P := by
    simp only [Complex.sub_im, Complex.mul_im, cwVal, g, gInt]
    push_cast
    ring
  rw [e1, e2]
  calc _ ≤ 1 / 2 ^ P + 1 / 2 ^ P := add_le_add hre him
    _ = 2 / 2 ^ P := by ring

/-- The static bounds: components at most `2^(n-1)` in absolute value. -/
def bnd (n : ℕ) : ℕ → ℕ := fun _ => 2 ^ (n - 1)

theorem pow_facts (n : ℕ) (hn : 1 ≤ n) :
    2 ^ (n - 1) < 2 ^ (2 * n + 2 - 1) ∧
      2 ^ (n - 1) * 2 ^ (n - 1) < 2 ^ (2 * n + 2 - 1) ∧
      2 ^ (n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) * 2 ^ (n - 1) < 2 ^ (2 * n + 2 - 1) ∧
      2 ^ (n - 1) + (2 ^ (n - 1) * 2 ^ (n - 1) + 2 ^ (n - 1) * 2 ^ (n - 1)) < 2 ^ (2 * n + 2 - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have e : 2 * (k + 1) + 2 - 1 = (k + k) + 3 := by omega
  rw [Nat.add_sub_cancel, e, pow_add, pow_add]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h2 := Nat.mul_le_mul h1 h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- The bounds after the first expression: variable `6` is a `2n + 2`-bit value. -/
def bnd' (n : ℕ) : ℕ → ℕ := fun u => if u = 6 then 2 ^ (2 * n + 2 - 1) else 2 ^ (n - 1)

theorem lets_in (n : ℕ) (v : ℕ → ℤ) (hv : ∀ u < 6, |v u| ≤ (2 ^ (n - 1) : ℕ))
    (e₁ e₂ : WExp) (h₁ : e₁.VarsLt 6) (h₂ : e₂.VarsLt 7)
    (m₁ : e₁.MagOK (bnd n) (2 * n + 2)) (m₂ : e₂.MagOK (bnd' n) (2 * n + 2))
    (hm : e₁.mag (bnd n) ≤ 2 ^ (2 * n + 2 - 1)) :
    LetsIn (2 * n + 2) [e₁, e₂] v 6 := by
  have hB : ∀ u < 6, |v u| ≤ (bnd n u : ℕ) := hv
  have hB7 : ∀ u < 7, |Function.update v 6 (e₁.eval v) u| ≤ (bnd' n u : ℕ) := by
    intro u hu
    by_cases h6 : u = 6
    · subst h6
      rw [Function.update_self]
      refine (abs_eval_le hB h₁).trans ?_
      have : bnd' n 6 = 2 ^ (2 * n + 2 - 1) := ite_eq_left rfl
      rw [this]
      exact_mod_cast hm
    · rw [Function.update_of_ne h6]
      have : bnd' n u = 2 ^ (n - 1) := ite_eq_right h6
      rw [this]
      exact hv u (by omega)
  exact ⟨allIn_of_magOK hB h₁ m₁, allIn_of_magOK hB7 h₂ m₂, trivial⟩

/-- **The first pass is in range** at word size `2n + 2`: for input words of `n ≥ 1` bits (two's
complement, so at most `2^(n-1)` in absolute value) every subexpression value fits. -/
theorem fwd_in (n P : ℕ) (hn : 1 ≤ n) (v : ℕ → ℤ) (hv : ∀ u < 6, |v u| ≤ (2 ^ (n - 1) : ℕ)) :
    LetsIn (2 * n + 2) (fwdProg P) v 6 := by
  obtain ⟨h2, hA, hA2, hA3⟩ := pow_facts n hn
  exact lets_in n v hv _ _ (by simp [reE, VarsLt]) (by simp [imE, VarsLt])
    ⟨h2, ⟨⟨h2, h2, hA⟩, ⟨h2, h2, hA⟩, hA2⟩, hA3⟩ ⟨h2, ⟨⟨h2, h2, hA⟩, ⟨h2, h2, hA⟩, hA2⟩, hA3⟩ hA3.le

/-- **The second pass is in range** at word size `2n + 2`. -/
theorem bwd_in (n P : ℕ) (hn : 1 ≤ n) (v : ℕ → ℤ) (hv : ∀ u < 6, |v u| ≤ (2 ^ (n - 1) : ℕ)) :
    LetsIn (2 * n + 2) (bwdProg P) v 6 := by
  obtain ⟨h2, hA, hA2, hA3⟩ := pow_facts n hn
  exact lets_in n v hv _ _ (by simp [reE, VarsLt]) (by simp [imE, VarsLt])
    ⟨h2, ⟨⟨h2, h2, hA⟩, ⟨h2, h2, hA⟩, hA2⟩, hA3⟩ ⟨h2, ⟨⟨h2, h2, hA⟩, ⟨h2, h2, hA⟩, hA2⟩, hA3⟩ hA3.le

theorem size_fwd (P : ℕ) : letsSize (fwdProg P) = 10 := by
  simp [letsSize, fwdProg, reE, imE, size]

theorem size_bwd (P : ℕ) : letsSize (bwdProg P) = 10 := by
  simp [letsSize, bwdProg, reE, imE, size]

/-- **The size of the multiplier**: the straight-line circuit of each pass has at most
`2 + 240 (n + 1)²` gates, for every `P`. -/
theorem fwd_gates (n P : ℕ) :
    (wcirc (2 * n + 2) 6 (letsProg 6 (fwdProg P))).length ≤ 2 + 240 * (n + 1) ^ 2 := by
  have h := length_letsCirc_le (2 * n + 2) 6 (fwdProg P)
  rw [size_fwd] at h
  calc _ ≤ 2 + 6 * (2 * n + 2) ^ 2 * 10 := h
    _ = 2 + 240 * (n + 1) ^ 2 := by ring

theorem bwd_gates (n P : ℕ) :
    (wcirc (2 * n + 2) 6 (letsProg 6 (bwdProg P))).length ≤ 2 + 240 * (n + 1) ^ 2 := by
  have h := length_letsCirc_le (2 * n + 2) 6 (bwdProg P)
  rw [size_bwd] at h
  calc _ ≤ 2 + 6 * (2 * n + 2) ^ 2 * 10 := h
    _ = 2 + 240 * (n + 1) ^ 2 := by ring

/-- **The compiled first pass is correct** (reduction to the package lemma `letCirc_spec`): on the
sign-extended input words the straight-line circuit is well formed and the words of variables `6`
and `7` hold `acc + g` (as integers, before reduction modulo `2^n`). -/
theorem fwd_circ (n P : ℕ) (hn : 1 ≤ n) (v : ℕ → ℤ) (hv : ∀ u < 6, |v u| ≤ (2 ^ (n - 1) : ℕ)) :
    WF (6 * (2 * n + 2)) (wcirc (2 * n + 2) 6 (letsProg 6 (fwdProg P))) ∧
      Holds (run (inBits (2 * n + 2) 6 v) (6 * (2 * n + 2))
          (wcirc (2 * n + 2) 6 (letsProg 6 (fwdProg P))))
        (wout (2 * n + 2) 6 (letsProg 6 (fwdProg P)) (letsReg 6 (fwdProg P) 6)) (2 * n + 2)
        (v 4 + (gInt P (v 0) (v 1) (v 2) (v 3)).1) ∧
      Holds (run (inBits (2 * n + 2) 6 v) (6 * (2 * n + 2))
          (wcirc (2 * n + 2) 6 (letsProg 6 (fwdProg P))))
        (wout (2 * n + 2) 6 (letsProg 6 (fwdProg P)) (letsReg 6 (fwdProg P) 7)) (2 * n + 2)
        (v 5 + (gInt P (v 0) (v 1) (v 2) (v 3)).2) := by
  obtain ⟨h2, -⟩ := pow_facts n hn
  have hin : ∀ i < 6, InRange (2 * n + 2) (v i) := fun i hi => inRange_of_abs (hv i hi) h2
  obtain ⟨hwf, hval, -⟩ := letCirc_spec (W := 2 * n + 2) (by omega) (fwd_ok P) v hin
    (fwd_in n P hn v hv)
  obtain ⟨e6, e7⟩ := fwd_eval P v
  refine ⟨hwf, ?_, ?_⟩
  · have := hval 6 (by simp [fwdProg]); rwa [e6] at this
  · have := hval 7 (by simp [fwdProg]); rwa [e7] at this

end MulAddProof

end Sec6

end LinearQuerySynthesis
