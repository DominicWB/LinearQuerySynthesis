/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.RowCost
import LinearQuerySynthesis.Exec.FeedbackStep

/-!
# The bit cost of the rounded child matrix

Counted versions of the phase table (`halfAngle`, `rootQ`, `qpow`, `phaseQ`), of the rounded
Neumann iteration and feedback update (`neuIter`, `feedbackQ`), and of the rounded child matrix
`childQ` of one reduction step, with their values (`*_val`, equal to the executable definitions)
and their bit costs in the cost model of `Exec.RowCost` (`*_cost`).

The cost of the child matrix (`childQC_cost`) is `O(t d³)` operations on numbers of
`O(e + t + K + log d)` bits, for a supplied matrix with denominators `2^e` within `1/16` of a
unitary whose row permutation makes the exact block contract. The magnitudes of the iterates come
from the error analysis of `FeedbackStep` (the iterates stay within `7` of zero), and those of the
phase table from the analysis of `qpow` in `Phase` (within `1/8` of the unit circle).

The frequency vectors and the pairing on the grid (`pairing (freqVec P j) z`, natural-number
arithmetic modulo `P` and `2^K`) are counted by `gridCost` (successive products for the powers
`(j+1)^{l+1}`, the reductions, and the products and sums of the pairing), with the cost `cN` of
natural-number operations; `gridCost_le` bounds it by `cGrid`.
-/

namespace LinearQuerySynthesis

namespace Exec

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

open Matrix

/-! ### Scalar costs and size helpers -/

/-- The cost of rounding a rational to `b` fractional bits. -/
def cRndQ (b : ℕ) (x : ℚ) : ℕ := 16 * (szQ x + b + 1) ^ 2

/-- The cost of the scaled integer square root `qsqrt b x`: the floor of `x 4^b`, Newton's
iteration for `Nat.sqrt` (at most one step per bit, one division each), and the scaling. -/
def cSqrt (b : ℕ) (x : ℚ) : ℕ := 16 * (szQ x + 2 * b + 2) ^ 3

/-- The bound of the cost of one diagonal entry of the phase table (`gridCost_le`). -/
def cGrid (L K P s : ℕ) : ℕ := 16 * (L + 1) ^ 3 * ((L + 1) * s.size + P.size + K + 2) ^ 2

/-- The cost of one operation on two natural numbers (sum, difference, product, quotient,
remainder, comparison). -/
def cN (a b : ℕ) : ℕ := 4 * (a.size + b.size + 1) ^ 2

theorem cN_mono {a a' b b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : cN a b ≤ cN a' b' := by
  unfold cN
  have h1 := Nat.size_le_size ha
  have h2 := Nat.size_le_size hb
  gcongr

theorem cN_comm (a b : ℕ) : cN a b = cN b a := by unfold cN; ring

/-- **The counted cost of the diagonal entry `j` of the phase table**: the frequency vector
`((j+1)^{l+1} mod P)_l` by successive products and reductions (the powers as natural numbers),
its entries modulo `2^K`, and the pairing `w · z = w₀ z₀ + ∑_l w_l z_l` modulo `2^K`. -/
def gridCost (L K P j : ℕ) : ℕ :=
  (∑ l : Fin L, (cN ((j + 1) ^ (l : ℕ)) (j + 1) + cN ((j + 1) ^ ((l : ℕ) + 1)) P +
    cN ((j + 1) ^ ((l : ℕ) + 1) % P) (2 ^ K) + 2 * cN (2 ^ K) (2 ^ K))) + cN (2 ^ K) (2 ^ K)

theorem size_pow_le_mul (a l : ℕ) : (a ^ l).size ≤ l * a.size + 1 := by
  refine Nat.size_le.2 ?_
  have h1 : a ^ l ≤ (2 ^ a.size) ^ l := Nat.pow_le_pow_left (Nat.lt_size_self a).le l
  rw [← pow_mul] at h1
  calc a ^ l ≤ 2 ^ (a.size * l) := h1
    _ < 2 ^ (l * a.size + 1) := Nat.pow_lt_pow_right (by norm_num) (by rw [Nat.mul_comm]; omega)

/-- **The counted cost of a diagonal entry is at most `cGrid`.** -/
theorem gridCost_le (L K P : ℕ) {j s : ℕ} (hj : j < s) : gridCost L K P j ≤ cGrid L K P s := by
  set Y := (L + 1) * s.size + P.size + K + 2 with hY
  have hjs : (j + 1).size ≤ s.size := Nat.size_le_size (by omega)
  have hK2 : (2 ^ K).size = K + 1 := Nat.size_pow
  have hY16 : ∀ a b : ℕ, a.size + b.size + 1 ≤ 2 * Y → cN a b ≤ 16 * Y ^ 2 := fun a b h => by
    unfold cN
    calc 4 * (a.size + b.size + 1) ^ 2 ≤ 4 * (2 * Y) ^ 2 := by gcongr
      _ = 16 * Y ^ 2 := by ring
  have hterm : ∀ l : Fin L, cN ((j + 1) ^ (l : ℕ)) (j + 1) + cN ((j + 1) ^ ((l : ℕ) + 1)) P +
      cN ((j + 1) ^ ((l : ℕ) + 1) % P) (2 ^ K) + 2 * cN (2 ^ K) (2 ^ K) ≤ 5 * (16 * Y ^ 2) := by
    intro l
    have hl := l.2
    have p1 := size_pow_le_mul (j + 1) (l : ℕ)
    have p2 := size_pow_le_mul (j + 1) ((l : ℕ) + 1)
    have q1 : (l : ℕ) * (j + 1).size ≤ L * s.size := Nat.mul_le_mul (by omega) hjs
    have q2 : ((l : ℕ) + 1) * (j + 1).size ≤ L * s.size := Nat.mul_le_mul (by omega) hjs
    have e1 : (L + 1) * s.size = L * s.size + s.size := by ring
    have hm : ((j + 1) ^ ((l : ℕ) + 1) % P).size ≤ ((j + 1) ^ ((l : ℕ) + 1)).size :=
      Nat.size_le_size (Nat.mod_le _ _)
    have c1 := hY16 ((j + 1) ^ (l : ℕ)) (j + 1) (by omega)
    have c2 := hY16 ((j + 1) ^ ((l : ℕ) + 1)) P (by omega)
    have c3 := hY16 ((j + 1) ^ ((l : ℕ) + 1) % P) (2 ^ K) (by omega)
    have c4 := hY16 (2 ^ K) (2 ^ K) (by omega)
    omega
  have hs := finset_sum_le _ _ hterm
  simp only [Fintype.card_fin] at hs
  have c4 := hY16 (2 ^ K) (2 ^ K) (by omega)
  have hL : 5 * L + 1 ≤ (L + 1) ^ 3 := by
    have e : (L + 1) ^ 3 = L ^ 3 + 3 * L ^ 2 + 3 * L + 1 := by ring
    have h2 : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
    omega
  unfold gridCost cGrid
  rw [← hY]
  calc (∑ l : Fin L, (cN ((j + 1) ^ (l : ℕ)) (j + 1) + cN ((j + 1) ^ ((l : ℕ) + 1)) P +
        cN ((j + 1) ^ ((l : ℕ) + 1) % P) (2 ^ K) + 2 * cN (2 ^ K) (2 ^ K))) + cN (2 ^ K) (2 ^ K)
      ≤ L * (5 * (16 * Y ^ 2)) + 16 * Y ^ 2 := by omega
    _ = (5 * L + 1) * (16 * Y ^ 2) := by ring
    _ ≤ (L + 1) ^ 3 * (16 * Y ^ 2) := Nat.mul_le_mul_right _ hL
    _ = 16 * (L + 1) ^ 3 * Y ^ 2 := by ring

theorem size_two_pow (e : ℕ) : (2 ^ e).size = e + 1 := Nat.size_pow

theorem Zof_two_pow_le (a e : ℕ) : Zof a (2 ^ e) ≤ 2 * (a.size + 2 * e + 2) := by
  unfold Zof
  have h1 := size_mul_le a (2 ^ e)
  rw [size_two_pow] at h1 ⊢
  omega

theorem cU_mono {Z Z' b : ℕ} (h : Z ≤ Z') : cU Z b ≤ cU Z' b := by
  unfold cU
  have : 6 * Z + b + 8 ≤ 6 * Z' + b + 8 := by omega
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)

theorem sq_le_cube {x y c : ℕ} (h : x ≤ y) (hc : c ≤ 16) (hy : 1 ≤ y) : c * x ^ 2 ≤ 16 * y ^ 3 := by
  have h1 : x ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left h 2
  have h2 : y ^ 2 ≤ y ^ 3 := Nat.pow_le_pow_right hy (by norm_num)
  calc c * x ^ 2 ≤ 16 * x ^ 2 := Nat.mul_le_mul_right _ hc
    _ ≤ 16 * y ^ 3 := Nat.mul_le_mul_left _ (h1.trans h2)

theorem szQ_one : szQ 1 = 2 := rfl

theorem szQ_two : szQ 2 = 3 := rfl

theorem szQ_zero : szQ 0 = 1 := rfl

theorem szQ_two_mul (c : ℚ) : szQ (2 * c) ≤ 4 * szQ c + 1 := by
  have e : 2 * c = c + c := by ring
  rw [e]
  have h := szQ_add_le c c
  omega

theorem szQ_le_of_bd {q : ℚ} {b : ℕ} (hd : q.den ∣ 2 ^ b) (hq : |(q : ℝ)| ≤ 2) :
    szQ q ≤ 2 * b + 4 := by
  have h := szQ_le (M := 2) hd (by positivity) (by exact_mod_cast hq)
  have h1 := size_mul_le 2 (2 ^ b)
  have h3 : (2 ^ b).size = b + 1 := size_two_pow b
  have h2 : (2 : ℕ).size = 2 := by simpa using size_two_pow 1
  omega

/-! ### The half-angle chain and the roots of unity -/

section Roots

theorem den_qsqrt_dvd (b : ℕ) (x : ℚ) : (qsqrt b x).den ∣ 2 ^ b := by
  unfold qsqrt
  have := den_intDiv_dvd ((Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ) : ℤ) (2 ^ b)
  push_cast at this
  exact this

/-- The counted half-angle chain. -/
def halfAngleC (b : ℕ) : ℕ → Cnt (ℚ × ℚ)
  | 0 => ⟨(0, 1), 0⟩
  | n + 1 =>
    let p := halfAngleC b n
    let x := (1 + p.val.1) / 2
    let c := qsqrt b x
    let q := p.val.2 / (2 * c)
    ⟨(c, rndQ b q), p.cost + cQ 1 p.val.1 + cQ (1 + p.val.1) 2 + cSqrt b x + cQ 2 c +
      cQ p.val.2 (2 * c) + cRndQ b q⟩

theorem halfAngleC_val (b : ℕ) : ∀ n, (halfAngleC b n).val = halfAngle b n
  | 0 => rfl
  | n + 1 => by
    simp only [halfAngleC, halfAngle, halfAngleC_val b n]

/-- The entries of the half-angle chain: denominators `2^b`, absolute values at most `2`. -/
theorem halfAngle_bd {b : ℕ} (hb : 7 ≤ b) (n : ℕ) :
    ((halfAngle b n).1.den ∣ 2 ^ b ∧ |((halfAngle b n).1 : ℝ)| ≤ 2) ∧
    ((halfAngle b n).2.den ∣ 2 ^ b ∧ |((halfAngle b n).2 : ℝ)| ≤ 2) := by
  rcases n with _ | n
  · simp [halfAngle]
  · have h := halfAngle_err hb (n + 1)
    have hε : (1 / 2 : ℝ) ^ b ≤ 1 / 128 := by
      calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
        _ = 1 / 128 := by norm_num
    have hc := Real.abs_cos_le_one (thetaN (n + 1))
    have hs := Real.abs_sin_le_one (thetaN (n + 1))
    have h1 := abs_sub_abs_le_abs_sub ((halfAngle b (n + 1)).1 : ℝ) (Real.cos (thetaN (n + 1)))
    have h2 := abs_sub_abs_le_abs_sub ((halfAngle b (n + 1)).2 : ℝ) (Real.sin (thetaN (n + 1)))
    refine ⟨⟨?_, by linarith [h.1]⟩, ⟨?_, by linarith [h.2]⟩⟩
    · simp only [halfAngle]; exact den_qsqrt_dvd b _
    · simp only [halfAngle]; exact den_rndQ_dvd b _

/-- The cost of one step of the half-angle chain. -/
def cHA (b : ℕ) : ℕ := 112 * (11 * b + 22) ^ 3

/-- **The cost of the half-angle chain**: `n` steps of at most `cHA b`. -/
theorem halfAngleC_cost {b : ℕ} (hb : 7 ≤ b) : ∀ n, (halfAngleC b n).cost ≤ n * cHA b
  | 0 => by simp [halfAngleC]
  | n + 1 => by
    have ih := halfAngleC_cost hb n
    obtain ⟨⟨hd1, hm1⟩, ⟨hd2, hm2⟩⟩ := halfAngle_bd hb n
    obtain ⟨⟨hd1', hm1'⟩, -⟩ := halfAngle_bd hb (n + 1)
    have hv := halfAngleC_val b n
    set p := halfAngleC b n with hp
    have s1 : szQ p.val.1 ≤ 2 * b + 4 := by rw [hv]; exact szQ_le_of_bd hd1 hm1
    have s2 : szQ p.val.2 ≤ 2 * b + 4 := by rw [hv]; exact szQ_le_of_bd hd2 hm2
    have hcq : qsqrt b ((1 + p.val.1) / 2) = (halfAngle b (n + 1)).1 := by
      rw [hv]; rfl
    have s3 : szQ (qsqrt b ((1 + p.val.1) / 2)) ≤ 2 * b + 4 := by
      rw [hcq]; exact szQ_le_of_bd hd1' hm1'
    have s4 : szQ (1 + p.val.1) ≤ 4 * b + 13 := by
      have := szQ_add_le 1 p.val.1; rw [szQ_one] at this; omega
    have s5 : szQ ((1 + p.val.1) / 2) ≤ 4 * b + 16 := by
      have := szQ_div_le (1 + p.val.1) 2; rw [szQ_two] at this; omega
    have s6 : szQ (2 * qsqrt b ((1 + p.val.1) / 2)) ≤ 8 * b + 17 := by
      have := szQ_two_mul (qsqrt b ((1 + p.val.1) / 2)); omega
    have s7 : szQ (p.val.2 / (2 * qsqrt b ((1 + p.val.1) / 2))) ≤ 10 * b + 21 := by
      have := szQ_div_le p.val.2 (2 * qsqrt b ((1 + p.val.1) / 2)); omega
    have hy : 1 ≤ 11 * b + 22 := by omega
    have c1 : cQ 1 p.val.1 ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; rw [szQ_one]; exact sq_le_cube (by omega) (by norm_num) hy
    have c2 : cQ (1 + p.val.1) 2 ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; rw [szQ_two]; exact sq_le_cube (by omega) (by norm_num) hy
    have c3 : cSqrt b ((1 + p.val.1) / 2) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cSqrt; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have c4 : cQ 2 (qsqrt b ((1 + p.val.1) / 2)) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; rw [szQ_two]; exact sq_le_cube (by omega) (by norm_num) hy
    have c5 : cQ p.val.2 (2 * qsqrt b ((1 + p.val.1) / 2)) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cQ; exact sq_le_cube (by omega) (by norm_num) hy
    have c6 : cRndQ b (p.val.2 / (2 * qsqrt b ((1 + p.val.1) / 2))) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold cRndQ; exact sq_le_cube (by omega) (by norm_num) hy
    show p.cost + cQ 1 p.val.1 + cQ (1 + p.val.1) 2 + cSqrt b ((1 + p.val.1) / 2) +
      cQ 2 (qsqrt b ((1 + p.val.1) / 2)) + cQ p.val.2 (2 * qsqrt b ((1 + p.val.1) / 2)) +
      cRndQ b (p.val.2 / (2 * qsqrt b ((1 + p.val.1) / 2))) ≤ (n + 1) * cHA b
    have e : (n + 1) * cHA b = n * cHA b + cHA b := Nat.add_one_mul _ _
    unfold cHA at ih e ⊢
    omega

/-- The counted root of unity `exp(2πi/2^K)`. -/
def rootQC (b K : ℕ) : Cnt QC :=
  if K = 0 then ⟨1, 0⟩ else if K = 1 then ⟨-1, 0⟩ else
    let p := halfAngleC b (K - 2)
    ⟨⟨p.val.1, p.val.2⟩, p.cost⟩

theorem rootQC_val (b K : ℕ) : (rootQC b K).val = rootQ b K := by
  unfold rootQC rootQ
  split_ifs <;> simp [halfAngleC_val]

theorem rootQC_cost {b : ℕ} (hb : 7 ≤ b) (K : ℕ) : (rootQC b K).cost ≤ K * cHA b := by
  unfold rootQC
  split_ifs
  · simp
  · simp
  · exact (halfAngleC_cost hb _).trans (Nat.mul_le_mul_right _ (by omega))

/-- The root of unity: denominators `2^b`, norm at most `2`. -/
theorem rootQ_bd {b : ℕ} (hb : 7 ≤ b) (K : ℕ) : Bd (2 ^ b) 2 (rootQ b K) := by
  refine ⟨?_, ?_⟩
  · unfold rootQ
    split_ifs
    · exact DenC.one _
    · exact ⟨by simp, by simp⟩
    · obtain ⟨⟨h1, -⟩, ⟨h2, -⟩⟩ := halfAngle_bd hb (K - 2)
      exact ⟨h1, h2⟩
  · have h := rootQ_err hb K
    have hζ : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ = 1 := by
      rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I
        by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hε : (1 / 2 : ℝ) ^ b ≤ 1 / 128 := by
      calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 7 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
        _ = 1 / 128 := by norm_num
    have := norm_sub_norm_le (QC.toC (rootQ b K)) (Complex.exp (2 * Real.pi * Complex.I / 2 ^ K))
    linarith

end Roots

/-! ### Powers by squaring and the phase table -/

section Powers

/-- The counted power `w^c` by squaring, rounded to `b` bits after each step. -/
def qpowC (b : ℕ) (w : QC) (c : ℕ) : Cnt QC :=
  if _h : c = 0 then ⟨1, 0⟩ else
    let h := qpowC b w (c / 2)
    let h2 := h.val * h.val
    let f := if c % 2 = 1 then w else 1
    ⟨rndC b (h2 * f), h.cost + cMul h.val h.val + cMul h2 f + cRnd b (h2 * f) + cIdx c⟩
termination_by c
decreasing_by omega

theorem qpowC_val (b : ℕ) (w : QC) (c : ℕ) : (qpowC b w c).val = qpow b w c := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases h : c = 0
    · subst h; rw [qpowC, qpow, dite_eq_left rfl, dite_eq_left rfl]
    · have e1 : (qpowC b w c).val = rndC b ((qpowC b w (c / 2)).val * (qpowC b w (c / 2)).val *
          (if c % 2 = 1 then w else 1)) := by
        rw [qpowC, dite_eq_right h]
      rw [e1, ih (c / 2) (by omega), qpow_eq b w h]

theorem qpow_den (b : ℕ) (w : QC) (c : ℕ) : DenC (2 ^ b) (qpow b w c) := by
  by_cases h : c = 0
  · subst h; rw [qpow, dite_eq_left rfl]; exact DenC.one _
  · rw [qpow_eq b w h]; exact DenC.rnd b _

/-- **The cost of a power by squaring**: one step per bit of the exponent, each two products, a
rounding and a parity test, when all powers stay within `9/8`. -/
theorem qpowC_cost {b : ℕ} {w : QC} (hw : Bd (2 ^ b) 2 w) {m : ℕ}
    (hq : ∀ c < 2 ^ m, ‖QC.toC (qpow b w c)‖ ≤ 9 / 8) :
    ∀ j ≤ m, ∀ c < 2 ^ j, (qpowC b w c).cost ≤
      j * (3 * cU (Zof 3 (2 ^ (3 * b))) b + cIdx (2 ^ m)) := by
  intro j
  induction j with
  | zero =>
    intro _ c hc
    have : c = 0 := by simpa using hc
    subst this
    rw [qpowC]; simp
  | succ j ih =>
    intro hj c hc
    by_cases h0 : c = 0
    · subst h0; rw [qpowC]; simp
    have hc2 : c / 2 < 2 ^ j := by
      rw [pow_succ] at hc; omega
    have ih' := ih (by omega) (c / 2) hc2
    have hcm : c / 2 < 2 ^ m :=
      lt_of_lt_of_le hc2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    set h := qpowC b w (c / 2) with hh
    have hv : h.val = qpow b w (c / 2) := qpowC_val b w (c / 2)
    have hbd : Bd (2 ^ b) (9 / 8) h.val := ⟨by rw [hv]; exact qpow_den b w _,
      by rw [hv]; exact hq _ hcm⟩
    have hf : Bd (2 ^ b) 2 (if c % 2 = 1 then w else 1) := by
      split_ifs
      · exact hw
      · exact ⟨DenC.one _, by rw [QC.toC_one, norm_one]; norm_num⟩
    have hh2 := hbd.mul hbd
    have hr := hh2.mul hf
    have hD3 : (2 : ℕ) ^ b * 2 ^ b * 2 ^ b = 2 ^ (3 * b) := by ring
    have hDm : 0 < 2 ^ (3 * b) := by positivity
    have d1 : (2 : ℕ) ^ b ∣ 2 ^ (3 * b) := Nat.pow_dvd_pow 2 (by omega)
    have d2 : (2 : ℕ) ^ b * 2 ^ b ∣ 2 ^ (3 * b) := by
      rw [← pow_add]; exact Nat.pow_dvd_pow 2 (by omega)
    have d3 : (2 : ℕ) ^ b * 2 ^ b * 2 ^ b ∣ 2 ^ (3 * b) := by rw [hD3]
    have z1 := hbd.sz d1 hDm (show (9 / 8 : ℝ) ≤ ((3 : ℕ) : ℝ) by norm_num)
    have z2 := hh2.sz d2 hDm (show (9 / 8 : ℝ) * (9 / 8) ≤ ((3 : ℕ) : ℝ) by norm_num)
    have z3 := hf.sz d1 hDm (show (2 : ℝ) ≤ ((3 : ℕ) : ℝ) by norm_num)
    have z4 := hr.sz d3 hDm (show (9 / 8 : ℝ) * (9 / 8) * 2 ≤ ((3 : ℕ) : ℝ) by norm_num)
    have k1 := cMul_le (b := b) z1 z1
    have k2 := cMul_le (b := b) z2 z3
    have k3 := cRnd_le (b := b) z4
    have k4 : cIdx c ≤ cIdx (2 ^ m) := by
      unfold cIdx
      have hcm' : c < 2 ^ m := lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) hj)
      have := Nat.size_le_size (show c ≤ 2 ^ m by omega)
      omega
    rw [qpowC, dite_eq_right h0]
    show h.cost + cMul h.val h.val + cMul (h.val * h.val) (if c % 2 = 1 then w else 1) +
      cRnd b (h.val * h.val * (if c % 2 = 1 then w else 1)) + cIdx c ≤ _
    have e : (j + 1) * (3 * cU (Zof 3 (2 ^ (3 * b))) b + cIdx (2 ^ m)) =
        j * (3 * cU (Zof 3 (2 ^ (3 * b))) b + cIdx (2 ^ m)) +
          (3 * cU (Zof 3 (2 ^ (3 * b))) b + cIdx (2 ^ m)) := Nat.add_one_mul _ _
    rw [e]
    omega

variable {L : ℕ} {s : ℕ}

/-- The counted phase table: the root once, then one power per diagonal entry. -/
def phaseQC (b K P : ℕ) (z : Grid (2 ^ K) L) : Cnt (QArr s s) :=
  let r := rootQC b K
  ⟨QArr.ofMat (diagonal fun j =>
      (qpowC b r.val (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val).val),
    r.cost + ∑ j : Fin s,
      ((qpowC b r.val (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val).cost + gridCost L K P j)⟩

theorem phaseQC_val (b K P : ℕ) (z : Grid (2 ^ K) L) :
    (phaseQC (s := s) b K P z).val = phaseQ b K P z := by
  simp only [phaseQC, phaseQ, qpowC_val, rootQC_val]

/-- The powers of the computed root of unity stay within `1/8` of the unit circle. -/
theorem qpow_rootQ_norm {b K : ℕ} (hb : 9 ≤ b) (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) ≤ 1 / 8) :
    ∀ c < 2 ^ K, ‖QC.toC (qpow b (rootQ b K) c)‖ ≤ 9 / 8 := by
  have hζ : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hε : 28 * (1 / 2 : ℝ) ^ b ≤ 1 / 16 := by
    have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    have e : (1 / 2 : ℝ) ^ 9 = 1 / 512 := by norm_num
    linarith
  have hm : (4 : ℝ) ^ K * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) ≤ 1 / 8 := by
    have : 28 * (1 / 2 : ℝ) ^ b + 2 * (1 / 2) ^ b = 30 * (1 / 2) ^ b := by ring
    rw [this]; exact hK
  have h := qpow_err b hζ (rootQ_err (by omega) K) hε K hm
  intro c hc
  have h1 := h c hc
  have h4 : (0 : ℝ) ≤ 28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b := by positivity
  have h2 : ((4 : ℝ) ^ K - 1) * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) ≤ 1 / 8 := by
    have : ((4 : ℝ) ^ K - 1) * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) ≤
        (4 : ℝ) ^ K * (28 * (1 / 2) ^ b + 2 * (1 / 2) ^ b) := by nlinarith
    linarith
  have h3 := norm_sub_norm_le (QC.toC (qpow b (rootQ b K) c))
    (Complex.exp (2 * Real.pi * Complex.I / 2 ^ K) ^ c)
  rw [norm_pow, hζ, one_pow] at h3
  linarith

/-- The entries of the phase table: denominators `2^b`, norms at most `9/8`. -/
theorem phaseQ_entry_bd {b K : ℕ} (hb : 9 ≤ b) (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) ≤ 1 / 8)
    (P : ℕ) (z : Grid (2 ^ K) L) (i j : Fin s) : Bd (2 ^ b) (9 / 8) ((phaseQ b K P z).get i j) := by
  simp only [phaseQ, QArr.get_ofMat]
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq]
    exact ⟨qpow_den b _ _, qpow_rootQ_norm hb hK _ (ZMod.val_lt _)⟩
  · rw [diagonal_apply_ne _ h]
    exact ⟨DenC.zero _, by rw [QC.toC_zero, norm_zero]; norm_num⟩

/-- The cost of one power of the phase table. -/
def cPow (b K : ℕ) : ℕ := K * (3 * cU (Zof 3 (2 ^ (3 * b))) b + cIdx (2 ^ K))

/-- **The cost of the phase table**: the root, then `s` powers and grid charges. -/
theorem phaseQC_cost {b K : ℕ} (hb : 9 ≤ b) (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) ≤ 1 / 8)
    (P : ℕ) (z : Grid (2 ^ K) L) :
    (phaseQC (s := s) b K P z).cost ≤ K * cHA b + s * (cPow b K + cGrid L K P s) := by
  simp only [phaseQC]
  have h1 := rootQC_cost (show 7 ≤ b by omega) K
  have hw : Bd (2 ^ b) 2 (rootQC b K).val := by rw [rootQC_val]; exact rootQ_bd (by omega) K
  have hq : ∀ c < 2 ^ K, ‖QC.toC (qpow b (rootQC b K).val c)‖ ≤ 9 / 8 := by
    rw [rootQC_val]; exact qpow_rootQ_norm hb hK
  have h2 := finset_sum_le (fun j : Fin s =>
      (qpowC b (rootQC b K).val (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val).cost +
        gridCost L K P j) (cPow b K + cGrid L K P s) fun j => by
    have := qpowC_cost hw hq K le_rfl (pairing (freqVec (M := 2 ^ K) (L := L) P j) z).val
      (ZMod.val_lt _)
    have hg := gridCost_le L K P j.2
    unfold cPow
    omega
  simp only [Fintype.card_fin] at h2
  omega

end Powers

/-! ### Counted rectangular matrix operations -/

section Rect

variable {m n l : ℕ}

/-- The counted product of rectangular matrices. -/
def mulRC (A : Matrix (Fin m) (Fin n) QC) (B : Matrix (Fin n) (Fin l) QC) :
    Cnt (Matrix (Fin m) (Fin l) QC) :=
  ⟨fun i j => (dotC (fun k => A i k) (fun k => B k j)).val,
    ∑ i, ∑ j, (dotC (fun k => A i k) (fun k => B k j)).cost⟩

/-- The counted entrywise sum of rectangular matrices. -/
def addRC (A B : Matrix (Fin m) (Fin n) QC) : Cnt (Matrix (Fin m) (Fin n) QC) :=
  ⟨A + B, ∑ i, ∑ j, cAdd (A i j) (B i j)⟩

/-- The counted entrywise rounding of a rectangular matrix. -/
def rndRC (b : ℕ) (A : Matrix (Fin m) (Fin n) QC) : Cnt (Matrix (Fin m) (Fin n) QC) :=
  ⟨rndM b A, ∑ i, ∑ j, cRnd b (A i j)⟩

theorem mulRC_val (A : Matrix (Fin m) (Fin n) QC) (B : Matrix (Fin n) (Fin l) QC) :
    (mulRC A B).val = A * B := by
  funext i j
  simp only [mulRC, dotC_val, Matrix.mul_apply]

theorem Bd.rectMul {Du Dv : ℕ} {Mu Mv : ℝ}
    {A : Matrix (Fin m) (Fin n) QC} {B : Matrix (Fin n) (Fin l) QC} (hA : ∀ i k, Bd Du Mu (A i k))
    (hB : ∀ k j, Bd Dv Mv (B k j)) (i : Fin m) (j : Fin l) :
    Bd (Du * Dv) (n * (Mu * Mv)) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_def]
    exact DenC.sum fun x hx => by
      obtain ⟨k, rfl⟩ := mem_map_finRange hx
      exact ((hA i k).mul (hB k j)).1
  · rw [QC.toC_sum]
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ (fun k => ‖QC.toC (A i k * B k j)‖) (Mu * Mv)
      fun k _ => ((hA i k).mul (hB k j)).2
    simpa [Finset.card_univ] using this

theorem mulRC_cost {Du Dv Dm Mm b : ℕ} (hDuv : Du * Dv ∣ Dm) (hDu : Du ∣ Dm) (hDv : Dv ∣ Dm)
    (hDm : 0 < Dm) {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hMu' : Mu ≤ Mm) (hMv' : Mv ≤ Mm)
    (hs : n * (Mu * Mv) ≤ Mm) {A : Matrix (Fin m) (Fin n) QC} {B : Matrix (Fin n) (Fin l) QC}
    (hA : ∀ i k, Bd Du Mu (A i k)) (hB : ∀ k j, Bd Dv Mv (B k j)) :
    (mulRC A B).cost ≤ 2 * m * l * n * cU (Zof Mm Dm) b := by
  simp only [mulRC]
  have h : ∀ i j, (dotC (fun k => A i k) (fun k => B k j)).cost ≤ 2 * n * cU (Zof Mm Dm) b :=
    fun i j => dotC_cost hDuv hDu hDv hDm hMu hMv hMu' hMv' hs (fun k => hA i k) (fun k => hB k j)
  have h2 := finset_sum_le (fun i => ∑ j, (dotC (fun k => A i k) (fun k => B k j)).cost)
    (l * (2 * n * cU (Zof Mm Dm) b)) fun i => by
      have := finset_sum_le _ _ (h i)
      simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem addRC_cost {Z b : ℕ} {A B : Matrix (Fin m) (Fin n) QC} (hA : ∀ i j, szC (A i j) ≤ Z)
    (hB : ∀ i j, szC (B i j) ≤ Z) : (addRC A B).cost ≤ m * n * cU Z b := by
  simp only [addRC]
  have h2 := finset_sum_le (fun i => ∑ j, cAdd (A i j) (B i j)) (n * cU Z b) fun i => by
    have := finset_sum_le _ _ fun j => cAdd_le (b := b) (hA i j) (hB i j)
    simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem rndRC_cost {Z b : ℕ} {A : Matrix (Fin m) (Fin n) QC} (hA : ∀ i j, szC (A i j) ≤ Z) :
    (rndRC b A).cost ≤ m * n * cU Z b := by
  simp only [rndRC]
  have h2 := finset_sum_le (fun i => ∑ j, cRnd b (A i j)) (n * cU Z b) fun i => by
    have := finset_sum_le _ _ fun j => cRnd_le (Z := Z) (b := b) (hA i j)
    simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem Bd.rnd (b : ℕ) {D : ℕ} {M : ℝ} {a : QC} (ha : Bd D M a) :
    Bd (2 ^ b) (M + 2 * (1 / 2) ^ b) (rndC b a) := by
  refine ⟨DenC.rnd b a, ?_⟩
  have := rndC_err b a
  have h2 := norm_sub_norm_le (QC.toC (rndC b a)) (QC.toC a)
  linarith [ha.2]

end Rect

/-! ### The counted Neumann iteration and feedback update -/

section Feedback

variable {k s : ℕ}

/-- The counted rounded Neumann iteration `H ← rnd(C + X H)`. -/
def neuIterC (b : ℕ) (C : QArr s k) (X : QArr s s) : ℕ → Cnt (QArr s k)
  | 0 => ⟨QArr.ofMat 0, 0⟩
  | n + 1 =>
    let H := neuIterC b C X n
    let P := mulRC X.get H.val.get
    let A := addRC C.get P.val
    let R := rndRC b A.val
    ⟨QArr.ofMat R.val, H.cost + P.cost + A.cost + R.cost⟩

theorem neuIterC_val (b : ℕ) (C : QArr s k) (X : QArr s s) :
    ∀ n, (neuIterC b C X n).val = neuIter b C X n
  | 0 => rfl
  | n + 1 => by
    simp only [neuIterC, neuIter, neuIterC_val b C X n, mulRC_val, addRC, rndRC]

/-- **The cost of the Neumann iteration**: `n` steps of `2 s² k + 2 s k` operations, when the
iterates stay within `7`. -/
theorem neuIterC_cost {b : ℕ} {C : QArr s k} {X : QArr s s} {DC DX Dm Mm : ℕ} {MC MX : ℝ}
    (hDm : 0 < Dm) (hDC : DC ∣ Dm) (hDX : DX ∣ Dm) (hDX2 : DX * 2 ^ b ∣ Dm) (h2b : 2 ^ b ∣ Dm)
    (hMC : 0 ≤ MC) (hMX : 0 ≤ MX)
    (hC : ∀ a c, Bd DC MC (C.get a c)) (hX : ∀ a c, Bd DX MX (X.get a c))
    (hM1 : MX ≤ Mm) (hM2 : (7 : ℝ) ≤ Mm) (hM4 : MC + s * (MX * 7) ≤ Mm) :
    ∀ n, (∀ j < n, ∀ a c, Bd (2 ^ b) 7 ((neuIter b C X j).get a c)) →
      (neuIterC b C X n).cost ≤ n * ((2 * s * k * s + 2 * s * k) * cU (Zof Mm Dm) b)
  | 0, _ => by simp [neuIterC]
  | n + 1, hH => by
    have ih := neuIterC_cost hDm hDC hDX hDX2 h2b hMC hMX hC hX hM1 hM2 hM4 n
      fun j hj => hH j (by omega)
    have hHn : ∀ a c, Bd (2 ^ b) 7 ((neuIterC b C X n).val.get a c) := by
      rw [neuIterC_val]; exact hH n (by omega)
    have hM3 : (s : ℝ) * (MX * 7) ≤ Mm := by linarith
    have hMC' : MC ≤ Mm := by
      have : (0 : ℝ) ≤ s * (MX * 7) := by positivity
      linarith
    have c1 := mulRC_cost (b := b) hDX2 hDX h2b hDm hMX (by norm_num) hM1 hM2 hM3 hX hHn
    have hP : ∀ a c, Bd (DX * 2 ^ b) (s * (MX * 7))
        ((mulRC X.get (neuIterC b C X n).val.get).val a c) := by
      intro a c; rw [mulRC_val]; exact Bd.rectMul hX hHn a c
    have z1 : ∀ a c, szC (C.get a c) ≤ Zof Mm Dm := fun a c => (hC a c).sz hDC hDm hMC'
    have z2 : ∀ a c, szC ((mulRC X.get (neuIterC b C X n).val.get).val a c) ≤ Zof Mm Dm :=
      fun a c => (hP a c).sz hDX2 hDm hM3
    have c2 := addRC_cost (b := b) z1 z2
    have z3 : ∀ a c, szC ((addRC C.get (mulRC X.get (neuIterC b C X n).val.get).val).val a c) ≤
        Zof Mm Dm := fun a c => by
      have h1 := ((hC a c).mono hDC le_rfl).add ((hP a c).mono hDX2 le_rfl)
      exact h1.sz dvd_rfl hDm hM4
    have c3 := rndRC_cost (b := b) z3
    show (neuIterC b C X n).cost + (mulRC X.get (neuIterC b C X n).val.get).cost +
      (addRC C.get (mulRC X.get (neuIterC b C X n).val.get).val).cost +
      (rndRC b (addRC C.get (mulRC X.get (neuIterC b C X n).val.get).val).val).cost ≤ _
    have e : (n + 1) * ((2 * s * k * s + 2 * s * k) * cU (Zof Mm Dm) b) =
        n * ((2 * s * k * s + 2 * s * k) * cU (Zof Mm Dm) b) +
          (2 * s * k * s * cU (Zof Mm Dm) b + s * k * cU (Zof Mm Dm) b +
            s * k * cU (Zof Mm Dm) b) := by ring
    rw [e]
    omega

/-- The counted feedback update `rnd(A + (B Z̃) H_n)`. -/
def feedbackQC (b n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (Zt : QArr s s) :
    Cnt (QArr k k) :=
  let Xm := mulRC W.toBlocks₂₂ Zt.get
  let H := neuIterC b (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat Xm.val) n
  let BZm := mulRC W.toBlocks₁₂ Zt.get
  let Pm := mulRC (QArr.ofMat BZm.val).get H.val.get
  let A := addRC W.toBlocks₁₁ Pm.val
  let R := rndRC b A.val
  ⟨QArr.ofMat R.val, Xm.cost + H.cost + BZm.cost + Pm.cost + A.cost + R.cost⟩

theorem feedbackQC_val (b n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) : (feedbackQC b n W Zt).val = feedbackQ b n W Zt := by
  simp only [feedbackQC, feedbackQ, mulRC_val, neuIterC_val, QArr.get_ofMat, addRC, rndRC]

/-- **The cost of the feedback update**: `4 (n + 2) d³` operations on numbers with denominators
dividing `D_W D_Z 2^b` and magnitudes at most `16 d²`, when the entries of `W` are within
`17/16`, those of `Z̃` within `9/8`, and the iterates within `7`. -/
theorem feedbackQC_cost {b n DW DZ : ℕ} {W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {Zt : QArr s s} (hd : 1 ≤ k + s) (hDW : 0 < DW) (hDZ : 0 < DZ)
    (hW : ∀ x y, Bd DW (17 / 16) (W x y)) (hZ : ∀ a c, Bd DZ (9 / 8) (Zt.get a c))
    (hH : ∀ j ≤ n, ∀ a c, Bd (2 ^ b) 7
      ((neuIter b (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat (W.toBlocks₂₂ * Zt.get)) j).get a c)) :
    (feedbackQC b n W Zt).cost ≤
      4 * (n + 2) * (k + s) ^ 3 * cU (Zof (16 * (k + s) ^ 2) (DW * DZ * 2 ^ b)) b := by
  set d := k + s with hdd
  set Dm := DW * DZ * 2 ^ b with hDmdef
  set Mm := 16 * d ^ 2 with hMm
  have hDm : 0 < Dm := by positivity
  have hs : (s : ℝ) ≤ d := by rw [hdd]; push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hk : (k : ℝ) ≤ d := by rw [hdd]; push_cast; linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMm' : ((Mm : ℕ) : ℝ) = 16 * (d : ℝ) ^ 2 := by rw [hMm]; push_cast; ring
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hsd2 : (s : ℝ) * s ≤ d ^ 2 := by nlinarith
  have hMbig : (11 : ℝ) * d ^ 2 + 2 ≤ (Mm : ℝ) := by rw [hMm']; nlinarith
  have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd1
  have hM13 : (13 : ℝ) ≤ Mm := by linarith
  -- divisibilities
  have dW : DW ∣ Dm := ⟨DZ * 2 ^ b, by rw [hDmdef]; ring⟩
  have dZ : DZ ∣ Dm := ⟨DW * 2 ^ b, by rw [hDmdef]; ring⟩
  have dWZ : DW * DZ ∣ Dm := ⟨2 ^ b, by rw [hDmdef]⟩
  have d2b : 2 ^ b ∣ Dm := ⟨DW * DZ, by rw [hDmdef]; ring⟩
  have dWZ2 : DW * DZ * 2 ^ b ∣ Dm := dvd_rfl
  -- the blocks
  have h11 : ∀ a c, Bd DW (17 / 16) (W.toBlocks₁₁ a c) := fun a c => hW _ _
  have h12 : ∀ a c, Bd DW (17 / 16) (W.toBlocks₁₂ a c) := fun a c => hW _ _
  have h21 : ∀ a c, Bd DW (17 / 16) ((QArr.ofMat W.toBlocks₂₁).get a c) := fun a c => by
    rw [QArr.get_ofMat]; exact hW _ _
  have h22 : ∀ a c, Bd DW (17 / 16) (W.toBlocks₂₂ a c) := fun a c => hW _ _
  have hM17 : (17 / 16 : ℝ) ≤ Mm := by linarith
  have hM98 : (9 / 8 : ℝ) ≤ Mm := by linarith
  have hprod : (s : ℝ) * (17 / 16 * (9 / 8)) ≤ Mm := by nlinarith
  -- the product `X = D Z̃`
  have c1 := mulRC_cost (b := b) dWZ dW dZ hDm (by norm_num) (by norm_num) hM17 hM98 hprod h22 hZ
  have hX : ∀ a c, Bd (DW * DZ) (s * (17 / 16 * (9 / 8)))
      ((QArr.ofMat (mulRC W.toBlocks₂₂ Zt.get).val).get a c) := fun a c => by
    rw [QArr.get_ofMat, mulRC_val]; exact Bd.rectMul h22 hZ a c
  -- the iteration
  have hH' : ∀ j ≤ n, ∀ a c, Bd (2 ^ b) 7 ((neuIter b (QArr.ofMat W.toBlocks₂₁)
      (QArr.ofMat (mulRC W.toBlocks₂₂ Zt.get).val) j).get a c) := by
    rw [mulRC_val]; exact hH
  have hMX0 : (0 : ℝ) ≤ s * (17 / 16 * (9 / 8)) := by positivity
  have hMX7 : (17 / 16 : ℝ) + s * (s * (17 / 16 * (9 / 8)) * 7) ≤ Mm := by nlinarith
  have c2 := neuIterC_cost (b := b) hDm dW dWZ dWZ2 d2b (by norm_num) hMX0 h21 hX hprod
    (by linarith) hMX7 n
    fun j hj => hH' j hj.le
  -- the product `B Z̃`
  have c3 := mulRC_cost (b := b) dWZ dW dZ hDm (by norm_num) (by norm_num) hM17 hM98 hprod h12 hZ
  have hBZ : ∀ a c, Bd (DW * DZ) (s * (17 / 16 * (9 / 8)))
      ((QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get a c) := fun a c => by
    rw [QArr.get_ofMat, mulRC_val]; exact Bd.rectMul h12 hZ a c
  -- the last iterate and the final product
  set Hn := (neuIterC b (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat (mulRC W.toBlocks₂₂ Zt.get).val) n)
  have hHn : ∀ a c, Bd (2 ^ b) 7 (Hn.val.get a c) := by
    rw [neuIterC_val]; exact hH' n le_rfl
  have hBZ7 : (s : ℝ) * (s * (17 / 16 * (9 / 8)) * 7) ≤ Mm := by nlinarith
  have h7 : (7 : ℝ) ≤ Mm := by linarith
  have hMX' : s * (17 / 16 * (9 / 8) : ℝ) ≤ Mm := by nlinarith
  have c4 := mulRC_cost (b := b) dWZ2 dWZ d2b hDm hMX0 (by norm_num) hMX' h7 hBZ7 hBZ hHn
  have hP : ∀ a c, Bd (DW * DZ * 2 ^ b) (s * (s * (17 / 16 * (9 / 8)) * 7))
      ((mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get Hn.val.get).val a c) := by
    intro a c; rw [mulRC_val]; exact Bd.rectMul hBZ hHn a c
  have z1 : ∀ a c, szC (W.toBlocks₁₁ a c ) ≤ Zof Mm Dm := fun a c => (h11 a c).sz dW hDm hM17
  have z2 : ∀ a c, szC ((mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get
      Hn.val.get).val a c ) ≤ Zof Mm Dm := fun a c => (hP a c).sz dWZ2 hDm hBZ7
  have c5 := addRC_cost (b := b) z1 z2
  have z3 : ∀ a c, szC ((addRC W.toBlocks₁₁ (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get
      Hn.val.get).val).val a c ) ≤ Zof Mm Dm := fun a c => by
    have h1 := ((h11 a c).mono dW le_rfl).add ((hP a c).mono dWZ2 le_rfl)
    exact h1.sz dvd_rfl hDm hMX7
  have c6 := rndRC_cost (b := b) z3
  show (mulRC W.toBlocks₂₂ Zt.get).cost + Hn.cost + (mulRC W.toBlocks₁₂ Zt.get).cost +
    (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get Hn.val.get).cost +
    (addRC W.toBlocks₁₁ (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get
      Hn.val.get).val).cost +
    (rndRC b (addRC W.toBlocks₁₁ (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get
      Hn.val.get).val).val).cost ≤ _
  have hcount : 2 * s * s * s + n * (2 * s * k * s + 2 * s * k) + 2 * k * s * s + 2 * k * k * s +
      k * k + k * k ≤ 4 * (n + 2) * d ^ 3 := by
    have h1 : n * s * k ≤ n * s * k * d := Nat.le_mul_of_pos_right _ hd
    have h2 : k * k ≤ k * k * d := Nat.le_mul_of_pos_right _ hd
    rw [hdd] at h1 h2 ⊢
    nlinarith [Nat.zero_le (n * k * s * s), Nat.zero_le (n * k * k * s), Nat.zero_le (k * s * s),
      Nat.zero_le (k * k * s), Nat.zero_le (k * k * k), Nat.zero_le (s * s * s),
      Nat.zero_le (n * s * s * s), Nat.zero_le (n * k * k * k)]
  have hsum : (mulRC W.toBlocks₂₂ Zt.get).cost + Hn.cost + (mulRC W.toBlocks₁₂ Zt.get).cost +
      (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get Hn.val.get).cost +
      (addRC W.toBlocks₁₁ (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get
        Hn.val.get).val).cost +
      (rndRC b (addRC W.toBlocks₁₁ (mulRC (QArr.ofMat (mulRC W.toBlocks₁₂ Zt.get).val).get
        Hn.val.get).val).val).cost ≤
      (2 * s * s * s + n * (2 * s * k * s + 2 * s * k) + 2 * k * s * s + 2 * k * k * s +
        k * k + k * k) * cU (Zof Mm Dm) b := by
    have e : (2 * s * s * s + n * (2 * s * k * s + 2 * s * k) + 2 * k * s * s + 2 * k * k * s +
        k * k + k * k) * cU (Zof Mm Dm) b = 2 * s * s * s * cU (Zof Mm Dm) b +
        n * ((2 * s * k * s + 2 * s * k) * cU (Zof Mm Dm) b) + 2 * k * s * s * cU (Zof Mm Dm) b +
        2 * k * k * s * cU (Zof Mm Dm) b + k * k * cU (Zof Mm Dm) b + k * k * cU (Zof Mm Dm) b := by ring
    rw [e]
    omega
  exact hsum.trans (Nat.mul_le_mul_right _ hcount)

end Feedback


/-! ### The counted child matrix -/

section Child

variable {L k s : ℕ}

/-- **The counted rounded child matrix**: the phase table, then the feedback update. -/
def childQC (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s))
    (K P t : ℕ) (z : Grid (2 ^ K) L) : Cnt (QArr k k) :=
  let Z := phaseQC (s := s) (phaseBits s K t) K P z
  let F := feedbackQC (stepBits k s t) (stepIters t) (sumView (sumArr (permRowsQ π V'))) Z.val
  ⟨F.val, Z.cost + F.cost⟩

theorem childQC_val (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) (K P t : ℕ) (z : Grid (2 ^ K) L) :
    (childQC V' π K P t z).val = childQ V' π K P t z := by
  simp only [childQC, childQ, feedbackQC_val, phaseQC_val]

/-- The cost bound of one child matrix: the phase table and `4 (2(t+4) + 2) d³` operations on
numbers with denominators `2^{e + b_Z + b}` and magnitudes at most `16 d²`. -/
def childCost (k s K L P t e : ℕ) : ℕ :=
  K * cHA (phaseBits s K t) + s * (cPow (phaseBits s K t) K + cGrid L K P s) +
    4 * (stepIters t + 2) * (k + s) ^ 3 *
      cU (Zof (16 * (k + s) ^ 2) (2 ^ e * 2 ^ phaseBits s K t * 2 ^ stepBits k s t))
        (stepBits k s t)

/-- **The cost of the rounded child matrix**: for a supplied matrix `V'` with denominators `2^e`
within `1/16` of a unitary `U` whose row permutation `π` makes the exact block contract
(`‖D(P_π⁻¹ U)‖ ≤ 1/2`, as `execPerm_spec` provides), the counted child costs at most
`childCost`. -/
theorem childQC_cost (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) (hd : 1 ≤ k + s)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16)
    (hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2) {eV : ℕ} (hV : ∀ x y, DenC (2 ^ eV) (V' x y))
    (K P t : ℕ) (z : Grid (2 ^ K) L) :
    (childQC V' π K P t z).cost ≤ childCost k s K L P t eV := by
  obtain ⟨hpb, hph1, -, hph16⟩ := step_params k s K t
  set bz := phaseBits s K t with hbz
  set b := stepBits k s t with hb
  set n := stepIters t with hn
  set W := permRowsQ π V' with hWdef
  set Wex := permMat π⁻¹ * U with hWex
  have hWu : Wex ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
  have hWe : ‖cm W - Wex‖ ≤ e := by
    rw [hWdef, cm_permRowsQ, hWex, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
  have hWn : ‖cm W‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le (cm W) Wex
    have := norm_le_one_of_mem_unitaryGroup hWu
    linarith
  -- the entries of `W`
  have hWb : ∀ x y, Bd (2 ^ eV) (17 / 16) (W x y) := fun x y =>
    ⟨hV (π x) y, (norm_apply_le_norm (cm W) x y).trans hWn⟩
  -- the phase table
  set Zp := phaseQC (s := s) bz K P z with hZp
  have hZv : Zp.val = phaseQ bz K P z := phaseQC_val bz K P z
  have hZb : ∀ a c, Bd (2 ^ bz) (9 / 8) (Zp.val.get a c) := by
    rw [hZv]; exact phaseQ_entry_bd hpb hph1 P z
  have hZc0 : ‖cm Zp.val.get - gridPhase P z‖ ≤ 1 / 16 := by
    rw [hZv]; exact (phaseQ_err hpb hph1 P z).trans hph16
  -- the contraction and the fixed point
  set Zc := cm Zp.val.get with hZcdef
  set Dc := blkD (cm W) with hDcdef
  set Cc := blkC (cm W) with hCcdef
  have hZ1 : ‖gridPhase (s := s) P z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (gridPhase_mem_unitaryGroup P z)
  have hZc : ‖Zc‖ ≤ 17 / 16 := by
    have := norm_sub_norm_le Zc (gridPhase P z); linarith
  have hDn : ‖Dc‖ ≤ 9 / 16 := by
    have h1 : ‖blkD (cm W) - blkD Wex‖ ≤ e := by
      have : blkD (cm W) - blkD Wex = (cm W - Wex).toBlocks₂₂ := by ext i j; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hWe
    have := norm_sub_norm_le (blkD (cm W)) (blkD Wex)
    linarith
  have hCn : ‖Cc‖ ≤ 17 / 16 := (norm_toBlocks₂₁_le _).trans hWn
  have hX : ‖Dc * Zc‖ ≤ 5 / 8 := by
    refine (norm_mul_le' _ _).trans ?_
    nlinarith [norm_nonneg Dc, norm_nonneg Zc]
  have hX1 : ‖Dc * Zc‖ < 1 := by linarith
  set Hs := (1 - Dc * Zc)⁻¹ * Cc with hHs
  have hfix : Hs = Cc + (Dc * Zc) * Hs := by
    conv_lhs => rw [hHs, inv_one_sub_eq hX1]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hHn : ‖Hs‖ ≤ 3 := by
    have h1 := norm_inv_one_sub_le hX1
    have h2 : (1 - ‖Dc * Zc‖)⁻¹ ≤ 8 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖Hs‖ ≤ ‖(1 - Dc * Zc)⁻¹‖ * ‖Cc‖ := norm_mul_le' _ _
      _ ≤ 8 / 3 * (17 / 16) := by
          apply mul_le_mul (h1.trans h2) hCn (norm_nonneg _) (by norm_num)
      _ ≤ 3 := by norm_num
  have hXc : cm (QArr.ofMat (W.toBlocks₂₂ * Zp.val.get)).get = Dc * Zc := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have hCc : cm (QArr.ofMat W.toBlocks₂₁).get = Cc := by rw [QArr.get_ofMat]; rfl
  have hit := neuIter_err (C := QArr.ofMat W.toBlocks₂₁) (X := QArr.ofMat (W.toBlocks₂₂ * Zp.val.get))
    (Hs := Hs) (by rw [hXc]; exact hX) (by rw [hXc, hCc]; exact hfix) b
  -- the rounding term
  have hro : ((s : ℝ) + k) * (1 / 2) ^ b ≤ 1 / 32 := by
    have hcd : ((k + s : ℕ) : ℝ) ≤ 2 ^ Nat.clog 2 (k + s) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (k + s)
    have e2 : (2 ^ Nat.clog 2 (k + s) : ℝ) * (1 / 2) ^ b = (1 / 2) ^ (t + 5) := by
      rw [hb, stepBits, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow, pow_add,
        pow_add]
      field_simp
    have h5 : (1 / 2 : ℝ) ^ (t + 5) ≤ 1 / 32 := by
      calc (1 / 2 : ℝ) ^ (t + 5) ≤ (1 / 2) ^ 5 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 32 := by norm_num
    have hp : (0 : ℝ) ≤ (1 / 2) ^ b := by positivity
    have : ((s : ℝ) + k) ≤ 2 ^ Nat.clog 2 (k + s) := by push_cast at hcd; linarith
    calc ((s : ℝ) + k) * (1 / 2) ^ b ≤ 2 ^ Nat.clog 2 (k + s) * (1 / 2) ^ b :=
          mul_le_mul_of_nonneg_right this hp
      _ ≤ 1 / 32 := by rw [e2]; exact h5
  -- the iterates stay within `7`
  have hH : ∀ j ≤ n, ∀ a c, Bd (2 ^ b) 7 ((neuIter b (QArr.ofMat W.toBlocks₂₁)
      (QArr.ofMat (W.toBlocks₂₂ * Zp.val.get)) j).get a c) := by
    intro j _ a c
    refine ⟨?_, ?_⟩
    · rcases j with _ | j
      · simp only [neuIter, QArr.get_ofMat]; exact DenC.zero _
      · simp only [neuIter, QArr.get_ofMat]; exact DenC.rnd b _
    · have h1 := hit j
      have h2 : (5 / 8 : ℝ) ^ j * ‖Hs‖ ≤ 3 := by
        have : (5 / 8 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith [norm_nonneg Hs]
      have h3 := norm_sub_norm_le (cm (neuIter b (QArr.ofMat W.toBlocks₂₁)
        (QArr.ofMat (W.toBlocks₂₂ * Zp.val.get)) j).get) Hs
      have h4 : ‖cm (neuIter b (QArr.ofMat W.toBlocks₂₁)
          (QArr.ofMat (W.toBlocks₂₂ * Zp.val.get)) j).get‖ ≤ 7 := by
        nlinarith
      exact (norm_apply_le_norm _ a c).trans h4
  -- assemble
  have hF := feedbackQC_cost (b := b) (n := n) (DW := 2 ^ eV) (DZ := 2 ^ bz) hd (by positivity)
    (by positivity) hWb hZb hH
  have hP := phaseQC_cost (s := s) (L := L) hpb hph1 P z
  have hsv : sumView (sumArr W) = W := sumView_sumArr W
  simp only [childQC]
  rw [hsv]
  unfold childCost
  rw [← hbz, ← hb, ← hn, ← hZp]
  rw [← hZp] at hP
  omega

end Child

end Exec

end LinearQuerySynthesis
