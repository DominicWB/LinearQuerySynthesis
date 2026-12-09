import LinearQuerySynthesis.Consistency.AddressWires
import LinearQuerySynthesis.MainTheorem
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import LinearQuerySynthesis.Consistency.GenA2HalfAngle6

/-! # Theorem A.2, generation: the computed constants of the terminal and their accuracy -/

/-!
* `rnd_ok`: an `r`-bit rounding of a rational within `2^{-r}/2` (strictly) of `t`, `|t| ≤ 1`, meets the
  two bounds of `RefP.round_ok`.
* `abE_ok`: the half-angle chain at precision `r + 6` (`Exec.halfAngle_err6`, the package's
  `Exec.halfAngle_err` at `b ≥ 6`, proved in `GenA2HalfAngle6.lean`) is within `30·2^{-r-6}` of
  `(cos θ, sin θ)`, `θ = π 2^j / 2^E`, and `RefP.cR E j - i RefP.sR E j = e^{iθ}`.
* `cosPi106_spec`: bounds the returned cosine approximation `cosPi106 r ∈ [0.9985, cos(π/106)]`
  within `2^{-r}` (via bisection using `T53_nonpos_iff`: on `[0.9985, 1]`, `T₅₃(x) ≤ 0 ↔ x ≤ cos(π/106)`).
* `attQ_err`, `att_round`, and `attE_ok` (`GenA2U2Att.lean:233`): `attQ_err` and `att_round` bound
  `|attQ - termAtt d| ≤ 1698·2^{-r-20}` and the square root of `1 - attQ²` within `11321·2^{-r-20}`
  of `sin(arccos(termAtt d))` for `d < 256`; `attE_ok` concludes the rounded-coefficient magnitude
  and `2^{-r}` error bounds of `RefP.round_ok` under `1 ≤ d < 256`.
* `gvE_ok'` (`k < d`) and `gvE_ok` (`k + 1 < d`, `GenA2U2Att.lean:242,279`): conclude the rounded
  Givens-coefficient magnitude and `2^{-r}` error bounds via `qsqrt (r + 4)`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### Admissible coefficients computed from the half-angle recursion -/

/-- The integer nearest to `2^r x`. -/
def rnd (r : ℕ) (x : ℚ) : ℤ := round ((2 : ℚ) ^ r * x)

/-- **Computed admissible coefficients of the phase reference** (replacing `RefP.abR`, the exact
rounding of `2^r cos θ`, `−2^r sin θ`): from `Exec.halfAngle (r + 6) (E - 1 - j)`, which approximates
`(cos θ, sin θ)` at `θ = π 2^j / 2^E = (π/2)/2^{E-1-j}` (`Exec.halfAngle_err6`, valid for all `r ≥ 0`), the cosine
coefficient and the negated sine coefficient (`RefP.cR`, `RefP.sR`: `c_j - i s_j = e^{iπ 2^j/2^E}`)
rounded to `r` bits. -/
def abE (r E : ℕ) (j : Fin E) : ℤ × ℤ :=
  let cs := Exec.halfAngle (r + 6) (E - 1 - j)
  (rnd r cs.1, -rnd r cs.2)

/-! #### Computed constants of the terminal

Computes the terminal attenuation and Givens constants (`oracle_synthesis_10-12-26.tex:2629`,
"target-independent attenuation constants are computable in polynomial time"). -/

/-- `(T_n(x), T_{n+1}(x))`, the Chebyshev polynomials by their recurrence. -/
def chebPair (x : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, x)
  | n + 1 => let q := chebPair x n; (q.2, 2 * x * q.2 - q.1)

/-- Bisection for a sign change `f lo ≤ 0 < f hi`, `k` halvings; returns the left end. -/
def bisectQ (f : ℚ → ℚ) : ℕ → ℚ → ℚ → ℚ
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if f mid ≤ 0 then bisectQ f k mid hi else bisectQ f k lo mid

/-- **`cos(π/106)` to `b` bits**: the largest zero of `T_53` (`T_53(cos θ) = cos 53θ`), by bisection
on `[0.9985, 1]`, where `T_53` is increasing (`0.9985 > cos(π/53)`). -/
def cosPi106 (b : ℕ) : ℚ := bisectQ (fun x => (chebPair x 53).1) (b + 1) (9985 / 10000) 1

/-- `sin(π/106)` from `cos(π/106)`. -/
def sinPi106 (b : ℕ) : ℚ := Exec.qsqrt b (1 - cosPi106 b ^ 2)

/-- `termAtt d = 2 √d sin(π/106)` to about `r + 10` bits. -/
def attQ (r d : ℕ) : ℚ := 2 * Exec.qsqrt (r + 20) d * sinPi106 (r + 20)

/-- **The computed attenuation coefficients** (replacing `attA r (termAtt d)`, `attB r (termAtt d)`,
the exact roundings of `2^r cos(arccos a)`, `2^r sin(arccos a)`). -/
def attAE (r d : ℕ) : ℤ := rnd r (attQ r d)

def attBE (r d : ℕ) : ℤ := rnd r (Exec.qsqrt (r + 20) (1 - attQ r d ^ 2))

/-- **The computed Givens coefficients** (replacing `gvA d r k`, `gvB d r k`: `cos(θ_k/2) = √(1/(d-k))`,
`sin(θ_k/2) = √((d-k-1)/(d-k))` for `θ_k = givensAngle d k`). -/
def gvAE (r d k : ℕ) : ℤ := rnd r (Exec.qsqrt (r + 4) (1 / ((d - k : ℕ) : ℚ)))

def gvBE (r d k : ℕ) : ℤ := rnd r (Exec.qsqrt (r + 4) ((((d - k : ℕ) : ℚ) - 1) / ((d - k : ℕ) : ℚ)))

/-! ### Rounding -/

theorem qsqrt_nonneg (b : ℕ) (x : ℚ) : 0 ≤ Exec.qsqrt b x := by
  unfold Exec.qsqrt; positivity

/-- **An `r`-bit rounding within `2^{-r}/2` of a target of modulus at most one is admissible**: the
two bounds of `RefP.round_ok`. -/
theorem rnd_ok (r : ℕ) {x : ℚ} {t : ℝ} (ht : |t| ≤ 1)
    (hx : |(x : ℝ) - t| < 1 / 2 * (1 / 2) ^ r) :
    (rnd r x).natAbs ≤ 2 ^ r ∧ |((rnd r x : ℤ) : ℝ) / 2 ^ r - t| ≤ 1 / 2 ^ r := by
  have hN : (0 : ℝ) < 2 ^ r := by positivity
  have h1 : |(2 : ℚ) ^ r * x - round ((2 : ℚ) ^ r * x)| ≤ 1 / 2 := abs_sub_round _
  have h1R : |(2 : ℝ) ^ r * (x : ℝ) - ((round ((2 : ℚ) ^ r * x) : ℤ) : ℝ)| ≤ 1 / 2 := by
    have := (Rat.cast_le (K := ℝ)).2 h1
    push_cast at this
    exact this
  have h2 : |(2 : ℝ) ^ r * (x : ℝ) - 2 ^ r * t| < 1 / 2 := by
    rw [← mul_sub, abs_mul, abs_of_pos hN]
    have e : (2 : ℝ) ^ r * (1 / 2 * (1 / 2) ^ r) = 1 / 2 := by
      rw [_root_.one_div_pow]; field_simp
    calc (2 : ℝ) ^ r * |(x : ℝ) - t| < 2 ^ r * (1 / 2 * (1 / 2) ^ r) :=
          mul_lt_mul_of_pos_left hx hN
      _ = 1 / 2 := e
  have hr : rnd r x = round ((2 : ℚ) ^ r * x) := rfl
  rw [hr]
  set z := round ((2 : ℚ) ^ r * x)
  have h3 : |(z : ℝ) - 2 ^ r * t| < 1 := by
    have := abs_sub_le (z : ℝ) ((2 : ℝ) ^ r * (x : ℝ)) (2 ^ r * t)
    rw [abs_sub_comm] at h1R
    linarith
  constructor
  · have h5 : |(2 : ℝ) ^ r * t| ≤ 2 ^ r := by
      rw [abs_mul, abs_of_pos hN]; nlinarith [abs_nonneg t]
    have h4 : |(z : ℝ)| < 2 ^ r + 1 := by
      have := abs_sub_abs_le_abs_sub (z : ℝ) (2 ^ r * t)
      linarith
    have h6 : ((z.natAbs : ℕ) : ℝ) < ((2 ^ r + 1 : ℕ) : ℝ) := by
      simp only [Nat.cast_natAbs, Int.cast_abs]
      push_cast
      exact h4
    exact Nat.lt_succ_iff.1 (by exact_mod_cast h6)
  · have e : (z : ℝ) / 2 ^ r - t = ((z : ℝ) - 2 ^ r * t) / 2 ^ r := by field_simp
    rw [e, abs_div, abs_of_pos hN]
    exact div_le_div_of_nonneg_right h3.le hN.le

/-! ### The phase reference -/

theorem ph_eq_exp (E : ℕ) (j : Fin E) :
    RefP.ph E j = Complex.exp (((Exec.thetaN (E - 1 - j) : ℝ) : ℂ) * Complex.I) := by
  have hE : E + 1 = (j : ℕ) + (E - 1 - j + 2) := by omega
  simp only [RefP.ph, Elem.ephase, Exec.thetaN]
  congr 1
  rw [hE, pow_add, pow_add]
  push_cast
  field_simp

theorem cR_eq (E : ℕ) (j : Fin E) : RefP.cR E j = Real.cos (Exec.thetaN (E - 1 - j)) := by
  rw [RefP.cR, ph_eq_exp, Complex.exp_ofReal_mul_I_re]

theorem sR_eq (E : ℕ) (j : Fin E) : RefP.sR E j = -Real.sin (Exec.thetaN (E - 1 - j)) := by
  rw [RefP.sR, ph_eq_exp, Complex.exp_ofReal_mul_I_im]

/-- **Admissibility of computed reference-rotation coefficients (`abE_ok`)**: proves `RefP.CoefOK r E (abE r E)`
from `Exec.halfAngle_err6` (valid for all `r ≥ 0`, i.e., `b = r + 6 ≥ 6`) and the rounding bound, so every lemma taking `RefP.CoefOK` applies to `abE`. -/
theorem abE_ok (r E : ℕ) : RefP.CoefOK r E (abE r E) := by
  intro j
  obtain ⟨hc, hs⟩ := Exec.halfAngle_err6 (b := r + 6) (by omega) (E - 1 - j)
  have hq : (0 : ℝ) < (1 / 2) ^ r := by positivity
  have h6 : (1 / 2 : ℝ) ^ (r + 6) = (1 / 2) ^ r / 64 := by rw [pow_add]; ring
  rw [h6] at hc hs
  have hA := rnd_ok r (x := (Exec.halfAngle (r + 6) (E - 1 - j)).1)
    (t := Real.cos (Exec.thetaN (E - 1 - j))) (Real.abs_cos_le_one _) (by linarith)
  have hB := rnd_ok r (x := (Exec.halfAngle (r + 6) (E - 1 - j)).2)
    (t := Real.sin (Exec.thetaN (E - 1 - j))) (Real.abs_sin_le_one _) (by linarith)
  refine ⟨hA.1, ?_, ?_, ?_⟩
  · show (-rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2).natAbs ≤ 2 ^ r
    rw [Int.natAbs_neg]; exact hB.1
  · rw [cR_eq]; exact hA.2
  · rw [sR_eq]
    show |(((-rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2 : ℤ)) : ℝ) / 2 ^ r -
      -Real.sin (Exec.thetaN (E - 1 - j))| ≤ 1 / 2 ^ r
    have e : (((-rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2 : ℤ)) : ℝ) / 2 ^ r -
        -Real.sin (Exec.thetaN (E - 1 - j)) =
        -(((rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2 : ℤ) : ℝ) / 2 ^ r -
          Real.sin (Exec.thetaN (E - 1 - j))) := by push_cast; ring
    rw [e, abs_neg]; exact hB.2

/-! ### `cos(π/106)` by bisection on `T₅₃` -/

/-- The recurrence computes the Chebyshev polynomials. -/
theorem chebPair_cast (x : ℚ) : ∀ n : ℕ,
    ((chebPair x n).1 : ℝ) = (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (x : ℝ) ∧
      ((chebPair x n).2 : ℝ) = (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)).eval (x : ℝ)
  | 0 => by simp [chebPair]
  | n + 1 => by
    obtain ⟨h1, h2⟩ := chebPair_cast x n
    have e : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
    have e2 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    refine ⟨?_, ?_⟩
    · show (((chebPair x n).2 : ℚ) : ℝ) = _
      rw [h2, e]
    · show ((2 * x * (chebPair x n).2 - (chebPair x n).1 : ℚ) : ℝ) = _
      rw [e, e2, Polynomial.Chebyshev.T_add_two]
      push_cast
      rw [h1, h2]
      simp

theorem cos_pi_div_53_lt : Real.cos (Real.pi / 53) < 9985 / 10000 := by
  have h1 := Real.pi_gt_d2
  have h2 := Real.pi_lt_d2
  have hy0 : (3.14 / 53 : ℝ) < Real.pi / 53 := by linarith
  have hy1 : Real.pi / 53 < (3.15 / 53 : ℝ) := by linarith
  have hya : |Real.pi / 53| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hb := Real.cos_bound hya
  have hy2 : (3.14 / 53 : ℝ) ^ 2 < (Real.pi / 53) ^ 2 := by gcongr
  have hy4 : |Real.pi / 53| ^ 4 ≤ (3.15 / 53 : ℝ) ^ 4 := by
    rw [abs_of_pos (by linarith)]; gcongr
  have := (abs_le.1 hb).2
  norm_num at hy2 hy4 this ⊢
  linarith

theorem cos_pi_div_106_ge : (9985 / 10000 : ℝ) ≤ Real.cos (Real.pi / 106) := by
  have h := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 106)
  have h2 := Real.pi_lt_d2
  have hp := Real.pi_pos
  have : (Real.pi / 106) ^ 2 ≤ (3.15 / 106 : ℝ) ^ 2 := by gcongr
  norm_num at this
  linarith

/-- **On `[0.9985, 1]`, `T₅₃(x) ≤ 0` exactly when `x ≤ cos(π/106)`**: with `x = cos θ`,
`θ ∈ [0, π/53)`, `T₅₃(x) = cos 53θ`. -/
theorem T53_nonpos_iff {x : ℝ} (hx0 : 9985 / 10000 ≤ x) (hx1 : x ≤ 1) :
    (Polynomial.Chebyshev.T ℝ 53).eval x ≤ 0 ↔ x ≤ Real.cos (Real.pi / 106) := by
  have hpi := Real.pi_pos
  have hc53 := cos_pi_div_53_lt
  have hc106 := cos_pi_div_106_ge
  set θ := Real.arccos x with hθ
  have hxθ : Real.cos θ = x := Real.cos_arccos (by linarith) hx1
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg x
  have hθ1 : θ < Real.pi / 53 := by
    have h := Real.arccos_lt_arccos (Real.neg_one_le_cos (Real.pi / 53)) (by linarith) hx1
    rwa [Real.arccos_cos (by positivity) (by linarith)] at h
  have hT : (Polynomial.Chebyshev.T ℝ 53).eval x = Real.cos (53 * θ) := by
    have h := Polynomial.Chebyshev.T_real_cos θ 53
    rw [hxθ] at h
    rw [h, Int.cast_ofNat]
  rw [hT]
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    have hθ2 : θ < Real.pi / 106 := by
      have h' := Real.arccos_lt_arccos (by linarith) hlt hx1
      rwa [Real.arccos_cos (by positivity) (by linarith)] at h'
    have : 0 < Real.cos (53 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    linarith
  · intro h
    have hθ2 : Real.pi / 106 ≤ θ := by
      have h' := Real.arccos_le_arccos h
      rwa [Real.arccos_cos (by positivity) (by linarith)] at h'
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)

theorem chebPair53_nonpos_iff {x : ℚ} (h0 : 9985 / 10000 ≤ x) (h1 : x ≤ 1) :
    (chebPair x 53).1 ≤ 0 ↔ (x : ℝ) ≤ Real.cos (Real.pi / 106) := by
  have hc : ((chebPair x 53).1 : ℝ) = (Polynomial.Chebyshev.T ℝ 53).eval (x : ℝ) :=
    (chebPair_cast x 53).1
  have h0' : (9985 / 10000 : ℝ) ≤ (x : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 h0
    push_cast at this
    exact this
  have h1' : (x : ℝ) ≤ 1 := by exact_mod_cast h1
  rw [← T53_nonpos_iff h0' h1', ← hc]
  exact Rat.cast_nonpos.symm

/-- **The bisection invariant**: if on `[A, B]` the test `f x ≤ 0` is `x ≤ c`, and `c` lies in
`[lo, hi] ⊆ [A, B]`, the left end after `k` halvings lies in `[A, c]` within `(hi - lo)/2^k` of
`c`. -/
theorem bisectQ_spec (f : ℚ → ℚ) (c : ℝ) (A B : ℚ)
    (hf : ∀ x : ℚ, A ≤ x → x ≤ B → (f x ≤ 0 ↔ (x : ℝ) ≤ c)) :
    ∀ (k : ℕ) (lo hi : ℚ), A ≤ lo → hi ≤ B → (lo : ℝ) ≤ c → c ≤ (hi : ℝ) →
      A ≤ bisectQ f k lo hi ∧ ((bisectQ f k lo hi : ℚ) : ℝ) ≤ c ∧
        c - (bisectQ f k lo hi : ℝ) ≤ ((hi : ℝ) - lo) / 2 ^ k
  | 0, lo, hi, hA, _, hlo, hhi => by
    simp only [bisectQ, pow_zero, div_one]
    exact ⟨hA, hlo, by linarith⟩
  | k + 1, lo, hi, hA, hB, hlo, hhi => by
    have hle : lo ≤ hi := by exact_mod_cast hlo.trans hhi
    have hm1 : A ≤ (lo + hi) / 2 := by linarith
    have hm2 : (lo + hi) / 2 ≤ B := by linarith
    have hmR : (((lo + hi) / 2 : ℚ) : ℝ) = ((lo : ℝ) + hi) / 2 := by push_cast; ring
    simp only [bisectQ]
    split_ifs with h
    · have hmc : (((lo + hi) / 2 : ℚ) : ℝ) ≤ c := (hf _ hm1 hm2).1 h
      obtain ⟨h1, h2, h3⟩ := bisectQ_spec f c A B hf k ((lo + hi) / 2) hi hm1 hB hmc hhi
      refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
      rw [hmR, pow_succ]
      field_simp
      ring
    · have hmc : c < (((lo + hi) / 2 : ℚ) : ℝ) := not_le.1 fun h' => h ((hf _ hm1 hm2).2 h')
      obtain ⟨h1, h2, h3⟩ := bisectQ_spec f c A B hf k lo ((lo + hi) / 2) hA (by linarith) hlo
        hmc.le
      refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
      rw [hmR, pow_succ]
      field_simp
      ring

/-- **The computed cosine, sharp form** (stronger than `cosPi106_spec`): `0.9985 ≤ cosPi106 b ≤
cos(π/106)`, within `(3/4000)·2^{-b}` (the interval `[0.9985, 1]` of length `3/2000`, halved `b + 1`
times). -/
theorem cosPi106_sharp (b : ℕ) :
    (9985 / 10000 : ℚ) ≤ cosPi106 b ∧ ((cosPi106 b : ℚ) : ℝ) ≤ Real.cos (Real.pi / 106) ∧
      Real.cos (Real.pi / 106) - ((cosPi106 b : ℚ) : ℝ) ≤ 3 / 4000 * (1 / 2 : ℝ) ^ b := by
  have hc0 := cos_pi_div_106_ge
  have hc1 := Real.cos_le_one (Real.pi / 106)
  obtain ⟨h1, h2, h3⟩ := bisectQ_spec (fun x => (chebPair x 53).1) (Real.cos (Real.pi / 106))
    (9985 / 10000) 1 (fun x hx0 hx1 => chebPair53_nonpos_iff hx0 hx1) (b + 1) (9985 / 10000) 1
    le_rfl le_rfl (by push_cast; linarith) (by push_cast; linarith)
  refine ⟨h1, h2, h3.trans (le_of_eq ?_)⟩
  rw [pow_succ, _root_.one_div_pow]
  push_cast
  field_simp
  norm_num

/-- **The computed cosine**: `0.9985 ≤ cosPi106 b ≤ cos(π/106)`, within `2^{-b}`. -/
theorem cosPi106_spec (b : ℕ) :
    (9985 / 10000 : ℚ) ≤ cosPi106 b ∧ ((cosPi106 b : ℚ) : ℝ) ≤ Real.cos (Real.pi / 106) ∧
      Real.cos (Real.pi / 106) - ((cosPi106 b : ℚ) : ℝ) ≤ (1 / 2 : ℝ) ^ b := by
  obtain ⟨h1, h2, h3⟩ := cosPi106_sharp b
  have hb : (0 : ℝ) < (1 / 2) ^ b := by positivity
  exact ⟨h1, h2, h3.trans (by linarith only [hb])⟩

/-- **Stronger form of `cosPi106_err`**: one-sided, with the constant `3/4000`. -/
theorem cosPi106_err_sharp (b : ℕ) :
    0 ≤ Real.cos (Real.pi / 106) - (cosPi106 b : ℝ) ∧
      Real.cos (Real.pi / 106) - (cosPi106 b : ℝ) ≤ 3 / 4000 * (1 / 2 : ℝ) ^ b := by
  obtain ⟨-, h2, h3⟩ := cosPi106_sharp b
  exact ⟨by linarith only [h2], h3⟩

/-- **Accuracy of `cosPi106 b`**: `|cosPi106 b - cos(π/106)| ≤ 2^{-b}`, proved via
`Polynomial.Chebyshev.T_real_cos`, monotonicity on `[cos(π/53), 1]`, and `cosPi106_spec`. -/
theorem cosPi106_err (b : ℕ) : |(cosPi106 b : ℝ) - Real.cos (Real.pi / 106)| ≤ (1 / 2 : ℝ) ^ b := by
  obtain ⟨-, h2, h3⟩ := cosPi106_spec b
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  exact h3

end GenA2

end RS

end Refined

end LinearQuerySynthesis
