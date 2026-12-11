/-
The definition `phaseCoeffsC` and the target statement are those of `Consistency.FieldGcd`,
unchanged.
-/
import LinearQuerySynthesis.Refined.GenParA
import LinearQuerySynthesis.Refined.CoefGen

/-! # Appendix H: the counted phase coefficients of a dyadic amplitude -/

namespace LinearQuerySynthesis

namespace Refined

/-!  ### The phase coefficients of a dyadic amplitude, counted -/

namespace CoefG

open Exec Gen

/-- **Appendix H.5: "For a nonzero dyadic amplitude, dividing its real and imaginary parts by its
modulus gives the two coefficients of its phase; a zero entry receives the fixed default."**
The counted form of `Coeffs.phaseCoeffs` (two quotients and two integer square roots,
`sqrtRatioC`). -/
def phaseCoeffsC (r : ℕ) (X Y : ℤ) : Cnt (ℤ × ℤ) :=
  let n := X.natAbs ^ 2 + Y.natAbs ^ 2
  if n = 0 then
    ⟨(((2 ^ r : ℕ) : ℤ), 0), cN X.natAbs X.natAbs + cN Y.natAbs Y.natAbs +
      cN (X.natAbs ^ 2) (Y.natAbs ^ 2) + cN n 0⟩
  else
    ⟨(Coeffs.sgnI X * ((CoefR.sqrtRatioC r (X.natAbs ^ 2) n).val : ℤ),
        Coeffs.sgnI Y * ((CoefR.sqrtRatioC r (Y.natAbs ^ 2) n).val : ℤ)),
      cN X.natAbs X.natAbs + cN Y.natAbs Y.natAbs + cN (X.natAbs ^ 2) (Y.natAbs ^ 2) + cN n 0 +
        (CoefR.sqrtRatioC r (X.natAbs ^ 2) n).cost + (CoefR.sqrtRatioC r (Y.natAbs ^ 2) n).cost + 2⟩

theorem phaseCoeffsC_val (r : ℕ) (X Y : ℤ) :
    (phaseCoeffsC r X Y).val = Coeffs.phaseCoeffs r X Y := by
  unfold phaseCoeffsC Coeffs.phaseCoeffs
  dsimp only
  split_ifs
  · rfl
  · simp only [CoefR.sqrtRatioC_val]

/-!
 ### The cost

In the model of `Gen.Basic` every arithmetic operation on words below `2^Z` costs at most `c_B(Z)`.
The integer square root `isqrtC` takes one step per bit of the root, so one coefficient costs
`O(r)` charged operations, that is `O(r (r + b)^2)` in the quadratic charge of the model.
-/

/-- **The cost of `⌊2^r √(p/q)⌋`** for `p ≤ q < 2^c`: at most `(6r + 6)` charged operations on
words below `2^Z`, `Z ≥ 4r + c + 3` (three for the power, product and quotient, and three per bit
of the root). -/
theorem sqrtRatioC_cost_le {r p q c Z : ℕ} (hpq : p ≤ q) (hq : q < 2 ^ c)
    (hZ : 4 * r + c + 3 ≤ Z) :
    (CoefR.sqrtRatioC r p q).cost ≤ (6 * r + 6) * cB Z := by
  have hpZ : ∀ {k : ℕ}, k ≤ Z → 2 ^ k ≤ 2 ^ Z := fun h => Nat.pow_le_pow_right (by norm_num) h
  have h2 : (2 : ℕ) < 2 ^ Z := lt_of_lt_of_le (by norm_num : (2 : ℕ) < 2 ^ 2) (hpZ (by omega))
  have h2r : 2 * r < 2 ^ Z := lt_of_lt_of_le Nat.lt_two_pow_self (hpZ (by omega))
  have hV : 2 ^ (2 * r) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp : p < 2 ^ Z := lt_of_lt_of_le (lt_of_le_of_lt hpq hq) (hpZ (by omega))
  have hqZ : q < 2 ^ Z := lt_of_lt_of_le hq (hpZ (by omega))
  have hVp : 2 ^ (2 * r) * p < 2 ^ Z := by
    calc 2 ^ (2 * r) * p < 2 ^ (2 * r) * 2 ^ c :=
          Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt hpq hq) (by positivity)
      _ = 2 ^ (2 * r + c) := by rw [pow_add]
      _ ≤ 2 ^ Z := hpZ (by omega)
  have hvV : 2 ^ (2 * r) * p / q ≤ 2 ^ (2 * r) := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0, Nat.div_zero]
      exact Nat.zero_le _
    · apply Nat.div_le_of_le_mul
      calc 2 ^ (2 * r) * p ≤ 2 ^ (2 * r) * q := Nat.mul_le_mul_left _ hpq
        _ = q * 2 ^ (2 * r) := by ring
  have c1 := cN_le_cB h2 h2r
  have c2 := cN_le_cB hV hp
  have c3 := cN_le_cB hVp hqZ
  show cN 2 (2 * r) + cN (2 ^ (2 * r)) p + cN (2 ^ (2 * r) * p) q +
    (isqrtC (2 ^ (2 * r) * p / q)).cost ≤ _
  generalize 2 ^ (2 * r) * p / q = v at hvV ⊢
  have hvs : v.size ≤ 2 * r + 1 :=
    Nat.size_le.2 (lt_of_le_of_lt hvV (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hw : 4 * v * v + 2 * v < 2 ^ Z := by
    have hVV : 2 ^ (2 * r) * 2 ^ (2 * r) = 2 ^ (4 * r) := by rw [← pow_add]; ring_nf
    have hvv : v * v ≤ 2 ^ (2 * r) * 2 ^ (2 * r) := Nat.mul_le_mul hvV hvV
    have hv1 : v ≤ 2 ^ (2 * r) * 2 ^ (2 * r) :=
      le_trans hvV (Nat.le_mul_of_pos_right _ (by positivity))
    have h8 : 8 * 2 ^ (4 * r) ≤ 2 ^ Z := by
      calc 8 * 2 ^ (4 * r) = 2 ^ (4 * r + 3) := by rw [pow_add]; ring
        _ ≤ 2 ^ Z := hpZ (by omega)
    have hpos : 0 < 2 ^ (4 * r) := by positivity
    rw [hVV] at hvv hv1
    nlinarith
  have hst : isqrtStepB v ≤ 3 * cB Z := by
    unfold isqrtStepB
    have := cN_le_cB hw hw
    omega
  have ci := isqrtC_cost v
  have ci' : v.size * isqrtStepB v ≤ (2 * r + 1) * (3 * cB Z) := Nat.mul_le_mul hvs hst
  nlinarith

/-- **The cost of the phase coefficients of a dyadic amplitude** `X + iY` with `|X|, |Y| < 2^b`:
at most `12r + 17` charged operations on words below `2^Z`, `Z ≥ 4r + 2b + 4`. -/
theorem phaseCoeffsC_cost_le {r b Z : ℕ} {X Y : ℤ} (hX : X.natAbs < 2 ^ b)
    (hY : Y.natAbs < 2 ^ b) (hZ : 4 * r + 2 * b + 4 ≤ Z) :
    (phaseCoeffsC r X Y).cost ≤ (12 * r + 17) * cB Z := by
  have hpZ : ∀ {k : ℕ}, k ≤ Z → 2 ^ k ≤ 2 ^ Z := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hXZ : X.natAbs < 2 ^ Z := lt_of_lt_of_le hX (hpZ (by omega))
  have hYZ : Y.natAbs < 2 ^ Z := lt_of_lt_of_le hY (hpZ (by omega))
  have hsq : ∀ {u : ℕ}, u < 2 ^ b → u ^ 2 < 2 ^ (2 * b) := by
    intro u hu
    calc u ^ 2 < (2 ^ b) ^ 2 := Nat.pow_lt_pow_left hu (by norm_num)
      _ = 2 ^ (2 * b) := by rw [← pow_mul, mul_comm]
  have hX2 := hsq hX
  have hY2 := hsq hY
  have hn : X.natAbs ^ 2 + Y.natAbs ^ 2 < 2 ^ (2 * b + 1) := by
    have e : 2 ^ (2 * b + 1) = 2 ^ (2 * b) * 2 := pow_succ 2 (2 * b)
    omega
  have hX2Z : X.natAbs ^ 2 < 2 ^ Z := lt_of_lt_of_le hX2 (hpZ (by omega))
  have hY2Z : Y.natAbs ^ 2 < 2 ^ Z := lt_of_lt_of_le hY2 (hpZ (by omega))
  have hnZ : X.natAbs ^ 2 + Y.natAbs ^ 2 < 2 ^ Z := lt_of_lt_of_le hn (hpZ (by omega))
  have c1 := cN_le_cB hXZ hXZ
  have c2 := cN_le_cB hYZ hYZ
  have c3 := cN_le_cB hX2Z hY2Z
  have c4 := cN_le_cB hnZ (show (0 : ℕ) < 2 ^ Z by positivity)
  have s1 := sqrtRatioC_cost_le (r := r) (Nat.le_add_right (X.natAbs ^ 2) (Y.natAbs ^ 2)) hn
    (by omega : 4 * r + (2 * b + 1) + 3 ≤ Z)
  have s2 := sqrtRatioC_cost_le (r := r) (Nat.le_add_left (Y.natAbs ^ 2) (X.natAbs ^ 2)) hn
    (by omega : 4 * r + (2 * b + 1) + 3 ≤ Z)
  have hcB : 2 ≤ cB Z := by unfold cB; nlinarith
  unfold phaseCoeffsC
  dsimp only
  split_ifs
  · dsimp only
    nlinarith
  · dsimp only
    nlinarith

end CoefG

end Refined

end LinearQuerySynthesis
