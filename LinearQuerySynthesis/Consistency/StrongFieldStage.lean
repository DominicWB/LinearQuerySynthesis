import LinearQuerySynthesis.Consistency.FieldGcd
import LinearQuerySynthesis.Consistency.LargeFractionRows

/-! # Appendices H.5 and H.3: stronger forms of the gcd test and the stage dimensions -/

/-!
* `Refined.GF2.gcdTest_iff_strong`, `gcdTest_eq_irrTest_strong`: no `f ≠ 0`, which follows from
  `1 ≤ f.size - 1` (`Nat.size 0 = 0`).
* `Refined.GF2.pgcd_eq_one_iff` and `gcdLoop_fst` keep a hypothesis their proofs discard (`have _h:= ha`,
  `have _h:= hd`); the stronger forms are already in the integrated file as `pgcd_eq_one_iff'` (no `a ≠ 0`)
  and `gcdLoop_fst'` (no `1 ≤ f.size - 1`); they are re-derived here.
* `Exec.stageDim_bounds_strong`: no `1 ≤ c` (at `c = 0` every stage keeps `N` rows, `1 / 0 = 0`, and both
  bounds read `N ≤ N`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GF2

open Polynomial

theorem ne_zero_of_one_le_size_sub_one {f : ℕ} (hd : 1 ≤ f.size - 1) : f ≠ 0 := by
  rintro rfl
  simp at hd

/-- `gcdTest_iff` without `f ≠ 0` (implied by `1 ≤ f.size - 1`). -/
theorem gcdTest_iff_strong {f : ℕ} (hd : 1 ≤ f.size - 1) :
    gcdTest f = true ↔ Irreducible (toPoly f) :=
  gcdTest_iff (ne_zero_of_one_le_size_sub_one hd) hd

/-- `gcdTest_eq_irrTest` without `f ≠ 0` (implied by `1 ≤ f.size - 1`). -/
theorem gcdTest_eq_irrTest_strong {f : ℕ} (hd : 1 ≤ f.size - 1) : gcdTest f = irrTest f :=
  gcdTest_eq_irrTest (ne_zero_of_one_le_size_sub_one hd) hd

theorem gcdTest_iff_of_strong {f : ℕ} (_hf : f ≠ 0) (hd : 1 ≤ f.size - 1) :
    gcdTest f = true ↔ Irreducible (toPoly f) :=
  gcdTest_iff_strong hd

theorem gcdTest_eq_irrTest_of_strong {f : ℕ} (_hf : f ≠ 0) (hd : 1 ≤ f.size - 1) :
    gcdTest f = irrTest f :=
  gcdTest_eq_irrTest_strong hd

theorem pgcd_eq_one_iff_of_strong {a b : ℕ} (_ha : a ≠ 0) :
    pgcd a b = 1 ↔ IsCoprime (toPoly a) (toPoly b) :=
  pgcd_eq_one_iff' a b

theorem gcdLoop_fst_of_strong {f : ℕ} (hf : f ≠ 0) (_hd : 1 ≤ f.size - 1) (i : ℕ) :
    toPoly f ∣ toPoly (gcdLoop f i).1 - X ^ 2 ^ i ∧ (gcdLoop f i).1 < 2 ^ (f.size - 1) :=
  gcdLoop_fst' hf i

example : @gcdTest_iff_of_strong = @gcdTest_iff := rfl
example : @gcdTest_eq_irrTest_of_strong = @gcdTest_eq_irrTest := rfl
example : @pgcd_eq_one_iff_of_strong = @pgcd_eq_one_iff := rfl
example : @gcdLoop_fst_of_strong = @gcdLoop_fst := rfl

end GF2

end Refined

namespace Exec

theorem stageDim_zero (N j : ℕ) : stageDim 0 N j = N := by
  induction j with
  | zero => rfl
  | succ j ih => simp [stageDim, ih]

/-- `stageDim_bounds` for every `c` (no `1 ≤ c`). -/
theorem stageDim_bounds_strong (c N j : ℕ) :
    (1 - 1 / (c : ℝ)) ^ j * N ≤ stageDim c N j ∧
      (stageDim c N j : ℝ) ≤ (1 - 1 / (c : ℝ)) ^ j * N + c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp [stageDim_zero]
  · exact stageDim_bounds c N j hc

theorem stageDim_bounds_of_strong (c N j : ℕ) (_hc : 1 ≤ c) :
    (1 - 1 / (c : ℝ)) ^ j * N ≤ stageDim c N j ∧
      (stageDim c N j : ℝ) ≤ (1 - 1 / (c : ℝ)) ^ j * N + c :=
  stageDim_bounds_strong c N j

example : @stageDim_bounds_of_strong = @stageDim_bounds := rfl

end Exec

end LinearQuerySynthesis
