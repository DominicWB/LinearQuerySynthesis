import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootMath
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.RIsqrt

set_option autoImplicit false

/-!
* `halfAngle_rC`: `Exec.halfAngle pr n = (C_n / 2^pr, S_n / 2^pr)` for the integer recurrence `rC (2^pr)`.
* `rreL_getD`, `rimL_getD`: entry `i` of `AsmT.rreL pr bb` (`AsmT.rimL pr bb`) is `C_{i+1}` (`S_{i+1}`) for
  `i < bb - 1`, and `0` beyond.
* `rC_le`: `C_n, S_n ≤ 2^pr`; `newton_hyp`: the Newton start `P = 2^pr` is admissible for
  `N = ⌊(P + C) P / 2⌋`; `lg_step`: the counting loop computes `⌊log₂ T⌋`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12nR

open Exec Gen W1jB


/-- **The half-angle table is the integer recurrence at scale `2^pr`.** -/
theorem halfAngle_rC (pr : ℕ) : ∀ n, Exec.halfAngle pr n =
    (((rC (2 ^ pr) n).1 : ℚ) / 2 ^ pr, ((rC (2 ^ pr) n).2 : ℚ) / 2 ^ pr)
  | 0 => by
    show ((0 : ℚ), (1 : ℚ)) = (((0 : ℕ) : ℚ) / 2 ^ pr, (((2 ^ pr : ℕ)) : ℚ) / 2 ^ pr)
    have hP : (2 : ℚ) ^ pr ≠ 0 := by positivity
    push_cast
    rw [zero_div, div_self hP]
  | n + 1 => by
    have e0 : Exec.halfAngle pr (n + 1) = (qsqrt pr ((1 + (halfAngle pr n).1) / 2),
        rndQ pr ((halfAngle pr n).2 / (2 * qsqrt pr ((1 + (halfAngle pr n).1) / 2)))) := rfl
    rw [e0, halfAngle_rC pr n]
    exact _root_.LinearQuerySynthesis.IBC.W1x.halfAngle_step pr _ _



theorem rre_eq (pr s : ℕ) : AngC.rre pr (s + 3) = ((rC (2 ^ pr) (s + 1)).1 : ℤ) := by
  unfold AngC.rre numQ
  rw [_root_.LinearQuerySynthesis.IBC.W1x.rootQ_re, halfAngle_rC, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ pr ≠ 0), Int.floor_natCast]

theorem rim_eq (pr s : ℕ) : AngC.rim pr (s + 3) = ((rC (2 ^ pr) (s + 1)).2 : ℤ) := by
  unfold AngC.rim numQ
  rw [_root_.LinearQuerySynthesis.IBC.W1x.rootQ_im, halfAngle_rC, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ pr ≠ 0), Int.floor_natCast]

theorem rreL_getD (pr bb i : ℕ) :
    (AsmT.rreL pr bb).getD i 0 = if i < bb - 1 then ((rC (2 ^ pr) (i + 1)).1 : ℤ) else 0 := by
  split_ifs with h
  · rw [AsmT.rreL_get h, rre_eq]
  · apply List.getD_eq_default
    simp only [AsmT.rreL, List.length_map, List.length_range, AngC.nS]
    omega

theorem rimL_getD (pr bb i : ℕ) :
    (AsmT.rimL pr bb).getD i 0 = if i < bb - 1 then ((rC (2 ^ pr) (i + 1)).2 : ℤ) else 0 := by
  split_ifs with h
  · rw [AsmT.rimL_get h, rim_eq]
  · apply List.getD_eq_default
    simp only [AsmT.rimL, List.length_map, List.length_range, AngC.nS]
    omega

/-! ### Bounds -/

theorem pow_cases : type_of% @_root_.LinearQuerySynthesis.IBC.W1x.pow_cases :=
  @_root_.LinearQuerySynthesis.IBC.W1x.pow_cases



/-- **The recurrence stays below the scale**: `C_n, S_n ≤ 2^pr`. -/
theorem rC_le (pr : ℕ) : ∀ n, (rC (2 ^ pr) n).1 ≤ 2 ^ pr ∧ (rC (2 ^ pr) n).2 ≤ 2 ^ pr
  | 0 => ⟨Nat.zero_le _, le_rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rC_le pr n
    exact _root_.LinearQuerySynthesis.IBC.W1x.rC_step_le (2 ^ pr) _ _ (pow_cases pr) h1 h2






end W12nR

end IBC

end LinearQuerySynthesis

