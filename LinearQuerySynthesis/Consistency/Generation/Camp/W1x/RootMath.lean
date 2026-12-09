import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt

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

namespace W1x

open Exec Gen W1jB

theorem halfAngle_step (pr C S : ℕ) :
    (qsqrt pr ((1 + (C : ℚ) / 2 ^ pr) / 2),
      rndQ pr (((S : ℚ) / 2 ^ pr) / (2 * qsqrt pr ((1 + (C : ℚ) / 2 ^ pr) / 2)))) =
    ((Nat.sqrt ((2 ^ pr + C) * 2 ^ pr / 2) : ℚ) / 2 ^ pr,
      ((S * 2 ^ pr / (2 * Nat.sqrt ((2 ^ pr + C) * 2 ^ pr / 2)) : ℕ) : ℚ) / 2 ^ pr) := by
  have hP : (2 : ℚ) ^ pr ≠ 0 := by positivity
  have hx : (1 + (C : ℚ) / 2 ^ pr) / 2 * 4 ^ pr = (((2 ^ pr + C) * 2 ^ pr : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by
    rw [show (4 : ℚ) ^ pr = 2 ^ pr * 2 ^ pr by rw [← mul_pow]; norm_num]
    push_cast
    field_simp
  have hq : qsqrt pr ((1 + (C : ℚ) / 2 ^ pr) / 2) = (Nat.sqrt ((2 ^ pr + C) * 2 ^ pr / 2) : ℚ) / 2 ^ pr := by
    unfold qsqrt
    rw [hx, Nat.floor_div_eq_div]
  rw [hq]
  refine Prod.ext rfl ?_
  show rndQ pr _ = _
  set C' := Nat.sqrt ((2 ^ pr + C) * 2 ^ pr / 2) with hC'
  have hy : ((S : ℚ) / 2 ^ pr) / (2 * ((C' : ℚ) / 2 ^ pr)) * 2 ^ pr =
      ((S * 2 ^ pr : ℕ) : ℚ) / ((2 * C' : ℕ) : ℚ) := by
    rcases Nat.eq_zero_or_pos C' with h0 | h0
    · rw [h0]; simp
    · have : (C' : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
  unfold rndQ
  rw [hy, Rat.floor_natCast_div_natCast, ← Int.natCast_div, Int.cast_natCast]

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
    exact halfAngle_step pr _ _

theorem rootQ_re (pr s : ℕ) : (rootQ pr (s + 3)).re = (halfAngle pr (s + 1)).1 := by
  simp [rootQ]

theorem rootQ_im (pr s : ℕ) : (rootQ pr (s + 3)).im = (halfAngle pr (s + 1)).2 := by
  simp [rootQ]

theorem rre_eq (pr s : ℕ) : AngC.rre pr (s + 3) = ((rC (2 ^ pr) (s + 1)).1 : ℤ) := by
  unfold AngC.rre numQ
  rw [rootQ_re, halfAngle_rC, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ pr ≠ 0), Int.floor_natCast]

theorem rim_eq (pr s : ℕ) : AngC.rim pr (s + 3) = ((rC (2 ^ pr) (s + 1)).2 : ℤ) := by
  unfold AngC.rim numQ
  rw [rootQ_im, halfAngle_rC, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ pr ≠ 0), Int.floor_natCast]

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

theorem pow_cases (pr : ℕ) : 2 ^ pr = 1 ∨ 2 ∣ 2 ^ pr := by
  rcases pr with _ | k
  · left; rfl
  · right; exact dvd_pow_self 2 (by omega)

/-- `P ≤ 2 ⌊√⌊(P + C) P / 2⌋⌋` when the root is nonzero (`P = 1` or `P` even). -/
theorem two_root_ge (P C : ℕ) (hP : P = 1 ∨ 2 ∣ P) (h0 : 0 < Nat.sqrt ((P + C) * P / 2)) :
    P ≤ 2 * Nat.sqrt ((P + C) * P / 2) := by
  rcases hP with hP | ⟨Q, hQ⟩
  · omega
  · have h1 : Q ≤ Nat.sqrt ((P + C) * P / 2) := by
      rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by norm_num)]
      subst hQ
      nlinarith
    omega

theorem rC_step_le (P C S : ℕ) (hP : P = 1 ∨ 2 ∣ P) (hC : C ≤ P) (hS : S ≤ P) :
    Nat.sqrt ((P + C) * P / 2) ≤ P ∧ S * P / (2 * Nat.sqrt ((P + C) * P / 2)) ≤ P := by
  have hN : (P + C) * P / 2 ≤ P * P := by
    apply Nat.div_le_of_le_mul
    nlinarith
  refine ⟨(Nat.sqrt_le_sqrt hN).trans (Nat.sqrt_eq P).le, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.sqrt ((P + C) * P / 2)) with h0 | h0
  · rw [h0]; simp
  · have h2 := two_root_ge P C hP h0
    have hP0 : 0 < P := by
      rcases hP with hP | hP
      · omega
      · rcases Nat.eq_zero_or_pos P with h | h
        · subst h; simp at h0
        · exact h
    calc S * P / (2 * Nat.sqrt ((P + C) * P / 2)) ≤ S * P / P := Nat.div_le_div_left h2 hP0
      _ = S := Nat.mul_div_cancel S hP0
      _ ≤ P := hS

/-- **The recurrence stays below the scale**: `C_n, S_n ≤ 2^pr`. -/
theorem rC_le (pr : ℕ) : ∀ n, (rC (2 ^ pr) n).1 ≤ 2 ^ pr ∧ (rC (2 ^ pr) n).2 ≤ 2 ^ pr
  | 0 => ⟨Nat.zero_le _, le_rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := rC_le pr n
    exact rC_step_le (2 ^ pr) _ _ (pow_cases pr) h1 h2

/-- **The Newton start `P` is admissible** for `N = ⌊(P + C) P / 2⌋`. -/
theorem newton_hyp (P C : ℕ) (hP : P = 1 ∨ 2 ∣ P) (hC : C ≤ P) :
    (P + C) * P / 2 < (P + 1) * (P + 1) ∧ (P * P ≤ 4 * ((P + C) * P / 2) ∨ P ≤ 1) := by
  have hN : (P + C) * P / 2 ≤ P * P := by
    apply Nat.div_le_of_le_mul
    nlinarith
  refine ⟨by nlinarith, ?_⟩
  rcases hP with hP | ⟨Q, hQ⟩
  · right; omega
  · left
    have h1 : P * P ≤ (P + C) * P := Nat.mul_le_mul_right _ (by omega)
    have h2 : P * P / 2 ≤ (P + C) * P / 2 := Nat.div_le_div_right h1
    have h3 : P * P = 2 * (2 * (Q * Q)) := by subst hQ; ring
    omega

theorem size_le_of_le_sq (pr N : ℕ) (h : N ≤ 2 ^ pr * 2 ^ pr) : Nat.size N ≤ 2 * pr + 1 := by
  apply Nat.size_le.2
  have : 2 ^ pr * 2 ^ pr = 2 ^ (2 * pr) := by rw [← pow_add]; ring_nf
  have h2 : 2 ^ (2 * pr + 1) = 2 * 2 ^ (2 * pr) := by rw [pow_succ]; ring
  have h3 : 1 ≤ 2 ^ (2 * pr) := Nat.one_le_two_pow
  omega

/-- **The counting step**: `2 + min (j+1) ⌊log₂ T⌋ = 2 + min j ⌊log₂ T⌋ + [0 < ⌊T / 2^(j+1)⌋]`. -/
theorem lg_step (T j : ℕ) :
    2 + min (j + 1) (Nat.log 2 T) = 2 + min j (Nat.log 2 T) + (if 0 < T / 2 ^ (j + 1) then 1 else 0) := by
  by_cases h : j + 1 ≤ Nat.log 2 T
  · have hT : T ≠ 0 := by
      intro h0; subst h0; simp at h
    have h1 : 2 ^ (j + 1) ≤ T :=
      (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.pow_log_le_self 2 hT)
    have h2 : 0 < T / 2 ^ (j + 1) := Nat.div_pos h1 (by positivity)
    simp only [h2, ↓reduceIte]
    omega
  · have h1 : T < 2 ^ (j + 1) :=
      lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) T)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.div_eq_of_lt h1]
    simp only [lt_irrefl, ↓reduceIte]
    omega

theorem div_pow_succ (T j : ℕ) : T / 2 ^ j / 2 = T / 2 ^ (j + 1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

theorem log_le_self' (T : ℕ) : Nat.log 2 T ≤ T :=
  (Nat.log_le_self 2 T)

end W1x

end IBC

end LinearQuerySynthesis

