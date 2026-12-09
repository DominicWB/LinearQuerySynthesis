import LinearQuerySynthesis.FbCirc.AngleCirc
import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
set_option autoImplicit false

/-!
The angle constants `AngC.rre prec K`, `AngC.rim prec K` are the numerators at scale `2^prec` of
`rootQ prec K` (`1`, `-1`, then the half-angle table `halfAngle prec (K - 2)`).

* `hQ b k`: the half-angle chain on integers at every precision `b` (also `b = 0`):
  `C' = Nat.sqrt ((2^b + C) 2^b / 2)`, `S' = S 2^b / (2 C')`, started at `(0, 2^b)`;
  `hQ_bd`: `C, S ≤ 2^b`.
* `halfAngle_hQ`: `Exec.halfAngle b k = (C_k / 2^b, S_k / 2^b)`.
* `rre_eq`, `rim_eq`: `AngC.rre b K = rreZ b K`, `AngC.rim b K = rimZ b K` (closed integer forms).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5q

open Exec

/-- One step of the integer half-angle chain at `b` bits (every `b`, also `b = 0`). -/
def hStepQ (b : ℕ) (q : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.sqrt ((2 ^ b + q.1) * 2 ^ b / 2), q.2 * 2 ^ b / (Nat.sqrt ((2 ^ b + q.1) * 2 ^ b / 2) * 2))

/-- **The half-angle chain at `b` bits, scaled by `2^b`.** -/
def hQ (b : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 2 ^ b)
  | k + 1 => hStepQ b (hQ b k)

theorem hStepQ_bd {b : ℕ} {q : ℕ × ℕ} (h1 : q.1 ≤ 2 ^ b) (h2 : q.2 ≤ 2 ^ b) :
    (hStepQ b q).1 ≤ 2 ^ b ∧ (hStepQ b q).2 ≤ q.2 := by
  unfold hStepQ
  obtain ⟨C, S⟩ := q
  simp only at h1 h2 ⊢
  have hP : 0 < 2 ^ b := Nat.two_pow_pos b
  have hN : (2 ^ b + C) * 2 ^ b / 2 ≤ 2 ^ b * 2 ^ b := by
    have : (2 ^ b + C) * 2 ^ b ≤ 2 * (2 ^ b * 2 ^ b) := by nlinarith
    omega
  have hc1 : Nat.sqrt ((2 ^ b + C) * 2 ^ b / 2) ≤ 2 ^ b := by
    calc Nat.sqrt ((2 ^ b + C) * 2 ^ b / 2) ≤ Nat.sqrt (2 ^ b * 2 ^ b) := Nat.sqrt_le_sqrt hN
      _ = 2 ^ b := Nat.sqrt_eq _
  refine ⟨hc1, ?_⟩
  generalize hc : Nat.sqrt ((2 ^ b + C) * 2 ^ b / 2) = c at hc1
  rcases Nat.eq_zero_or_pos c with h0 | hcpos
  · subst h0; simp
  have hPc : 2 ^ b ≤ c * 2 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; simp; omega
    · obtain ⟨H, hH⟩ : ∃ H, 2 ^ b = 2 * H := ⟨2 ^ (b - 1), by rw [← pow_succ']; congr 1; omega⟩
      have hHc : H ≤ c := by
        rw [← hc, Nat.le_sqrt, hH]
        have e : (2 * H + C) * (2 * H) / 2 = (2 * H + C) * H := by
          rw [show (2 * H + C) * (2 * H) = 2 * ((2 * H + C) * H) by ring]; omega
        rw [e]; nlinarith
      omega
  calc S * 2 ^ b / (c * 2) ≤ S * 2 ^ b / 2 ^ b := Nat.div_le_div_left hPc hP
    _ = S := Nat.mul_div_cancel S hP

theorem hQ_bd (b : ℕ) : ∀ k, (hQ b k).1 ≤ 2 ^ b ∧ (hQ b k).2 ≤ 2 ^ b
  | 0 => by simp [hQ]
  | k + 1 => by
    obtain ⟨h1, h2⟩ := hQ_bd b k
    obtain ⟨h3, h4⟩ := hStepQ_bd (b := b) h1 h2
    exact ⟨h3, h4.trans h2⟩

/-- **The half-angle table on integers**, at every precision. -/
theorem halfAngle_hQ (b : ℕ) :
    ∀ k, Exec.halfAngle b k = (((hQ b k).1 : ℚ) / 2 ^ b, ((hQ b k).2 : ℚ) / 2 ^ b)
  | 0 => by
    simp [Exec.halfAngle, hQ]
  | k + 1 => by
    have ih := halfAngle_hQ b k
    simp only [Exec.halfAngle, ih]
    show (Exec.qsqrt b ((1 + ((hQ b k).1 : ℚ) / 2 ^ b) / 2), Exec.rndQ b (((hQ b k).2 : ℚ) / 2 ^ b /
      (2 * Exec.qsqrt b ((1 + ((hQ b k).1 : ℚ) / 2 ^ b) / 2)))) = _
    have hq : Exec.qsqrt b ((1 + ((hQ b k).1 : ℚ) / 2 ^ b) / 2) =
        ((hQ b (k + 1)).1 : ℚ) / 2 ^ b := by
      unfold Exec.qsqrt
      congr 2
      show _ = Nat.sqrt ((2 ^ b + (hQ b k).1) * 2 ^ b / 2)
      congr 1
      have e4 : ((1 + ((hQ b k).1 : ℚ) / 2 ^ b) / 2 * 4 ^ b) =
          (((2 ^ b + (hQ b k).1) * 2 ^ b : ℕ) : ℚ) / ((2 : ℕ) : ℚ) := by
        rw [show (4 : ℚ) ^ b = 2 ^ b * 2 ^ b by rw [← mul_pow]; norm_num]
        push_cast
        field_simp
      rw [e4, Nat.floor_div_eq_div]
    rw [hq]
    congr 1
    set c := (hQ b (k + 1)).1 with hc
    unfold Exec.rndQ
    have e5 : ((hQ b k).2 : ℚ) / 2 ^ b / (2 * ((c : ℚ) / 2 ^ b)) * 2 ^ b =
        ((((hQ b k).2 * 2 ^ b : ℕ) : ℤ) : ℚ) / ((c * 2 : ℕ) : ℚ) := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0]; simp
      · have : (0 : ℚ) < c := by exact_mod_cast h0
        push_cast
        field_simp
    rw [e5, Rat.floor_intCast_div_natCast, ← Int.natCast_div]
    show _ = (((hStepQ b (hQ b k)).2 : ℕ) : ℚ) / 2 ^ b
    rfl

/-! ### The angle constants in closed form -/

/-- The real numerators: `2^b`, `-2^b`, then the chain. -/
def rreZ (b K : ℕ) : ℤ := if K = 0 then 2 ^ b else if K = 1 then 0 - 2 ^ b else ((hQ b (K - 2)).1 : ℤ)

/-- The imaginary numerators: `0`, `0`, then the chain. -/
def rimZ (b K : ℕ) : ℤ := if K < 2 then 0 else ((hQ b (K - 2)).2 : ℤ)

theorem floor_pow_two (b : ℕ) : ⌊(2 : ℚ) ^ b⌋ = 2 ^ b := by
  have : (((2 : ℤ) ^ b : ℤ) : ℚ) = (2 : ℚ) ^ b := by push_cast; ring
  rw [← this, Int.floor_intCast]

theorem floor_nat_div_mul (b x : ℕ) : ⌊(x : ℚ) / 2 ^ b * 2 ^ b⌋ = (x : ℤ) := by
  rw [div_mul_cancel₀ _ (by positivity), Int.floor_natCast]

theorem rre_eq (b K : ℕ) : AngC.rre b K = rreZ b K := by
  unfold AngC.rre Exec.numQ rreZ Exec.rootQ
  rcases Nat.lt_or_ge K 2 with hK | hK
  · interval_cases K
    · simp [floor_pow_two]
    · simp only [one_ne_zero, ite_false, ite_true, QC.neg_re, QC.one_re, zero_sub]
      have : (-1 : ℚ) * 2 ^ b = (((-(2 : ℤ) ^ b) : ℤ) : ℚ) := by push_cast; ring
      rw [this, Int.floor_intCast]
  · have h0 : K ≠ 0 := by omega
    have h1 : K ≠ 1 := by omega
    simp only [h0, h1, ite_false, halfAngle_hQ]
    exact floor_nat_div_mul b _

theorem rim_eq (b K : ℕ) : AngC.rim b K = rimZ b K := by
  unfold AngC.rim Exec.numQ rimZ Exec.rootQ
  rcases Nat.lt_or_ge K 2 with hK | hK
  · interval_cases K
    · simp
    · simp
  · have h0 : K ≠ 0 := by omega
    have h1 : K ≠ 1 := by omega
    have h2 : ¬ K < 2 := by omega
    simp only [h0, h1, h2, ite_false, halfAngle_hQ]
    exact floor_nat_div_mul b _

end W5q

end LP

end IBC

end LinearQuerySynthesis
