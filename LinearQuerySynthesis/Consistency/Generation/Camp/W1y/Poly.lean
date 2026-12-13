import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Prm1
import Mathlib.Analysis.SpecificLimits.Normed

set_option autoImplicit false

/-! Supporting definitions and lemmas (`poly_le_exp`, `clog_pow4`, `J1_le`, `vA2_split`, `sum_pow4`, `fit_ii`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open W1jB Filter Topology

theorem poly_le_exp (d : ℕ) : ∃ C : ℕ, ∀ x : ℕ, (x + 1) ^ d ≤ C * 2 ^ x := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨(N0 + 1) ^ d + 2 ^ d, fun x => ?_⟩
  rcases Nat.lt_or_ge x (N0 + 1) with hx | hx
  · have h1 : (x + 1) ^ d ≤ (N0 + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : 1 ≤ 2 ^ x := Nat.one_le_two_pow
    calc (x + 1) ^ d ≤ (N0 + 1) ^ d := h1
      _ ≤ (N0 + 1) ^ d + 2 ^ d := Nat.le_add_right _ _
      _ = ((N0 + 1) ^ d + 2 ^ d) * 1 := (Nat.mul_one _).symm
      _ ≤ ((N0 + 1) ^ d + 2 ^ d) * 2 ^ x := Nat.mul_le_mul_left _ h2
  · have hr := hN0 x (by omega)
    have hpos : (0 : ℝ) < 2 ^ x := by positivity
    have h3 : ((x : ℝ)) ^ d < 2 ^ x := by
      have := (div_lt_one hpos).1 hr
      exact_mod_cast this
    have h4 : x ^ d < 2 ^ x := by exact_mod_cast h3
    have h5 : (x + 1) ^ d ≤ (2 * x) ^ d := Nat.pow_le_pow_left (by omega) d
    calc (x + 1) ^ d ≤ (2 * x) ^ d := h5
      _ = 2 ^ d * x ^ d := by rw [mul_pow]
      _ ≤ 2 ^ d * 2 ^ x := Nat.mul_le_mul_left _ h4.le
      _ ≤ ((N0 + 1) ^ d + 2 ^ d) * 2 ^ x := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

theorem clog_pow4 : ∃ C : ℕ, ∀ x : ℕ, (Nat.clog 2 (x + 3)) ^ 4 ≤ C * (x + 1) := by
  obtain ⟨C, hC⟩ := poly_le_exp 4
  refine ⟨7 * C, fun x => ?_⟩
  have h1 : (Nat.clog 2 (x + 3)) ^ 4 ≤ (Nat.clog 2 (x + 3) + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 := hC (Nat.clog 2 (x + 3))
  have h3 : 2 ^ Nat.clog 2 (x + 3) ≤ 2 * (x + 3) + 1 := two_pow_clog_le
  have h4 : C * 2 ^ Nat.clog 2 (x + 3) ≤ C * (7 * (x + 1)) := Nat.mul_le_mul_left _ (by omega)
  calc (Nat.clog 2 (x + 3)) ^ 4 ≤ C * 2 ^ Nat.clog 2 (x + 3) := h1.trans h2
    _ ≤ C * (7 * (x + 1)) := h4
    _ = 7 * C * (x + 1) := by ring

theorem J1_le (n : ℕ) : Prm.J n + 1 ≤ 181 * (n + 1) := by have := Prm.J_le n; omega


theorem vA2_split (n p : ℕ) : vA2 n p = (n + 1) + Nat.clog 2 (n + p + 3) := by
  show 1 + n + Nat.clog 2 (n + p + 3) = _; ring

theorem sum_pow4 (a c : ℕ) : (a + c) ^ 4 ≤ 8 * (a ^ 4 + c ^ 4) := by
  nlinarith [sq_nonneg ((a : ℤ) - c), sq_nonneg ((a : ℤ) + c), sq_nonneg ((a : ℤ) ^ 2 - c ^ 2), Nat.zero_le (a * c),
    Nat.zero_le (a ^ 2 * c ^ 2), Nat.zero_le (a ^ 3 * c), Nat.zero_le (a * c ^ 3)]

theorem fit_ii {C17 C13 D4 : ℕ} (h17 : ∀ x : ℕ, (x + 1) ^ 17 ≤ C17 * 2 ^ x) (h13 : ∀ x : ℕ, (x + 1) ^ 13 ≤ C13 * 2 ^ x)
    (hD4 : ∀ x : ℕ, (Nat.clog 2 (x + 3)) ^ 4 ≤ D4 * (x + 1)) (n p : ℕ) :
    (n + 1) ^ 13 * vA2 n p ^ 4 ≤ 8 * (C17 + C13 * D4) * (2 ^ n * (2 ^ n + p)) := by
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hM1 : 1 ≤ 2 ^ n + p := by omega
  have a1 : vA2 n p ^ 4 ≤ 8 * ((n + 1) ^ 4 + (Nat.clog 2 (n + p + 3)) ^ 4) := by
    rw [vA2_split]; exact sum_pow4 _ _
  have a3 : (Nat.clog 2 (n + p + 3)) ^ 4 ≤ D4 * (n + p + 1) := hD4 (n + p)
  have a4 : n + p + 1 ≤ 2 ^ n + p := by have := _root_.LinearQuerySynthesis.IBC.W12f.n1_le_N n; omega
  have a17 := h17 n
  have a13 := h13 n
  generalize Nat.clog 2 (n + p + 3) = c at a1 a3
  generalize vA2 n p = v at a1 ⊢
  generalize 2 ^ n + p = M at a4 hM1 ⊢
  generalize n + p + 1 = B at a3 a4
  generalize 2 ^ n = N at a17 a13 hN1 ⊢
  generalize n + 1 = k at a1 a17 a13 ⊢
  have b1 : k ^ 13 * k ^ 4 ≤ C17 * (N * M) := by
    rw [← pow_add]
    calc k ^ (13 + 4) ≤ C17 * N := a17
      _ ≤ C17 * (N * M) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have b2 : k ^ 13 * c ^ 4 ≤ C13 * D4 * (N * M) := by
    calc k ^ 13 * c ^ 4 ≤ (C13 * N) * (D4 * M) := Nat.mul_le_mul a13 (a3.trans (Nat.mul_le_mul_left _ a4))
      _ = C13 * D4 * (N * M) := by ring
  calc k ^ 13 * v ^ 4 ≤ k ^ 13 * (8 * (k ^ 4 + c ^ 4)) := Nat.mul_le_mul_left _ a1
    _ = 8 * (k ^ 13 * k ^ 4 + k ^ 13 * c ^ 4) := by ring
    _ ≤ 8 * (C17 * (N * M) + C13 * D4 * (N * M)) := Nat.mul_le_mul_left _ (Nat.add_le_add b1 b2)
    _ = 8 * (C17 + C13 * D4) * (N * M) := by ring

theorem fit_iii {C5 C4 : ℕ} (h5 : ∀ x : ℕ, (x + 1) ^ 5 ≤ C5 * 2 ^ x) (h4 : ∀ x : ℕ, (x + 1) ^ 4 ≤ C4 * 2 ^ x)
    (n p : ℕ) : (n + 1) ^ 4 * (n + p + 1) ≤ (C5 + C4) * ((2 ^ n) ^ 2 * (2 ^ n + p)) := by
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have a5 := h5 n
  have a4 := h4 n
  have hb : n + p + 1 = (n + 1) + p := by ring
  rw [hb]
  generalize 2 ^ n = N at a5 a4 hN1 ⊢
  generalize n + 1 = k at a5 a4 ⊢
  have hNN : N ≤ N ^ 2 * (N + p) := by nlinarith
  have hNp : N * p ≤ N ^ 2 * (N + p) := by nlinarith
  have a1 : C5 * N ≤ C5 * (N ^ 2 * (N + p)) := Nat.mul_le_mul_left _ hNN
  have a2 : C4 * (N * p) ≤ C4 * (N ^ 2 * (N + p)) := Nat.mul_le_mul_left _ hNp
  calc k ^ 4 * (k + p) = k ^ 5 + k ^ 4 * p := by ring
    _ ≤ C5 * N + C4 * N * p := Nat.add_le_add a5 (Nat.mul_le_mul_right _ a4)
    _ = C5 * N + C4 * (N * p) := by ring
    _ ≤ C5 * (N ^ 2 * (N + p)) + C4 * (N ^ 2 * (N + p)) := Nat.add_le_add a1 a2
    _ = (C5 + C4) * (N ^ 2 * (N + p)) := by ring

theorem fit_terms {J1 N k b v M C13 Cii Ciii : ℕ} (hJ : J1 ≤ 181 * k) (i1 : k ^ 13 ≤ C13 * N)
    (i2 : k ^ 13 * v ^ 4 ≤ Cii * (N * M)) (i3 : k ^ 4 * b ≤ Ciii * (N ^ 2 * M)) (hNM : N ≤ M) :
    J1 * (N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2 + N * k ^ 12 * b ^ 2 * v ^ 6 + k ^ 3 * b ^ 3 * v ^ 2) ≤
      (181 * C13 + 181 * Cii + 181 * Ciii) * (N ^ 2 * M * b ^ 2 * v ^ 2) := by
  have t1 : J1 * (N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2) ≤ 181 * C13 * (N ^ 2 * M * b ^ 2 * v ^ 2) := by
    calc J1 * (N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2) ≤ (181 * k) * (N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2) := Nat.mul_le_mul_right _ hJ
      _ = 181 * k ^ 13 * (N ^ 2 * b ^ 2 * v ^ 2) := by ring
      _ ≤ 181 * (C13 * N) * (N ^ 2 * b ^ 2 * v ^ 2) := by gcongr
      _ = 181 * C13 * (N ^ 2 * N * b ^ 2 * v ^ 2) := by ring
      _ ≤ 181 * C13 * (N ^ 2 * M * b ^ 2 * v ^ 2) := by gcongr
  have t2 : J1 * (N * k ^ 12 * b ^ 2 * v ^ 6) ≤ 181 * Cii * (N ^ 2 * M * b ^ 2 * v ^ 2) := by
    calc J1 * (N * k ^ 12 * b ^ 2 * v ^ 6) ≤ (181 * k) * (N * k ^ 12 * b ^ 2 * v ^ 6) := Nat.mul_le_mul_right _ hJ
      _ = 181 * (k ^ 13 * v ^ 4) * (N * b ^ 2 * v ^ 2) := by ring
      _ ≤ 181 * (Cii * (N * M)) * (N * b ^ 2 * v ^ 2) := by gcongr
      _ = 181 * Cii * (N ^ 2 * M * b ^ 2 * v ^ 2) := by ring
  have t3 : J1 * (k ^ 3 * b ^ 3 * v ^ 2) ≤ 181 * Ciii * (N ^ 2 * M * b ^ 2 * v ^ 2) := by
    calc J1 * (k ^ 3 * b ^ 3 * v ^ 2) ≤ (181 * k) * (k ^ 3 * b ^ 3 * v ^ 2) := Nat.mul_le_mul_right _ hJ
      _ = 181 * (k ^ 4 * b) * (b ^ 2 * v ^ 2) := by ring
      _ ≤ 181 * (Ciii * (N ^ 2 * M)) * (b ^ 2 * v ^ 2) := by gcongr
      _ = 181 * Ciii * (N ^ 2 * M * b ^ 2 * v ^ 2) := by ring
  calc J1 * (N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2 + N * k ^ 12 * b ^ 2 * v ^ 6 + k ^ 3 * b ^ 3 * v ^ 2)
      = J1 * (N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2) + J1 * (N * k ^ 12 * b ^ 2 * v ^ 6) + J1 * (k ^ 3 * b ^ 3 * v ^ 2) := by ring
    _ ≤ 181 * C13 * (N ^ 2 * M * b ^ 2 * v ^ 2) + 181 * Cii * (N ^ 2 * M * b ^ 2 * v ^ 2) +
        181 * Ciii * (N ^ 2 * M * b ^ 2 * v ^ 2) := Nat.add_le_add (Nat.add_le_add t1 t2) t3
    _ = _ := by ring

/--  **The fit of D12**. -/
theorem bdG_fit : BdG_fit := by
  obtain ⟨C13, h13⟩ := poly_le_exp 13
  obtain ⟨C17, h17⟩ := poly_le_exp 17
  obtain ⟨C5, h5⟩ := poly_le_exp 5
  obtain ⟨C4, h4⟩ := poly_le_exp 4
  obtain ⟨D4, hD4⟩ := clog_pow4
  refine ⟨181 * C13 + 181 * (8 * (C17 + C13 * D4)) + 181 * (C5 + C4), fun n p => ?_⟩
  have hJ := J1_le n
  have i1 : (n + 1) ^ 13 ≤ C13 * 2 ^ n := h13 n
  have i2 := fit_ii h17 h13 hD4 n p
  have i3 := fit_iii h5 h4 n p
  have hNM : 2 ^ n ≤ 2 ^ n + p := Nat.le_add_right _ _
  show (Prm.J n + 1) * ((2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 +
      2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 + (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2) ≤
    _ * ((2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 * vA2 n p ^ 2)
  exact fit_terms hJ i1 i2 i3 hNM

/--  **`BdG` within the `A1` budget** `(p+1)^8 N³ (n+1)^4` (`BdA1 8`). -/
theorem bdG_le_A1 : ∃ k C : ℕ, ∀ n p : ℕ, BdG n p ≤ C * ((p + 1) ^ k * ((2 ^ n) ^ 3 * (n + 1) ^ 4)) := by
  obtain ⟨C16, h16⟩ := poly_le_exp 16
  obtain ⟨C8, h8⟩ := poly_le_exp 8
  refine ⟨8, 3 * 4 ^ 8 * (C8 + C16), fun n p => ?_⟩
  have hN1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hk1 : 1 ≤ n + 1 := by omega
  have hp1 : 1 ≤ p + 1 := by omega
  have hbk : n + p + 1 ≤ (n + 1) * (p + 1) := by nlinarith
  have hvk : vA2 n p ≤ 4 * ((n + 1) * (p + 1)) := by
    have := clog_le_self (n + p + 3)
    have e : vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) := rfl
    nlinarith
  have hk16 := h16 n
  have hk8 := h8 n
  show (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 +
      2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 + (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ _
  generalize vA2 n p = v at hvk ⊢
  generalize n + p + 1 = b at hbk ⊢
  generalize 2 ^ n = N at hN1 hk16 hk8 ⊢
  generalize n + 1 = k at hk1 hbk hvk hk16 hk8 ⊢
  generalize p + 1 = P at hp1 hbk hvk ⊢
  have hkp : 1 ≤ k * P := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨q, hq⟩ : ∃ q, q = 4 * (k * P) := ⟨_, rfl⟩
  rw [← hq] at hvk
  have hb4 : b ≤ q := by omega
  have hq1 : 1 ≤ q := by omega
  have hq8 : ∀ e, e ≤ 8 → q ^ e ≤ 4 ^ 8 * (k ^ 8 * P ^ 8) := fun e he => by
    calc q ^ e ≤ q ^ 8 := Nat.pow_le_pow_right hq1 he
      _ = 4 ^ 8 * (k ^ 8 * P ^ 8) := by rw [hq, mul_pow, mul_pow]
  have T1 : N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2 ≤ N ^ 2 * k ^ 12 * q ^ 4 := by
    calc N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2 ≤ N ^ 2 * k ^ 12 * q ^ 2 * q ^ 2 := by gcongr
      _ = N ^ 2 * k ^ 12 * q ^ 4 := by ring
  have T2 : N * k ^ 12 * b ^ 2 * v ^ 6 ≤ N * k ^ 12 * q ^ 8 := by
    calc N * k ^ 12 * b ^ 2 * v ^ 6 ≤ N * k ^ 12 * q ^ 2 * q ^ 6 := by gcongr
      _ = N * k ^ 12 * q ^ 8 := by ring
  have T3 : k ^ 3 * b ^ 3 * v ^ 2 ≤ k ^ 3 * q ^ 5 := by
    calc k ^ 3 * b ^ 3 * v ^ 2 ≤ k ^ 3 * q ^ 3 * q ^ 2 := by gcongr
      _ = k ^ 3 * q ^ 5 := by ring
  have U1 : N ^ 2 * k ^ 12 * (k ^ 8 * P ^ 8) ≤ C16 * (P ^ 8 * (N ^ 3 * k ^ 4)) := by
    calc N ^ 2 * k ^ 12 * (k ^ 8 * P ^ 8) = (k + 0) ^ 16 * (N ^ 2 * k ^ 4 * P ^ 8) := by ring
      _ ≤ (C16 * N) * (N ^ 2 * k ^ 4 * P ^ 8) := Nat.mul_le_mul_right _ (by simpa using hk16)
      _ = C16 * (P ^ 8 * (N ^ 3 * k ^ 4)) := by ring
  have U2 : N * k ^ 12 * (k ^ 8 * P ^ 8) ≤ C16 * (P ^ 8 * (N ^ 3 * k ^ 4)) := by
    calc N * k ^ 12 * (k ^ 8 * P ^ 8) = (k + 0) ^ 16 * (N * k ^ 4 * P ^ 8) := by ring
      _ ≤ (C16 * N) * (N * k ^ 4 * P ^ 8) := Nat.mul_le_mul_right _ (by simpa using hk16)
      _ = C16 * (P ^ 8 * (N ^ 2 * k ^ 4)) := by ring
      _ ≤ C16 * (P ^ 8 * (N ^ 3 * k ^ 4)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hN1 (by norm_num))))
  have U3 : k ^ 3 * (k ^ 8 * P ^ 8) ≤ C8 * (P ^ 8 * (N ^ 3 * k ^ 4)) := by
    calc k ^ 3 * (k ^ 8 * P ^ 8) = (k + 0) ^ 8 * (k ^ 3 * P ^ 8) := by ring
      _ ≤ (C8 * N) * (k ^ 3 * P ^ 8) := Nat.mul_le_mul_right _ (by simpa using hk8)
      _ ≤ (C8 * N ^ 3) * (k ^ 4 * P ^ 8) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) N))
            (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk1 (by norm_num)))
      _ = C8 * (P ^ 8 * (N ^ 3 * k ^ 4)) := by ring
  have V1 : N ^ 2 * k ^ 12 * b ^ 2 * v ^ 2 ≤ 4 ^ 8 * (C16 * (P ^ 8 * (N ^ 3 * k ^ 4))) := by
    calc _ ≤ N ^ 2 * k ^ 12 * q ^ 4 := T1
      _ ≤ N ^ 2 * k ^ 12 * (4 ^ 8 * (k ^ 8 * P ^ 8)) := Nat.mul_le_mul_left _ (hq8 4 (by norm_num))
      _ = 4 ^ 8 * (N ^ 2 * k ^ 12 * (k ^ 8 * P ^ 8)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ U1
  have V2 : N * k ^ 12 * b ^ 2 * v ^ 6 ≤ 4 ^ 8 * (C16 * (P ^ 8 * (N ^ 3 * k ^ 4))) := by
    calc _ ≤ N * k ^ 12 * q ^ 8 := T2
      _ ≤ N * k ^ 12 * (4 ^ 8 * (k ^ 8 * P ^ 8)) := Nat.mul_le_mul_left _ (hq8 8 le_rfl)
      _ = 4 ^ 8 * (N * k ^ 12 * (k ^ 8 * P ^ 8)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ U2
  have V3 : k ^ 3 * b ^ 3 * v ^ 2 ≤ 4 ^ 8 * (C8 * (P ^ 8 * (N ^ 3 * k ^ 4))) := by
    calc _ ≤ k ^ 3 * q ^ 5 := T3
      _ ≤ k ^ 3 * (4 ^ 8 * (k ^ 8 * P ^ 8)) := Nat.mul_le_mul_left _ (hq8 5 (by norm_num))
      _ = 4 ^ 8 * (k ^ 3 * (k ^ 8 * P ^ 8)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ U3
  generalize P ^ 8 * (N ^ 3 * k ^ 4) = X at V1 V2 V3 ⊢
  calc _ ≤ 4 ^ 8 * (C16 * X) + 4 ^ 8 * (C16 * X) + 4 ^ 8 * (C8 * X) := Nat.add_le_add (Nat.add_le_add V1 V2) V3
    _ ≤ 4 ^ 8 * (C16 * X) + 4 ^ 8 * (C16 * X) + 4 ^ 8 * (C8 * X) + 4 ^ 8 * (2 * (C8 * X) + C16 * X) :=
        Nat.le_add_right _ _
    _ = 3 * 4 ^ 8 * (C8 + C16) * X := by ring

end W1y

end IBC

end LinearQuerySynthesis

