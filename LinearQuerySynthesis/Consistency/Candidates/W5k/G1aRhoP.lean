import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDec2
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPure
set_option autoImplicit false

/-!
`rho b = sqrt (NN b)` with `NN b = 2^(2b-1)` (`0` for `b = 0`). Round `u = 1, …, b` computes
`rrU u = sqrt (NN / 4^(b-u))` from `rrU` and the remainder `remU`: with
`A = 4 remU + dU u` and `B = 4 rrU + 1`, the new bit is `[B ≤ A]`, `rrU u = 2 rrU + [B ≤ A]`
and `remU u = A - [B ≤ A] B`. The comparison and the subtraction run bit by bit (a borrow chain).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-! ## Integer square roots -/

theorem sqrt_div4 (n : ℕ) : Nat.sqrt (n / 4) = Nat.sqrt n / 2 := by
  symm
  rw [Nat.eq_sqrt]
  have h1 := Nat.sqrt_le n
  have h2 := Nat.lt_succ_sqrt n
  generalize Nat.sqrt n = s at h1 h2
  have h3 : s / 2 * 2 ≤ s := Nat.div_mul_le_self s 2
  have h4 : s < (s / 2 + 1) * 2 := by omega
  constructor
  · rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc s / 2 * (s / 2) * 4 = (s / 2 * 2) * (s / 2 * 2) := by ring
      _ ≤ s * s := Nat.mul_le_mul h3 h3
      _ ≤ n := h1
  · rw [Nat.div_lt_iff_lt_mul (by norm_num)]
    have h5 : s + 1 ≤ (s / 2 + 1) * 2 := h4
    calc n < (s + 1) * (s + 1) := h2
      _ ≤ ((s / 2 + 1) * 2) * ((s / 2 + 1) * 2) := Nat.mul_le_mul h5 h5
      _ = (s / 2 + 1) * (s / 2 + 1) * 4 := by ring

/-- The radicand of `rho b`. -/
def NN (b : ℕ) : ℕ := if b = 0 then 0 else 2 ^ (2 * b - 1)

theorem rho_NN (b : ℕ) : WiredRowsFinish.rho b = Nat.sqrt (NN b) := by
  rw [rho_eq_sqrt]; unfold NN; split_ifs <;> simp

theorem NN_lt (b : ℕ) : NN b < 4 ^ b := by
  unfold NN; split_ifs with h
  · positivity
  · rw [show (4 : ℕ) ^ b = 2 ^ (2 * b) by rw [pow_mul]; norm_num]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- The root after round `u` (of `NN / 4^(b-u)`). -/
def rrU (b u : ℕ) : ℕ := Nat.sqrt (NN b / 4 ^ (b - u))

/-- The remainder after round `u`. -/
def remU (b u : ℕ) : ℕ := NN b / 4 ^ (b - u) - rrU b u * rrU b u

/-- The two bits of `NN` brought down in round `u`. -/
def dU (u : ℕ) : ℕ := if u = 1 then 2 else 0

/-- The minuend of round `u`. -/
def AU (b u : ℕ) : ℕ := if u = 0 then 0 else 4 * remU b (u - 1) + dU u

/-- The subtrahend of round `u`. -/
def BU (b u : ℕ) : ℕ := if u = 0 then 0 else 4 * rrU b (u - 1) + 1

/-- The new bit of round `u`. -/
def cU (b u : ℕ) : ℕ := if BU b u ≤ AU b u then 1 else 0

theorem rrU_zero (b : ℕ) : rrU b 0 = 0 := by
  unfold rrU; simp [Nat.div_eq_of_lt (NN_lt b)]

theorem remU_zero (b : ℕ) : remU b 0 = 0 := by
  unfold remU; rw [rrU_zero]; simp [Nat.div_eq_of_lt (NN_lt b)]

theorem rrU_b (b : ℕ) : rrU b b = WiredRowsFinish.rho b := by
  rw [rho_NN]; unfold rrU; simp

theorem rr_sq_le (b u : ℕ) : rrU b u * rrU b u ≤ NN b / 4 ^ (b - u) := Nat.sqrt_le _

theorem rem_le (b u : ℕ) : remU b u ≤ 2 * rrU b u := by
  have h := Nat.lt_succ_sqrt (NN b / 4 ^ (b - u))
  have hr : remU b u = NN b / 4 ^ (b - u) - rrU b u * rrU b u := rfl
  have hs : Nat.sqrt (NN b / 4 ^ (b - u)) = rrU b u := rfl
  rw [hs] at h; rw [hr]
  generalize NN b / 4 ^ (b - u) = n at *
  generalize rrU b u = s at *
  have e : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by ring
  rw [Nat.succ_eq_add_one, e] at h
  omega

theorem rrU_lt (b u : ℕ) (hu : u ≤ b) : rrU b u < 2 ^ u := by
  unfold rrU
  rw [Nat.sqrt_lt']
  have e1 : (2 ^ u) ^ 2 = 4 ^ u := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have e2 : 4 ^ u * 4 ^ (b - u) = 4 ^ b := by rw [← pow_add]; congr 1; omega
  rw [e1, Nat.div_lt_iff_lt_mul (by positivity), e2]
  exact NN_lt b

/-- The round recurrence. -/
theorem round_step (b u : ℕ) (hu : 1 ≤ u) (hub : u ≤ b) :
    rrU b u = 2 * rrU b (u - 1) + cU b u ∧ remU b u = AU b u - cU b u * BU b u := by
  have hj : b - (u - 1) = b - u + 1 := by omega
  have hn' : NN b / 4 ^ (b - (u - 1)) = NN b / 4 ^ (b - u) / 4 := by
    rw [hj, pow_succ, ← Nat.div_div_eq_div_mul]
  have hd : NN b / 4 ^ (b - u) % 4 = dU u := by
    have hb : b ≠ 0 := by omega
    have e : NN b / 4 ^ (b - u) = 2 ^ (2 * u - 1) := by
      unfold NN
      simp only [hb, ↓reduceIte]
      rw [show (4 : ℕ) ^ (b - u) = 2 ^ (2 * (b - u)) by rw [pow_mul]; norm_num,
        Nat.pow_div (by omega) (by norm_num)]
      congr 1; omega
    rw [e]; unfold dU
    by_cases h1 : u = 1
    · simp only [h1, ↓reduceIte]; norm_num
    · simp only [h1, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, 2 * u - 1 = k + 2 := ⟨2 * u - 3, by omega⟩
      rw [hk, pow_add]; norm_num
  have hq : rrU b (u - 1) = rrU b u / 2 := by unfold rrU; rw [hn', sqrt_div4]
  have hrem' : remU b (u - 1) = NN b / 4 ^ (b - u) / 4 - rrU b (u - 1) * rrU b (u - 1) := by
    unfold remU; rw [hn']
  have hqq : rrU b (u - 1) * rrU b (u - 1) ≤ NN b / 4 ^ (b - u) / 4 := by rw [← hn']; exact rr_sq_le b (u - 1)
  have h1 := rr_sq_le b u
  have h2 : NN b / 4 ^ (b - u) < (rrU b u + 1) * (rrU b u + 1) := Nat.lt_succ_sqrt _
  have hA : AU b u = 4 * remU b (u - 1) + dU u := by unfold AU; simp only [show u ≠ 0 by omega, ↓reduceIte]
  have hB : BU b u = 4 * rrU b (u - 1) + 1 := by unfold BU; simp only [show u ≠ 0 by omega, ↓reduceIte]
  have hremu : remU b u = NN b / 4 ^ (b - u) - rrU b u * rrU b u := rfl
  rw [show b - u = b - u from rfl] at h1
  unfold cU; rw [hA, hB]
  generalize NN b / 4 ^ (b - u) = n at *
  generalize rrU b u = s at *
  generalize rrU b (u - 1) = q at *
  generalize remU b (u - 1) = r' at *
  generalize remU b u = r at *
  generalize dU u = d at *
  have hn4 : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have e1 : (2 * q + 1) * (2 * q + 1) = 4 * (q * q) + 4 * q + 1 := by ring
  have e0 : (2 * q) * (2 * q) = 4 * (q * q) := by ring
  rcases Nat.lt_or_ge (s % 2) 1 with h0 | h0
  · have hs' : s = 2 * q := by omega
    subst hs'
    have hlt : ¬ (4 * q + 1 ≤ 4 * r' + d) := by
      rw [show 2 * q + 1 = 2 * q + 1 from rfl, e1] at h2; omega
    simp only [hlt, ↓reduceIte]
    refine ⟨by omega, ?_⟩
    rw [hremu, e0]; omega
  · have hs' : s = 2 * q + 1 := by omega
    subst hs'
    have hle : 4 * q + 1 ≤ 4 * r' + d := by rw [e1] at h1; omega
    simp only [hle, ↓reduceIte]
    refine ⟨trivial, ?_⟩
    rw [hremu, e1]; omega

/-! ## Bit-serial comparison and subtraction -/

/-- The borrow into bit `p` of `A - B`. -/
def binF (A B p : ℕ) : ℕ := if A % 2 ^ p < B % 2 ^ p then 1 else 0

theorem binF_succ (A B p : ℕ) :
    binF A B (p + 1) = if A / 2 ^ p % 2 < B / 2 ^ p % 2 + binF A B p then 1 else 0 := by
  unfold binF
  have hA : A % 2 ^ (p + 1) = A % 2 ^ p + 2 ^ p * (A / 2 ^ p % 2) := by
    rw [pow_succ, Nat.mod_mul, Nat.add_comm]
  have hB : B % 2 ^ (p + 1) = B % 2 ^ p + 2 ^ p * (B / 2 ^ p % 2) := by
    rw [pow_succ, Nat.mod_mul, Nat.add_comm]
  rw [hA, hB]
  have ha : A / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hb : B / 2 ^ p % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hx : A % 2 ^ p < 2 ^ p := Nat.mod_lt _ (by positivity)
  have hy : B % 2 ^ p < 2 ^ p := Nat.mod_lt _ (by positivity)
  generalize A / 2 ^ p % 2 = a at ha ⊢
  generalize B / 2 ^ p % 2 = b' at hb ⊢
  generalize A % 2 ^ p = x at hx ⊢
  generalize B % 2 ^ p = y at hy ⊢
  generalize 2 ^ p = P at hx hy ⊢
  interval_cases a <;> interval_cases b' <;> by_cases hxy : x < y <;> simp [hxy] <;> nlinarith

theorem sub_bit (A B p : ℕ) (h : B ≤ A) :
    (A - B) / 2 ^ p % 2 = (A / 2 ^ p % 2 + B / 2 ^ p % 2 + binF A B p) % 2 := by
  have hP : 0 < 2 ^ p := by positivity
  have hd : (A - B) / 2 ^ p = A / 2 ^ p - B / 2 ^ p - binF A B p := by
    unfold binF
    have eA := Nat.div_add_mod A (2 ^ p)
    have eB := Nat.div_add_mod B (2 ^ p)
    have hx : A % 2 ^ p < 2 ^ p := Nat.mod_lt _ hP
    have hy : B % 2 ^ p < 2 ^ p := Nat.mod_lt _ hP
    generalize A / 2 ^ p = qa at eA ⊢
    generalize B / 2 ^ p = qb at eB ⊢
    generalize A % 2 ^ p = x at eA hx ⊢
    generalize B % 2 ^ p = y at eB hy ⊢
    generalize 2 ^ p = P at eA eB hx hy hP ⊢
    subst eA eB
    split_ifs with hxy
    · have hq : qb + 1 ≤ qa := by
        by_contra hc; rw [not_le] at hc
        have : P * qa ≤ P * qb := Nat.mul_le_mul_left _ (by omega)
        omega
      have e : P * qa + x - (P * qb + y) = (P - (y - x)) + P * (qa - qb - 1) := by
        have : P * qa = P * (qa - qb - 1) + P * qb + P := by
          rw [← Nat.mul_add, ← Nat.mul_add_one]; congr 1; omega
        omega
      rw [e, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega)]
      omega
    · have hq : qb ≤ qa := by
        by_contra hc; rw [not_le] at hc
        have : P * (qb - qa) ≥ P := Nat.le_mul_of_pos_right _ (by omega)
        have e : P * qb = P * qa + P * (qb - qa) := by rw [← Nat.mul_add]; congr 1; omega
        omega
      have e : P * qa + x - (P * qb + y) = (x - y) + P * (qa - qb) := by
        have : P * qa = P * (qa - qb) + P * qb := by rw [← Nat.mul_add]; congr 1; omega
        omega
      rw [e, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega)]
      omega
  rw [hd]
  have hle : B / 2 ^ p + binF A B p ≤ A / 2 ^ p := by
    have h1 : (A - B) / 2 ^ p + B / 2 ^ p + binF A B p = A / 2 ^ p := by
      rw [hd]
      have : B / 2 ^ p + binF A B p ≤ A / 2 ^ p := by
        by_contra hc; rw [not_le] at hc
        have hBA : B / 2 ^ p ≤ A / 2 ^ p := Nat.div_le_div_right h
        unfold binF at hc
        split_ifs at hc with hxy
        · have : B / 2 ^ p = A / 2 ^ p := by omega
          have eA := Nat.div_add_mod A (2 ^ p)
          have eB := Nat.div_add_mod B (2 ^ p)
          rw [this] at eB
          omega
        · omega
      omega
    omega
  have hb : binF A B p ≤ 1 := by unfold binF; split_ifs <;> omega
  omega

theorem binF_top (A B W : ℕ) (hA : A < 2 ^ W) (hB : B < 2 ^ W) :
    binF A B W = if B ≤ A then 0 else 1 := by
  unfold binF; rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB]
  split_ifs <;> omega

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
