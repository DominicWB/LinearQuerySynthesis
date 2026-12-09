import LinearQuerySynthesis.RandomSubcubic.HaarCutoff

/-! A numerical threshold for the Haar-tail part of the walk argument.
This is not the separate size condition in the published approximate-design theorem. -/

namespace LinearQuerySynthesis.RandomSubcubic.PublicCutoff
open HaarCutoff

private theorem doubling (a : ℕ) (ha : 20 ≤ a) :
    18 * (a + 1) * 1024 ≤ 2 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    rw [Nat.pow_succ]
    calc
      _ ≤ (18 * (a + 1) * 1024) * 2 := by
        calc
          _ ≤ 18 * ((a+1)*2) * 1024 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
          _ = _ := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ih

/-- Enough room in the exponential for the logarithmic trace power.
Holds for every dimension, not only powers of two. -/
theorem order_fits {s q : ℕ} (hq : 2^20 ≤ q) (hs : 0 < s) (hsq : s ≤ q) :
    6 * order s * 1024 ≤ q := by
  let k := Nat.clog 2 (s+1)
  change 6 * (3*k) * 1024 ≤ q
  by_cases hk : k ≤ 20
  · have hq' : 1048576 ≤ q := hq
    omega
  · have h := Nat.pow_pred_clog_lt_self (b := 2) (by decide) (x := s+1) (by omega)
    change 2^k.pred < s+1 at h
    have hkpos : 0 < k := by omega
    have heq : k.pred + 1 = k := Nat.succ_pred_eq_of_pos hkpos
    have hk' : 20 ≤ k.pred := by omega
    have hd := doubling k.pred hk'
    rw [heq] at hd
    have hsq' : 2^k.pred ≤ q := (Nat.le_of_lt_succ h).trans hsq
    calc
      _ = 18 * k * 1024 := by ring
      _ ≤ _ := hd.trans hsq' 

/-- Explicit uniform Haar cutoff replacing a choice from convergence at infinity. -/
theorem tail {s q : ℕ} (hq : 2^20 ≤ q) (hs : 0 < s) (hsq : s ≤ q) :
    Real.exp (-(q:ℝ)/1024) ≤ 1 / 64^(order s) := by
  have h : (6:ℝ) * (order s:ℝ) * 1024 ≤ q := by exact_mod_cast order_fits hq hs hsq
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
  have h64 : (64:ℝ) ≤ Real.exp 6 := by
    have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h2 6
    rw [← Real.exp_nat_mul] at h6
    norm_num at h6 ⊢
    exact h6
  have hpow : (64:ℝ)^(order s) ≤ Real.exp ((q:ℝ)/1024) := calc
    _ ≤ (Real.exp 6)^(order s) := pow_le_pow_left₀ (by norm_num) h64 _
    _ = Real.exp ((order s:ℝ) * 6) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  rw [neg_div, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hpow

end LinearQuerySynthesis.RandomSubcubic.PublicCutoff
