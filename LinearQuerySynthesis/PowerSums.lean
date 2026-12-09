/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Order.BigOperators.Group.Multiset

/-!
# Power-sum decoding

Over a field in which `1, …, m` are invertible, the power sums `p_t = ∑_{a∈μ} a^t`,
`1 ≤ t ≤ m`, determine a multiset `μ` of size `m` (Appendix C.2: "Newton's identities recover the
monic polynomial `∏_{j=1}^m (X - i_j)`, since `1, …, m` are invertible in `𝔽_P`. Scanning
`1, …, s` gives the roots with multiplicity."). Newton's identities determine the elementary
symmetric functions, these determine the monic polynomial `∏_{a∈μ} (X - a)`, and its multiset of
roots is `μ`.


-/

open Polynomial Finset

namespace LinearQuerySynthesis

variable {K : Type*}

/-- `∑_{a∈μ} a^n` is the evaluation of the `n`-th power-sum polynomial at an enumeration of `μ`. -/
private lemma aeval_psum_toList [CommRing K] (μ : Multiset K) (n : ℕ) :
    MvPolynomial.aeval μ.toList.get (MvPolynomial.psum (Fin μ.toList.length) K n) =
      (μ.map (· ^ n)).sum := by
  have hf : (Finset.univ.val.map μ.toList.get) = μ := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  conv_rhs => rw [← hf, Multiset.map_map]
  rfl

/-- Newton's identities for a multiset: `k e_k = (-1)^(k+1) ∑_{i+j=k, i<k} (-1)^i e_i p_j`. -/
theorem multiset_newton [CommRing K] (μ : Multiset K) (k : ℕ) :
    (k : K) * μ.esymm k =
      (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * μ.esymm a.1 * (μ.map (· ^ a.2)).sum := by
  have hf : (Finset.univ.val.map μ.toList.get) = μ := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have h := congrArg (MvPolynomial.aeval μ.toList.get)
    (MvPolynomial.mul_esymm_eq_sum (Fin μ.toList.length) K k)
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_natCast,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hf, aeval_psum_toList] at h
  exact h

/-- Equal power sums `p_1, …, p_m` give equal elementary symmetric functions `e_0, …, e_m`, by
Newton's identities, when `1, …, m` are invertible. -/
theorem esymm_eq_of_powerSum_eq [CommRing K] [IsDomain K] {μ ν : Multiset K}
    (hchar : ∀ j : ℕ, 1 ≤ j → j ≤ Multiset.card μ → (j : K) ≠ 0)
    (hpow : ∀ t : ℕ, 1 ≤ t → t ≤ Multiset.card μ →
      (μ.map (· ^ t)).sum = (ν.map (· ^ t)).sum) :
    ∀ j ≤ Multiset.card μ, μ.esymm j = ν.esymm j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp [Multiset.esymm]
  · have h1 := multiset_newton μ j
    have h2 := multiset_newton ν j
    have hrhs : ∑ a ∈ antidiagonal j with a.1 < j,
          (-1) ^ a.1 * μ.esymm a.1 * (μ.map (· ^ a.2)).sum =
        ∑ a ∈ antidiagonal j with a.1 < j,
          (-1) ^ a.1 * ν.esymm a.1 * (ν.map (· ^ a.2)).sum := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega), hpow a.2 (by omega) (by omega)]
    rw [hrhs, ← h2] at h1
    exact mul_left_cancel₀ (hchar j hj0 hj) h1

/-- Over a field in which `1, …, m` are invertible, two multisets of the same size `m` with the
same power sums `p_1, …, p_m` are equal. -/
theorem multiset_eq_of_powerSum_eq [Field K] {μ ν : Multiset K}
    (hcard : Multiset.card μ = Multiset.card ν)
    (hchar : ∀ j : ℕ, 1 ≤ j → j ≤ Multiset.card μ → (j : K) ≠ 0)
    (hpow : ∀ t : ℕ, 1 ≤ t → t ≤ Multiset.card μ →
      (μ.map (· ^ t)).sum = (ν.map (· ^ t)).sum) :
    μ = ν := by
  have he := esymm_eq_of_powerSum_eq hchar hpow
  have hpoly : (μ.map fun a => X - C a).prod = (ν.map fun a => X - C a).prod := by
    ext n
    by_cases hn : n ≤ Multiset.card μ
    · rw [Multiset.prod_X_sub_C_coeff μ hn, Multiset.prod_X_sub_C_coeff ν (hcard ▸ hn), ← hcard,
        he _ (Nat.sub_le _ _)]
    · rw [not_le] at hn
      rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card]),
        coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card, ← hcard])]
  rw [← roots_multiset_prod_X_sub_C μ, hpoly, roots_multiset_prod_X_sub_C]

end LinearQuerySynthesis
