import LinearQuerySynthesis.Consistency.CitedDefs

/-! # Theorem J.1: `RationalNineQuarters` from [amanovMatrixPolynomials], Theorem 1.1 -/

/-!
* `Cited.schoolE`, `Cited.schoolbook`, `Cited.schoolbook_tensorIdentity`: the schoolbook
  decomposition of `⟨k,k,k⟩` into `k³` products (`t ↔ (a, b, c)`: `A_{ab} B_{bc}` into `C_{ac}`).
* **`Cited.rankBigO_three`** (target): `RankBigO 3`, so the set defining `omegaQ` is nonempty.
* **`Cited.rationalNineQuarters_of_published`** (target): `AVZ_Theorem_1_1 →
  RandomSubcubic.Exponent.RationalNineQuarters`.
-/

namespace LinearQuerySynthesis

namespace Cited

open RandomSubcubic.Rational

/-- The products of the schoolbook formula, `t ↔ ((a, b), c)`. -/
def schoolE (k : ℕ) : Fin (k * k * k) ≃ (Fin k × Fin k) × Fin k :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))

/-- **The schoolbook formula**: product `t = ((a, b), c)` multiplies `A_{ab}` by `B_{bc}` and adds
the product into `C_{ac}`. -/
def schoolbook (k : ℕ) : Formula k (k * k * k) where
  left t x y := if x = (schoolE k t).1.1 ∧ y = (schoolE k t).1.2 then 1 else 0
  right t z w := if z = (schoolE k t).1.2 ∧ w = (schoolE k t).2 then 1 else 0
  out i j t := if i = (schoolE k t).1.1 ∧ j = (schoolE k t).2 then 1 else 0

theorem schoolbook_tensorIdentity (k : ℕ) : TensorIdentity (schoolbook k) := by
  intro i j x y z w
  have key : ∀ p : (Fin k × Fin k) × Fin k,
      ((if i = p.1.1 ∧ j = p.2 then (1 : ℚ) else 0) *
          (if x = p.1.1 ∧ y = p.1.2 then (1 : ℚ) else 0)) *
        (if z = p.1.2 ∧ w = p.2 then (1 : ℚ) else 0) =
      if p = ((i, y), j) then (if x = i ∧ z = y ∧ w = j then (1 : ℚ) else 0) else 0 := by
    rintro ⟨⟨a, b⟩, c⟩
    rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, ← ite_and, mul_one, mul_one]
    refine if_congr ?_ rfl rfl
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ⟨rfl, rfl⟩⟩
      simp
    · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
      simp
  rw [ratSum_eq_sum]
  refine (Fintype.sum_equiv (schoolE k) _ (fun p : (Fin k × Fin k) × Fin k =>
    if p = ((i, y), j) then (if x = i ∧ z = y ∧ w = j then (1 : ℚ) else 0) else 0)
    fun t => key (schoolE k t)).trans ?_
  simp

/-- The schoolbook formula (rank `k³`): the set of `omegaQ` is nonempty, so `omegaQ` is a genuine
infimum. -/
theorem rankBigO_three : RankBigO 3 := by
  refine ⟨1, 0, fun k _ => ⟨k * k * k, schoolbook k, ?_, schoolbook_tensorIdentity k⟩⟩
  rw [one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact le_of_eq (by push_cast; ring)

/-- **`RationalNineQuarters` from the published theorem** (`oracle_synthesis_10-12-26.tex:2755`,
"Such a `k` exists by the definition of the exponent in terms of exact tensor rank, taking a
slightly smaller exponent slack before choosing `k`"): an exponent `τ' < 9/4 + γ/2` of the set
(`rankBigO_three`, `exists_lt_of_csInf_lt`), a side `k ≥ max(2, k₀)` with `c k^{τ'} ≤ k^{9/4+γ}`
and `k² ≤ k^{9/4+γ}`, and padding with zero products to rank at least `k²`
(`Cited.formula_pad`). -/
theorem rationalNineQuarters_of_published (h : AVZ_Theorem_1_1) :
    RandomSubcubic.Exponent.RationalNineQuarters := by
  intro γ hγ
  have hne : ({τ : ℝ | RankBigO τ}).Nonempty := ⟨3, rankBigO_three⟩
  have hlt : sInf {τ : ℝ | RankBigO τ} < 9 / 4 + γ / 2 := by
    have h' : omegaQ ≤ 9 / 4 := h
    unfold omegaQ at h'
    linarith
  obtain ⟨τ, hτ, hτlt⟩ := exists_lt_of_csInf_lt hne hlt
  have hτ' : RankBigO τ := hτ
  obtain ⟨c, k₀, hk⟩ := hτ'
  have hδ : 0 < 9 / 4 + γ - τ := by linarith
  have hev : ∀ᶠ k : ℕ in Filter.atTop, c ≤ (k : ℝ) ^ (9 / 4 + γ - τ) :=
    ((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop c)
  obtain ⟨k, hkc, hkm⟩ := (hev.and (Filter.eventually_ge_atTop (max 2 k₀))).exists
  have hk2 : 2 ≤ k := le_of_max_le_left hkm
  have hk0 : k₀ ≤ k := le_of_max_le_right hkm
  obtain ⟨r, f, hr, hf⟩ := hk k hk0
  obtain ⟨f', hf'⟩ := formula_pad (le_max_left r (k * k)) f hf
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h1 : (r : ℝ) ≤ (k : ℝ) ^ (9 / 4 + γ) := by
    calc (r : ℝ) ≤ c * (k : ℝ) ^ τ := hr
      _ ≤ (k : ℝ) ^ (9 / 4 + γ - τ) * (k : ℝ) ^ τ :=
          mul_le_mul_of_nonneg_right hkc (Real.rpow_nonneg kpos.le _)
      _ = (k : ℝ) ^ (9 / 4 + γ) := by
          rw [← Real.rpow_add kpos]
          congr 1
          ring
  have h2 : ((k * k : ℕ) : ℝ) ≤ (k : ℝ) ^ (9 / 4 + γ) := by
    calc ((k * k : ℕ) : ℝ) = (k : ℝ) ^ ((2 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ (k : ℝ) ^ (9 / 4 + γ) :=
          Real.rpow_le_rpow_of_exponent_le hk1 (by push_cast; linarith)
  refine ⟨⟨k, max r (k * k), hk2, le_max_right _ _, ?_, f', hf'⟩⟩
  rcases le_total r (k * k) with hle | hle
  · rw [max_eq_right hle]; exact h2
  · rw [max_eq_left hle]; exact h1

end Cited

end LinearQuerySynthesis
