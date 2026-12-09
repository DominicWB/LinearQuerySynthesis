/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.RowSelect

/-!
# The trace difference of a greedy step is positive

Under the hypotheses of `apxScore_err` (the exact barrier invariant at a step `|𝓘| < s` with
`8s ≤ d`), the shared denominator `b̃ = Tr Ã - Tr R̃` of the approximate scores is at least `2/d`
(`apxScore_bt_pos`): it is within `2sε ≤ 2/d` of the exact barrier drop, which is at least `4/d`.
Hence the test `q₁ + q₂/b̃ < 3/4` of a candidate is equivalent to the comparison of integers
`4(b̃ q₁ + q₂) < 3 b̃` after clearing denominators (`score_lt_iff`), with no division.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

section BtPos

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ] {s : ℕ}

/-- **The shared denominator of the approximate scores is at least `2/d`** under the exact
barrier invariant. -/
theorem apxScore_bt_pos {X : Matrix ρ (Fin s) QC} (hs1 : 1 ≤ s)
    (h8 : 8 * s ≤ Fintype.card ρ) {I : List ρ} (hI : I.Nodup) (hlen : I.length < s)
    (hinv : BarrierInv (cm X) I.toFinset) :
    2 / (Fintype.card ρ : ℝ) ≤ (((scoreData X (Fintype.card ρ) (selBits (Fintype.card ρ))
        (selDbl (Fintype.card ρ)) I).bt : ℚ) : ℝ) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  set d := Fintype.card ρ with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (by omega : 4 ≤ d)
  set Y := cm X with hY
  set J := I.toFinset with hJdef
  have hJ : J.card = I.length := List.toFinset_card_of_nodup hI
  have hu' : exU (σ := Fin s) J = (4 * s + 4 * I.length) / d := by
    simp only [exU, hJ, Fintype.card_fin]
    rfl
  set Δ : ℝ := 4 / d with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have huΔ : exU (σ := Fin s) J + Δ ≤ 1 := by
    rw [hu', hΔ, ← add_div, div_le_one hd0]
    have h1 : (I.length : ℝ) + 1 ≤ s := by exact_mod_cast hlen
    have h2 : (8 * s : ℝ) ≤ d := by exact_mod_cast h8
    linarith
  -- the computed barrier matrices
  have huQR : (((4 * s + 4 * I.length) / d : ℚ) : ℝ) = exU (σ := Fin s) J := by
    rw [hu']; push_cast; ring
  have hT : cm (gramQ X I).get = rowGram Y J := cm_gramQ X hI
  have hA : cm (scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get) = exA Y J := by
    rw [cm_sub, cm_scalarQ, hT, huQR]; rfl
  have hR : cm (scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get) =
      exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [cm_sub, cm_scalarQ, hT]
    have : ((((4 * s + 4 * I.length) / d + 4 / d : ℚ)) : ℝ) = exU (σ := Fin s) J + Δ := by
      rw [hΔ]; push_cast; rw [← huQR]; push_cast; ring
    rw [this, add_smul]
    simp only [exA]; abel
  -- spectral bounds
  have hT0 : 0 ≤ rowGram Y J := rowGram_nonneg Y J
  obtain ⟨⟨hloA, hupA⟩, ⟨hloR, hupR⟩, hnA, hnR, hR1⟩ :=
    barrier_bounds hT0 hd0 hΔ0 huΔ hinv.1 hinv.2
  have eR : (exU (σ := Fin s) J + Δ) • (1 : Matrix (Fin s) (Fin s) ℂ) - rowGram Y J =
      exA Y J + Δ • 1 := by
    rw [add_smul]; simp only [exA]; abel
  rw [eR] at hloR hupR hnR hR1
  change (4 / d : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ exA Y J at hloA
  change exA Y J ≤ 1 at hupA
  change ‖(exA Y J)⁻¹‖ ≤ d / 4 at hnA
  -- the approximate inverses
  obtain ⟨hρ1, hε⟩ := sel_params (d := d) (s := s) (by omega) (by omega)
  have hAt := neuInv_err (Q := scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get) hd4
    (by rw [hA]; exact hloA) (by rw [hA]; exact hupA) (selBits d) (selDbl d) hρ1
  have hRt := neuInv_err (Q := scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get) hd4
    (by rw [hR]; exact hloR) (by rw [hR]; exact hupR) (selBits d) (selDbl d) hρ1
  rw [hA] at hAt
  rw [hR] at hRt
  set ε := (6 : ℝ) ^ selDbl d * ((s + s) * (1 / 2) ^ selBits d) +
    d / 4 * Real.exp (-4 * (2 ^ selDbl d : ℕ) / d) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by
    refine hε.trans ?_
    rw [div_le_one (by positivity)]
    have : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ (by linarith)
    linarith
  set At := (neuInv (selBits d) (selDbl d) (scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get)).get
  set Rt := (neuInv (selBits d) (selDbl d)
    (scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get)).get
  set R := exR Y J with hRdef
  have hRe : R = (exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ))⁻¹ := rfl
  rw [← hRe] at hRt hnR hR1
  have hbt : (((scoreData X d (selBits d) (selDbl d) I).bt : ℚ) : ℝ) =
      rtr (cm At) - rtr (cm Rt) := by
    simp only [scoreData]
    push_cast
    rw [trQ_cast, trQ_cast]
  rw [hbt]
  -- the four comparisons
  have hR0 : 0 ≤ R := by
    have hpd : (exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ)).PosDef :=
      posDef_of_smul_one_le (by positivity) hloR
    exact (Matrix.nonneg_iff_posSemidef).2 hpd.inv.posSemidef
  have hRH : Rᴴ = R := by
    have := (Matrix.nonneg_iff_posSemidef).1 hR0
    exact this.1
  have hRR : ‖R * R‖ = ‖R‖ ^ 2 := by
    have := norm_conjTranspose_mul_self' R
    rwa [hRH] at this
  have hRR0 : 0 ≤ R * R := by
    have := conjTranspose_mul_self_nonneg R
    rwa [hRH] at this
  have hb : |(rtr (cm At) - rtr (cm Rt)) - (rtr (exA Y J)⁻¹ - rtr R)| ≤ 2 * s * ε := by
    have e : (rtr (cm At) - rtr (cm Rt)) - (rtr (exA Y J)⁻¹ - rtr R) =
        rtr (cm At - (exA Y J)⁻¹) - rtr (cm Rt - R) := by rw [rtr_sub, rtr_sub]; ring
    rw [e]
    have h1 := (abs_rtr_le (cm At - (exA Y J)⁻¹)).trans
      (mul_le_mul_of_nonneg_left hAt (Nat.cast_nonneg _))
    have h2 := (abs_rtr_le (cm Rt - R)).trans (mul_le_mul_of_nonneg_left hRt (Nat.cast_nonneg _))
    rw [Fintype.card_fin] at h1 h2
    calc |rtr (cm At - (exA Y J)⁻¹) - rtr (cm Rt - R)|
        ≤ |rtr (cm At - (exA Y J)⁻¹)| + |rtr (cm Rt - R)| := abs_sub _ _
      _ ≤ s * ε + s * ε := add_le_add h1 h2
      _ = 2 * s * ε := by ring
  have hb4 : 4 / (d : ℝ) ≤ rtr (exA Y J)⁻¹ - rtr R := by
    obtain ⟨hb', -⟩ := exB_ge hinv (by omega)
    have htr : 1 ≤ rtr (R * R) := by
      have := norm_le_rtr_of_nonneg hRR0
      rw [hRR] at this
      nlinarith
    have : (4 / d : ℝ) * 1 ≤ (4 / d) * rtr (R * R) :=
      mul_le_mul_of_nonneg_left htr (by positivity)
    have hb'' : (4 / d : ℝ) * rtr (R * R) ≤ rtr (exA Y J)⁻¹ - rtr R := hb'
    linarith
  have hsd : (s : ℝ) ≤ d := by exact_mod_cast (by omega : s ≤ d)
  have hεD : ε * (d : ℝ) ^ 5 ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (d : ℝ) ^ 5)] at hε
    nlinarith
  have h2s : 2 * s * ε ≤ 2 / d := by
    have h1 : 2 * (s : ℝ) * ε ≤ 2 * d * ε := by nlinarith
    have h2 : 2 * (d : ℝ) * ε ≤ 2 / d := by
      rw [le_div_iff₀ hd0]
      have : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith
    linarith
  have := abs_le.1 hb
  have h4 : 4 / (d : ℝ) - 2 / d = 2 / d := by ring
  linarith

/-- **The score test without division**: for `b > 0`, `q₁ + q₂ / b < 3/4` iff
`4(b q₁ + q₂) < 3b`. -/
theorem score_lt_iff {q₁ q₂ b : ℚ} (hb : 0 < b) : q₁ + q₂ / b < 3 / 4 ↔ 4 * (b * q₁ + q₂) < 3 * b := by
  have e : q₁ + q₂ / b = (b * q₁ + q₂) / b := by field_simp
  rw [e, div_lt_iff₀ hb]
  constructor <;> intro h <;> linarith

/-- **Some unused row passes the test** at every step of the scan (as in `selRows_spec`). -/
theorem exists_pass {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {I : List ρ} (hI : I.Nodup) (hlen : I.length < s)
    (hinv : BarrierInv (cm X) I.toFinset) :
    ∃ i, i ∉ I ∧ apxScore (scoreData X (Fintype.card ρ) (selBits (Fintype.card ρ))
      (selDbl (Fintype.card ρ)) I) (X i) < 3 / 4 := by
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  set d := Fintype.card ρ with hd
  have hdpos : 0 < d := by omega
  have hYY : (cm X)ᴴ * cm X ≤ 1 := by
    have := (norm_le_iff_conjTranspose_mul_self_le (cm X) zero_le_one).1 hX
    simpa using this
  set J := I.toFinset
  have hJ : J.card = I.length := List.toFinset_card_of_nodup hI
  obtain ⟨i₀, hi₀J, hi₀⟩ := exists_exScore_le hYY hinv (by rw [hJ]; omega)
  rw [hJ] at hi₀
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  have hsmall : exScore (cm X) J i₀ ≤ 64 / 127 := by
    have h1 : (127 / 128 : ℝ) * d ≤ d - I.length := by
      have : (128 * I.length : ℝ) ≤ d := by exact_mod_cast (by omega : 128 * I.length ≤ d)
      linarith
    have h2 : 0 ≤ exScore (cm X) J i₀ := (sum_exScore_le hYY hinv hdpos).1 i₀
    have h3 : exScore (cm X) J i₀ * ((127 / 128 : ℝ) * d) ≤ d / 2 :=
      (mul_le_mul_of_nonneg_left h1 h2).trans hi₀
    have h4 : exScore (cm X) J i₀ * ((127 / 128 : ℝ) * d) =
        (exScore (cm X) J i₀ * (127 / 128)) * d := by ring
    rw [h4] at h3
    have h5 : exScore (cm X) J i₀ * (127 / 128) ≤ 1 / 2 := by
      by_contra hc
      push Not at hc
      have : (1 / 2 : ℝ) * d < (exScore (cm X) J i₀ * (127 / 128)) * d :=
        mul_lt_mul_of_pos_right hc hdR
      linarith
    linarith
  have herr := apxScore_err hX hs1 (by omega) hI hlen hinv i₀
  have h34 : ((3 / 4 : ℚ) : ℝ) = 3 / 4 := by norm_num
  refine ⟨i₀, fun h => hi₀J (List.mem_toFinset.2 h), ?_⟩
  have h := (abs_le.1 herr).2
  have : ((apxScore (scoreData X d (selBits d) (selDbl d) I) (X i₀) : ℚ) : ℝ) < 3 / 4 := by
    linarith
  rw [← h34] at this
  exact (Rat.cast_lt (K := ℝ)).1 this

end BtPos

end Exec

end LinearQuerySynthesis
