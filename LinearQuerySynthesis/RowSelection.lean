/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Selecting a contracting submatrix (auxiliary moving-barrier lemma `lemma_2_1`)

Let `Y` be a `d × s` contraction with `1 ≤ s ≤ d/2`. The moving-barrier lemma chooses `s` distinct rows `𝓘`
with `‖Y_𝓘‖² < 8s/d`, by the one-sided barrier argument of Batson, Spielman and Srivastava.

Write the rows as `v_i†`, so that `∑_i v_i v_i† = Y†Y ⪯ I`. With `T` the sum of the outer
products of the selected rows, the proof maintains `T ≺ u I` and
`Φ_u(T) = Tr (uI - T)⁻¹ ≤ d/4`, starting from `T = 0`, `u = 4s/d` and raising `u` by
`Δ = 4/d` with each selected row.

The formal proof uses only matrix identities and the Loewner order:
* `potential_drop`: with `R = ((u + Δ)I - T)⁻¹` and `b = Φ_u(T) - Tr R`, `b ≥ Δ Tr(R²)`
  by the resolvent
  identity and the positivity of `R (uI - T)⁻¹ R`;
* `sum_rows_quadratic` (used inside `barrierInv_step`): the scores `g_i = v_i†R v_i + v_i†R²v_i / b`
  sum to at most `Tr R + Tr(R²)/b`, since `Tr(X(I - Y†Y)) ≥ 0` for `X ⪰ 0`;
* `rankOne_update`: if `v†Rv < 1`, then `(u + Δ)I - T - vv†` is positive definite and its inverse
  has trace `Tr R + v†R²v / (1 - v†Rv)` (Sherman–Morrison); positivity is read off from the
  positive definite inverse.

Main result: `lemma_2_1`. The application with `s = ⌊d/128⌋` for `d ≥ 256` (the dimension schedule of
Appendix B) is `rowSelection_quarter`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

section TraceFacts

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The real part of the trace. -/
noncomputable def rtr (X : Matrix σ σ ℂ) : ℝ := (trace X).re

theorem rtr_add (X X' : Matrix σ σ ℂ) : rtr (X + X') = rtr X + rtr X' := by
  simp [rtr, trace_add]

theorem rtr_sub (X X' : Matrix σ σ ℂ) : rtr (X - X') = rtr X - rtr X' := by
  simp [rtr, trace_sub]

theorem rtr_smul (c : ℝ) (X : Matrix σ σ ℂ) : rtr (c • X) = c * rtr X := by
  simp [rtr, trace_smul]

theorem rtr_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix σ σ ℂ) :
    rtr (∑ i ∈ s, f i) = ∑ i ∈ s, rtr (f i) := by
  simp [rtr, trace_sum]

theorem rtr_nonneg {X : Matrix σ σ ℂ} (hX : 0 ≤ X) : 0 ≤ rtr X := by
  have := ((Matrix.nonneg_iff_posSemidef).1 hX).trace_nonneg
  exact (Complex.nonneg_iff.1 this).1

theorem rtr_pos [Nonempty σ] {X : Matrix σ σ ℂ} (hX : X.PosDef) : 0 < rtr X := by
  have := hX.trace_pos
  exact (Complex.pos_iff.1 this).1

theorem rtr_mul_comm {m : Type*} [Fintype m] (A : Matrix σ m ℂ) (B : Matrix m σ ℂ) :
    rtr (A * B) = (trace (B * A)).re := by
  rw [rtr, trace_mul_comm]

/-- `Tr(X P) ≥ 0` for positive semidefinite `X` and `P`. -/
theorem rtr_mul_nonneg {X P : Matrix σ σ ℂ} (hX : 0 ≤ X) (hP : 0 ≤ P) : 0 ≤ rtr (X * P) := by
  set Q := CFC.sqrt X
  have hQ : Q * Q = X := CFC.sqrt_mul_sqrt_self X hX
  have hQsa : Qᴴ = Q := by
    have : IsSelfAdjoint Q := (CFC.sqrt_nonneg X).isSelfAdjoint
    simpa [star_eq_conjTranspose] using this.star_eq
  rw [← hQ, rtr, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have h : 0 ≤ Qᴴ * P * Q := conj_nonneg hP Q
  rw [hQsa] at h
  have := rtr_nonneg h
  rwa [rtr, Matrix.mul_assoc] at this

theorem rtr_mono {X X' : Matrix σ σ ℂ} (h : X ≤ X') : rtr X ≤ rtr X' := by
  have := rtr_nonneg (sub_nonneg.2 h)
  rw [rtr_sub] at this; linarith

end TraceFacts

/-! ### Rows and their outer products -/

section Rows

variable {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]

/-- The row `i` of `Y` as a `1 × s` matrix (the manuscript's `v_i†`). -/
def rowVec (Y : Matrix ρ σ ℂ) (i : ρ) : Matrix Unit σ ℂ := Matrix.of fun _ b => Y i b

/-- The sum `T = ∑_{i∈𝓘} v_i v_i†` of the outer products of the rows in `𝓘`. -/
noncomputable def rowGram (Y : Matrix ρ σ ℂ) (I : Finset ρ) : Matrix σ σ ℂ :=
  ∑ i ∈ I, (rowVec Y i)ᴴ * rowVec Y i

/-- The restriction `Y_𝓘` of `Y` to the rows in `𝓘`. -/
def restrictRows (Y : Matrix ρ σ ℂ) (I : Finset ρ) : Matrix I σ ℂ := Y.submatrix Subtype.val id

theorem restrictRows_gram (Y : Matrix ρ σ ℂ) (I : Finset ρ) :
    (restrictRows Y I)ᴴ * restrictRows Y I = rowGram Y I := by
  ext a b
  simp only [restrictRows, rowGram, rowVec, mul_apply, conjTranspose_apply, submatrix_apply,
    id_eq, Matrix.sum_apply, of_apply, Fintype.univ_punit, Finset.sum_singleton]
  exact (Finset.sum_coe_sort I fun i => star (Y i a) * Y i b)

theorem rowGram_univ (Y : Matrix ρ σ ℂ) : rowGram Y Finset.univ = Yᴴ * Y := by
  ext a b
  simp [rowGram, rowVec, mul_apply, Matrix.sum_apply]

theorem rowGram_insert (Y : Matrix ρ σ ℂ) {I : Finset ρ} {i : ρ} (hi : i ∉ I) :
    rowGram Y (insert i I) = rowGram Y I + (rowVec Y i)ᴴ * rowVec Y i := by
  rw [rowGram, Finset.sum_insert hi, add_comm]; rfl

theorem rowGram_nonneg (Y : Matrix ρ σ ℂ) (I : Finset ρ) : 0 ≤ rowGram Y I :=
  Finset.sum_nonneg fun _ _ => conjTranspose_mul_self_nonneg _

/-- `∑_i v_i† X v_i = Tr(X Y†Y)` (the score sum, first step). -/
theorem sum_rows_quadratic (Y : Matrix ρ σ ℂ) (X : Matrix σ σ ℂ) :
    ∑ i, (trace (rowVec Y i * X * (rowVec Y i)ᴴ)).re = rtr (X * (Yᴴ * Y)) := by
  rw [← rowGram_univ, rowGram, Matrix.mul_sum, rtr_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rtr, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]

theorem rowQuad_nonneg (Y : Matrix ρ σ ℂ) (i : ρ) {X : Matrix σ σ ℂ} (hX : 0 ≤ X) :
    0 ≤ (trace (rowVec Y i * X * (rowVec Y i)ᴴ)).re := by
  have h := conj_nonneg hX ((rowVec Y i)ᴴ)
  rw [conjTranspose_conjTranspose] at h
  exact rtr_nonneg h

end Rows

/-! ### The potential and its drop -/

section Potential

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem smul_one_sub_add (u Δ : ℝ) (T : Matrix σ σ ℂ) :
    (u + Δ) • (1 : Matrix σ σ ℂ) - T = (u • (1 : Matrix σ σ ℂ) - T) + Δ • 1 := by
  rw [add_smul]; abel

theorem posDef_of_posDef_add {A : Matrix σ σ ℂ} (hA : A.PosDef) {Δ : ℝ} (hΔ : 0 < Δ) :
    (A + Δ • (1 : Matrix σ σ ℂ)).PosDef := by
  have h1 : (Δ • (1 : Matrix σ σ ℂ)).PosSemidef := by
    rw [← Matrix.nonneg_iff_posSemidef]; exact smul_nonneg hΔ.le zero_le_one
  exact hA.add_posSemidef h1

/-- **Potential drop**: with `A = uI - T ≻ 0`, `A' = A + Δ I` and `R = A'⁻¹`,
`Tr A⁻¹ - Tr R ≥ Δ Tr(R²)` (proof of the moving-barrier lemma). -/
theorem potential_drop {A : Matrix σ σ ℂ} (hA : A.PosDef) {Δ : ℝ} (hΔ : 0 < Δ) :
    Δ * rtr ((A + Δ • (1 : Matrix σ σ ℂ))⁻¹ * (A + Δ • (1 : Matrix σ σ ℂ))⁻¹) ≤
      rtr A⁻¹ - rtr (A + Δ • (1 : Matrix σ σ ℂ))⁻¹ := by
  set A' := A + Δ • (1 : Matrix σ σ ℂ)
  have hA' : A'.PosDef := posDef_of_posDef_add hA hΔ
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hdet' : IsUnit A'.det := (isUnit_iff_isUnit_det A').1 hA'.isUnit
  -- resolvent identity `A⁻¹ - A'⁻¹ = Δ A⁻¹ A'⁻¹`
  have hres : A⁻¹ - A'⁻¹ = Δ • (A⁻¹ * A'⁻¹) := by
    have e : A⁻¹ - A'⁻¹ = A⁻¹ * (A' - A) * A'⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ hdet, Matrix.one_mul,
        Matrix.mul_assoc, mul_nonsing_inv _ hdet', Matrix.mul_one]
    rw [e, show A' - A = Δ • (1 : Matrix σ σ ℂ) by simp [A'], Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  -- `A⁻¹` and `A'⁻¹` commute
  have hcomm : A⁻¹ * A'⁻¹ = A'⁻¹ * A⁻¹ := by
    have hc : Commute A A' := by
      show A * (A + Δ • 1) = (A + Δ • 1) * A
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        Matrix.one_mul]
    rw [← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hc.eq]
  -- `Tr(A⁻¹ A'⁻¹) - Tr(A'⁻²) = Δ Tr(A'⁻¹ A⁻¹ A'⁻¹) ≥ 0`
  have hpos : 0 ≤ rtr (A'⁻¹ * A⁻¹ * A'⁻¹) := by
    have h0 : 0 ≤ A⁻¹ := (Matrix.nonneg_iff_posSemidef).2 hA.inv.posSemidef
    have h := conj_nonneg h0 (A'⁻¹)
    have hsa : (A'⁻¹)ᴴ = A'⁻¹ := hA'.inv.isHermitian
    rw [hsa] at h
    exact rtr_nonneg h
  have hstep : rtr (A⁻¹ * A'⁻¹) - rtr (A'⁻¹ * A'⁻¹) = Δ * rtr (A'⁻¹ * A⁻¹ * A'⁻¹) := by
    rw [← rtr_sub, ← Matrix.sub_mul, hres, Matrix.smul_mul, rtr_smul, hcomm]
  have hb : rtr A⁻¹ - rtr A'⁻¹ = Δ * rtr (A⁻¹ * A'⁻¹) := by
    rw [← rtr_sub, hres, rtr_smul]
  rw [hb]
  have : rtr (A'⁻¹ * A'⁻¹) ≤ rtr (A⁻¹ * A'⁻¹) := by nlinarith
  exact mul_le_mul_of_nonneg_left this hΔ.le

end Potential

/-! ### The rank-one update (Sherman–Morrison) -/

section RankOne

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- If `R = A⁻¹ ≻ 0` and `c = 1 - v†Rv > 0`, then `A - vv†` is positive definite, with inverse
`R + c⁻¹ R v v† R` (Sherman–Morrison), so its inverse has trace `Tr R + v†R²v / c`. -/
theorem rankOne_update {A : Matrix σ σ ℂ} (hA : A.PosDef) (v : Matrix Unit σ ℂ)
    (hc : (trace (v * A⁻¹ * vᴴ)).re < 1) :
    (A - vᴴ * v).PosDef ∧
      rtr (A - vᴴ * v)⁻¹ = rtr A⁻¹ + (trace (v * A⁻¹ * A⁻¹ * vᴴ)).re /
        (1 - (trace (v * A⁻¹ * vᴴ)).re) := by
  set R := A⁻¹
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).1 hA.isUnit
  have hR : R.PosDef := hA.inv
  have hRsa : Rᴴ = R := hR.isHermitian
  -- the scalar `v R v†` (a `1 × 1` matrix) is real
  set q : Matrix Unit Unit ℂ := v * R * vᴴ with hq
  have hq_entry : q () () = ((trace q).re : ℂ) := by
    have hsa : qᴴ = q := by rw [hq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hRsa, Matrix.mul_assoc]
    have h1 : star (q () ()) = q () () := by
      have := congrArg (fun X : Matrix Unit Unit ℂ => X () ()) hsa
      simpa [conjTranspose_apply] using this
    rw [trace, Fintype.univ_punit, Finset.sum_singleton, diag_apply]
    exact (Complex.conj_eq_iff_re.1 h1).symm
  set c : ℝ := 1 - (trace q).re with hcdef
  have hc0 : 0 < c := by rw [hcdef]; linarith
  have hq1 : q = (1 - c : ℂ) • (1 : Matrix Unit Unit ℂ) := by
    ext ⟨⟩ ⟨⟩
    rw [hq_entry]; simp [hcdef]
  -- candidate inverse `B = R + c⁻¹ (R v†)(v R)`
  set B := R + (c⁻¹ : ℂ) • (R * vᴴ * (v * R)) with hB
  have hAB : (A - vᴴ * v) * B = 1 := by
    have hAR : A * R = 1 := mul_nonsing_inv A hdet
    rw [hB, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hAR, Matrix.mul_smul, Matrix.mul_smul]
    have e1 : A * (R * vᴴ * (v * R)) = vᴴ * (v * R) := by
      rw [← Matrix.mul_assoc A (R * vᴴ), ← Matrix.mul_assoc A R, hAR, Matrix.one_mul]
    have e2 : vᴴ * v * (R * vᴴ * (v * R)) = vᴴ * q * (v * R) := by
      rw [hq]; simp only [Matrix.mul_assoc]
    have e3 : vᴴ * v * R = vᴴ * (v * R) := Matrix.mul_assoc _ _ _
    rw [e1, e2, e3, hq1, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc0.ne'
    have hzero : ((c : ℂ))⁻¹ - 1 - ((c : ℂ))⁻¹ * (1 - (c : ℂ)) = 0 := by
      rw [mul_sub, mul_one, inv_mul_cancel₀ hc']; ring
    set X := vᴴ * (v * R)
    have e4 : ((c : ℂ))⁻¹ • X - (X + (((c : ℂ))⁻¹ * (1 - (c : ℂ))) • X) =
        (((c : ℂ))⁻¹ - 1 - ((c : ℂ))⁻¹ * (1 - (c : ℂ))) • X := by
      rw [sub_smul, sub_smul, one_smul]; abel
    rw [add_sub_assoc, e4, hzero, zero_smul, add_zero]
  -- `B` is positive definite
  have hBpd : B.PosDef := by
    have h1 : ((c⁻¹ : ℂ) • (R * vᴴ * (v * R))).PosSemidef := by
      rw [← Matrix.nonneg_iff_posSemidef]
      have e : R * vᴴ * (v * R) = (v * R)ᴴ * (v * R) := by
        rw [conjTranspose_mul, hRsa, Matrix.mul_assoc]
      rw [e, show (c⁻¹ : ℂ) = ((c⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.coe_smul]
      exact smul_nonneg (inv_nonneg.2 hc0.le) (conjTranspose_mul_self_nonneg _)
    exact hR.add_posSemidef h1
  have hinv : (A - vᴴ * v)⁻¹ = B := inv_eq_right_inv hAB
  refine ⟨?_, ?_⟩
  · rw [← Matrix.posDef_inv_iff, hinv]; exact hBpd
  · rw [hinv, hB, rtr_add]
    congr 1
    rw [rtr, trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
      div_eq_inv_mul, hcdef]
    congr 1
    rw [trace_mul_comm, Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]

end RankOne

/-! ### Moving-barrier lemma -/

section Lemma21

variable {ρ σ : Type*} [Fintype ρ] [Fintype σ] [DecidableEq ρ] [DecidableEq σ]

/-- The barrier invariant after selecting the rows `𝓘`: with `u = (4s + 4|𝓘|)/d`,
`uI - T ≻ 0` and `Tr (uI - T)⁻¹ ≤ d/4`. -/
def BarrierInv (Y : Matrix ρ σ ℂ) (I : Finset ρ) : Prop :=
  let u : ℝ := (4 * Fintype.card σ + 4 * I.card) / Fintype.card ρ
  (u • (1 : Matrix σ σ ℂ) - rowGram Y I).PosDef ∧
    rtr (u • (1 : Matrix σ σ ℂ) - rowGram Y I)⁻¹ ≤ Fintype.card ρ / 4

theorem barrierInv_empty [Nonempty σ] (Y : Matrix ρ σ ℂ) (hd : 0 < Fintype.card ρ) :
    BarrierInv Y ∅ := by
  have hd' : (0 : ℝ) < Fintype.card ρ := by exact_mod_cast hd
  have hs : (0 : ℝ) < Fintype.card σ := by exact_mod_cast Fintype.card_pos
  set u : ℝ := (4 * Fintype.card σ + 4 * (∅ : Finset ρ).card) / Fintype.card ρ with hu
  have hu' : u = 4 * Fintype.card σ / Fintype.card ρ := by simp [hu]
  have hupos : 0 < u := by rw [hu']; positivity
  simp only [BarrierInv, rowGram, Finset.sum_empty, sub_zero]
  rw [← hu]
  have hinv : (u • (1 : Matrix σ σ ℂ))⁻¹ = u⁻¹ • (1 : Matrix σ σ ℂ) := by
    apply inv_eq_right_inv
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hupos.ne', one_smul, Matrix.one_mul]
  refine ⟨?_, ?_⟩
  · rw [← Complex.coe_smul]
    exact Matrix.PosDef.one.smul (by exact_mod_cast hupos)
  · rw [hinv, rtr_smul, rtr, trace_one, Complex.natCast_re, hu']
    field_simp
    rfl

theorem posDef_mul_self {R : Matrix σ σ ℂ} (hR : R.PosDef) : (R * R).PosDef := by
  have h := Matrix.PosDef.conjTranspose_mul_self R hR.mulVec_injective
  rwa [hR.isHermitian.eq] at h

/-- **One selection step** (proof of the moving-barrier lemma). If the invariant holds for `𝓘` with
`|𝓘| < s ≤ d/2` and `Y†Y ⪯ I`, some unused row keeps it for `𝓘 ∪ {i}`. -/
theorem barrierInv_step [Nonempty σ] {Y : Matrix ρ σ ℂ} (hY : Yᴴ * Y ≤ 1)
    (hsd : 2 * Fintype.card σ ≤ Fintype.card ρ) {I : Finset ρ} (hI : BarrierInv Y I)
    (hIs : I.card < Fintype.card σ) : ∃ i ∉ I, BarrierInv Y (insert i I) := by
  set d : ℕ := Fintype.card ρ
  set s : ℕ := Fintype.card σ
  have hd0 : 0 < d := by have := Fintype.card_pos (α := σ); omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
  set u : ℝ := (4 * s + 4 * I.card) / d with hu
  set Δ : ℝ := 4 / d with hΔ
  have hΔ0 : 0 < Δ := by positivity
  set T := rowGram Y I
  set A := u • (1 : Matrix σ σ ℂ) - T
  obtain ⟨hA, hΦ⟩ : A.PosDef ∧ rtr A⁻¹ ≤ d / 4 := hI
  set A' := A + Δ • (1 : Matrix σ σ ℂ)
  have hA' : A'.PosDef := posDef_of_posDef_add hA hΔ0
  set R := A'⁻¹
  have hR : R.PosDef := hA'.inv
  have hR0 : 0 ≤ R := (Matrix.nonneg_iff_posSemidef).2 hR.posSemidef
  have hRR : (R * R).PosDef := posDef_mul_self hR
  have hRR0 : 0 ≤ R * R := (Matrix.nonneg_iff_posSemidef).2 hRR.posSemidef
  have htrRR : 0 < rtr (R * R) := rtr_pos hRR
  set b : ℝ := rtr A⁻¹ - rtr R
  have hb : Δ * rtr (R * R) ≤ b := potential_drop hA hΔ0
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  -- scores
  set q₁ : ρ → ℝ := fun i => (trace (rowVec Y i * R * (rowVec Y i)ᴴ)).re
  set q₂ : ρ → ℝ := fun i => (trace (rowVec Y i * (R * R) * (rowVec Y i)ᴴ)).re
  have hq₁ : ∀ i, 0 ≤ q₁ i := fun i => rowQuad_nonneg Y i hR0
  have hq₂ : ∀ i, 0 ≤ q₂ i := fun i => rowQuad_nonneg Y i hRR0
  have hsum₁ : ∑ i, q₁ i ≤ rtr R := by
    rw [sum_rows_quadratic]
    have := rtr_mul_nonneg hR0 (sub_nonneg.2 hY)
    rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub] at this; linarith
  have hsum₂ : ∑ i, q₂ i ≤ rtr (R * R) := by
    rw [sum_rows_quadratic]
    have := rtr_mul_nonneg hRR0 (sub_nonneg.2 hY)
    rw [Matrix.mul_sub, Matrix.mul_one, rtr_sub] at this; linarith
  set g : ρ → ℝ := fun i => q₁ i + q₂ i / b
  have hg0 : ∀ i, 0 ≤ g i := fun i => add_nonneg (hq₁ i) (div_nonneg (hq₂ i) hb0.le)
  have hsumg : ∑ i, g i ≤ d / 2 := by
    have h1 : ∑ i, g i = ∑ i, q₁ i + (∑ i, q₂ i) / b := by
      simp only [g, Finset.sum_add_distrib, Finset.sum_div]
    rw [h1]
    have h2 : (∑ i, q₂ i) / b ≤ 1 / Δ := by
      rw [div_le_div_iff₀ hb0 hΔ0]
      nlinarith
    have h3 : rtr R ≤ d / 4 := by linarith
    have h4 : 1 / Δ = d / 4 := by rw [hΔ]; field_simp
    linarith
  -- an unused row with score below one
  set U := Finset.univ \ I
  have hUcard : (d : ℝ) / 2 < U.card := by
    have : U.card = d - I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ]
    rw [this, Nat.cast_sub (by omega)]
    have : (2 * I.card : ℝ) < d := by exact_mod_cast (by omega : 2 * I.card < d)
    linarith
  have hsumU : ∑ i ∈ U, g i < ∑ i ∈ U, (1 : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    calc ∑ i ∈ U, g i ≤ ∑ i, g i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun i _ _ => hg0 i
      _ ≤ d / 2 := hsumg
      _ < U.card := hUcard
  obtain ⟨i, hiU, hgi⟩ := Finset.exists_lt_of_sum_lt hsumU
  have hiI : i ∉ I := by simpa [U] using hiU
  have hq₁i : q₁ i < 1 := by
    have : 0 ≤ q₂ i / b := div_nonneg (hq₂ i) hb0.le
    simp only [g] at hgi; linarith
  have hq₂i : q₂ i / (1 - q₁ i) < b := by
    have h1 : 0 < 1 - q₁ i := by linarith
    rw [div_lt_iff₀ h1]
    have : q₂ i / b < 1 - q₁ i := by simp only [g] at hgi; linarith
    rwa [div_lt_iff₀ hb0, mul_comm] at this
  -- the update
  obtain ⟨hpd, htr⟩ := rankOne_update hA' (rowVec Y i) hq₁i
  refine ⟨i, hiI, ?_⟩
  have hu' : ((4 * s + 4 * (insert i I).card) / d : ℝ) = u + Δ := by
    rw [Finset.card_insert_of_notMem hiI, hu, hΔ]; push_cast; ring
  have hM : ((4 * s + 4 * (insert i I).card) / d : ℝ) • (1 : Matrix σ σ ℂ) -
      rowGram Y (insert i I) = A' - (rowVec Y i)ᴴ * rowVec Y i := by
    rw [hu', rowGram_insert Y hiI, smul_one_sub_add]
    simp only [A', A, T]; abel
  show (_ : Matrix σ σ ℂ).PosDef ∧ _
  rw [hM]
  refine ⟨hpd, ?_⟩
  rw [htr]
  have : (trace (rowVec Y i * A'⁻¹ * A'⁻¹ * (rowVec Y i)ᴴ)).re = q₂ i := by
    simp only [q₂, R, Matrix.mul_assoc]
  rw [this]
  have : rtr A'⁻¹ + q₂ i / (1 - q₁ i) < rtr A⁻¹ := by
    have := hq₂i; simp only [b] at this; linarith
  linarith

theorem norm_lt_of_posDef_sub [Nonempty σ] {T : Matrix σ σ ℂ} (hT : 0 ≤ T) {u : ℝ}
    (h : (u • (1 : Matrix σ σ ℂ) - T).PosDef) : ‖T‖ < u := by
  have hspec := CStarAlgebra.norm_mem_spectrum_of_nonneg T hT
  have hmem : u - ‖T‖ ∈ spectrum ℝ (algebraMap ℝ (Matrix σ σ ℂ) u - T) := by
    rw [← spectrum.singleton_sub_eq]
    exact ⟨u, rfl, ‖T‖, hspec, rfl⟩
  rw [algebraMap_eq_smul_one'] at hmem
  have hsp : IsStrictlyPositive (u • (1 : Matrix σ σ ℂ) - T) :=
    (Matrix.isStrictlyPositive_iff_posDef).2 h
  have := hsp.spectrum_pos hmem
  linarith

/-- **Moving-barrier lemma** (Row selection). Let `Y` be a `d × s` contraction with `1 ≤ s ≤ d/2`. There
are `s` distinct rows `𝓘` with `‖Y_𝓘‖² < 8s/d`. -/
theorem lemma_2_1 (Y : Matrix ρ σ ℂ) (hY : ‖Y‖ ≤ 1) (hs : 1 ≤ Fintype.card σ)
    (hsd : 2 * Fintype.card σ ≤ Fintype.card ρ) :
    ∃ I : Finset ρ, I.card = Fintype.card σ ∧
      ‖restrictRows Y I‖ ^ 2 < 8 * Fintype.card σ / Fintype.card ρ := by
  have : Nonempty σ := Fintype.card_pos_iff.1 hs
  have hd : 0 < Fintype.card ρ := by omega
  have hYY : Yᴴ * Y ≤ 1 := by
    have := (norm_le_iff_conjTranspose_mul_self_le Y zero_le_one).1 hY
    simpa using this
  -- induction on the number of selected rows
  have key : ∀ j ≤ Fintype.card σ, ∃ I : Finset ρ, I.card = j ∧ BarrierInv Y I := by
    intro j
    induction j with
    | zero => intro _; exact ⟨∅, rfl, barrierInv_empty Y hd⟩
    | succ j ih =>
      intro hj
      obtain ⟨I, hIc, hI⟩ := ih (by omega)
      obtain ⟨i, hi, hi'⟩ := barrierInv_step hYY hsd hI (by omega)
      exact ⟨insert i I, by rw [Finset.card_insert_of_notMem hi, hIc], hi'⟩
  obtain ⟨I, hIc, hI⟩ := key _ le_rfl
  refine ⟨I, hIc, ?_⟩
  have hpd := hI.1
  rw [hIc] at hpd
  rw [← norm_conjTranspose_mul_self', restrictRows_gram]
  have := norm_lt_of_posDef_sub (rowGram_nonneg Y I) hpd
  calc ‖rowGram Y I‖ < (4 * Fintype.card σ + 4 * Fintype.card σ) / Fintype.card ρ := this
    _ = 8 * Fintype.card σ / Fintype.card ρ := by ring

end Lemma21

end LinearQuerySynthesis
