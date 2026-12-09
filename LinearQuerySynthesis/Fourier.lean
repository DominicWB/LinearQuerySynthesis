/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PhaseGrid

/-!
# Fourier analysis on the phase grid and the frequency support of the encoder columns

Appendix D.1: "The Fourier expansion identifies which input indices can give any particular
output." For a function `f` on the grid `G`, its Fourier coefficient is
`f̂(w) = |G|⁻¹ ∑_z conj(χ_w(z)) f(z)`, and `f = ∑_w f̂(w) χ_w` (`fourier_inversion`).

`FourierSupp f S` says that `f̂` vanishes outside `S`. The entries of
`Z(DZ)^{m-1}C` are sums over paths of `m` phases (Appendix C.2: "A term with `m` phases has
frequency `w = ± ∑_{j=1}^m v_{i_j}`"); `fourierSupp_pathEntry` records the consequence used by the
encoder: the `(i, a)` entry has Fourier support in the frequencies `∑_{j∈μ} v_j` of multisets `μ`
of size `m` that contain the initial index `i`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

open Matrix

variable {M L s : ℕ} [NeZero M]

section FourierCoeff

/-- The Fourier coefficient `f̂(w) = |G|⁻¹ ∑_z conj(χ_w(z)) f(z)`. -/
noncomputable def fourierCoeff (f : Grid M L → ℂ) (w : Grid M L) : ℂ :=
  (Fintype.card (Grid M L) : ℂ)⁻¹ * ∑ z, star (chi w z) * f z

theorem chi_comm (w z : Grid M L) : chi w z = chi z w := by rw [chi, chi, pairing_comm]

theorem card_grid_ne_zero : (Fintype.card (Grid M L) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- Fourier inversion: `f(z) = ∑_w f̂(w) χ_w(z)`. -/
theorem fourier_inversion (f : Grid M L → ℂ) (z : Grid M L) :
    f z = ∑ w, fourierCoeff f w * chi w z := by
  simp only [fourierCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ z' : Grid M L, ∑ w, (Fintype.card (Grid M L) : ℂ)⁻¹ * (star (chi w z') * f z') *
      chi w z = if z' = z then f z else 0 := by
    intro z'
    have e : ∑ w : Grid M L, chi z w * star (chi z' w) =
        if z = z' then (Fintype.card (Grid M L) : ℂ) else 0 := sum_chi_mul_star z z'
    calc ∑ w, (Fintype.card (Grid M L) : ℂ)⁻¹ * (star (chi w z') * f z') * chi w z
        = (Fintype.card (Grid M L) : ℂ)⁻¹ * f z' * ∑ w, chi z w * star (chi z' w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [chi_comm w z, chi_comm w z']; ring
      _ = if z' = z then f z else 0 := by
          rw [e]
          by_cases hz : z' = z
          · subst hz
            have hc := card_grid_ne_zero (M := M) (L := L)
            simp only [ite_true]
            field_simp
          · simp [hz, Ne.symm hz]
  rw [Finset.sum_congr rfl fun z' _ => h z', Finset.sum_ite_eq']
  simp

/-- `χ_v · f` has Fourier coefficients `f̂(w - v)`. -/
theorem fourierCoeff_chi_mul (v : Grid M L) (f : Grid M L → ℂ) (w : Grid M L) :
    fourierCoeff (fun z => chi v z * f z) w = fourierCoeff f (w - v) := by
  simp only [fourierCoeff]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← chi_neg_left, ← chi_neg_left, ← mul_assoc, ← chi_add_left]
  congr 2; abel

theorem fourierCoeff_add (f g : Grid M L → ℂ) (w : Grid M L) :
    fourierCoeff (fun z => f z + g z) w = fourierCoeff f w + fourierCoeff g w := by
  simp only [fourierCoeff, mul_add, Finset.sum_add_distrib]

theorem fourierCoeff_smul (c : ℂ) (f : Grid M L → ℂ) (w : Grid M L) :
    fourierCoeff (fun z => c * f z) w = c * fourierCoeff f w := by
  simp only [fourierCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => by ring

theorem fourierCoeff_sum {ι : Type*} (t : Finset ι) (f : ι → Grid M L → ℂ) (w : Grid M L) :
    fourierCoeff (fun z => ∑ k ∈ t, f k z) w = ∑ k ∈ t, fourierCoeff (f k) w := by
  simp only [fourierCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem fourierCoeff_const (c : ℂ) (w : Grid M L) :
    fourierCoeff (fun _ => c) w = if w = 0 then c else 0 := by
  simp only [fourierCoeff]
  have h := sum_chi_mul_star (0 : Grid M L) w
  simp only [chi_zero_left, one_mul] at h
  rw [← Finset.sum_mul, h]
  by_cases hw : w = 0
  · subst hw
    have hc := card_grid_ne_zero (M := M) (L := L)
    simp only [ite_true]
    field_simp
  · simp [hw, Ne.symm hw]

theorem fourierCoeff_star (f : Grid M L → ℂ) (w : Grid M L) :
    fourierCoeff (fun z => star (f z)) w = star (fourierCoeff f (-w)) := by
  simp only [fourierCoeff, star_mul', star_sum, chi_neg_left, star_star, star_inv₀,
    star_natCast]

/-- The Fourier support of `f` lies in `S`. -/
def FourierSupp (f : Grid M L → ℂ) (S : Set (Grid M L)) : Prop :=
  ∀ w, fourierCoeff f w ≠ 0 → w ∈ S

theorem FourierSupp.smul {f : Grid M L → ℂ} {S : Set (Grid M L)} (h : FourierSupp f S) (c : ℂ) :
    FourierSupp (fun z => c * f z) S := by
  intro w hw
  rw [fourierCoeff_smul] at hw
  exact h w (right_ne_zero_of_mul hw)

theorem FourierSupp.sum {ι : Type*} (t : Finset ι) {f : ι → Grid M L → ℂ} {S : Set (Grid M L)}
    (h : ∀ k ∈ t, FourierSupp (f k) S) : FourierSupp (fun z => ∑ k ∈ t, f k z) S := by
  intro w hw
  rw [fourierCoeff_sum] at hw
  obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact h k hk w hk'

theorem FourierSupp.chi_mul {f : Grid M L → ℂ} {S : Set (Grid M L)} (h : FourierSupp f S)
    (v : Grid M L) : FourierSupp (fun z => chi v z * f z) {w | w - v ∈ S} := by
  intro w hw
  rw [fourierCoeff_chi_mul] at hw
  exact h _ hw

theorem FourierSupp.mono {f : Grid M L → ℂ} {S S' : Set (Grid M L)} (h : FourierSupp f S)
    (hS : S ⊆ S') : FourierSupp f S' := fun w hw => hS (h w hw)

theorem FourierSupp.star {f : Grid M L → ℂ} {S : Set (Grid M L)} (h : FourierSupp f S) :
    FourierSupp (fun z => star (f z)) {w | -w ∈ S} := by
  intro w hw
  rw [fourierCoeff_star] at hw
  exact h _ (fun h0 => hw (by rw [h0, star_zero]))

theorem fourierSupp_const (c : ℂ) : FourierSupp (fun _ : Grid M L => c) {0} := by
  intro w hw
  rw [fourierCoeff_const] at hw
  by_contra h
  exact hw (ite_eq_right h)

end FourierCoeff

/-! ### The frequency support of the path entries -/

section Paths

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The frequencies of multisets of size `m` containing `i`: `{∑_{j∈μ} v_j : |μ| = m, i ∈ μ}`. -/
def pathFreqs (P : ℕ) (m : ℕ) (i : Fin s) : Set (Grid M L) :=
  {w | ∃ μ : Multiset (Fin s), Multiset.card μ = m ∧ i ∈ μ ∧ w = multisetFreq P μ}

theorem gridPhase_mul_apply (P : ℕ) (z : Grid M L) {n : Type*} [Fintype n]
    (X : Matrix (Fin s) n ℂ) (i : Fin s) (a : n) :
    ((gridPhase P z : Matrix (Fin s) (Fin s) ℂ) * X) i a = chi (freqVec P i) z * X i a := by
  rw [gridPhase, diagonal_mul]

/-- The path matrix `Z(z) (D Z(z))^h C`, whose entries are sums over paths of `h + 1` phases. -/
noncomputable def pathMatrix (P : ℕ) (D : Matrix (Fin s) (Fin s) ℂ) (C : Matrix (Fin s) κ ℂ)
    (h : ℕ) (z : Grid M L) : Matrix (Fin s) κ ℂ :=
  gridPhase P z * (D * gridPhase P z) ^ h * C

/-- The entries of `Z (D Z)^h C` have Fourier support in the frequencies of multisets of size
`h + 1` containing the initial index (Appendix C.2; Appendix D.1: "Every term of (D.1) contains a
conjugated phase for its initial index `j`"). -/
theorem fourierSupp_pathEntry (P : ℕ) (D : Matrix (Fin s) (Fin s) ℂ) (C : Matrix (Fin s) κ ℂ)
    (h : ℕ) (i : Fin s) (a : κ) :
    FourierSupp (fun z : Grid M L => pathMatrix P D C h z i a) (pathFreqs P (h + 1) i) := by
  induction h generalizing i with
  | zero =>
    have e : ∀ z : Grid M L, pathMatrix P D C 0 z i a = chi (freqVec P i) z * C i a := fun z => by
      rw [pathMatrix, pow_zero, Matrix.mul_one, gridPhase_mul_apply]
    simp_rw [e]
    have := ((fourierSupp_const (M := M) (L := L) (C i a)).chi_mul (freqVec P i))
    refine this.mono ?_
    intro w hw
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_eq_zero] at hw
    exact ⟨{i}, rfl, Multiset.mem_singleton_self i, by simp [hw, multisetFreq]⟩
  | succ h ih =>
    have e : ∀ z : Grid M L, pathMatrix P D C (h + 1) z i a =
        chi (freqVec P i) z * ∑ k, D i k * pathMatrix P D C h z k a := by
      intro z
      have : pathMatrix P D C (h + 1) z = gridPhase P z * (D * pathMatrix P D C h z) := by
        rw [pathMatrix, pathMatrix, pow_succ']
        simp only [Matrix.mul_assoc]
      rw [this, gridPhase_mul_apply]
      rfl
    simp_rw [e]
    have hsum : FourierSupp (fun z : Grid M L =>
        ∑ k, D i k * pathMatrix P D C h z k a)
        {w | ∃ k : Fin s, w ∈ pathFreqs (M := M) (L := L) P (h + 1) k} := by
      refine FourierSupp.sum _ fun k _ => ?_
      exact ((ih k).smul (D i k)).mono fun w hw => ⟨k, hw⟩
    refine (hsum.chi_mul (freqVec P i)).mono ?_
    intro w hw
    obtain ⟨k, μ, hμc, hkμ, hμ⟩ := hw
    refine ⟨i ::ₘ μ, by rw [Multiset.card_cons, hμc], Multiset.mem_cons_self i μ, ?_⟩
    rw [multisetFreq_cons, ← hμ]; abel

end Paths

end LinearQuerySynthesis
