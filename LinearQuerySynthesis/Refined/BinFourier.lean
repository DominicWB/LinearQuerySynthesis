/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinaryField

/-!
# Fourier analysis on the binary grid and the frequency support of the encoder columns

The port of `LinearQuerySynthesis.Fourier` to the binary grid of Appendix H.3 (namespace
`Refined.Bin`): the same statements with the characters `chiB`, the label frequencies `freqB` and
the phase matrices `binPhase`.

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

namespace Refined

namespace Bin

open Matrix

variable {L nR s : ℕ}

section FourierCoeff

/-- The Fourier coefficient `f̂(w) = |G|⁻¹ ∑_z conj(χ_w(z)) f(z)`. -/
noncomputable def fourierCoeff (f : BGrid L nR → ℂ) (w : BGrid L nR) : ℂ :=
  (Fintype.card (BGrid L nR) : ℂ)⁻¹ * ∑ z, star (chiB w z) * f z

theorem chiB_comm (w z : BGrid L nR) : chiB w z = chiB z w := by
  unfold chiB
  rw [mul_comm w.1 z.1]
  congr 1
  refine Finset.prod_congr rfl fun u _ => Finset.prod_congr rfl fun h _ => ?_
  rw [mul_comm]

theorem card_bgrid_ne_zero : (Fintype.card (BGrid L nR) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero

/-- Fourier inversion: `f(z) = ∑_w f̂(w) χ_w(z)`. -/
theorem fourier_inversion (f : BGrid L nR → ℂ) (z : BGrid L nR) :
    f z = ∑ w, fourierCoeff f w * chiB w z := by
  simp only [fourierCoeff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h : ∀ z' : BGrid L nR, ∑ w, (Fintype.card (BGrid L nR) : ℂ)⁻¹ * (star (chiB w z') * f z') *
      chiB w z = if z' = z then f z else 0 := by
    intro z'
    have e : ∑ w : BGrid L nR, chiB z w * star (chiB z' w) =
        if z = z' then (Fintype.card (BGrid L nR) : ℂ) else 0 := sum_chiB_mul_star z z'
    calc ∑ w, (Fintype.card (BGrid L nR) : ℂ)⁻¹ * (star (chiB w z') * f z') * chiB w z
        = (Fintype.card (BGrid L nR) : ℂ)⁻¹ * f z' * ∑ w, chiB z w * star (chiB z' w) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [chiB_comm w z, chiB_comm w z']; ring
      _ = if z' = z then f z else 0 := by
          rw [e]
          by_cases hz : z' = z
          · subst hz
            have hc := card_bgrid_ne_zero (L := L) (nR := nR)
            simp only [ite_true]
            field_simp
          · simp [hz, Ne.symm hz]
  rw [Finset.sum_congr rfl fun z' _ => h z', Finset.sum_ite_eq']
  simp

/-- `χ_v · f` has Fourier coefficients `f̂(w - v)`. -/
theorem fourierCoeff_chi_mul (v : BGrid L nR) (f : BGrid L nR → ℂ) (w : BGrid L nR) :
    fourierCoeff (fun z => chiB v z * f z) w = fourierCoeff f (w - v) := by
  simp only [fourierCoeff]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← chiB_neg_left, ← chiB_neg_left, ← mul_assoc, ← chiB_add_left]
  congr 2; abel

theorem fourierCoeff_add (f g : BGrid L nR → ℂ) (w : BGrid L nR) :
    fourierCoeff (fun z => f z + g z) w = fourierCoeff f w + fourierCoeff g w := by
  simp only [fourierCoeff, mul_add, Finset.sum_add_distrib]

theorem fourierCoeff_smul (c : ℂ) (f : BGrid L nR → ℂ) (w : BGrid L nR) :
    fourierCoeff (fun z => c * f z) w = c * fourierCoeff f w := by
  simp only [fourierCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => by ring

theorem fourierCoeff_sum {ι : Type*} (t : Finset ι) (f : ι → BGrid L nR → ℂ) (w : BGrid L nR) :
    fourierCoeff (fun z => ∑ k ∈ t, f k z) w = ∑ k ∈ t, fourierCoeff (f k) w := by
  simp only [fourierCoeff, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem fourierCoeff_const (c : ℂ) (w : BGrid L nR) :
    fourierCoeff (fun _ => c) w = if w = 0 then c else 0 := by
  simp only [fourierCoeff]
  have h := sum_chiB_mul_star (0 : BGrid L nR) w
  simp only [chiB_zero_left, one_mul] at h
  rw [← Finset.sum_mul, h]
  by_cases hw : w = 0
  · subst hw
    have hc := card_bgrid_ne_zero (L := L) (nR := nR)
    simp only [ite_true]
    field_simp
  · simp [hw, Ne.symm hw]

theorem fourierCoeff_star (f : BGrid L nR → ℂ) (w : BGrid L nR) :
    fourierCoeff (fun z => star (f z)) w = star (fourierCoeff f (-w)) := by
  simp only [fourierCoeff, star_mul', star_sum, chiB_neg_left, star_star, star_inv₀,
    star_natCast]

/-- The Fourier support of `f` lies in `S`. -/
def FourierSupp (f : BGrid L nR → ℂ) (S : Set (BGrid L nR)) : Prop :=
  ∀ w, fourierCoeff f w ≠ 0 → w ∈ S

theorem FourierSupp.smul {f : BGrid L nR → ℂ} {S : Set (BGrid L nR)} (h : FourierSupp f S) (c : ℂ) :
    FourierSupp (fun z => c * f z) S := by
  intro w hw
  rw [fourierCoeff_smul] at hw
  exact h w (right_ne_zero_of_mul hw)

theorem FourierSupp.sum {ι : Type*} (t : Finset ι) {f : ι → BGrid L nR → ℂ} {S : Set (BGrid L nR)}
    (h : ∀ k ∈ t, FourierSupp (f k) S) : FourierSupp (fun z => ∑ k ∈ t, f k z) S := by
  intro w hw
  rw [fourierCoeff_sum] at hw
  obtain ⟨k, hk, hk'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  exact h k hk w hk'

theorem FourierSupp.chi_mul {f : BGrid L nR → ℂ} {S : Set (BGrid L nR)} (h : FourierSupp f S)
    (v : BGrid L nR) : FourierSupp (fun z => chiB v z * f z) {w | w - v ∈ S} := by
  intro w hw
  rw [fourierCoeff_chi_mul] at hw
  exact h _ hw

theorem FourierSupp.mono {f : BGrid L nR → ℂ} {S S' : Set (BGrid L nR)} (h : FourierSupp f S)
    (hS : S ⊆ S') : FourierSupp f S' := fun w hw => hS (h w hw)

theorem FourierSupp.star {f : BGrid L nR → ℂ} {S : Set (BGrid L nR)} (h : FourierSupp f S) :
    FourierSupp (fun z => star (f z)) {w | -w ∈ S} := by
  intro w hw
  rw [fourierCoeff_star] at hw
  exact h _ (fun h0 => hw (by rw [h0, star_zero]))

theorem fourierSupp_const (c : ℂ) : FourierSupp (fun _ : BGrid L nR => c) {0} := by
  intro w hw
  rw [fourierCoeff_const] at hw
  by_contra h
  exact hw (ite_eq_right h)

end FourierCoeff

/-! ### The frequency support of the path entries -/

section Paths

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {F : Type*} [Field F]
  (coord : F →+ (Fin nR → ZMod 2)) (α : Fin s → F)

theorem msFreqB_cons (i : Fin s) (μ : Multiset (Fin s)) :
    msFreqB (L := L) coord α (i ::ₘ μ) = freqB coord α i + msFreqB coord α μ := by
  simp [msFreqB]

/-- The frequencies of multisets of size `k` containing `i`: `{∑_{j∈μ} ν_j : |μ| = k, i ∈ μ}`. -/
def pathFreqs (k : ℕ) (i : Fin s) : Set (BGrid L nR) :=
  {w | ∃ μ : Multiset (Fin s), Multiset.card μ = k ∧ i ∈ μ ∧ w = msFreqB coord α μ}

theorem binPhase_mul_apply (z : BGrid L nR) {n : Type*} [Fintype n]
    (X : Matrix (Fin s) n ℂ) (i : Fin s) (a : n) :
    ((binPhase coord α z : Matrix (Fin s) (Fin s) ℂ) * X) i a = chiB (freqB coord α i) z * X i a := by
  rw [binPhase, diagonal_mul]

/-- The path matrix `Z(z) (D Z(z))^h C` on the binary grid. -/
noncomputable def pathMatrix (D : Matrix (Fin s) (Fin s) ℂ) (C : Matrix (Fin s) κ ℂ)
    (h : ℕ) (z : BGrid L nR) : Matrix (Fin s) κ ℂ :=
  binPhase coord α z * (D * binPhase coord α z) ^ h * C

omit [DecidableEq κ] in
/-- The entries of `Z (D Z)^h C` have Fourier support in the frequencies of multisets of size
`h + 1` containing the initial index. -/
theorem fourierSupp_pathEntry (D : Matrix (Fin s) (Fin s) ℂ) (C : Matrix (Fin s) κ ℂ)
    (h : ℕ) (i : Fin s) (a : κ) :
    FourierSupp (fun z : BGrid L nR => pathMatrix coord α D C h z i a)
      (pathFreqs coord α (h + 1) i) := by
  induction h generalizing i with
  | zero =>
    have e : ∀ z : BGrid L nR, pathMatrix coord α D C 0 z i a =
        chiB (freqB coord α i) z * C i a := fun z => by
      rw [pathMatrix, pow_zero, Matrix.mul_one, binPhase_mul_apply]
    simp_rw [e]
    have := ((fourierSupp_const (L := L) (nR := nR) (C i a)).chi_mul (freqB coord α i))
    refine this.mono ?_
    intro w hw
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_eq_zero] at hw
    exact ⟨{i}, rfl, Multiset.mem_singleton_self i, by simp [hw, msFreqB]⟩
  | succ h ih =>
    have e : ∀ z : BGrid L nR, pathMatrix coord α D C (h + 1) z i a =
        chiB (freqB coord α i) z * ∑ k, D i k * pathMatrix coord α D C h z k a := by
      intro z
      have : pathMatrix coord α D C (h + 1) z =
          binPhase coord α z * (D * pathMatrix coord α D C h z) := by
        rw [pathMatrix, pathMatrix, pow_succ']
        simp only [Matrix.mul_assoc]
      rw [this, binPhase_mul_apply]
      rfl
    simp_rw [e]
    have hsum : FourierSupp (fun z : BGrid L nR =>
        ∑ k, D i k * pathMatrix coord α D C h z k a)
        {w | ∃ k : Fin s, w ∈ pathFreqs (L := L) (nR := nR) coord α (h + 1) k} := by
      refine FourierSupp.sum _ fun k _ => ?_
      exact ((ih k).smul (D i k)).mono fun w hw => ⟨k, hw⟩
    refine (hsum.chi_mul (freqB coord α i)).mono ?_
    intro w hw
    obtain ⟨k, μ, hμc, hkμ, hμ⟩ := hw
    refine ⟨i ::ₘ μ, by rw [Multiset.card_cons, hμc], Multiset.mem_cons_self i μ, ?_⟩
    rw [msFreqB_cons, ← hμ]; abel

end Paths

end Bin

end Refined

end LinearQuerySynthesis
