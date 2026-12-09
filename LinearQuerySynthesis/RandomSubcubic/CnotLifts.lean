import LinearQuerySynthesis.Elem.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Determinant-one lifts for the CNOT letters of the two-qubit local walk.
A two-qubit CNOT in either orientation permutes the four basis labels by one
transposition. The two lifts have different scalar phases and must be separate
uniform generator slots, even though their physical Clifford+T instructions
are identical. Only this two-qubit determinant, not the determinant after
extension to a larger space, is relevant to the local generator set. -/
namespace LinearQuerySynthesis.RandomSubcubic.CnotLifts
open Matrix Elem

theorem swap_det (i j : Fin 4) (h : i ≠ j) :
    ((Equiv.swap i j).permMatrix ℂ).det = -1 := by
  rw [Matrix.det_permutation, Equiv.Perm.sign_swap h]
  norm_num

theorem omega_unit : ω*star ω=1 := by
  rw [star_ω, mul_comm, ← pow_succ]
  exact ω_pow_eight

/-- The compensating phase for T on one of two qubits. Its square times
the physical one-qubit T determinant equals one. -/
noncomputable def eta : ℂ := Complex.exp (-(↑Real.pi/4*Complex.I)/2)

theorem eta_sq : eta^2 * ω = 1 := by
  rw [eta, ω, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2; push_cast; ring

theorem eta_unit : eta*star eta=1 := by
  rw [eta, Complex.star_def, Complex.mul_conj']
  have he : -(↑Real.pi/4*Complex.I)/2 = ((-(Real.pi/8):ℝ):ℂ)*Complex.I := by push_cast; ring
  rw [he, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- The determinant factor on a two-qubit embedded T is ω². -/
theorem lifted_T_det {τ : Type} [Fintype τ] [DecidableEq τ] (d : Fintype.card τ=4)
    (A : Matrix τ τ ℂ) (h : A.det = ω^2) : (eta • A).det = 1 := by
  rw [Matrix.det_smul, d, h, show 4=2*2 by decide, pow_mul, ← mul_pow, eta_sq, one_pow]

theorem plus_det (A : Matrix (Fin 4) (Fin 4) ℂ) (ha : A.det = -1) :
    (ω • A).det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, ω_pow_four, ha]
  norm_num

theorem minus_det (A : Matrix (Fin 4) (Fin 4) ℂ) (ha : A.det = -1) :
    ((star ω) • A).det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, ← star_pow, ω_pow_four, ha]
  norm_num

theorem adjoint_lift (A : Matrix (Fin 4) (Fin 4) ℂ) (ha : A.conjTranspose = A) :
    (ω • A).conjTranspose = (star ω) • A := by
  rw [Matrix.conjTranspose_smul, ha]

/-- No determinant-one scalar lift of an involution of determinant -1
can itself have scalar square one. -/
theorem no_self_inverse_phase (A : Matrix (Fin 4) (Fin 4) ℂ) (ha : A.det = -1)
    (c : ℂ) (h : (c • A).det=1) : c^2 ≠ 1 := by
  intro he
  rw [Matrix.det_smul, Fintype.card_fin, ha, show 4=2*2 by decide, pow_mul, he] at h
  norm_num at h

end LinearQuerySynthesis.RandomSubcubic.CnotLifts
