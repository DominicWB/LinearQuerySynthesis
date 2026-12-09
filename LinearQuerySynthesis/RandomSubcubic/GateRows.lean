import LinearQuerySynthesis.RandomSubcubic.WordNumerics
import LinearQuerySynthesis.RandomSubcubic.UndoBasis
import LinearQuerySynthesis.Elem.Basic
import LinearQuerySynthesis.Enum

/-! # Classical row updates implement the actual elementary basis word
The gate matrix is the elementary gate of the main library, with its physical
phase, acting on the first power-of-two sector and as the identity elsewhere.
The classical branch inspects at most two rows for each letter. -/
namespace LinearQuerySynthesis.RandomSubcubic.GateRows
open Matrix Elem WordNumerics
open scoped Matrix Matrix.Norms.L2Operator

/-- Low integer indices form the active qubit sector. -/
def layout {d : ℕ} (m : ℕ) (h : 2^m ≤ d) :
    Fin d ≃ St (Fin m) ⊕ Fin (d - 2^m) :=
  ((finCongr (by omega : d = 2^m + (d-2^m))).trans finSumFinEquiv.symm).trans
    ((wordEquiv m).symm.sumCongr (Equiv.refl _))

variable {d m t : ℕ} (e : Fin d ≃ St (Fin m) ⊕ Fin t)

def row (g : EG (Fin m)) (i : Fin d) : Row d :=
  match e i with
  | .inr _ => .copy i
  | .inl x =>
    let idx := fun y => e.symm (.inl y)
    match g with
    | .H a =>
      let s := split a
      .butterfly (idx (s.symm ((s x).1, 0))) (idx (s.symm ((s x).1, 1))) (decide (x a = 1))
    | .T a => if x a = 1 then .phase i false else .copy i
    | .Tdg a => if x a = 1 then .phase i true else .copy i
    | .CNOT a b => .copy (idx ((cnotPerm a b).symm x))

noncomputable def physical (g : EG (Fin m)) : Matrix (Fin d) (Fin d) ℂ :=
  (UndoBasis.active (B := Fin t) g.mat).submatrix e e

theorem physical_unitary (g : EG (Fin m)) : physical e g ∈ unitaryGroup _ ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (UndoBasis.active_unitary g.mat_mem_unitaryGroup) e

private theorem ω_explicit : ω = ((Real.sqrt 2 / 2 : ℝ) : ℂ) +
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [ω, show (↑Real.pi / 4 * Complex.I) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]

private theorem binary_sum (f : ZMod 2 → ℂ) : ∑ a, f a = f 0 + f 1 := Fin.sum_univ_two f

private theorem two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

private theorem had_scale : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = c := by
  rw [← Complex.ofReal_inv]
  apply congrArg Complex.ofReal
  change (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2
  have hp : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private theorem phase_plus : Exec.QC.toC (sign false) * c = ω := by
  rw [ω_explicit]
  have he : Exec.QC.toC (sign false) = 1 + Complex.I := by
    apply Complex.ext <;> norm_num [Exec.QC.toC, sign]
  rw [he]
  unfold c
  ring

private theorem phase_minus : Exec.QC.toC (sign true) * c = star ω := by
  rw [ω_explicit]
  have he : Exec.QC.toC (sign true) = 1 - Complex.I := by
    apply Complex.ext <;> norm_num [Exec.QC.toC, sign]
  rw [he]
  unfold c
  simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  ring

variable {k : ℕ}

private theorem onWire_action (a : Fin m) (g : Matrix (ZMod 2) (ZMod 2) ℂ)
    (X : Matrix (St (Fin m)) (Fin k) ℂ) (x : St (Fin m)) (j : Fin k) :
    (onWire a g * X) x j =
      g (x a) 0 * X ((split a).symm (((split a) x).1,0)) j +
      g (x a) 1 * X ((split a).symm (((split a) x).1,1)) j := by
  rw [Matrix.mul_apply, ← (split a).symm.sum_comp]
  simp only [onWire, ctrlW, Matrix.submatrix_apply, Equiv.apply_symm_apply, ctrl_apply,
    Fintype.sum_prod_type, ite_mul, zero_mul, split_apply_snd]
  simp_rw [Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  exact binary_sum _

private theorem physical_inl (g : EG (Fin m)) (X : Matrix (Fin d) (Fin k) ℂ)
    (x : St (Fin m)) (j : Fin k) :
    (physical e g * X) (e.symm (.inl x)) j =
      (g.mat * (Matrix.of fun y l => X (e.symm (.inl y)) l)) x j := by
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type, Matrix.mul_apply]
  simp [physical, UndoBasis.active]

private theorem physical_inr (g : EG (Fin m)) (X : Matrix (Fin d) (Fin k) ℂ)
    (x : Fin t) (j : Fin k) :
    (physical e g * X) (e.symm (.inr x)) j = X (e.symm (.inr x)) j := by
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_sum_type]
  simp [physical, UndoBasis.active, Matrix.one_apply, ite_mul]

/-- Every classical row is the action of its original, unnormalised-in-phase
elementary gate on the addressed dense matrix (including inactive rows). -/
theorem row_action (g : EG (Fin m)) (X : Matrix (Fin d) (Fin k) ℂ) (i : Fin d) (j : Fin k) :
    refRow (fun l => X l j) (row e g i) = (physical e g * X) i j := by
  obtain ⟨x,rfl⟩ := e.symm.surjective i
  cases x with
  | inr z => rw [physical_inr]; simp [row, refRow]
  | inl x =>
    rw [physical_inl]
    cases g with
    | CNOT a b =>
      simp [row, refRow, EG.mat, permMat_mul_apply]
    | T a =>
      rw [EG.mat, matT, onWire_diagonal, Matrix.diagonal_mul]
      rcases two_cases (x a) with h|h <;>
        simp [row, refRow, h, tph, phase_plus, show ZMod.val (1 : ZMod 2) = 1 from rfl]
    | Tdg a =>
      rw [EG.mat, matTdg, onWire_diagonal, Matrix.diagonal_mul]
      rcases two_cases (x a) with h|h <;>
        simp [row, refRow, h, tph, phase_minus, show ZMod.val (1 : ZMod 2) = 1 from rfl]
    | H a =>
      rw [EG.mat, onWire_action]
      rcases two_cases (x a) with h|h <;>
        simp [row, refRow, h, matH, sgn, had_scale] <;> ring

/-- Agreement through the full chronological word, for any rectangular input. -/
theorem word_action (gs : List (EG (Fin m))) (X : ArrayPair d k) :
    value (run (gs.map (row e)) X) = UndoBasis.eval (physical e) gs * value X := by
  rw [run_spec]
  suffices h : ∀ gs (A : Matrix (Fin d) (Fin k) ℂ),
      runRef (gs.map (row e)) A = UndoBasis.eval (physical e) gs * A from h gs (value X)
  intro gs
  induction gs with
  | nil => intro A; simp [runRef, UndoBasis.eval]
  | cons g gs ih =>
    intro A
    simp only [List.map_cons, runRef, UndoBasis.eval, Matrix.mul_assoc]
    rw [show (fun i j => refRow (fun a => A a j) (row e g i)) = physical e g * A from
      funext (fun i => funext fun j => row_action e g A i j)]
    exact ih _

end LinearQuerySynthesis.RandomSubcubic.GateRows
