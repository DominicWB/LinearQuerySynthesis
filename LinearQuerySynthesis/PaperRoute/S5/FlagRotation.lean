/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_E_rot
import LinearQuerySynthesis.PaperRoute.S5.P_Spec_B_phase

/-!
# The flag rotation of Appendix F from smaller primitives (`FlagRotCircuits`)

Part 1: one-qubit algebra. `R_z`, `R_y` (by Clifford conjugation of `R_z`), the form
`flagRot a = R_z(φ) R_y(2θ) R_z(-φ)`, Lipschitz bounds, and the error of the
controlled-rotation gadget `V, CNOT, V†, CNOT` (the two scalar phases cancel exactly).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

namespace FlagRotProof

open Matrix Gates

/-! ### One-qubit rotations -/

/-- `R_z(β) = exp(-iβσ_z/2) = diag(e^{-iβ/2}, e^{iβ/2})` (`false` is `|0⟩`). -/
noncomputable def rzMat (β : ℝ) : Matrix Bool Bool ℂ :=
  diagonal fun a => Complex.exp (((if a then β / 2 else -(β / 2) : ℝ) : ℂ) * Complex.I)

/-- `R_y(β) = exp(-iβσ_y/2)`: `cos(β/2)` on the diagonal, `sin(β/2)` at `(1,0)` and
`-sin(β/2)` at `(0,1)`. -/
noncomputable def ryMat (β : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then ((Real.cos (β / 2) : ℝ) : ℂ)
    else if a then ((Real.sin (β / 2) : ℝ) : ℂ) else -((Real.sin (β / 2) : ℝ) : ℂ)

theorem rzMat_mul (s t : ℝ) : rzMat s * rzMat t = rzMat (s + t) := by
  rw [rzMat, rzMat, diagonal_mul_diagonal, rzMat]
  congr 1
  funext a
  rw [← Complex.exp_add]
  congr 1
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;> ring

theorem rzMat_mul_assoc (s t : ℝ) (M : Matrix Bool Bool ℂ) :
    rzMat s * (rzMat t * M) = rzMat (s + t) * M := by
  rw [← Matrix.mul_assoc, rzMat_mul]

theorem rzMat_zero : rzMat 0 = 1 := by
  rw [rzMat, ← diagonal_one]
  congr 1
  funext a
  cases a <;> simp

theorem rzMat_conjTranspose (t : ℝ) : (rzMat t)ᴴ = rzMat (-t) := by
  rw [rzMat, diagonal_conjTranspose, rzMat]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I] <;> push_cast <;> ring

theorem rzMat_mem_unitaryGroup (t : ℝ) : rzMat t ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, rzMat_conjTranspose, rzMat_mul, add_neg_cancel,
    rzMat_zero]

theorem conjT_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) : Uᴴ ∈ unitaryGroup ι ℂ := by
  rw [← star_eq_conjTranspose]; exact Unitary.star_mem hU

theorem matX_mul_self : Gate.matX * Gate.matX = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, Gate.matX]

theorem matX_mul_rzMat (t : ℝ) : Gate.matX * rzMat t = rzMat (-t) * Gate.matX := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, Gate.matX, rzMat] <;> congr 1 <;> ring

theorem matX_rzMat_assoc (t : ℝ) (M : Matrix Bool Bool ℂ) :
    Gate.matX * (rzMat t * M) = rzMat (-t) * (Gate.matX * M) := by
  rw [← Matrix.mul_assoc, matX_mul_rzMat, Matrix.mul_assoc]

theorem matX_matX_assoc (M : Matrix Bool Bool ℂ) : Gate.matX * (Gate.matX * M) = M := by
  rw [← Matrix.mul_assoc, matX_mul_self, Matrix.one_mul]

theorem matX_mem_unitaryGroup : Gate.matX ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Gate.matX_conjTranspose, matX_mul_self]

theorem matH_mem_unitaryGroup : Gate.matH ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, Gate.matH_mul_conjTranspose]

/-! ### Norms of `2 × 2` matrices -/

section Norm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A diagonal matrix has norm at most the largest modulus of its entries. -/
theorem norm_diagonal_le {d : ι → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖d i‖ ≤ C) :
    ‖diagonal d‖ ≤ C := by
  refine Col.ERot.norm_le_of_sum_sq _ hC fun v => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h i) 2) (by positivity)

end Norm

/-- `|e^{is} - e^{it}| ≤ |s - t|`. -/
theorem norm_exp_sub_exp_le (s t : ℝ) :
    ‖Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I)‖ ≤ |s - t| := by
  have e : Complex.exp ((s : ℂ) * Complex.I) - Complex.exp ((t : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq (Real.norm_eq_abs _)

/-- **Lipschitz bound for `R_z`.** -/
theorem norm_rzMat_sub_le (s t : ℝ) : ‖rzMat s - rzMat t‖ ≤ |s - t| := by
  rw [rzMat, rzMat, diagonal_sub]
  refine norm_diagonal_le (abs_nonneg _) fun a => ?_
  refine (norm_exp_sub_exp_le _ _).trans ?_
  cases a
  · simp only [Bool.false_eq_true, ite_false]
    rw [show -(s / 2) - -(t / 2) = -((s - t) / 2) by ring, abs_neg, abs_div, abs_two]
    linarith [abs_nonneg (s - t)]
  · simp only [ite_true]
    rw [show s / 2 - t / 2 = (s - t) / 2 by ring, abs_div, abs_two]
    linarith [abs_nonneg (s - t)]

/-- **`R_y` by Clifford conjugation of `R_z`**: `R_y(β) = (SH) R_z(β) (SH)†`. -/
theorem ryMat_eq (β : ℝ) :
    Gate.matS * Gate.matH * rzMat β * Gate.matH * Gate.matSᴴ = ryMat β := by
  have hr : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  have hc : Complex.exp (((β / 2 : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (β / 2) : ℝ) : ℂ) + ((Real.sin (β / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hc' : Complex.exp (((-(β / 2) : ℝ) : ℂ) * Complex.I) =
      ((Real.cos (β / 2) : ℝ) : ℂ) - ((Real.sin (β / 2) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    push_cast; ring
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  set r : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hr_def
  set c : ℂ := ((Real.cos (β / 2) : ℝ) : ℂ) with hc_def
  set s : ℂ := ((Real.sin (β / 2) : ℝ) : ℂ) with hs_def
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.matS, Gate.matH, rzMat, ryMat,
      Matrix.conjTranspose_apply, diagonal_apply, Matrix.of_apply, Bool.true_and, Bool.false_and,
      ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, mul_one, mul_zero, zero_mul,
      add_zero, zero_add, one_mul, mul_neg, neg_mul, Complex.star_def, Complex.conj_I, hc, hc',
      map_zero, map_one]
  · linear_combination (2 * c) * hr
  · linear_combination (2 * s * r * r) * hI - (2 * s) * hr
  · linear_combination (-2 * s * r * r) * hI + (2 * s) * hr
  · linear_combination (-2 * c * r * r) * hI + (2 * c) * hr

theorem ryMat_eq' (β : ℝ) :
    ryMat β = (Gate.matS * Gate.matH) * rzMat β * (Gate.matH * Gate.matSᴴ) := by
  rw [← ryMat_eq]; simp only [Matrix.mul_assoc]

theorem matSH_mem : Gate.matS * Gate.matH ∈ unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _ Gate.matS_mem_unitaryGroup matH_mem_unitaryGroup

theorem matHSd_mem : Gate.matH * Gate.matSᴴ ∈ unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _ matH_mem_unitaryGroup (conjT_mem Gate.matS_mem_unitaryGroup)

theorem ryMat_mem_unitaryGroup (β : ℝ) : ryMat β ∈ unitaryGroup Bool ℂ := by
  rw [ryMat_eq']
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ matSH_mem (rzMat_mem_unitaryGroup β)) matHSd_mem

/-- **Lipschitz bound for `R_y`.** -/
theorem norm_ryMat_sub_le (s t : ℝ) : ‖ryMat s - ryMat t‖ ≤ |s - t| := by
  rw [ryMat_eq', ryMat_eq', ← Matrix.sub_mul, ← Matrix.mul_sub, norm_mul_unitary matHSd_mem,
    norm_unitary_mul matSH_mem]
  exact norm_rzMat_sub_le s t

/-! ### The flag rotation in angle form -/

/-- `R_z(φ) R_y(2θ) R_z(-φ)`, the clipped rotation in angle form. -/
noncomputable def angRot (θ φ : ℝ) : Matrix Bool Bool ℂ := rzMat φ * ryMat (2 * θ) * rzMat (-φ)

theorem angRot_mem_unitaryGroup (θ φ : ℝ) : angRot θ φ ∈ unitaryGroup Bool ℂ :=
  Submonoid.mul_mem _ (Submonoid.mul_mem _ (rzMat_mem_unitaryGroup φ) (ryMat_mem_unitaryGroup _))
    (rzMat_mem_unitaryGroup _)

theorem exp_mul_mul_exp (x y : ℝ) (c : ℂ) :
    Complex.exp ((x : ℂ) * Complex.I) * c * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) * c := by
  rw [mul_right_comm, ← Complex.exp_add]
  push_cast; ring_nf

/-- The entries of `R_z(φ) R_y(2θ) R_z(-φ)`. -/
theorem angRot_apply (θ φ : ℝ) (a b : Bool) :
    angRot θ φ a b = if a = b then ((Real.cos θ : ℝ) : ℂ) else
      if a then Complex.exp ((φ : ℂ) * Complex.I) * ((Real.sin θ : ℝ) : ℂ)
      else -(Complex.exp (-((φ : ℂ) * Complex.I)) * ((Real.sin θ : ℝ) : ℂ)) := by
  have h2 : 2 * θ / 2 = θ := by ring
  cases a <;> cases b <;>
    simp only [angRot, rzMat, ryMat, mul_diagonal, diagonal_mul, Matrix.of_apply, h2,
      Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true, exp_mul_mul_exp]
  · rw [show -(φ / 2) + -(-φ / 2) = (0 : ℝ) by ring]; simp
  · rw [show -(φ / 2) + -φ / 2 = -φ by ring, mul_neg]
    push_cast; ring_nf
  · rw [show φ / 2 + -(-φ / 2) = φ by ring]
  · rw [show φ / 2 + -φ / 2 = (0 : ℝ) by ring]; simp

/-- The clipped angle `θ = arcsin min(|a|, 3/4)`. -/
noncomputable def clipAngle (a : ℂ) : ℝ := Real.arcsin (min ‖a‖ (3 / 4))

theorem clipAmp_eq_polar (a : ℂ) :
    clipAmp a = ((min ‖a‖ (3 / 4) : ℝ) : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I) := by
  by_cases ha : ‖a‖ ≤ 3 / 4
  · rw [clipAmp_of_norm_le ha, min_eq_left ha, Complex.norm_mul_exp_arg_mul_I]
  · have hpos : 0 < ‖a‖ := by linarith
    simp only [clipAmp, ha, ite_false]
    rw [min_eq_right (by linarith)]
    calc ((3 / 4 / ‖a‖ : ℝ) : ℂ) * a =
        ((3 / 4 / ‖a‖ : ℝ) : ℂ) * (‖a‖ * Complex.exp ((Complex.arg a : ℂ) * Complex.I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']

theorem norm_clipAmp (a : ℂ) : ‖clipAmp a‖ = min ‖a‖ (3 / 4) := by
  rw [clipAmp_eq_polar, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (le_min (norm_nonneg _) (by norm_num))]

/-- **The flag rotation is `R_z(φ) R_y(2θ) R_z(-φ)`** with `θ = arcsin min(|a|, 3/4)` and
`φ = arg a` (both angles are zero at the origin). -/
theorem flagRot_eq_angRot (a : ℂ) : flagRot a = angRot (clipAngle a) (Complex.arg a) := by
  set t := min ‖a‖ (3 / 4) with ht
  have ht0 : 0 ≤ t := le_min (norm_nonneg _) (by norm_num)
  have ht1 : t ≤ 3 / 4 := min_le_right _ _
  have hsin : Real.sin (Real.arcsin t) = t := Real.sin_arcsin (by linarith) (by linarith)
  have hcos : Real.cos (Real.arcsin t) = Real.sqrt (1 - t ^ 2) := Real.cos_arcsin t
  ext u v
  rw [angRot_apply, clipAngle, ← ht, hsin, hcos]
  simp only [flagRot, rotMat, Matrix.of_apply, norm_clipAmp, ← ht]
  cases u <;> cases v <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · rw [clipAmp_eq_polar, ← ht, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_comm, mul_neg]
  · rw [clipAmp_eq_polar, ← ht, mul_comm]

/-- **Angle errors**: `‖R(θ,φ) - R(θ',φ')‖ ≤ 2|θ - θ'| + 2|φ - φ'|`. -/
theorem norm_angRot_sub_le (θ θ' φ φ' : ℝ) :
    ‖angRot θ φ - angRot θ' φ'‖ ≤ 2 * |θ - θ'| + 2 * |φ - φ'| := by
  have e : angRot θ φ - angRot θ' φ' =
      (rzMat φ - rzMat φ') * (ryMat (2 * θ) * rzMat (-φ)) +
        rzMat φ' * (ryMat (2 * θ) - ryMat (2 * θ')) * rzMat (-φ) +
          rzMat φ' * ryMat (2 * θ') * (rzMat (-φ) - rzMat (-φ')) := by
    simp only [angRot, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_mul_unitary (Submonoid.mul_mem _ (ryMat_mem_unitaryGroup _) (rzMat_mem_unitaryGroup _)),
    norm_mul_unitary (rzMat_mem_unitaryGroup _), norm_unitary_mul (rzMat_mem_unitaryGroup _),
    norm_unitary_mul (Submonoid.mul_mem _ (rzMat_mem_unitaryGroup _) (ryMat_mem_unitaryGroup _))]
  have h1 := norm_rzMat_sub_le φ φ'
  have h2 := norm_ryMat_sub_le (2 * θ) (2 * θ')
  have h3 := norm_rzMat_sub_le (-φ) (-φ')
  rw [show 2 * θ - 2 * θ' = 2 * (θ - θ') by ring, abs_mul, abs_two] at h2
  rw [show -φ - -φ' = -(φ - φ') by ring, abs_neg] at h3
  linarith [abs_nonneg (φ - φ')]

/-! ### The controlled-rotation gadget -/

/-- **The gadget `V, CNOT, V†, CNOT` on control one**: if `V` is within `η` of
`R_z(β/2)` up to a scalar phase, `X V† X V` is within `2η` of `R_z(β)`; the two scalar phases
cancel exactly, because `X R_z(-β/2) X = R_z(β/2)`. -/
theorem gadget_err {Q : Matrix Bool Bool ℂ} (hQ : Q ∈ unitaryGroup Bool ℂ) {γ η β : ℝ}
    (h : ‖Q - Complex.exp ((γ : ℂ) * Complex.I) • rzMat (β / 2)‖ ≤ η) :
    ‖Gate.matX * (Qᴴ * (Gate.matX * Q)) - rzMat β‖ ≤ 2 * η := by
  set u : ℂ := Complex.exp ((γ : ℂ) * Complex.I) with hu
  set R := rzMat (β / 2) with hR
  have hu1 : star u * u = 1 := by
    rw [hu, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    simp
  have hu1' : u * star u = 1 := by rw [mul_comm]; exact hu1
  have hideal : Gate.matX * (u • R)ᴴ * (Gate.matX * (u • R)) = rzMat β := by
    rw [conjTranspose_smul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, hu1', one_smul]
    rw [hR, rzMat_conjTranspose, ← Matrix.mul_assoc, matX_mul_rzMat,
      Matrix.mul_assoc (rzMat _), matX_mul_self, Matrix.mul_one, rzMat_mul]
    congr 1; ring
  have hXQ : Gate.matX * Qᴴ * Gate.matX ∈ unitaryGroup Bool ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ matX_mem_unitaryGroup
      (conjT_mem hQ)) matX_mem_unitaryGroup
  have huR : Gate.matX * (u • R) ∈ unitaryGroup Bool ℂ := by
    refine Submonoid.mul_mem _ matX_mem_unitaryGroup ?_
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu1, one_smul]
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.1 (rzMat_mem_unitaryGroup (β / 2))
  have e : Gate.matX * (Qᴴ * (Gate.matX * Q)) - rzMat β =
      Gate.matX * Qᴴ * Gate.matX * (Q - u • R) +
        Gate.matX * (Q - u • R)ᴴ * (Gate.matX * (u • R)) := by
    rw [← hideal, conjTranspose_sub]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_unitary_mul hXQ, norm_mul_unitary huR, norm_unitary_mul matX_mem_unitaryGroup,
    norm_conjTranspose']
  linarith

/-! ### One-wire circuits as `2 × 2` matrices -/

/-- A one-wire matrix read as a `2 × 2` matrix. -/
def toQ (M : Matrix (Unit → Bool) (Unit → Bool) ℂ) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => M (fun _ => a) (fun _ => b)

theorem sum_unit_fun (f : (Unit → Bool) → ℂ) : ∑ z, f z = ∑ c : Bool, f (fun _ => c) := by
  refine Fintype.sum_equiv (Equiv.funUnique Unit Bool) _ _ fun z => ?_
  have hz : z = fun _ => z () := funext fun u => by cases u; rfl
  conv_lhs => rw [hz]
  rfl

theorem toQ_mul (M N : Matrix (Unit → Bool) (Unit → Bool) ℂ) : toQ (M * N) = toQ M * toQ N := by
  ext a b
  simp only [toQ, Matrix.of_apply, Matrix.mul_apply]
  exact sum_unit_fun _

theorem toQ_one : toQ 1 = 1 := by
  ext a b
  simp only [toQ, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (congrFun e ())]

theorem toQ_conjTranspose (M : Matrix (Unit → Bool) (Unit → Bool) ℂ) : toQ Mᴴ = (toQ M)ᴴ := by
  ext a b; rfl

theorem toQ_sub (M N : Matrix (Unit → Bool) (Unit → Bool) ℂ) : toQ (M - N) = toQ M - toQ N := by
  ext a b; rfl

theorem toQ_smul (u : ℂ) (M : Matrix (Unit → Bool) (Unit → Bool) ℂ) : toQ (u • M) = u • toQ M := by
  ext a b; rfl

theorem toQ_onWire (g : Matrix Bool Bool ℂ) : toQ (Gate.onWire () g) = g := by
  ext a b
  simp only [toQ, Gate.onWire, Matrix.of_apply]
  rw [ite_eq_left fun w hw => absurd (Subsingleton.elim w ()) hw]

theorem toQ_mem_unitaryGroup {M : Matrix (Unit → Bool) (Unit → Bool) ℂ}
    (hM : M ∈ unitaryGroup (Unit → Bool) ℂ) : toQ M ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ← toQ_conjTranspose, ← toQ_mul]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at hM
  rw [hM, toQ_one]

theorem norm_toQ_le (M : Matrix (Unit → Bool) (Unit → Bool) ℂ) : ‖toQ M‖ ≤ ‖M‖ :=
  Col.ERot.norm_le_of_blocks (toQ M) M (fun _ => ()) (fun a _ => a) (fun _ => ()) (fun b _ => b)
    (fun _ _ _ h => congrFun h ()) (fun _ _ _ h => congrFun h ()) fun _ _ => by simp [toQ]

/-! ### Circuits acting on a flag wire -/

section FlagWire

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem liftMat_unit (F : W) (M : Matrix (Unit → Bool) (Unit → Bool) ℂ) :
    liftMat (fun _ : Unit => F) M = Gate.onWire F (toQ M) := by
  ext x y
  simp only [liftMat, Gate.onWire, toQ, Matrix.of_apply]
  by_cases h : ∀ w, w ≠ F → x w = y w
  · rw [ite_eq_left fun w' hw' => h w' (Ne.symm (hw' ())), ite_eq_left h]; rfl
  · rw [ite_eq_right fun h' => h fun w hw => h' w fun _ => Ne.symm hw, ite_eq_right h]

theorem cnot_mat_eq {c F : W} (_hc : c ≠ F) :
    (Gate.CNOT c F).mat = Gate.ctrlOnWire F (fun y => if y c then Gate.matX else 1) := by
  ext x y
  simp only [Gate.mat, Gate.basisMap, Gate.cnotFun, Gate.ctrlOnWire, Matrix.of_apply]
  by_cases hag : ∀ w, w ≠ F → x w = y w
  · have hx := Gate.eq_update_of_agree hag
    have key : (x = Function.update y F (xor (y F) (y c))) ↔ x F = xor (y F) (y c) :=
      ⟨fun e => by rw [e, Function.update_self], fun e => by rw [hx, e]⟩
    rw [ite_eq_left hag]
    simp only [key]
    cases hyc : y c <;> cases hyF : y F <;> cases hxF : x F <;> simp [Gate.matX]
  · have key : ¬ (x = Function.update y F (xor (y F) (y c))) := fun e =>
      hag fun w hw => by rw [e, Function.update_of_ne hw]
    simp only [key, hag, ite_false]

omit [Fintype W] in
theorem offWire_cnot {c F : W} (hc : c ≠ F) :
    Gate.OffWire F (fun y : W → Bool => if y c then Gate.matX else 1) := fun y b => by
  simp only [Function.update_of_ne hc]

/-- `c` acts on the flag wire `F` as the one-qubit matrices `B y`, controlled by the other wires
(`B` unitary and independent of the flag), each within `ε` of the unitary `G y`. -/
def Approx (F : W) (c : Circ W) (G : (W → Bool) → Matrix Bool Bool ℂ) (ε : ℝ) : Prop :=
  (∀ y, G y ∈ unitaryGroup Bool ℂ) ∧
  ∃ B : (W → Bool) → Matrix Bool Bool ℂ, c.eval = Gate.ctrlOnWire F B ∧ Gate.OffWire F B ∧
    (∀ y, B y ∈ unitaryGroup Bool ℂ) ∧ ∀ y, ‖B y - G y‖ ≤ ε

theorem Approx.append {F : W} {c₁ c₂ : Circ W} {G₁ G₂ : (W → Bool) → Matrix Bool Bool ℂ}
    {ε₁ ε₂ : ℝ} (h₁ : Approx F c₁ G₁ ε₁) (h₂ : Approx F c₂ G₂ ε₂) :
    Approx F (c₁ ++ c₂) (fun y => G₂ y * G₁ y) (ε₁ + ε₂) := by
  obtain ⟨g₁, B₁, e₁, o₁, u₁, h₁⟩ := h₁
  obtain ⟨g₂, B₂, e₂, o₂, u₂, h₂⟩ := h₂
  refine ⟨fun y => Submonoid.mul_mem _ (g₂ y) (g₁ y), fun y => B₂ y * B₁ y, ?_,
    fun y b => by simp only [o₁ y b, o₂ y b], fun y => Submonoid.mul_mem _ (u₂ y) (u₁ y),
    fun y => ?_⟩
  · rw [Circ.eval_append, e₁, e₂, Gate.ctrlOnWire_mul o₂]
  · have e : B₂ y * B₁ y - G₂ y * G₁ y = (B₂ y - G₂ y) * B₁ y + G₂ y * (B₁ y - G₁ y) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul_unitary (u₁ y), norm_unitary_mul (g₂ y)]
    linarith [h₁ y, h₂ y]

theorem Approx.mono {F : W} {c : Circ W} {G G' : (W → Bool) → Matrix Bool Bool ℂ} {ε δ : ℝ}
    (h : Approx F c G ε) (hG' : ∀ y, G' y ∈ unitaryGroup Bool ℂ)
    (hG : ∀ y, ‖G y - G' y‖ ≤ δ) : Approx F c G' (ε + δ) := by
  obtain ⟨-, B, e, o, u, hB⟩ := h
  refine ⟨hG', B, e, o, u, fun y => ?_⟩
  calc ‖B y - G' y‖ = ‖(B y - G y) + (G y - G' y)‖ := by congr 1; abel
    _ ≤ ε + δ := (norm_add_le _ _).trans (add_le_add (hB y) (hG y))

theorem Approx.congr {F : W} {c : Circ W} {G G' : (W → Bool) → Matrix Bool Bool ℂ} {ε ε' : ℝ}
    (h : Approx F c G ε) (hG : ∀ y, G y = G' y) (hε : ε ≤ ε') : Approx F c G' ε' := by
  obtain ⟨g, B, e, o, u, hB⟩ := h
  exact ⟨fun y => hG y ▸ g y, B, e, o, u, fun y => (hG y ▸ hB y).trans hε⟩

theorem approx_nil (F : W) : Approx F [] (fun _ => 1) 0 :=
  ⟨fun _ => (unitaryGroup Bool ℂ).one_mem, fun _ => 1, by rw [Gate.ctrlOnWire_one]; rfl,
    Gate.offWire_const F 1, fun _ => (unitaryGroup Bool ℂ).one_mem, fun _ => by simp⟩

theorem approx_single (F : W) (g : Gate W) {M : Matrix Bool Bool ℂ}
    (hg : g.mat = Gate.onWire F M) (hM : M ∈ unitaryGroup Bool ℂ) : Approx F [g] (fun _ => M) 0 :=
  ⟨fun _ => hM, fun _ => M, by rw [Circ.eval, Circ.eval, Matrix.one_mul, hg]; rfl,
    Gate.offWire_const F M, fun _ => hM, fun _ => by simp⟩

theorem ite_matX_mem (b : Bool) :
    (if b then Gate.matX else 1 : Matrix Bool Bool ℂ) ∈ unitaryGroup Bool ℂ := by
  split_ifs; exacts [matX_mem_unitaryGroup, (unitaryGroup Bool ℂ).one_mem]

theorem approx_cnot {F c : W} (hc : c ≠ F) :
    Approx F [Gate.CNOT c F] (fun y => if y c then Gate.matX else 1) 0 :=
  ⟨fun y => ite_matX_mem (y c), fun y => if y c then Gate.matX else 1,
    by rw [Circ.eval, Circ.eval, Matrix.one_mul, cnot_mat_eq hc], offWire_cnot hc,
    fun y => ite_matX_mem (y c), fun _ => by simp⟩

theorem approx_relabel (F : W) {V : Circ Unit} (hV : V.WF) :
    Approx F (Circ.relabel (fun _ => F) V) (fun _ => toQ V.eval) 0 :=
  ⟨fun _ => toQ_mem_unitaryGroup (Circ.eval_mem_unitaryGroup hV), fun _ => toQ V.eval, by
      rw [Circ.eval_relabel (fun _ _ _ => Subsingleton.elim _ _) V, liftMat_unit]; rfl,
    Gate.offWire_const F _, fun _ => toQ_mem_unitaryGroup (Circ.eval_mem_unitaryGroup hV),
    fun _ => by simp⟩

theorem norm_le_one_of_ite {b : Bool} {M : Matrix Bool Bool ℂ} (hM : M ∈ unitaryGroup Bool ℂ) :
    ‖(if b then M else 1 : Matrix Bool Bool ℂ)‖ ≤ 1 := by
  split_ifs
  · exact norm_le_one_of_mem_unitaryGroup hM
  · exact norm_le_one_of_mem_unitaryGroup (unitaryGroup Bool ℂ).one_mem

/-- **The controlled-rotation gadget**: `V` on the flag, CNOT from `c`, `V†`, CNOT. -/
def gad (F c : W) (V : Circ Unit) : Circ W :=
  Circ.relabel (fun _ => F) V ++
    ([Gate.CNOT c F] ++ (Circ.relabel (fun _ => F) V.adjoint ++ [Gate.CNOT c F]))

/-- On control zero the gadget is exactly the identity; on control one it is within `2η` of
`R_z(β)` when `V` is within `η` of `R_z(β/2)` up to a scalar phase. -/
theorem approx_gad {F c : W} (hc : c ≠ F) {V : Circ Unit} (hV : V.WF) {γ η β : ℝ}
    (hη : ‖V.eval - Complex.exp ((γ : ℂ) * Complex.I) • Gate.onWire () (rzMat (β / 2))‖ ≤ η) :
    Approx F (gad F c V) (fun y => if y c then rzMat β else 1) (2 * η) := by
  set Q := toQ V.eval with hQ
  have uQ : Q ∈ unitaryGroup Bool ℂ := toQ_mem_unitaryGroup (Circ.eval_mem_unitaryGroup hV)
  have hadj : toQ V.adjoint.eval = Qᴴ := by rw [Circ.eval_adjoint hV, toQ_conjTranspose]
  have a1 := approx_relabel F hV
  rw [← hQ] at a1
  have a2 := approx_cnot (F := F) hc
  have a3 := approx_relabel F (Circ.WF_adjoint hV)
  rw [hadj] at a3
  have a := a1.append (a2.append (a3.append a2))
  have hQη : ‖Q - Complex.exp ((γ : ℂ) * Complex.I) • rzMat (β / 2)‖ ≤ η := by
    refine le_trans ?_ hη
    rw [hQ, ← toQ_onWire (rzMat (β / 2)), ← toQ_smul, ← toQ_sub]
    exact norm_toQ_le _
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hQη
  refine (a.mono (δ := 2 * η) (fun y => ?_) fun y => ?_).congr (fun _ => rfl) (by norm_num)
  · split_ifs; exacts [rzMat_mem_unitaryGroup β, (unitaryGroup Bool ℂ).one_mem]
  cases hyc : y c
  · have hQQ : Qᴴ * Q = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 uQ
    simp only [Bool.false_eq_true, ite_false, Matrix.one_mul, Matrix.mul_one, hQQ, sub_self,
      norm_zero]
    linarith
  · simp only [ite_true]
    have h := gadget_err uQ hQη
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc] at h

/-- The synthesis hypothesis for a choice `syn` of one-qubit circuits at tolerance `η`. -/
def SynOK (syn : ℝ → Circ Unit) (η : ℝ) : Prop :=
  ∀ β, (syn β).WF ∧ ∃ γ : ℝ,
    ‖(syn β).eval - Complex.exp ((γ : ℂ) * Complex.I) • Gate.onWire () (rzMat β)‖ ≤ η

/-- Gadgets for a list of (control wire, angle) pairs, `V` synthesised for the half angles. -/
noncomputable def gadList (F : W) (syn : ℝ → Circ Unit) : List (W × ℝ) → Circ W
  | [] => []
  | p :: L => gad F p.1 (syn (p.2 / 2)) ++ gadList F syn L

/-- The rotation angle of a gadget list on a basis state: the angles whose controls are one. -/
noncomputable def listAngle (y : W → Bool) (L : List (W × ℝ)) : ℝ :=
  (L.map fun p => if y p.1 then p.2 else 0).sum

theorem approx_gadList (F : W) {syn : ℝ → Circ Unit} {η : ℝ} (hsyn : SynOK syn η) :
    ∀ L : List (W × ℝ), (∀ p ∈ L, p.1 ≠ F) →
      Approx F (gadList F syn L) (fun y => rzMat (listAngle y L)) (2 * η * L.length)
  | [], _ => (approx_nil F).congr (fun _ => by simp [listAngle, rzMat_zero]) (by simp)
  | p :: L, hL => by
    obtain ⟨hw, γ, hγ⟩ := hsyn (p.2 / 2)
    have h1 := approx_gad (hL p List.mem_cons_self) hw (β := p.2) hγ
    have h2 := approx_gadList F hsyn L fun q hq => hL q (List.mem_cons_of_mem _ hq)
    have hε : 2 * η + 2 * η * (L.length : ℝ) = 2 * η * ((p :: L).length : ℕ) := by
      simp only [List.length_cons]; push_cast; ring
    refine (h1.append h2).congr (fun y => ?_) hε.le
    simp only [listAngle, List.map_cons, List.sum_cons]
    split_ifs
    · rw [rzMat_mul, add_comm]
    · rw [Matrix.mul_one, zero_add]

omit [Fintype W] [DecidableEq W] in
theorem nonClifford_gad (F c : W) (V : Circ Unit) :
    (gad F c V).nonClifford = 2 * V.nonClifford := by
  simp only [gad, Circ.nonClifford_append, Circ.nonClifford_relabel, Circ.nonClifford_adjoint]
  simp [Circ.nonClifford, Gate.nonClifford]; ring

omit [Fintype W] [DecidableEq W] in
theorem nonClifford_gadList_le (F : W) {syn : ℝ → Circ Unit} {K : ℕ}
    (hK : ∀ β, (syn β).nonClifford ≤ K) :
    ∀ L : List (W × ℝ), (gadList F syn L).nonClifford ≤ 2 * K * L.length
  | [] => by simp [gadList, Circ.nonClifford]
  | p :: L => by
    rw [gadList, Circ.nonClifford_append, nonClifford_gad, List.length_cons]
    calc 2 * (syn (p.2 / 2)).nonClifford + (gadList F syn L).nonClifford ≤
        2 * K + 2 * K * L.length :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 (hK _)) (nonClifford_gadList_le F hK L)
      _ = 2 * K * (L.length + 1) := by ring

omit [Fintype W] [DecidableEq W] in
theorem WF_gad {F c : W} (hc : c ≠ F) {V : Circ Unit} (hV : V.WF) : (gad F c V).WF := by
  have hinj : Function.Injective (fun _ : Unit => F) := fun _ _ _ => Subsingleton.elim _ _
  intro g hg
  simp only [gad, List.mem_append, List.mem_singleton] at hg
  rcases hg with h | h | h | h
  · exact Col.WF_relabel hinj hV g h
  · subst h; exact hc
  · exact Col.WF_relabel hinj (Circ.WF_adjoint hV) g h
  · subst h; exact hc

omit [Fintype W] [DecidableEq W] in
theorem WF_gadList (F : W) {syn : ℝ → Circ Unit} (hsyn : ∀ β, (syn β).WF) :
    ∀ L : List (W × ℝ), (∀ p ∈ L, p.1 ≠ F) → (gadList F syn L).WF
  | [], _ => fun g hg => by simp [gadList] at hg
  | p :: L, hL => by
    intro g hg
    rw [gadList, List.mem_append] at hg
    rcases hg with h | h
    · exact WF_gad (hL p List.mem_cons_self) (hsyn _) g h
    · exact WF_gadList F hsyn L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) g h

end FlagWire

/-! ### The octant restoration -/

/-- `±1` from a sign bit. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- **The octant restoration of the construction**: the angle from the acute angle `α`, the order bit
`o` (`|x| < |y|`) and the sign bits `bx` (`x < 0`) and `by` (`y < 0`). -/
noncomputable def octant (α : ℝ) (o bx byy : Bool) : ℝ :=
  sgn byy * ((if bx then Real.pi else 0) + sgn bx * ((if o then Real.pi / 2 else 0) + sgn o * α))

/-- The acute angle `arcsin(min(|x|,|y|)/|x+iy|)` (zero at the origin). It does not
change when both components are rescaled by the same power of two. -/
noncomputable def acuteAngle (z : ℂ) : ℝ := Real.arcsin (min |z.re| |z.im| / ‖z‖)

theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

theorem abs_octant_sub (α α' : ℝ) (o bx byy : Bool) :
    |octant α o bx byy - octant α' o bx byy| = |α - α'| := by
  have : octant α o bx byy - octant α' o bx byy = sgn byy * sgn bx * sgn o * (α - α') := by
    simp only [octant]; ring
  rw [this, abs_mul, abs_mul, abs_mul, abs_sgn, abs_sgn, abs_sgn]; ring

/-- The angle `arcsin(|y|/|z|)` of `|x| + i|y|` from the acute angle and the order bit. -/
theorem quadrant_angle (z : ℂ) :
    (if decide (|z.re| < |z.im|) then Real.pi / 2 else 0) +
        sgn (decide (|z.re| < |z.im|)) * acuteAngle z = Real.arcsin (|z.im| / ‖z‖) := by
  by_cases h : |z.re| < |z.im|
  · have hz : z ≠ 0 := fun e => by simp [e] at h
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    simp only [h, decide_true, ite_true, sgn, acuteAngle, min_eq_left h.le]
    have h2 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hs : Real.sqrt (1 - (|z.re| / ‖z‖) ^ 2) = |z.im| / ‖z‖ := by
      rw [← Real.sqrt_sq (div_nonneg (abs_nonneg z.im) hn.le)]
      congr 1
      rw [div_pow, div_pow, sq_abs, sq_abs]
      field_simp
      linarith
    rw [← hs, ← Real.arccos_eq_arcsin (div_nonneg (abs_nonneg _) hn.le),
      Real.arccos_eq_pi_div_two_sub_arcsin]
    ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, sgn, one_mul, zero_add, acuteAngle,
      min_eq_right (not_lt.1 h)]

/-- **`arg` by octant restoration**: `arg z` from the acute angle, the order of the
magnitudes and the signs of the two components; zero at the origin. -/
theorem arg_eq_octant (z : ℂ) :
    Complex.arg z = octant (acuteAngle z) (decide (|z.re| < |z.im|)) (decide (z.re < 0))
      (decide (z.im < 0)) := by
  rw [octant, quadrant_angle]
  by_cases hx : z.re < 0
  · by_cases hy : z.im < 0
    · rw [Complex.arg_of_re_neg_of_im_neg hx hy]
      simp only [hx, hy, decide_true, ite_true, sgn, Complex.neg_im, abs_of_neg hy]
      ring
    · rw [Complex.arg_of_re_neg_of_im_nonneg hx (not_lt.1 hy)]
      simp only [hx, hy, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, sgn,
        Complex.neg_im, abs_of_nonneg (not_lt.1 hy), neg_div, Real.arcsin_neg]
      ring
  · rw [Complex.arg_of_re_nonneg (not_lt.1 hx)]
    by_cases hy : z.im < 0
    · simp only [hx, hy, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, sgn,
        abs_of_neg hy, neg_div, Real.arcsin_neg]
      ring
    · simp only [hx, hy, decide_false, Bool.false_eq_true, ite_false, sgn,
        abs_of_nonneg (not_lt.1 hy)]
      ring

/-! ### The rotation circuits on the flag -/

section Circuits

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- An angle word of `m` bits as a fixed-point number in `[0, 1)`: bit `j` has weight
`2^j / 2^m`. -/
noncomputable def angW (m : ℕ) (u : Fin m → Bool) : ℝ :=
  ∑ j : Fin m, if u j then (2 : ℝ) ^ (j : ℕ) / 2 ^ m else 0

/-- The gadget list of an angle word: bit `j` (on wire `aw j`) rotates by `κ 2^j / 2^m`. -/
noncomputable def wordList (m : ℕ) (κ : ℝ) (aw : Fin m → W) : List (W × ℝ) :=
  List.ofFn fun j => (aw j, κ * ((2 : ℝ) ^ (j : ℕ) / 2 ^ m))

omit [Fintype W] [DecidableEq W] in
theorem listAngle_wordList (y : W → Bool) (m : ℕ) (κ : ℝ) (aw : Fin m → W) :
    listAngle y (wordList m κ aw) = κ * angW m (fun j => y (aw j)) := by
  simp only [listAngle, wordList, List.map_ofFn, List.sum_ofFn, angW, Finset.mul_sum,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
theorem length_wordList (m : ℕ) (κ : ℝ) (aw : Fin m → W) : (wordList m κ aw).length = m :=
  List.length_ofFn

/-- **`R_z(φ)` with the octant restored**: CNOTs from the sign bits `yW`, `xW` and the
order bit `oW` to the flag around the rotation by the acute-angle word `aw`, the fixed
rotation by `π/2` controlled by `oW` and the fixed rotation by `π` controlled by `xW`. -/
noncomputable def phiCirc (F xW yW oW : W) (m : ℕ) (aw : Fin m → W) (syn : ℝ → Circ Unit) :
    Circ W :=
  [Gate.CNOT yW F] ++ ([Gate.CNOT xW F] ++ ([Gate.CNOT oW F] ++
    (gadList F syn (wordList m 1 aw) ++ ([Gate.CNOT oW F] ++
      (gadList F syn [(oW, Real.pi / 2)] ++ ([Gate.CNOT xW F] ++
        (gadList F syn [(xW, Real.pi)] ++ [Gate.CNOT yW F])))))))

theorem approx_phiCirc {F xW yW oW : W} (hx : xW ≠ F) (hy : yW ≠ F) (ho : oW ≠ F) {m : ℕ}
    {aw : Fin m → W} (haw : ∀ j, aw j ≠ F) {syn : ℝ → Circ Unit} {η : ℝ} (hsyn : SynOK syn η) :
    Approx F (phiCirc F xW yW oW m aw syn)
      (fun y => rzMat (octant (angW m fun j => y (aw j)) (y oW) (y xW) (y yW)))
      (2 * η * (m + 2)) := by
  have hw : ∀ p ∈ wordList m 1 aw, p.1 ≠ F := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    exact haw j
  have a := (approx_cnot hy).append ((approx_cnot hx).append ((approx_cnot ho).append
    ((approx_gadList F hsyn _ hw).append ((approx_cnot ho).append
      ((approx_gadList F hsyn [(oW, Real.pi / 2)] (by simpa using ho)).append
        ((approx_cnot hx).append ((approx_gadList F hsyn [(xW, Real.pi)] (by simpa using hx)).append
          (approx_cnot hy))))))))
  have hε : (0 : ℝ) + (0 + (0 + (2 * η * ((wordList m 1 aw).length : ℕ) + (0 + (2 * η *
      (([(oW, Real.pi / 2)] : List (W × ℝ)).length : ℕ) + (0 + (2 * η *
      (([(xW, Real.pi)] : List (W × ℝ)).length : ℕ) + 0))))))) = 2 * η * (m + 2) := by
    simp only [length_wordList, List.length_cons, List.length_nil]; push_cast; ring
  refine a.congr (fun y => ?_) hε.le
  rw [listAngle_wordList, one_mul]
  simp only [listAngle, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  generalize angW m (fun j => y (aw j)) = A
  cases y yW <;> cases y xW <;> cases y oW <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, Matrix.mul_assoc, Matrix.one_mul,
      Matrix.mul_one, rzMat_zero, matX_mul_self,
      matX_mul_rzMat, rzMat_mul_assoc, rzMat_mul] <;>
    congr 1 <;> simp only [octant, sgn, ite_true, ite_false, Bool.false_eq_true] <;> ring

/-- **`R_y(2θ)` on the clipped-angle word** `tw`: `(SH) R_z(2θ) (SH)†`, with `S† = S³`. -/
noncomputable def thetaCirc (F : W) (m : ℕ) (tw : Fin m → W) (syn : ℝ → Circ Unit) : Circ W :=
  [Gate.S F] ++ ([Gate.S F] ++ ([Gate.S F] ++ ([Gate.H F] ++
    (gadList F syn (wordList m 2 tw) ++ ([Gate.H F] ++ [Gate.S F])))))

theorem approx_thetaCirc {F : W} {m : ℕ} {tw : Fin m → W} (htw : ∀ j, tw j ≠ F)
    {syn : ℝ → Circ Unit} {η : ℝ} (hsyn : SynOK syn η) :
    Approx F (thetaCirc F m tw syn) (fun y => ryMat (2 * angW m fun j => y (tw j))) (2 * η * m) := by
  have hw : ∀ p ∈ wordList m 2 tw, p.1 ≠ F := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    exact htw j
  have aS := approx_single F (Gate.S F) (M := Gate.matS) rfl Gate.matS_mem_unitaryGroup
  have aH := approx_single F (Gate.H F) (M := Gate.matH) rfl matH_mem_unitaryGroup
  have a := aS.append (aS.append (aS.append (aH.append ((approx_gadList F hsyn _ hw).append
    (aH.append aS)))))
  have hε : (0 : ℝ) + (0 + (0 + (0 + (2 * η * ((wordList m 2 tw).length : ℕ) + (0 + 0))))) =
      2 * η * m := by
    simp only [length_wordList]; ring
  refine a.congr (fun y => ?_) hε.le
  simp only [listAngle_wordList]
  rw [← ryMat_eq, ← Gate.matS_cube]
  simp only [Matrix.mul_assoc]

/-- The middle of the flag-rotation circuit: `X Φ X` (that is `R_z(-φ)`), then `Θ`, then `Φ`. -/
noncomputable def midCirc (F xW yW oW : W) (m : ℕ) (aw tw : Fin m → W) (syn : ℝ → Circ Unit) :
    Circ W :=
  [Gate.X F] ++ (phiCirc F xW yW oW m aw syn ++ ([Gate.X F] ++
    (thetaCirc F m tw syn ++ phiCirc F xW yW oW m aw syn)))

/-- **The middle realises `R_z(φ̂) R_y(2θ̂) R_z(-φ̂)`** on the angle words held by the work
wires, within `2η(3m + 4)` (telescoping over the `3m + 4` gadgets). -/
theorem approx_midCirc {F xW yW oW : W} (hx : xW ≠ F) (hy : yW ≠ F) (ho : oW ≠ F) {m : ℕ}
    {aw tw : Fin m → W} (haw : ∀ j, aw j ≠ F) (htw : ∀ j, tw j ≠ F) {syn : ℝ → Circ Unit}
    {η : ℝ} (hsyn : SynOK syn η) :
    Approx F (midCirc F xW yW oW m aw tw syn)
      (fun y => angRot (angW m fun j => y (tw j))
        (octant (angW m fun j => y (aw j)) (y oW) (y xW) (y yW)))
      (2 * η * (3 * m + 4)) := by
  have aX := approx_single F (Gate.X F) (M := Gate.matX) rfl matX_mem_unitaryGroup
  have aP := approx_phiCirc hx hy ho haw hsyn
  have a := aX.append (aP.append (aX.append ((approx_thetaCirc htw hsyn).append aP)))
  refine a.congr (fun y => ?_) (le_of_eq (by ring))
  simp only [angRot, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Gate.matX, matX_mul_rzMat, Matrix.mul_assoc, matX_mul_self,
    Matrix.mul_one]
end Circuits

/-! ### Block-diagonal matrices over a classical label -/

section Blocks

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The block-diagonal matrix with the `2 × 2` block `M x` for each label `x`. -/
def blkM (M : X → Matrix Bool Bool ℂ) : Matrix (X × Bool) (X × Bool) ℂ :=
  Matrix.of fun q p => if q.1 = p.1 then M p.1 q.2 p.2 else 0

omit [Fintype X] in
theorem blkM_sub (M N : X → Matrix Bool Bool ℂ) : blkM M - blkM N = blkM (M - N) := by
  ext q p
  simp only [blkM, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> simp

/-- **A block-diagonal matrix has norm at most the largest block norm** (the errors for
different value words lie in orthogonal subspaces). -/
theorem norm_blkM_le {M : X → Matrix Bool Bool ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x, ‖M x‖ ≤ C) :
    ‖blkM M‖ ≤ C := by
  refine Col.ERot.norm_le_of_sum_sq _ hC fun v => ?_
  have hv : ∀ q : X × Bool, (blkM M *ᵥ v) q = (M q.1 *ᵥ fun b => v (q.1, b)) q.2 := by
    intro q
    simp only [blkM, mulVec, dotProduct, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single q.1]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · simp
  simp only [hv, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (Col.ERot.sum_sq_mulVec_le (M x) _).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
    (Finset.sum_nonneg fun _ _ => by positivity)

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Basis columns read through an injection form an isometry. -/
theorem norm_basisCols_le {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → W → Bool}
    (hf : Function.Injective f) : ‖(Col.basisCols f : Matrix (W → Bool) ι ℂ)‖ ≤ 1 := by
  refine norm_le_one_of_isometry ?_
  ext p q
  simp only [Matrix.mul_apply, conjTranspose_apply, Col.basisCols, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (f q)]
  · by_cases h : p = q
    · subst h; simp
    · have h' : f q ≠ f p := fun e => h (hf e).symm
      simp [h, h']
  · intro z _ hz; simp [hz]
  · simp

/-- **A flag-controlled matrix on basis columns.** If the columns `f (x, b)` differ only on the
flag `F`, where they hold `b`, then `ctrlOnWire F B` acts on them as the block-diagonal matrix of
the blocks `B (f (x, 0))`. -/
theorem ctrlOnWire_mul_basisCols (F : W) {B : (W → Bool) → Matrix Bool Bool ℂ}
    (hB : Gate.OffWire F B) {f : X × Bool → W → Bool} (hinj : Function.Injective f)
    (hf : ∀ x b, f (x, b) = Function.update (f (x, false)) F b) :
    Gate.ctrlOnWire F B * Col.basisCols f = Col.basisCols f * blkM (fun x => B (f (x, false))) := by
  ext z ⟨x, b⟩
  have hfF : ∀ b', f (x, b') F = b' := fun b' => by rw [hf, Function.update_self]
  simp only [Matrix.mul_apply, Col.basisCols, Matrix.of_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul, Gate.ctrlOnWire,
    blkM]
  by_cases hag : ∀ w, w ≠ F → z w = f (x, b) w
  · have hz : z = f (x, z F) := by
      funext w
      by_cases hw : w = F
      · subst hw; rw [hfF]
      · rw [hag w hw, hf x b, hf x (z F), Function.update_of_ne hw, Function.update_of_ne hw]
    rw [ite_eq_left hag, Finset.sum_eq_single (x, z F)]
    · rw [ite_eq_left hz, ite_eq_left rfl, hfF, hf x b, hB]
    · intro q _ hq
      have hne : ¬ z = f q := fun e => hq (hinj (e.symm.trans hz))
      simp [hne]
    · simp
  · rw [ite_eq_right hag]
    refine (Finset.sum_eq_zero fun q _ => ?_).symm
    by_cases e : z = f q
    · rw [ite_eq_left e]
      rw [ite_eq_right]
      intro hq
      apply hag
      intro w hw
      rw [e, ← hq, hf q.1 q.2, hf q.1 b, Function.update_of_ne hw, Function.update_of_ne hw]
    · rw [ite_eq_right e]; simp

end Blocks

/-! ### Well-formedness and gate counts of the middle -/

section Counts

variable {W : Type*}

theorem WF_append {c₁ c₂ : Circ W} (h₁ : c₁.WF) (h₂ : c₂.WF) : (c₁ ++ c₂).WF := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  exacts [h₁ g h, h₂ g h]

theorem WF_single {g : Gate W} (hg : g.WF) : Circ.WF [g] := by
  intro g' hg'; rw [List.mem_singleton.1 hg']; exact hg

theorem nonClifford_gadList_le' [DecidableEq W] (F : W) {syn : ℝ → Circ Unit} {K : ℝ}
    (hK : ∀ β, ((syn β).nonClifford : ℝ) ≤ K) :
    ∀ L : List (W × ℝ), ((gadList F syn L).nonClifford : ℝ) ≤ 2 * K * L.length
  | [] => by simp [gadList, Circ.nonClifford]
  | p :: L => by
    rw [gadList, Circ.nonClifford_append, nonClifford_gad, List.length_cons]
    have h1 := hK (p.2 / 2)
    have h2 := nonClifford_gadList_le' F hK L
    push_cast
    linarith

theorem WF_midCirc [DecidableEq W] {F xW yW oW : W} (hx : xW ≠ F) (hy : yW ≠ F) (ho : oW ≠ F)
    {m : ℕ} {aw tw : Fin m → W} (haw : ∀ j, aw j ≠ F) (htw : ∀ j, tw j ≠ F)
    {syn : ℝ → Circ Unit} (hsyn : ∀ β, (syn β).WF) : (midCirc F xW yW oW m aw tw syn).WF := by
  have hwl : ∀ (κ : ℝ) (v : Fin m → W), (∀ j, v j ≠ F) → ∀ p ∈ wordList m κ v, p.1 ≠ F := by
    intro κ v hv p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hp
    exact hv j
  have hP : (phiCirc F xW yW oW m aw syn).WF := by
    refine WF_append (WF_single hy) (WF_append (WF_single hx) (WF_append (WF_single ho)
      (WF_append (WF_gadList F hsyn _ (hwl 1 aw haw)) (WF_append (WF_single ho)
        (WF_append (WF_gadList F hsyn _ (by simpa using ho)) (WF_append (WF_single hx)
          (WF_append (WF_gadList F hsyn _ (by simpa using hx)) (WF_single hy))))))))
  have hT : (thetaCirc F m tw syn).WF := by
    refine WF_append (WF_single trivial) (WF_append (WF_single trivial) (WF_append
      (WF_single trivial) (WF_append (WF_single trivial) (WF_append
        (WF_gadList F hsyn _ (hwl 2 tw htw)) (WF_append (WF_single trivial)
          (WF_single trivial))))))
  exact WF_append (WF_single trivial) (WF_append hP (WF_append (WF_single trivial)
    (WF_append hT hP)))

theorem nonClifford_midCirc_le [DecidableEq W] (F xW yW oW : W) (m : ℕ) (aw tw : Fin m → W)
    {syn : ℝ → Circ Unit} {K : ℝ} (hK : ∀ β, ((syn β).nonClifford : ℝ) ≤ K) :
    ((midCirc F xW yW oW m aw tw syn).nonClifford : ℝ) ≤ 2 * K * (3 * m + 4) := by
  have h1 := nonClifford_gadList_le' F hK (wordList m 1 aw)
  have h2 := nonClifford_gadList_le' F hK [(oW, Real.pi / 2)]
  have h3 := nonClifford_gadList_le' F hK [(xW, Real.pi)]
  have h4 := nonClifford_gadList_le' F hK (wordList m 2 tw)
  simp only [length_wordList, List.length_cons, List.length_nil] at h1 h2 h3 h4
  simp only [midCirc, phiCirc, thetaCirc, Circ.nonClifford_append]
  simp only [Circ.nonClifford, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Gate.nonClifford, add_zero, zero_add] at *
  push_cast at *
  linarith

end Counts

/-! ### The bits read from the value word -/

theorem sum_bits_lt : ∀ (n : ℕ) (v : Fin n → Bool),
    (∑ i : Fin n, if v i then (2 : ℤ) ^ (i : ℕ) else 0) < 2 ^ n
  | 0, _ => by simp
  | n + 1, v => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_bits_lt n (fun i => v (Fin.castSucc i))
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    have h2 : (if v (Fin.last n) then (2 : ℤ) ^ n else 0) ≤ 2 ^ n := by
      split_ifs
      · exact le_rfl
      · positivity
    rw [pow_succ]; linarith

/-- The top bit of a two's complement word is its sign. -/
theorem twos_neg_iff {n : ℕ} (v : Fin (n + 1) → Bool) : twos v < 0 ↔ v (Fin.last n) = true := by
  rw [twos_eq]
  have h1 := sum_bits_lt (n + 1) v
  have h0 : 0 ≤ ∑ i : Fin (n + 1), (if v i then (2 : ℤ) ^ (i : ℕ) else 0) :=
    Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  cases hv : v (Fin.last n)
  · simp only [Bool.false_eq_true, ite_false, sub_zero, iff_false, not_lt]; exact h0
  · simp only [ite_true, iff_true]; linarith

theorem sign_bit_re (P : ℕ) (x : CWord (P + 2) → Bool) :
    decide ((cwVal (P + 2) P x).re < 0) = x (false, Fin.last (P + 1)) := by
  have h : (cwVal (P + 2) P x).re < 0 ↔ x (false, Fin.last (P + 1)) = true := by
    show ((cwInt x).1 : ℝ) / 2 ^ P < 0 ↔ _
    rw [div_lt_iff₀ (by positivity), zero_mul, Int.cast_lt_zero]
    exact twos_neg_iff (fun i => x (false, i))
  cases hb : x (false, Fin.last (P + 1)) <;> simp_all

theorem sign_bit_im (P : ℕ) (x : CWord (P + 2) → Bool) :
    decide ((cwVal (P + 2) P x).im < 0) = x (true, Fin.last (P + 1)) := by
  have h : (cwVal (P + 2) P x).im < 0 ↔ x (true, Fin.last (P + 1)) = true := by
    show ((cwInt x).2 : ℝ) / 2 ^ P < 0 ↔ _
    rw [div_lt_iff₀ (by positivity), zero_mul, Int.cast_lt_zero]
    exact twos_neg_iff (fun i => x (true, i))
  cases hb : x (true, Fin.last (P + 1)) <;> simp_all

/-- The order of the magnitudes by an exact integer comparison. -/
theorem ord_bit (P : ℕ) (x : CWord (P + 2) → Bool) :
    decide (|(cwInt x).1| < |(cwInt x).2|) =
      decide (|(cwVal (P + 2) P x).re| < |(cwVal (P + 2) P x).im|) := by
  refine decide_eq_decide.2 ?_
  show _ ↔ |((cwInt x).1 : ℝ) / 2 ^ P| < |((cwInt x).2 : ℝ) / 2 ^ P|
  rw [abs_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ P),
    div_lt_div_iff_of_pos_right (by positivity), ← Int.cast_abs, ← Int.cast_abs, Int.cast_lt]

/-! ### The two primitives -/

/-- **Fixed-rotation synthesis** ([vmw, Theorem 4.3] with [boykin], through `Elem.RzSynth` and
`FlagRotProof.rzSynthesis_of_rzSynth`; "synthesise the half-angle rotation to `O(ξ/m)` up to scalar
phase"). For every angle `β` and tolerance `0 < η ≤ 1` there are a one-qubit Clifford+T circuit `V`
and a phase `γ` with `‖V - e^{iγ} R_z(β)‖ ≤ η` and at most `c (log₂(1/η) + 1)^e` non-Clifford
gates. Ross and Selinger give at most `K + 4 log₂(1/η)` `T` gates without ancillas
(`3 log₂(1/η) + O(log log(1/η))` typically; their running time rests on their Hypothesis 8.3); the
Solovay–Kitaev algorithm gives a polylogarithmic count. -/
def RzSynthesis : Prop :=
  ∃ (c : ℝ) (e : ℕ), ∀ (β η : ℝ), 0 < η → η ≤ 1 →
    ∃ (V : Circ Unit) (γ : ℝ), V.WF ∧
      (V.nonClifford : ℝ) ≤ c * (Real.logb 2 (1 / η) + 1) ^ e ∧
      ‖V.eval - Complex.exp ((γ : ℂ) * Complex.I) • Gate.onWire () (rzMat β)‖ ≤ η

/-- **Reversible angle arithmetic** (the manuscript's own step, proved:
`FlagRotProof.flagAngleArith`, argument route of `sec:assembly`). For every precision `P` and word
length `m` a clean reversible circuit maps a
value word `x` (two's complement, `P` fractional bits per component) with zero work to `x`, the
`m`-bit words `al x` and `th x`, and the order bit `|Re| < |Im|` of the integer components (an
exact integer comparison), with the scratch returned to zero. `al x` is within `2^{-m}` of the
acute angle `arcsin(min(|x|,|y|)/|x+iy|)` (computed after rescaling, where its argument is at
most `1/√2`) and `th x` within `2^{-m}` of the clipped angle `arcsin min(|x+iy|, 3/4)`; the
non-Clifford count and the scratch are polynomial in `P + m + 1`. The octant restoration and the
rotations are not part of this primitive: they are proved below. -/
def FlagAngleArith : Prop :=
  ∃ (c : ℝ) (e : ℕ), ∀ (P m : ℕ), ∃ (w : ℕ)
      (A : Circ (CWord (P + 2) ⊕ (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin w)))
      (al th : (CWord (P + 2) → Bool) → Fin m → Bool),
    A.WF ∧ (A.nonClifford : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
    (w : ℝ) ≤ c * ((P : ℝ) + m + 1) ^ e ∧
    (∀ x, |angW m (al x) - acuteAngle (cwVal (P + 2) P x)| ≤ 1 / 2 ^ m) ∧
    (∀ x, |angW m (th x) - clipAngle (cwVal (P + 2) P x)| ≤ 1 / 2 ^ m) ∧
    ∀ x, A.eval * ket (Sum.elim x (zeros _)) =
      ket (Sum.elim x (Sum.elim (Sum.elim (Sum.elim (al x) (th x))
        fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin w))))

/-! ### The circuit and its error -/

section Core

variable (P m wA : ℕ)

/-- The wires of the flag-rotation circuit: the value word, the flag and `2m + 1 + wA` work wires
(the two angle words, the order bit and the arithmetic scratch). -/
abbrev FW := CWord (P + 2) ⊕ Unit ⊕ Fin (2 * m + 1 + wA)

/-- The wires of the arithmetic primitive. -/
abbrev AW := CWord (P + 2) ⊕ (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin wA)

theorem card_arithWork :
    Fintype.card (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin wA) = 2 * m + 1 + wA := by
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; ring

/-- The arithmetic work wires among the work wires of the flag rotation. -/
noncomputable def workEquiv : (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin wA) ≃ Fin (2 * m + 1 + wA) :=
  Fintype.equivFinOfCardEq (card_arithWork m wA)

/-- The arithmetic wires inside the flag-rotation wires; the flag is not in the range. -/
noncomputable def arithInj : AW P m wA → FW P m wA :=
  Sum.elim Sum.inl fun r => Sum.inr (Sum.inr (workEquiv m wA r))

theorem arithInj_injective : Function.Injective (arithInj P m wA) := by
  intro a b hab
  rcases a with a | a <;> rcases b with b | b <;>
    simp [arithInj, (workEquiv m wA).injective.eq_iff] at hab ⊢ <;> exact hab

/-- The flag-rotation circuit of the arithmetic, the middle and the uncomputation. -/
noncomputable def flagCirc (A : Circ (AW P m wA)) (syn : ℝ → Circ Unit) : Circ (FW P m wA) :=
  let ι := arithInj P m wA
  Circ.relabel ι A ++
    (midCirc (Sum.inr (Sum.inl ())) (Sum.inl (false, Fin.last (P + 1)))
      (Sum.inl (true, Fin.last (P + 1))) (ι (Sum.inr (Sum.inl (Sum.inr ())))) m
      (fun j => ι (Sum.inr (Sum.inl (Sum.inl (Sum.inl j)))))
      (fun j => ι (Sum.inr (Sum.inl (Sum.inl (Sum.inr j))))) syn ++
     (Circ.relabel ι A).adjoint)

/-- **The core estimate.** From the arithmetic circuit `A` (with its error bounds) and a
synthesis `syn` within `η` with at most `K` non-Clifford gates per rotation, the circuit
`flagCirc` is well formed, has at most `2 #A + 2K(3m + 4)` non-Clifford gates, and implements the
flag rotation on clean inputs within `2η(3m + 4) + 4/2^m`, coherently over the value word. -/
theorem flagRot_core (A : Circ (AW P m wA)) (al th : (CWord (P + 2) → Bool) → Fin m → Bool)
    (hAWF : A.WF)
    (hal : ∀ x, |angW m (al x) - acuteAngle (cwVal (P + 2) P x)| ≤ 1 / 2 ^ m)
    (hth : ∀ x, |angW m (th x) - clipAngle (cwVal (P + 2) P x)| ≤ 1 / 2 ^ m)
    (hAs : ∀ x, A.eval * ket (Sum.elim x (zeros _)) =
      ket (Sum.elim x (Sum.elim (Sum.elim (Sum.elim (al x) (th x))
        fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin wA)))))
    {syn : ℝ → Circ Unit} {η K : ℝ} (hsyn : SynOK syn η)
    (hK : ∀ β, ((syn β).nonClifford : ℝ) ≤ K) :
    (flagCirc P m wA A syn).WF ∧
      ((flagCirc P m wA A syn).nonClifford : ℝ) ≤ 2 * A.nonClifford + 2 * K * (3 * m + 4) ∧
      ‖(flagCirc P m wA A syn).eval * rotIn P (2 * m + 1 + wA) - rotOut P (2 * m + 1 + wA)‖ ≤
        2 * η * (3 * m + 4) + 4 / 2 ^ m := by
  classical
  set w := 2 * m + 1 + wA with hw
  set e := workEquiv m wA with he
  set ι := arithInj P m wA with hιdef
  have hι : Function.Injective ι := arithInj_injective P m wA
  set F : FW P m wA := Sum.inr (Sum.inl ()) with hF
  set xW : FW P m wA := Sum.inl (false, Fin.last (P + 1)) with hxW
  set yW : FW P m wA := Sum.inl (true, Fin.last (P + 1)) with hyW
  set oW : FW P m wA := ι (Sum.inr (Sum.inl (Sum.inr ()))) with hoW
  set aW : Fin m → FW P m wA := fun j => ι (Sum.inr (Sum.inl (Sum.inl (Sum.inl j)))) with haW
  set tW : Fin m → FW P m wA := fun j => ι (Sum.inr (Sum.inl (Sum.inl (Sum.inr j)))) with htW
  have hxF : xW ≠ F := by simp [xW, F]
  have hyF : yW ≠ F := by simp [yW, F]
  have hιF : ∀ r, ι r ≠ F := by
    intro r; rcases r with r | r <;> simp [ι, arithInj, F]
  have hoF : oW ≠ F := hιF _
  have haF : ∀ j, aW j ≠ F := fun j => hιF _
  have htF : ∀ j, tW j ≠ F := fun j => hιF _
  have hA'WF : (Circ.relabel ι A).WF := Col.WF_relabel hι hAWF
  have hsynWF : ∀ β, (syn β).WF := fun β => (hsyn β).1
  have hflag : flagCirc P m wA A syn =
      Circ.relabel ι A ++ (midCirc F xW yW oW m aW tW syn ++ (Circ.relabel ι A).adjoint) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hflag]
    exact WF_append hA'WF (WF_append (WF_midCirc hxF hyF hoF haF htF hsynWF)
      (Circ.WF_adjoint hA'WF))
  · rw [hflag, Circ.nonClifford_append, Circ.nonClifford_append, Circ.nonClifford_adjoint,
      Circ.nonClifford_relabel]
    have := nonClifford_midCirc_le F xW yW oW m aW tW hK
    push_cast
    linarith
  -- the error
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hsyn 0).2.choose_spec
  -- the columns before and after the arithmetic
  set outA : (CWord (P + 2) → Bool) → (((Fin m ⊕ Fin m) ⊕ Unit) ⊕ Fin wA) → Bool :=
    fun x => Sum.elim (Sum.elim (Sum.elim (al x) (th x))
      fun _ => decide (|(cwInt x).1| < |(cwInt x).2|)) (zeros (Fin wA)) with houtA
  set embIn : (CWord (P + 2) → Bool) × Bool → FW P m wA → Bool :=
    fun p => Sum.elim p.1 (Sum.elim (fun _ => p.2) (zeros (Fin w))) with hembIn
  set embMid : (CWord (P + 2) → Bool) × Bool → FW P m wA → Bool :=
    fun p => Sum.elim p.1 (Sum.elim (fun _ => p.2) fun i => outA p.1 (e.symm i)) with hembMid
  have hrotIn : rotIn P w = Col.basisCols embIn := rfl
  have hval : ∀ p r, embMid p (ι (Sum.inr r)) = outA p.1 r := by
    intro p r; simp [embMid, ι, arithInj, e]
  have hinjIn : Function.Injective embIn := by
    intro p q h
    have h1 : p.1 = q.1 := funext fun c => congrFun h (Sum.inl c)
    have h2 : p.2 = q.2 := congrFun h F
    exact Prod.ext h1 h2
  have hinjMid : Function.Injective embMid := by
    intro p q h
    have h1 : p.1 = q.1 := funext fun c => congrFun h (Sum.inl c)
    have h2 : p.2 = q.2 := congrFun h F
    exact Prod.ext h1 h2
  have hupdIn : ∀ x b, embIn (x, b) = Function.update (embIn (x, false)) F b := by
    intro x b; funext v
    rcases v with c | (u | i)
    · simp [embIn, F]
    · cases u; simp [embIn, F]
    · simp [embIn, F]
  have hupdMid : ∀ x b, embMid (x, b) = Function.update (embMid (x, false)) F b := by
    intro x b; funext v
    rcases v with c | (u | i)
    · simp [embMid, F]
    · cases u; simp [embMid, F]
    · simp [embMid, F]
  -- the arithmetic on the clean columns
  have hA1 : (Circ.relabel ι A).eval * Col.basisCols embIn = Col.basisCols embMid := by
    refine Col.BPhase.mul_basisCols_of_ket _ _ _ fun p => ?_
    refine Col.BPhase.relabel_mul_ket hι (hAs p.1) ?_ ?_ ?_
    · funext r; rcases r with c | r
      · rfl
      · simp [embIn, ι, arithInj, zeros]
    · funext r; rcases r with c | r
      · rfl
      · simpa [ι] using hval p r
    · intro v hv
      rcases v with c | (u | i)
      · exact absurd rfl (hv (Sum.inl c))
      · rfl
      · exact absurd (by simp [ι, arithInj, e]) (hv (Sum.inr (e.symm i)))
  have hA'u := Circ.eval_mem_unitaryGroup hA'WF
  have hA2 : (Circ.relabel ι A).evalᴴ * Col.basisCols embMid = Col.basisCols embIn := by
    rw [← hA1, ← Matrix.mul_assoc]
    rw [show (Circ.relabel ι A).evalᴴ * (Circ.relabel ι A).eval = 1 by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.1 hA'u, Matrix.one_mul]
  -- the middle on the computed columns
  obtain ⟨-, B, hMid, hBoff, -, hBerr⟩ := approx_midCirc hxF hyF hoF haF htF hsyn
  have hM : (midCirc F xW yW oW m aW tW syn).eval * Col.basisCols embMid =
      Col.basisCols embMid * blkM (fun x => B (embMid (x, false))) := by
    rw [hMid]; exact ctrlOnWire_mul_basisCols F hBoff hinjMid hupdMid
  have hC : (flagCirc P m wA A syn).eval * rotIn P w =
      Col.basisCols embIn * blkM (fun x => B (embMid (x, false))) := by
    rw [hflag, Circ.eval_append, Circ.eval_append, Circ.eval_adjoint hA'WF, hrotIn,
      Matrix.mul_assoc, hA1, Matrix.mul_assoc, hM, ← Matrix.mul_assoc, hA2]
  -- the target on the clean columns
  set Rst : (FW P m wA → Bool) → Matrix Bool Bool ℂ :=
    fun y => flagRot (cwVal (P + 2) P fun c => y (Sum.inl c)) with hRst
  have hRoff : Gate.OffWire F Rst := fun y b => by
    simp only [Rst]
    congr 2
  have hrotOut : rotOut P w = Gate.ctrlOnWire F Rst * Col.basisCols embIn := by
    ext z p
    simp only [rotOut, Matrix.mul_apply, Col.basisCols, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Gate.ctrlOnWire]
    have hiff : ((fun c => z (Sum.inl c)) = p.1 ∧ (fun i => z (Sum.inr (Sum.inr i))) = zeros (Fin w))
        ↔ ∀ v, v ≠ F → z v = embIn p v := by
      constructor
      · rintro ⟨h1, h2⟩ v hv
        rcases v with c | (u | i)
        · exact congrFun h1 c
        · exact absurd (by cases u; rfl) hv
        · exact congrFun h2 i
      · intro h
        exact ⟨funext fun c => h (Sum.inl c) (by simp [F]),
          funext fun i => h (Sum.inr (Sum.inr i)) (by simp [F])⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rfl
  have hT : rotOut P w = Col.basisCols embIn * blkM (fun x => flagRot (cwVal (P + 2) P x)) := by
    rw [hrotOut, ctrlOnWire_mul_basisCols F hRoff hinjIn hupdIn]; rfl
  rw [hC, hT, ← Matrix.mul_sub, blkM_sub]
  refine (norm_mul_le' _ _).trans ?_
  have hblk : ‖blkM ((fun x => B (embMid (x, false))) - fun x => flagRot (cwVal (P + 2) P x))‖ ≤
      2 * η * (3 * m + 4) + 4 / 2 ^ m := by
    refine norm_blkM_le (by positivity) fun x => ?_
    simp only [Pi.sub_apply]
    have h1 := hBerr (embMid (x, false))
    have ht : (fun j => embMid (x, false) (tW j)) = th x := funext fun j => by
      simpa [tW, outA] using hval (x, false) (Sum.inl (Sum.inl (Sum.inr j)))
    have ha : (fun j => embMid (x, false) (aW j)) = al x := funext fun j => by
      simpa [aW, outA] using hval (x, false) (Sum.inl (Sum.inl (Sum.inl j)))
    have ho : embMid (x, false) oW = decide (|(cwInt x).1| < |(cwInt x).2|) := by
      simpa [oW, outA] using hval (x, false) (Sum.inl (Sum.inr ()))
    have hx : embMid (x, false) xW = x (false, Fin.last (P + 1)) := rfl
    have hy : embMid (x, false) yW = x (true, Fin.last (P + 1)) := rfl
    simp only [ht, ha, ho, hx, hy] at h1
    have h2 : ‖angRot (angW m (th x)) (octant (angW m (al x))
        (decide (|(cwInt x).1| < |(cwInt x).2|)) (x (false, Fin.last (P + 1)))
        (x (true, Fin.last (P + 1)))) - flagRot (cwVal (P + 2) P x)‖ ≤ 4 / 2 ^ m := by
      rw [flagRot_eq_angRot, arg_eq_octant, ← ord_bit, sign_bit_re, sign_bit_im]
      refine (norm_angRot_sub_le _ _ _ _).trans ?_
      rw [abs_octant_sub]
      have := hth x
      have := hal x
      have : (4 : ℝ) / 2 ^ m = 2 * (1 / 2 ^ m) + 2 * (1 / 2 ^ m) := by ring
      linarith
    calc ‖B (embMid (x, false)) - flagRot (cwVal (P + 2) P x)‖ =
        ‖(B (embMid (x, false)) - angRot (angW m (th x)) (octant (angW m (al x))
          (decide (|(cwInt x).1| < |(cwInt x).2|)) (x (false, Fin.last (P + 1)))
          (x (true, Fin.last (P + 1))))) + (angRot (angW m (th x)) (octant (angW m (al x))
          (decide (|(cwInt x).1| < |(cwInt x).2|)) (x (false, Fin.last (P + 1)))
          (x (true, Fin.last (P + 1)))) - flagRot (cwVal (P + 2) P x))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 h2)
  calc ‖Col.basisCols embIn‖ * _ ≤ 1 * (2 * η * (3 * m + 4) + 4 / 2 ^ m) :=
        mul_le_mul (norm_basisCols_le hinjIn) hblk (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end Core

/-! ### The discharge of `FlagRotCircuits` -/

theorem logb_two_le (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlx : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

/-- The word length `m = ⌈log₂(1/ξ)⌉ + 3`: at most `log₂(1/ξ) + 4`, and the angle error
`4/2^m` is at most `ξ/2`. -/
theorem choose_m {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ((⌈Real.logb 2 (1 / ξ)⌉₊ + 3 : ℕ) : ℝ) ≤ Real.logb 2 (1 / ξ) + 4 ∧
      (4 : ℝ) / 2 ^ (⌈Real.logb 2 (1 / ξ)⌉₊ + 3) ≤ ξ / 2 := by
  set t := Real.logb 2 (1 / ξ) with ht
  have ht0 : 0 ≤ t := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hξ0]; linarith)
  constructor
  · push_cast
    have := Nat.ceil_lt_add_one ht0
    linarith
  · have h2t : (2 : ℝ) ^ t = 1 / ξ := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
    have hle : (2 : ℝ) ^ t ≤ 2 ^ (⌈t⌉₊ : ℕ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil t)
    rw [h2t, div_le_iff₀ hξ0] at hle
    rw [pow_add, div_le_iff₀ (by positivity)]
    norm_num
    nlinarith

/-- **`FlagRotCircuits` from the two primitives**.
Given the reversible angle arithmetic of [hrs] (`FlagAngleArith`) and the fixed-rotation
synthesis of [sk, rs] (`RzSynthesis`), the flag rotation has Clifford+T circuits with
`poly(P + log₂(1/ξ) + 1)` non-Clifford gates and workspace and operator-norm error at most `ξ`
on clean inputs. The proof is the construction of compute the angle words, restore
the octant from the two sign bits and the order bit, apply `R_z(φ̂) R_y(2θ̂) R_z(-φ̂)` by one
controlled-rotation gadget per angle bit (`V, CNOT, V†, CNOT`, the scalar phases cancelling
exactly), uncompute the angle words, and telescope; the bound holds coherently because the
value word is preserved (`flagRot_core`). -/
theorem flagRotCircuits_of_primitives (hA : FlagAngleArith) (hR : RzSynthesis) :
    FlagRotCircuits := by
  obtain ⟨cA, eA, hA⟩ := hA
  obtain ⟨cR, eR, hR⟩ := hR
  have hcA : 0 ≤ cA := by
    obtain ⟨_, A, _, _, _, hnc, _⟩ := hA 0 0
    have h := (Nat.cast_nonneg _).trans hnc
    simpa using h
  have hcR : 0 ≤ cR := by
    obtain ⟨V, _, _, hnc, _⟩ := hR 0 1 one_pos le_rfl
    have h := (Nat.cast_nonneg _).trans hnc
    simpa using h
  refine ⟨2 * cA * 5 ^ eA + 32 * cR * 130 ^ eR + 9 + cA * 5 ^ eA, eA + eR + 1,
    fun P ξ hξ0 hξ1 => ?_⟩
  set t := Real.logb 2 (1 / ξ) with ht
  have ht0 : 0 ≤ t := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hξ0]; linarith)
  set L := (P : ℝ) + t + 1 with hL
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨hmL, hm2⟩ := choose_m hξ0 hξ1
  set m := ⌈t⌉₊ + 3 with hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set η := ξ / (4 * (3 * (m : ℝ) + 4)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith
  choose syn γ hsWF hsnc hserr using fun β => hR β η hη0 hη1
  have hsyn : SynOK syn η := fun β => ⟨hsWF β, γ β, hserr β⟩
  obtain ⟨wA, A, al, th, hAWF, hAnc, hAw, hal, hth, hAs⟩ := hA P m
  obtain ⟨hWF, hcnt, herr⟩ := flagRot_core P m wA A al th hAWF hal hth hAs hsyn hsnc
  -- the logarithmic parameter
  have hPm : (P : ℝ) + m + 1 ≤ 5 * L := by linarith
  have hApow : ((P : ℝ) + m + 1) ^ eA ≤ 5 ^ eA * L ^ (eA + eR + 1) := by
    calc ((P : ℝ) + m + 1) ^ eA ≤ (5 * L) ^ eA := pow_le_pow_left₀ (by positivity) hPm eA
      _ = 5 ^ eA * L ^ eA := mul_pow _ _ _
      _ ≤ 5 ^ eA * L ^ (eA + eR + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
  have hlogη : Real.logb 2 (1 / η) + 1 ≤ 130 * L := by
    have e1 : 1 / η = (4 * (3 * (m : ℝ) + 4)) * (1 / ξ) := by rw [hη]; field_simp
    rw [e1, Real.logb_mul (by positivity) (by positivity), ← ht]
    have := logb_two_le (4 * (3 * (m : ℝ) + 4)) (by positivity)
    linarith
  have hlogη0 : 0 ≤ Real.logb 2 (1 / η) + 1 := by
    have : 0 ≤ Real.logb 2 (1 / η) :=
      Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hη0]; linarith)
    linarith
  have hK : cR * (Real.logb 2 (1 / η) + 1) ^ eR ≤ cR * (130 ^ eR * L ^ eR) := by
    refine mul_le_mul_of_nonneg_left ?_ hcR
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlogη0 hlogη eR
  have h3m : 3 * (m : ℝ) + 4 ≤ 16 * L := by linarith
  have hLe : L ^ eR * L ≤ L ^ (eA + eR + 1) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hL1 (by omega)
  have hLpos : 0 ≤ L ^ eR := by positivity
  have hL1e : L ≤ L ^ (eA + eR + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (eA + eR + 1) := pow_le_pow_right₀ hL1 (by omega)
  have hLe0 : 0 ≤ L ^ (eA + eR + 1) := by positivity
  have hAnc' : (A.nonClifford : ℝ) ≤ cA * 5 ^ eA * L ^ (eA + eR + 1) :=
    hAnc.trans ((mul_le_mul_of_nonneg_left hApow hcA).trans_eq (by ring))
  have hwA : (wA : ℝ) ≤ cA * 5 ^ eA * L ^ (eA + eR + 1) :=
    hAw.trans ((mul_le_mul_of_nonneg_left hApow hcA).trans_eq (by ring))
  have hK0 : 0 ≤ cR * (Real.logb 2 (1 / η) + 1) ^ eR := by positivity
  have hKm : 2 * (cR * (Real.logb 2 (1 / η) + 1) ^ eR) * (3 * m + 4) ≤
      32 * cR * 130 ^ eR * L ^ (eA + eR + 1) := by
    have h1 : 2 * (cR * (Real.logb 2 (1 / η) + 1) ^ eR) * (3 * m + 4) ≤
        2 * (cR * (130 ^ eR * L ^ eR)) * (16 * L) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num)) h3m (by positivity) (by positivity)
    have h2 : 2 * (cR * (130 ^ eR * L ^ eR)) * (16 * L) =
        32 * cR * 130 ^ eR * (L ^ eR * L) := by ring
    have h3 : 32 * cR * 130 ^ eR * (L ^ eR * L) ≤ 32 * cR * 130 ^ eR * L ^ (eA + eR + 1) :=
      mul_le_mul_of_nonneg_left hLe (by positivity)
    linarith
  have hsplit : (2 * cA * 5 ^ eA + 32 * cR * 130 ^ eR + 9 + cA * 5 ^ eA) * L ^ (eA + eR + 1) =
      2 * (cA * 5 ^ eA * L ^ (eA + eR + 1)) + 32 * cR * 130 ^ eR * L ^ (eA + eR + 1) +
        9 * L ^ (eA + eR + 1) + cA * 5 ^ eA * L ^ (eA + eR + 1) := by ring
  have hc5 : 0 ≤ cA * 5 ^ eA * L ^ (eA + eR + 1) := by positivity
  have hc130 : 0 ≤ 32 * cR * 130 ^ eR * L ^ (eA + eR + 1) := by positivity
  refine ⟨2 * m + 1 + wA, flagCirc P m wA A syn, hWF, ?_, ?_, ?_⟩
  · -- the non-Clifford count
    rw [hsplit]
    linarith
  · -- the workspace
    push_cast
    rw [hsplit]
    have h9 : 2 * (m : ℝ) + 1 ≤ 9 * L ^ (eA + eR + 1) := by linarith
    linarith
  · -- the error
    refine herr.trans ?_
    have e1 : 2 * η * (3 * m + 4) = ξ / 2 := by rw [hη]; field_simp; ring
    rw [e1]
    linarith
