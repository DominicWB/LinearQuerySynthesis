import LinearQuerySynthesis.PaperRoute.S5.FlagRotation
import LinearQuerySynthesis.Elem.Rot

/-! # Theorem F.1: `RzSynthesis` (gate model of Appendix F) from `Elem.RzSynth` -/


open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Sec6

namespace FlagRotProof

open Matrix Gates

/-- A letter of a one-qubit word of `H, T, T†` as an Appendix F gate on the single wire. -/
def ogGate : Elem.OG → Gate Unit
  | .H => Gate.H ()
  | .T => Gate.T ()
  | .Tdg => Gate.Tdg ()

/-- `false ↦ 0`, `true ↦ 1`. -/
def boolZ2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun z := decide (z = 1)
  left_inv b := by cases b <;> decide
  right_inv z := by revert z; decide

/-- The basis states of one wire as `ZMod 2` (the `Elem` convention: `0` is `|0⟩`). -/
def unitZ : (Unit → Bool) ≃ ZMod 2 := (Equiv.funUnique Unit Bool).trans boolZ2

theorem unitZ_apply (x : Unit → Bool) : unitZ x = if x () then 1 else 0 := rfl

theorem zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

theorem zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

theorem omega_eq : Elem.ω = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
  rw [Elem.ω]; push_cast; ring_nf

theorem star_omega : star Elem.ω = Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) := by
  rw [omega_eq, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf

/-- A one-qubit matrix on the only wire is the matrix read at that wire. -/
theorem onWire_unit_apply (g : Matrix Bool Bool ℂ) (x y : Unit → Bool) :
    Gate.onWire () g x y = g (x ()) (y ()) := by
  simp only [Gate.onWire, Matrix.of_apply]
  rw [ite_eq_left fun w hw => absurd (Subsingleton.elim w ()) hw]

/-- **Each letter is the `Elem` matrix relabelled along `unitZ`.** -/
theorem ogGate_mat (o : Elem.OG) : (ogGate o).mat = o.mat.submatrix unitZ unitZ := by
  ext x y
  rw [submatrix_apply, unitZ_apply, unitZ_apply]
  cases o with
  | H =>
    simp only [ogGate, Gate.mat, onWire_unit_apply, Gate.matH, Elem.OG.mat, Elem.matH,
      Matrix.of_apply]
    cases x () <;> cases y () <;> simp [LinearQuerySynthesis.sgn, zmod2_zero_ne_one.symm]
  | T =>
    simp only [ogGate, Gate.mat, onWire_unit_apply, Gate.matT, Elem.OG.mat, Elem.matT,
      Matrix.diagonal_apply]
    cases x () <;> cases y () <;> simp [Elem.tph, zmod2_val_one, omega_eq, zmod2_zero_ne_one.symm]
  | Tdg =>
    simp only [ogGate, Gate.mat, onWire_unit_apply, Gate.matTdg, Elem.OG.mat, Elem.matTdg,
      Matrix.diagonal_apply]
    cases x () <;> cases y () <;> simp [Elem.tph, zmod2_val_one, star_omega, zmod2_zero_ne_one.symm]

/-- **The circuit of a word is the word's matrix relabelled along `unitZ`.** -/
theorem eval_map_ogGate (V : List Elem.OG) :
    Circ.eval (V.map ogGate) = (Elem.owEval V).submatrix unitZ unitZ := by
  induction V with
  | nil => exact (submatrix_one_equiv unitZ).symm
  | cons o V ih =>
    rw [List.map_cons, Circ.eval, ih, ogGate_mat, Elem.owEval, submatrix_mul_equiv]

/-- **`R_z(β)` of the gate model is `Elem.rz β` relabelled along `unitZ`.** -/
theorem onWire_rzMat (β : ℝ) : Gate.onWire () (rzMat β) = (Elem.rz β).submatrix unitZ unitZ := by
  ext x y
  rw [submatrix_apply, unitZ_apply, unitZ_apply, onWire_unit_apply]
  simp only [rzMat, Elem.rz, Matrix.diagonal_apply]
  cases x () <;> cases y () <;> simp [zmod2_zero_ne_one.symm]

theorem wf_map_ogGate (V : List Elem.OG) : Circ.WF (V.map ogGate) := by
  intro g hg
  obtain ⟨o, -, rfl⟩ := List.mem_map.1 hg
  cases o <;> trivial

theorem nonClifford_map_ogGate (V : List Elem.OG) : Circ.nonClifford (V.map ogGate) ≤ V.length := by
  unfold Circ.nonClifford
  induction V with
  | nil => simp
  | cons o V ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons]
    have h1 : (ogGate o).nonClifford ≤ 1 := by cases o <;> simp [ogGate, Gate.nonClifford]
    omega

/-- **`RzSynthesis` (gate model of Appendix F) from `Elem.RzSynth`**: the word of `H, T, T†` as a
circuit on one wire; the two one-qubit conventions (`ZMod 2` and `Bool`) agree entrywise and the
operator norm is invariant under the relabelling; the non-Clifford count is at most the length. -/
theorem rzSynthesis_of_rzSynth (h : Elem.RzSynth) : RzSynthesis := by
  obtain ⟨c, e, hc⟩ := h
  refine ⟨c, e, fun β η hη hη1 => ?_⟩
  obtain ⟨V, γ, hlen, herr⟩ := hc β η hη hη1
  refine ⟨V.map ogGate, γ, wf_map_ogGate V, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast nonClifford_map_ogGate V) hlen
  · rw [eval_map_ogGate, onWire_rzMat]
    have e : (Elem.owEval V).submatrix unitZ unitZ -
        Complex.exp ((γ : ℂ) * Complex.I) • (Elem.rz β).submatrix unitZ unitZ =
        (Elem.owEval V - Complex.exp ((γ : ℂ) * Complex.I) • Elem.rz β).submatrix unitZ unitZ := by
      ext x y; simp
    rw [e]
    exact (Elem.norm_submatrix_le _ unitZ.injective unitZ.injective).trans herr

end FlagRotProof

end Sec6

end LinearQuerySynthesis
