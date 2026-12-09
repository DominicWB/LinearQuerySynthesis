/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.EncoderPhysical

/-!
# The child port identity and the global channel bound

Private child work and port
tests give `J_G† C J_G = ⊕_z A_{j+1,(h,z)}`, the local estimate for `stage_bound`.

Registers at one fixed inherited history `h`: the phase grid `G` (preserved control), the enlarged
index register `I`, the child-private scratch `S_c` (zero value `c₀`) and the parent scratch `S_p`
(zero value `p₀`). The child `W_{j+1}` is a single circuit controlled by `z`, acting on `I × S_c`;
the valid child inputs are embedded in `I` by `J_I`.

* `withZero J p₀ = J ⊗ |p₀⟩`: an embedding with a register held at zero; `withZero_isometry`.
* `untouched_leakage`: a step that does not touch a register held at zero by its ports returns
  none of the leakage in which that register is nonzero (retained flags, untouched scratch).
* `global_no_return_fails`: the repeated-index row `(|i⟩ + |dummy⟩)/√2` shows that the global
  no-return condition fails for the row eraser, while the prefix condition holds.
* `liftR_mul_withZero`, `withZero_conjTranspose_mul`: a zero test on a register that an operator
  does not touch can be moved through it.
* **`child_port_identity`**: with `C = ⊕_z (⟨c₀| W_z |c₀⟩ ⊗ I_{S_p})` (the child compressed on its
  private zero scratch only, tensored with the identity on the untouched parent wires) and
  `J_G = ⊕_z (J_I ⊗ |p₀⟩)`, `J_G† C J_G = ⊕_z A_z` where `A_z = (J_I ⊗ |c₀⟩)† W_z (J_I ⊗ |c₀⟩)` is
  the child's own compressed block. No assertion about the child's action on an invalid index or
  on dirty scratch is used. `norm_childOp_le`: `C` is a contraction.
* **`stage_bound_child`**: `stage_bound_coherent` with the child hypothesis `hchild` discharged by
  the port identity.
* `isometric_channel_error`, `global_cleaning_channel`: the diamond distance between two
  isometric channels is at most twice the isometry distance, so the clean-isometry error
  `2√2 α₀` with `α₀ ≤ e/8` gives diamond error at most `e` on data and returned work together.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Zero

variable {I X X' S : Type*} [Fintype I] [Fintype X] [Fintype X'] [Fintype S] [DecidableEq I]
  [DecidableEq X] [DecidableEq X'] [DecidableEq S]

/-- `J ⊗ |p₀⟩`: the embedding `J` with a further register held at its zero value `p₀`. -/
def withZero (J : Matrix I X ℂ) (p₀ : S) : Matrix (I × S) X ℂ :=
  Matrix.of fun p a => if p.2 = p₀ then J p.1 a else 0

theorem withZero_mul (J : Matrix I X ℂ) (p₀ : S) (K : Matrix X X' ℂ) :
    withZero J p₀ * K = withZero (J * K) p₀ := by
  ext p a
  simp only [withZero, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul]
  by_cases h : p.2 = p₀ <;> simp [h]

/-- An operator acting only on the first register commutes with the zero embedding of the second. -/
theorem liftR_mul_withZero (B : Matrix I I ℂ) (J : Matrix I X ℂ) (p₀ : S) :
    (liftR B : Matrix (I × S) (I × S) ℂ) * withZero J p₀ = withZero (B * J) p₀ := by
  ext p a
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [liftR, withZero, Matrix.of_apply]
  by_cases h : p.2 = p₀
  · rw [ite_eq_left h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single p₀]
    · simp [h]
    · intro c _ hc; simp [hc]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : p.2 = c
    · subst hc; simp [h]
    · simp [hc]

/-- The zero test on the second register: `(J ⊗ |p₀⟩)† (K ⊗ |p₀⟩) = J† K`. -/
theorem withZero_conjTranspose_mul (J : Matrix I X ℂ) (K : Matrix I X' ℂ) (p₀ : S) :
    (withZero J p₀)ᴴ * withZero K p₀ = Jᴴ * K := by
  ext a a'
  simp only [Matrix.mul_apply, conjTranspose_apply, withZero, Matrix.of_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single p₀]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem withZero_isometry {J : Matrix I X ℂ} (hJ : Jᴴ * J = 1) (p₀ : S) :
    (withZero J p₀)ᴴ * withZero J p₀ = 1 := by
  rw [withZero_conjTranspose_mul, hJ]

theorem liftR_conjTranspose (B : Matrix I I ℂ) :
    (liftR B : Matrix (I × S) (I × S) ℂ)ᴴ = liftR Bᴴ := by
  ext p q
  simp only [conjTranspose_apply, liftR, Matrix.of_apply]
  by_cases h : q.2 = p.2
  · simp [h]
  · simp [h, Ne.symm h]

/-- **Retained flags and untouched scratch**: a step that does not touch a register
which its clean input and output ports hold at zero returns none of the leakage in which that
register is nonzero. The prefix condition of `selected_block_five` then reduces to the zero slice
`(1 ⊗ ⟨p₀|) F` of the actual prefix. -/
theorem untouched_leakage (W : Matrix I I ℂ) (ι : Matrix I X ℂ) (ι' : Matrix I X' ℂ) (p₀ : S) :
    (withZero ι' p₀)ᴴ * (liftR W : Matrix (I × S) (I × S) ℂ) *
        (1 - withZero ι p₀ * (withZero ι p₀)ᴴ) =
      ι'ᴴ * W * (1 - ι * ιᴴ) * (withZero (1 : Matrix I I ℂ) p₀)ᴴ := by
  obtain ⟨E, hEdef⟩ : ∃ E : Matrix (I × S) I ℂ, E = withZero (1 : Matrix I I ℂ) p₀ := ⟨_, rfl⟩
  have hι : withZero ι p₀ = E * ι := by rw [hEdef, withZero_mul, Matrix.one_mul]
  have hι' : withZero ι' p₀ = E * ι' := by rw [hEdef, withZero_mul, Matrix.one_mul]
  have hEE : Eᴴ * E = 1 := by
    rw [hEdef]; exact withZero_isometry (by rw [conjTranspose_one, Matrix.one_mul]) p₀
  have hEW : Eᴴ * (liftR W : Matrix (I × S) (I × S) ℂ) = W * Eᴴ := by
    have h1 := liftR_mul_withZero (S := S) Wᴴ (1 : Matrix I I ℂ) p₀
    rw [Matrix.mul_one, show withZero Wᴴ p₀ = withZero (1 : Matrix I I ℂ) p₀ * Wᴴ by
      rw [withZero_mul, Matrix.one_mul], ← hEdef] at h1
    have h2 := congrArg conjTranspose h1
    rw [conjTranspose_mul, conjTranspose_mul, liftR_conjTranspose] at h2
    simpa only [conjTranspose_conjTranspose] using h2
  rw [hι, hι', ← hEdef, conjTranspose_mul, conjTranspose_mul]
  simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Eᴴ (liftR W), hEW]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Eᴴ E, hEE, Matrix.one_mul]

end Zero

section Repeated

/-- The valid-index port of a two-label index register: label `0` is the valid index `i`. -/
def validPort : Matrix (Fin 2) Unit ℂ := Matrix.of fun j _ => if j = 0 then 1 else 0

/-- The row functional of the repeated-index row `(|i⟩ + |dummy⟩)/√2`. -/
noncomputable def repeatedRow : Matrix Unit (Fin 2) ℂ :=
  Matrix.of fun _ _ => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem validPort_isometry : validPortᴴ * validPort = 1 := by
  ext ⟨⟩ ⟨⟩
  simp [validPort, Matrix.mul_apply]

/-- **The global no-return condition fails for the row eraser.** For a degree-two row visiting the
same index twice, the row state is `(|i⟩ + |dummy⟩)/√2`; its row functional is nonzero on the dummy
label, which lies outside the valid port, so `ι₃† W₃ (1 - ι₂ ι₂†) ≠ 0` even in exact arithmetic. On a
prefix supported on the valid index, as the column preparation produces, the prefix condition of
`selected_block_five` holds. -/
theorem global_no_return_fails :
    repeatedRow * (1 - validPort * validPortᴴ) ≠ 0 ∧
      repeatedRow * (1 - validPort * validPortᴴ) * validPort = 0 := by
  constructor
  · intro h
    have h1 := congrFun (congrFun h ()) 1
    simp [repeatedRow, validPort, Matrix.mul_apply, Matrix.one_apply,
      Matrix.sub_apply, conjTranspose_apply] at h1
  · rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, validPort_isometry,
      Matrix.mul_one, sub_self, Matrix.mul_zero]

end Repeated

section Port

variable {Γ I Sc Sp X : Type*} [Fintype Γ] [Fintype I] [Fintype Sc] [Fintype Sp] [Fintype X]
  [DecidableEq Γ] [DecidableEq I] [DecidableEq Sc] [DecidableEq Sp] [DecidableEq X]

/-- Compression of a controlled operator by a constant embedding. -/
theorem ctrl_compress {K : Type*} [Fintype K] [DecidableEq K] (J : Matrix K X ℂ)
    (F : Γ → Matrix K K ℂ) :
    (ctrl fun _ : Γ => J)ᴴ * ctrl F * ctrl (fun _ : Γ => J) = ctrl fun z => Jᴴ * F z * J := by
  rw [ctrl_conjTranspose, ctrl_mul_ctrl, ctrl_mul_ctrl]

/-- The child operator compressed on its private zero scratch only, tensored with the identity on
the untouched parent wires. -/
noncomputable def childOp (W : Γ → Matrix (I × Sc) (I × Sc) ℂ) (c₀ : Sc) :
    Matrix (Γ × (I × Sp)) (Γ × (I × Sp)) ℂ :=
  ctrl fun z => liftR ((withZero (1 : Matrix I I ℂ) c₀)ᴴ * W z * withZero 1 c₀)

/-- **The child port identity**: `J_G† C J_G = ⊕_z A_{j+1,(h,z)}`, where `A_z` is the
child's compressed block on its valid inputs with zero private scratch. The parent zero tests are on
registers the child does not touch, and the child's zero tests are exactly those defining its own
compressed block. -/
theorem child_port_identity (W : Γ → Matrix (I × Sc) (I × Sc) ℂ) (c₀ : Sc) (p₀ : Sp)
    (JI : Matrix I X ℂ) :
    (ctrl fun _ : Γ => withZero JI p₀)ᴴ * childOp W c₀ * ctrl (fun _ : Γ => withZero JI p₀) =
      ctrl fun z => (withZero JI c₀)ᴴ * W z * withZero JI c₀ := by
  rw [childOp, ctrl_compress]
  congr 1
  funext z
  rw [Matrix.mul_assoc, liftR_mul_withZero, withZero_conjTranspose_mul,
    show withZero JI c₀ = withZero (1 : Matrix I I ℂ) c₀ * JI by rw [withZero_mul, Matrix.one_mul],
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The child operator is a contraction when the child circuit is. -/
theorem norm_childOp_le {W : Γ → Matrix (I × Sc) (I × Sc) ℂ} (hW : ∀ z, ‖W z‖ ≤ 1) (c₀ : Sc) :
    ‖(childOp W c₀ : Matrix (Γ × (I × Sp)) (Γ × (I × Sp)) ℂ)‖ ≤ 1 := by
  refine norm_ctrl_le zero_le_one fun z => (norm_liftR_le _).trans ?_
  have hι : ‖withZero (1 : Matrix I I ℂ) c₀‖ ≤ 1 :=
    norm_le_one_of_isometry (withZero_isometry (by rw [conjTranspose_one, Matrix.one_mul]) c₀)
  have hιH : ‖(withZero (1 : Matrix I I ℂ) c₀)ᴴ‖ ≤ 1 := by rwa [norm_conjTranspose']
  exact norm_mul_le_of_norm_le_one_right (norm_mul_le_of_norm_le_one hιH (hW z)) hι

theorem ctrl_withZero_isometry {JI : Matrix I X ℂ} (hJI : JIᴴ * JI = 1) (p₀ : Sp) :
    (ctrl fun _ : Γ => withZero JI p₀)ᴴ * ctrl (fun _ : Γ => withZero JI p₀) = 1 := by
  rw [ctrl_conjTranspose, ctrl_mul_ctrl]
  simp only [withZero_isometry hJI p₀]
  exact ctrl_one

end Port

/-- **`stage_bound` with the child port identity**: the child is a single circuit
`W_{j+1}` controlled by `z` with private zero scratch, and the local child estimate is stated for its
own compressed block `A_z = (J_I ⊗ |c₀⟩)† W_z (J_I ⊗ |c₀⟩)`. -/
theorem stage_bound_child {κ : Type*} [Fintype κ] [DecidableEq κ] {s M L P : ℕ} [NeZero M]
    {V : Matrix (κ ⊕ Fin s) (κ ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (κ ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) (hL1 : 1 ≤ L) (hLM : 2 * L < M)
    {I Sc Sp : Type*} [Fintype I] [Fintype Sc] [Fintype Sp] [DecidableEq I] [DecidableEq Sc]
    [DecidableEq Sp] {JI : Matrix I κ ℂ} (hJI : JIᴴ * JI = 1) (c₀ : Sc) (p₀ : Sp)
    {ιD : Matrix (Grid M L × (I × Sp)) (κ ⊕ Fin s) ℂ} (hιD : ιDᴴ * ιD = 1)
    {Uin Uout : Matrix (Grid M L × (I × Sp)) (Grid M L × (I × Sp)) ℂ}
    (hUin : Uin ∈ unitaryGroup _ ℂ) (hUout : Uout ∈ unitaryGroup _ ℂ)
    {W : Grid M L → Matrix (I × Sc) (I × Sc) ℂ} (hW : ∀ z, ‖W z‖ ≤ 1) {η α' : ℝ} (hα' : 0 ≤ α')
    (hin : ‖(2 : ℂ) • ((ctrl fun _ : Grid M L => withZero JI p₀)ᴴ * Uin * ιD) -
      gridInFieldMap P V L‖ ≤ η)
    (hout : ‖(2 : ℂ) • ((ctrl fun _ : Grid M L => withZero JI p₀)ᴴ * Uout * ιD) -
      gridOutFieldMap P V L‖ ≤ η)
    (hz : ∀ z, ‖(withZero JI c₀)ᴴ * W z * withZero JI c₀ - feedback V (gridPhase P z)‖ ≤ α') :
    ‖ιDᴴ * ((oaaRound Uout ιD (ctrl fun _ : Grid M L => withZero JI p₀))ᴴ * childOp W c₀ *
        oaaRound Uin ιD (ctrl fun _ : Grid M L => withZero JI p₀)) * ιD - V‖ ≤
      α' + 16 * ((1 / 2 : ℝ) ^ (2 * L) + η) :=
  stage_bound_coherent hV hD hL1 hLM hιD (ctrl_withZero_isometry hJI p₀) hUin hUout
    (norm_childOp_le hW c₀) hα' hin hout (child_port_identity W c₀ p₀ JI) hz

section Channel

variable {X₁ X₂ : Type*} [Fintype X₁] [Fintype X₂] [DecidableEq X₁] [DecidableEq X₂]

/-- "the diamond distance between the implemented and ideal isometric channels is at most
twice the isometry distance" (for contractions; the diamond norm itself, no factor `1/2`). -/
theorem isometric_channel_error {B₁ B₂ : Matrix X₂ X₁ ℂ} (h₁ : ‖B₁‖ ≤ 1) (h₂ : ‖B₂‖ ≤ 1) {α : ℝ}
    (hα : ‖B₁ - B₂‖ ≤ α) :
    Channels.DiamondNormLE (Channels.conjMap B₁ - Channels.conjMap B₂) (2 * α) :=
  Channels.diamondNormLE_conjMap_sub_conjMap_of_le B₁ B₂ (by rwa [Channels.norm_toOp])
    (by rwa [Channels.norm_toOp]) (by rwa [Channels.norm_toOp])

/-- Global cleaning: a clean isometry within `2√2 α₀` of the ideal one, with
`α₀ ≤ e/8` (`final_accuracy_global`), gives diamond error at most `e` on data and all persistent
output work together (`4√2 α₀ ≤ e`, `global_cleaning_error`). -/
theorem global_cleaning_channel {B₁ B₂ : Matrix X₂ X₁ ℂ} (h₁ : ‖B₁‖ ≤ 1) (h₂ : ‖B₂‖ ≤ 1)
    {α₀ e : ℝ} (he : 0 ≤ e) (hB : ‖B₁ - B₂‖ ≤ 2 * Real.sqrt 2 * α₀) (hα : α₀ ≤ e / 8) :
    Channels.DiamondNormLE (Channels.conjMap B₁ - Channels.conjMap B₂) e :=
  (isometric_channel_error h₁ h₂ hB).mono (global_cleaning_error he hα)

end Channel

end LinearQuerySynthesis
