import LinearQuerySynthesis.Assembly

/-! # Undoing the accepted basis on a coherent history
Gate lists below are in chronological order. The active block uses the
matrix of the actual gate, including its scalar; the complementary
block is the identity. The row permutation is applied after this word.
No basis is chosen a second time when undoing the mixer. -/

open scoped Matrix Matrix.Norms.L2Operator
namespace LinearQuerySynthesis.RandomSubcubic.UndoBasis
open Matrix

variable {α A B H : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype H] [DecidableEq H]

/-- First list entry acts first on the state. -/
def eval (gate : α → Matrix A A ℂ) : List α → Matrix A A ℂ
  | [] => 1
  | i :: tail => eval gate tail * gate i

theorem eval_append (gate : α → Matrix A A ℂ) (u v : List α) :
    eval gate (u ++ v) = eval gate v * eval gate u := by
  induction u with
  | nil => simp [eval]
  | cons i t ih => simp [eval, ih, Matrix.mul_assoc]

theorem eval_reverse_adjoint (gate : α → Matrix A A ℂ) (w : List α) :
    eval (fun i => (gate i)ᴴ) w.reverse = (eval gate w)ᴴ := by
  induction w with
  | nil => simp [eval]
  | cons i t ih => simp [List.reverse_cons, eval_append, eval, ih, Matrix.conjTranspose_mul]

theorem eval_unitary {gate : α → Matrix A A ℂ} (hg : ∀ i, gate i ∈ unitaryGroup A ℂ)
    (w : List α) : eval gate w ∈ unitaryGroup A ℂ := by
  induction w with
  | nil => exact (unitaryGroup A ℂ).one_mem
  | cons i t ih => exact (unitaryGroup A ℂ).mul_mem ih (hg i)

/-- Act only on A; this fixes the phase convention on A relative to B. -/
def active (Q : Matrix A A ℂ) : Matrix (A ⊕ B) (A ⊕ B) ℂ := fromBlocks Q 0 0 1

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem active_adjoint (Q : Matrix A A ℂ) :
    (active (B := B) Q)ᴴ = active (B := B) Qᴴ := by
  simp [active, fromBlocks_conjTranspose]

theorem active_unitary {Q : Matrix A A ℂ} (hQ : Q ∈ unitaryGroup A ℂ) :
    active (B := B) Q ∈ unitaryGroup (A ⊕ B) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, active_adjoint]
  have h : Q * Qᴴ = 1 := by simpa [star_eq_conjTranspose] using hQ.2
  simp [active, fromBlocks_multiply, h, fromBlocks_one]

omit [Fintype A] [DecidableEq A] [Fintype B] in
/-- A scalar on the active block cannot be dropped if there is a nonzero
active entry. In particular Q and cQ remain distinguishable even though
both act by the identity on the complement. -/
theorem active_scalar_ne_of_entry (Q : Matrix A A ℂ) (c : ℂ) (hc : c ≠ 1)
    {i j : A} (hij : Q i j ≠ 0) :
    active (B := B) (c • Q) ≠ active (B := B) Q := by
  intro heq
  have h := congrArg (fun (M : Matrix (A ⊕ B) (A ⊕ B) ℂ) => M (.inl i) (.inl j)) heq
  change c * Q i j = Q i j at h
  exact hc ((mul_eq_right₀ hij).mp h)

omit [Fintype A] [DecidableEq A] [Fintype B] in
/-- If the complementary sector is populated, a change of scalar on the
active sector cannot even be absorbed into a *global* scalar. -/
theorem active_not_projectively_equal (Q : Matrix A A ℂ) (c : ℂ) (hc : c ≠ 1)
    (b : B) {i j : A} (hij : Q i j ≠ 0) (z : ℂ) :
    active (B := B) (c • Q) ≠ z • active (B := B) Q := by
  intro heq
  have hb := congrArg (fun (M : Matrix (A ⊕ B) (A ⊕ B) ℂ) => M (.inr b) (.inr b)) heq
  have hz : z = 1 := by simpa [active] using hb.symm
  subst z
  exact active_scalar_ne_of_entry Q c hc hij (by simpa using heq)

/-- The public permutation is represented by its matrix P. The same
identity also allows any public unitary. -/
def mixer (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ) (w : List α) :=
  P * active (B := B) (eval gate w)

/-- The physical recovery order: undo the permutation, then run the
adjoints of the actual word in reverse chronological order. -/
def undo (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ) (w : List α) :=
  active (B := B) (eval (fun i => (gate i)ᴴ) w.reverse) * Pᴴ

theorem undo_eq_adjoint (P : Matrix (A ⊕ B) (A ⊕ B) ℂ) (gate : α → Matrix A A ℂ)
    (w : List α) : undo P gate w = (mixer P gate w)ᴴ := by
  simp [undo, mixer, Matrix.conjTranspose_mul, active_adjoint, eval_reverse_adjoint]

theorem mixer_unitary {P : Matrix (A ⊕ B) (A ⊕ B) ℂ} {gate : α → Matrix A A ℂ}
    (hP : P ∈ unitaryGroup (A ⊕ B) ℂ) (hg : ∀ i, gate i ∈ unitaryGroup A ℂ)
    (w : List α) : mixer P gate w ∈ unitaryGroup (A ⊕ B) ℂ :=
  (unitaryGroup _ ℂ).mul_mem hP (active_unitary (eval_unitary hg w))

/-- This equality tests the inverse on an arbitrary state, not just on
states diagonal in the history register. -/
theorem coherent_undo_eq_adjoint (P : Matrix (A ⊕ B) (A ⊕ B) ℂ)
    (gate : α → Matrix A A ℂ) (selected : H → List α) :
    ctrl (fun h => undo P gate (selected h)) =
      (ctrl (fun h => mixer P gate (selected h)))ᴴ := by
  rw [ctrl_conjTranspose]
  exact congrArg ctrl (funext fun h => undo_eq_adjoint P gate (selected h))

/-- The recovered block has exactly the old error even if X contains
off-diagonal history blocks; the input space K is arbitrary. -/
theorem coherent_error_eq {K : Type*} [Fintype K] [DecidableEq K]
    {P : Matrix (A ⊕ B) (A ⊕ B) ℂ} (hP : P ∈ unitaryGroup _ ℂ)
    {gate : α → Matrix A A ℂ} (hg : ∀ i, gate i ∈ unitaryGroup A ℂ)
    (selected : H → List α) (X V : Matrix (H × (A ⊕ B)) K ℂ) :
    ‖ctrl (fun h => undo P gate (selected h)) * X - V‖ =
      ‖X - ctrl (fun h => mixer P gate (selected h)) * V‖ := by
  let R := ctrl (fun h => mixer P gate (selected h))
  have hR : R ∈ unitaryGroup _ ℂ :=
    ctrl_mem_unitaryGroup fun h => mixer_unitary hP hg (selected h)
  have hleft : R * Rᴴ = 1 := by simpa [star_eq_conjTranspose] using hR.2
  rw [coherent_undo_eq_adjoint]
  change ‖Rᴴ * X - V‖ = ‖X - R * V‖
  rw [← norm_unitary_mul hR (Rᴴ * X - V), Matrix.mul_sub, ← Matrix.mul_assoc, hleft,
    Matrix.one_mul]

/-- Per-history screen/assembly guarantees transfer uniformly to the
coherently controlled unmixing with no number-of-histories multiplier. -/
theorem coherent_error_le {P : Matrix (A ⊕ B) (A ⊕ B) ℂ}
    (hP : P ∈ unitaryGroup _ ℂ) {gate : α → Matrix A A ℂ}
    (hg : ∀ i, gate i ∈ unitaryGroup A ℂ) (selected : H → List α)
    (X V : H → Matrix (A ⊕ B) (A ⊕ B) ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hs : ∀ h, ‖X h - mixer P gate (selected h) * V h‖ ≤ η) :
    ‖ctrl (fun h => undo P gate (selected h)) * ctrl X - ctrl V‖ ≤ η := by
  rw [coherent_error_eq hP hg selected, ctrl_mul_ctrl, ← ctrl_sub]
  exact norm_ctrl_le hη hs

end LinearQuerySynthesis.RandomSubcubic.UndoBasis
