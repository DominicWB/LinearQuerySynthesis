import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NormNum

/-! # The cyclic-permutation observable for positive trace moments

The nested product type below is just a convenient indexing of t-copy tensor
powers. The proof opens the single trace into a sum of closed index paths,
so the identity does not depend on an external swap-test theorem.
-/
namespace LinearQuerySynthesis.RandomSubcubic.TwirlTrace
open Matrix
open scoped Matrix Matrix.Norms.L2Operator Kronecker
variable {σ τ θ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  [Fintype θ] [DecidableEq θ]

def Slots (σ : Type) : ℕ → Type
  | 0 => Unit
  | g+1 => σ × Slots σ g

instance instFinSlots (g : ℕ) : Fintype (Slots σ g) :=
  match g with
  | 0 => inferInstanceAs (Fintype Unit)
  | g+1 => letI := instFinSlots g; inferInstanceAs (Fintype (σ × Slots σ g))

instance instDecSlots (g : ℕ) : DecidableEq (Slots σ g) :=
  match g with
  | 0 => inferInstanceAs (DecidableEq Unit)
  | g+1 => letI := instDecSlots g; inferInstanceAs (DecidableEq (σ × Slots σ g))

def tensor (A : Matrix σ τ ℂ) : (t : ℕ) → Matrix (Slots σ t) (Slots τ t) ℂ
  | 0 => fun _ _ => 1
  | g+1 => fun x y => A x.1 y.1 * tensor A g x.2 y.2

/-- Append the last slot to the right of a bituple. -/
def snocEquiv (σ : Type) : (g : ℕ) → (Slots σ g × σ) ≃ Slots σ (g+1)
  | 0 => Equiv.prodComm _ _
  | g+1 => (Equiv.prodAssoc σ (Slots σ g) σ).trans
      (Equiv.prodCongr (Equiv.refl σ) (snocEquiv σ g))

def rot (σ : Type) (g : ℕ) : Equiv.Perm (Slots σ (g+1)) :=
  (Equiv.prodComm σ (Slots σ g)).trans (snocEquiv σ g)

/-- A tensor entry is a path monomial from a to b when its second tuple
is the shifted first tuple, with b appended. Summing intermediate coordinates
gives exactly the corresponding matrix power entry. -/
theorem sum_paths (A : Matrix σ σ ℂ) (g : ℕ) (a b : σ) :
    (∑ x : Slots σ g, tensor A (g+1) (a,x) (snocEquiv σ g (x,b))) = (A^(g+1)) a b := by
  induction g generalizing a b with
  | zero =>
    change (∑ _ : Unit, A a b * 1) = (A^(0+1)) a b
    simp
  | succ g ih =>
    change (∑ yz : σ × Slots σ g, A a yz.1 *
        tensor A (g+1) (yz.1, yz.2) (snocEquiv σ g (yz.2,b))) = _
    rw [Fintype.sum_prod_type, pow_succ', Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only
    rw [← Finset.mul_sum, ih]

/-- Matrix of the cyclic permutation, with its columns indexed by the inputs. -/
def obs (g : ℕ) : Matrix (Slots σ (g+1)) (Slots σ (g+1)) ℂ :=
  fun y x => if y = rot σ g x then 1 else 0

theorem obs_isometry (g : ℕ) : (obs (σ := σ) g)ᴴ * obs g = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, obs, Matrix.one_apply,
    apply_ite]
  split <;> grind

/-- Applying the cyclic permutation to a tensor power and taking the trace
gives Tr(A^t), with t=g+1. -/
theorem trace_cyclic_tensor (A : Matrix σ σ ℂ) (g : ℕ) :
    (tensor A (g+1) * obs g).trace = (A^(g+1)).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, obs, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  change (∑ x : σ × Slots σ g, tensor A (g+1) x ((rot σ g) x)) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  exact sum_paths A g x x

omit [Fintype σ] [DecidableEq σ] [DecidableEq τ] [Fintype θ] [DecidableEq θ] in
theorem tensor_mul (A : Matrix σ τ ℂ) (B : Matrix τ θ ℂ) (t : ℕ) :
    tensor (A*B) t = tensor A t * tensor B t := by
  induction t with
  | zero => ext i j; change (1:ℂ) = ∑ _ : Unit, 1*1; simp
  | succ t ih =>
    change (A*B) ⊗ₖ tensor (A*B) t = (A ⊗ₖ tensor A t) * (B ⊗ₖ tensor B t)
    rw [ih, Matrix.mul_kronecker_mul]

omit [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] in
theorem tensor_star (A : Matrix σ τ ℂ) (t : ℕ) :
    tensor Aᴴ t = (tensor A t)ᴴ := by
  induction t with
  | zero => ext i j; change (1:ℂ) = star (1:ℂ); simp
  | succ t ih =>
    change Aᴴ ⊗ₖ tensor Aᴴ t = (A ⊗ₖ tensor A t)ᴴ
    rw [ih, Matrix.conjTranspose_kronecker]

omit [Fintype σ] in
theorem tensor_one (t : ℕ) :
    tensor (1 : Matrix σ σ ℂ) t = 1 := by
  induction t with
  | zero => ext x y; cases x; cases y; rfl
  | succ t ih =>
    change (1 : Matrix σ σ ℂ) ⊗ₖ tensor 1 t = (1 : Matrix (σ × Slots σ t) _ _)
    rw [ih, Matrix.one_kronecker_one]
    rfl

omit [DecidableEq σ] in
theorem trace_tensor (A : Matrix σ σ ℂ) (t : ℕ) : (tensor A t).trace = A.trace^t := by
  induction t with
  | zero => change (∑ _ : Unit, (1:ℂ)) = A.trace^0; simp
  | succ t ih =>
    change (A ⊗ₖ tensor A t).trace = _
    rw [Matrix.trace_kronecker, ih, pow_succ']

omit [DecidableEq σ] in
private theorem norm_le_one_of_isometry (A : Matrix σ τ ℂ) (hA : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h1 := Matrix.l2_opNorm_conjTranspose_mul_self (1 : Matrix τ τ ℂ)
  rw [Matrix.conjTranspose_one, Matrix.one_mul] at h1
  have h1le : ‖(1 : Matrix τ τ ℂ)‖ ≤ 1 := by nlinarith
  have ha := Matrix.l2_opNorm_conjTranspose_mul_self A
  rw [hA] at ha
  nlinarith [norm_nonneg (1 : Matrix τ τ ℂ), norm_nonneg A]

/-- The actual full-space observable, including the coordinate projection P. -/
def test (P : Matrix σ τ ℂ) (g : ℕ) : Matrix (Slots τ (g+1)) (Slots τ (g+1)) ℂ :=
  (tensor P (g+1))ᴴ * obs g * tensor P (g+1)

theorem test_norm_le_one (P : Matrix σ τ ℂ) (hP : P*Pᴴ=1) (g : ℕ) : ‖test P g‖ ≤ 1 := by
  let L := tensor P (g+1)
  have hL : L*Lᴴ = 1 := by
    dsimp only [L]
    rw [← tensor_star, ← tensor_mul, hP, tensor_one]
  have ha : ‖Lᴴ‖ ≤ 1 := norm_le_one_of_isometry _ (by simpa only [Matrix.conjTranspose_conjTranspose] using hL)
  have hb : ‖L‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose L) ▸ ha
  have hc := norm_le_one_of_isometry _ (obs_isometry (σ := σ) g)
  change ‖Lᴴ * obs g * L‖ ≤ _
  calc
    _ ≤ ‖Lᴴ*obs g‖ * ‖L‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Lᴴ‖ * ‖obs (σ := σ) g‖) * ‖L‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

private theorem pow_split (A : Matrix σ τ ℂ) (B : Matrix τ σ ℂ) (g : ℕ) :
    (A*B)^(g+1) = A*(B*A)^g*B := by
  induction g with
  | zero => simp
  | succ g ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]

private theorem trace_pow_swap (A : Matrix σ τ ℂ) (B : Matrix τ σ ℂ) (g : ℕ) :
    ((A*B)^(g+1)).trace = ((B*A)^(g+1)).trace := by
  rw [pow_split, Matrix.trace_mul_comm _ B, ← Matrix.mul_assoc, ← pow_succ']

omit [DecidableEq τ] in
/-- Pointwise trace identity behind the finite-design comparison for D=P Q Y.
This is *exact*, applies even to nonunitary Q, and never discards its phase. -/
theorem twirl_witness (P : Matrix σ τ ℂ) (Q : Matrix τ τ ℂ) (Y : Matrix τ σ ℂ) (g : ℕ) :
    (((P*Q*Y)ᴴ*(P*Q*Y))^(g+1)).trace =
      (tensor (Q*(Y*Yᴴ)*Qᴴ) (g+1) * test P g).trace := by
  let A := Q*(Y*Yᴴ)*Qᴴ
  have h : (P*Q*Y)*(P*Q*Y)ᴴ = P*A*Pᴴ := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [trace_pow_swap, h, ← trace_cyclic_tensor, tensor_mul, tensor_mul, tensor_star]
  let L := tensor P (g+1)
  let X := tensor A (g+1)
  change (L * X * Lᴴ * obs g).trace = (X * (Lᴴ * obs g * L)).trace
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm L]
  simp only [Matrix.mul_assoc]

end LinearQuerySynthesis.RandomSubcubic.TwirlTrace
