/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.WordCircuit

/-!
# Elementary gates: `H`, `T`, `T†` and CNOT on qubit wires

The gate set of the manuscript: the Hadamard `H`, `T = diag(1, ω)`, `T† = diag(1, ω̄)`
(`ω = e^{iπ/4}`) and CNOT, on qubit wires `W`. A basis state is `St W = W → ZMod 2`.

* `matH`, `matT`, `matTdg`, `matX`: the one-qubit matrices on `ZMod 2` (`0` is `|0⟩`).
* `split i : St W ≃ Rest i × ZMod 2`: a basis state as the other wires and wire `i`;
  `ctrlW i F`: the one-qubit matrix `F r` on wire `i` when the other wires hold `r`; `onWire i g`
  the constant case. `ctrlW_mul`, `ctrlW_conjTranspose`, `ctrlW_mem_unitaryGroup`,
  `diagonal_eq_ctrlW` (a diagonal matrix is controlled-diagonal on any wire), `flipW` and
  `permMat_flipW` (flipping wire `i` by a bit of the other wires is controlled-`X`).
* `EG W`: the four elementary gates, `EG.mat` their matrices, `EG.adj` (`T ↔ T†`).
* `ECirc W`: a list of elementary gates, the first applied first; `ECirc.eval`, `eval_append`,
  `eval_mem_unitaryGroup`, `ECirc.adj` and `eval_adj` (the reversed circuit is the adjoint).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-- The basis states of the wires `W`: one bit per wire. -/
abbrev St (W : Type*) := W → ZMod 2

/-! ### One-qubit matrices -/

/-- `ω = e^{iπ/4}`. -/
noncomputable def ω : ℂ := Complex.exp (Real.pi / 4 * Complex.I)

theorem ω_pow_four : ω ^ 4 = -1 := by
  rw [ω, ← Complex.exp_nat_mul]
  rw [show ((4 : ℕ) : ℂ) * (↑Real.pi / 4 * Complex.I) = ↑Real.pi * Complex.I by push_cast; ring,
    Complex.exp_pi_mul_I]

theorem ω_pow_eight : ω ^ 8 = 1 := by
  rw [show 8 = 4 * 2 by norm_num, pow_mul, ω_pow_four]; norm_num

theorem ω_pow_mod (k : ℕ) : ω ^ k = ω ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8, pow_add, pow_mul, ω_pow_eight, one_pow, one_mul]

theorem star_ω : star ω = ω ^ 7 := by
  have h1 : star ω * ω = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ω,
      show (↑Real.pi / 4 * Complex.I) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    simp
  have h2 : ω ^ 7 * ω = 1 := by rw [← pow_succ, ω_pow_eight]
  have hω : ω ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hω (h1.trans h2.symm)

/-- The phase of `T` on the bit `a`: `ω^a`. -/
noncomputable def tph (a : ZMod 2) : ℂ := ω ^ a.val

/-- The Hadamard matrix. -/
noncomputable def matH : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (a * b)

/-- `T = diag(1, ω)`. -/
noncomputable def matT : Matrix (ZMod 2) (ZMod 2) ℂ := diagonal tph

/-- `T† = diag(1, ω̄)`. -/
noncomputable def matTdg : Matrix (ZMod 2) (ZMod 2) ℂ := diagonal fun a => star (tph a)

/-- The bit flip `X`. -/
def matX : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun a b => if a = b + 1 then 1 else 0

theorem sqrt_two_inv_sq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring

theorem matH_conjTranspose : matHᴴ = matH := by
  ext a b
  simp only [conjTranspose_apply, matH, Matrix.of_apply, star_mul', mul_comm b a]
  congr 1
  · simp [← Complex.ofReal_inv]
  · unfold sgn; split_ifs <;> simp

theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by revert a b; decide

theorem matH_mul_matH : matH * matH = 1 := by
  ext a b
  simp only [matH, mul_apply, Matrix.of_apply]
  have h : ∀ c : ZMod 2, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (a * c) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
      sgn (c * b)) = 1 / 2 * sgn ((a + b) * c) := by
    intro c
    rw [add_mul, sgn_add, mul_comm c b, ← sqrt_two_inv_sq]; ring
  rw [Finset.sum_congr rfl fun c _ => h c, ← Finset.mul_sum, sum_sgn_mul, one_apply]
  have hab := zmod2_add_eq_zero_iff a b
  by_cases e : a = b
  · rw [ite_eq_left (hab.2 e), ite_eq_left e]; norm_num
  · rw [ite_eq_right (fun h => e (hab.1 h)), ite_eq_right e]; norm_num

theorem matH_mem_unitaryGroup : matH ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, matH_conjTranspose, matH_mul_matH]

theorem star_tph_mul (a : ZMod 2) : star (tph a) * tph a = 1 := by
  rw [tph, star_pow, star_ω, ← pow_mul, ← pow_add, ω_pow_mod]
  have : (7 * a.val + a.val) % 8 = 0 := by
    have : (7 * a.val + a.val) = 8 * a.val := by ring
    omega
  rw [this, pow_zero]

theorem matTdg_eq : matTdg = matTᴴ := by
  ext a b
  simp [matTdg, matT, diagonal_apply, conjTranspose_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h, Ne.symm h]

theorem matT_mem_unitaryGroup : matT ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← matTdg_eq, matTdg, matT, diagonal_mul_diagonal]
  simp_rw [star_tph_mul]; exact diagonal_one

theorem matTdg_mem_unitaryGroup : matTdg ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [matTdg_eq, ← star_eq_conjTranspose]; exact Unitary.star_mem matT_mem_unitaryGroup

/-- `X` is the permutation matrix of `b ↦ b + 1`. -/
theorem matX_eq : matX = permMat (Equiv.addRight (1 : ZMod 2)) := by
  ext a b; rfl

/-! ### One wire and the others -/

variable {W : Type*} [DecidableEq W]

/-- The values of the wires other than `i`. -/
abbrev Rest (i : W) := {w : W // w ≠ i} → ZMod 2

/-- A basis state as the other wires and wire `i`. -/
def split (i : W) : St W ≃ Rest i × ZMod 2 :=
  (Equiv.piSplitAt i (fun _ => ZMod 2)).trans (Equiv.prodComm _ _)

@[simp] theorem split_apply_fst (i : W) (x : St W) : (split i x).1 = fun w => x w.1 := rfl

@[simp] theorem split_apply_snd (i : W) (x : St W) : (split i x).2 = x i := rfl

theorem split_symm_apply (i : W) (r : Rest i) (b : ZMod 2) (w : W) :
    (split i).symm (r, b) w = if h : w = i then b else r ⟨w, h⟩ := by
  simp only [split, Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk, Equiv.piSplitAt_symm_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

@[simp] theorem split_symm_apply_self (i : W) (r : Rest i) (b : ZMod 2) :
    (split i).symm (r, b) i = b := by
  rw [split_symm_apply, dite_eq_left rfl]

theorem split_symm_apply_ne {i w : W} (h : w ≠ i) (r : Rest i) (b : ZMod 2) :
    (split i).symm (r, b) w = r ⟨w, h⟩ := by
  rw [split_symm_apply, dite_eq_right h]

variable [Fintype W]

/-- **The one-qubit matrix `F r` on wire `i`**, chosen by the values `r` of the other wires. -/
noncomputable def ctrlW (i : W) (F : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (St W) (St W) ℂ :=
  (ctrl F).submatrix (split i) (split i)

/-- A one-qubit matrix on wire `i`. -/
noncomputable def onWire (i : W) (g : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix (St W) (St W) ℂ :=
  ctrlW i fun _ => g

theorem ctrlW_mul (i : W) (F G : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ) :
    ctrlW i F * ctrlW i G = ctrlW i fun r => F r * G r := by
  rw [ctrlW, ctrlW, Matrix.submatrix_mul_equiv, ctrl_mul_ctrl, ctrlW]

theorem ctrlW_one (i : W) : ctrlW i (fun _ => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  rw [ctrlW, ctrl_one, Matrix.submatrix_one_equiv]

theorem ctrlW_conjTranspose (i : W) (F : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (ctrlW i F)ᴴ = ctrlW i fun r => (F r)ᴴ := by
  rw [ctrlW, conjTranspose_submatrix, ctrl_conjTranspose, ctrlW]

theorem ctrlW_mem_unitaryGroup {i : W} {F : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ}
    (hF : ∀ r, F r ∈ unitaryGroup (ZMod 2) ℂ) : ctrlW i F ∈ unitaryGroup (St W) ℂ :=
  WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup hF) (split i)

theorem onWire_mul (i : W) (g h : Matrix (ZMod 2) (ZMod 2) ℂ) :
    onWire i g * onWire i h = onWire i (g * h) := ctrlW_mul i _ _

theorem onWire_one (i : W) : onWire i (1 : Matrix (ZMod 2) (ZMod 2) ℂ) = 1 := ctrlW_one i

theorem onWire_conjTranspose (i : W) (g : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire i g)ᴴ = onWire i gᴴ := ctrlW_conjTranspose i _

theorem onWire_mem_unitaryGroup {i : W} {g : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hg : g ∈ unitaryGroup (ZMod 2) ℂ) : onWire i g ∈ unitaryGroup (St W) ℂ :=
  ctrlW_mem_unitaryGroup fun _ => hg

/-- A diagonal matrix on a product is controlled-diagonal. -/
theorem diagonal_prod_eq_ctrl {Γ κ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ] [DecidableEq κ]
    (d : Γ × κ → ℂ) : diagonal d = ctrl fun r => diagonal fun b => d (r, b) := by
  ext ⟨r, b⟩ ⟨r', b'⟩
  simp only [diagonal_apply, ctrl_apply, Prod.ext_iff]
  by_cases h1 : r = r' <;> by_cases h2 : b = b' <;> simp [h1, h2]

/-- **A diagonal matrix is controlled-diagonal on any wire.** -/
theorem diagonal_eq_ctrlW (i : W) (d : St W → ℂ) :
    diagonal d = ctrlW i fun r => diagonal fun b => d ((split i).symm (r, b)) := by
  have h := Matrix.submatrix_diagonal_equiv (d ∘ (split i).symm) (split i)
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
  rw [← h, diagonal_prod_eq_ctrl, ctrlW]
  rfl

theorem onWire_diagonal (i : W) (d : ZMod 2 → ℂ) :
    onWire i (diagonal d) = diagonal fun x => d (x i) := by
  rw [diagonal_eq_ctrlW i]
  simp only [split_symm_apply_self]
  rfl

/-- The permutation matrix of a permutation conjugated by an equivalence. -/
theorem permMat_submatrix {S S' : Type*} [Fintype S] [DecidableEq S] [Fintype S'] [DecidableEq S']
    (e : S ≃ S') (σ : Equiv.Perm S') :
    (permMat σ).submatrix e e = permMat ((e.trans σ).trans e.symm) := by
  ext p q
  simp only [submatrix_apply, permMat, Matrix.of_apply]
  by_cases h : e p = σ (e q)
  · have h' : p = ((e.trans σ).trans e.symm) q := by simp [← h]
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ p = ((e.trans σ).trans e.symm) q := fun h' => h (by rw [h']; simp)
    rw [ite_eq_right h, ite_eq_right h']

/-- The shear `(r, b) ↦ (r, b + h r)` on `Rest i × ZMod 2`. -/
def shear {Γ : Type*} (h : Γ → ZMod 2) : Equiv.Perm (Γ × ZMod 2) where
  toFun p := (p.1, p.2 + h p.1)
  invFun p := (p.1, p.2 + h p.1)
  left_inv p := by
    obtain ⟨r, b⟩ := p
    simp only [Prod.mk.injEq, true_and]
    generalize h r = c; generalize b = b'
    revert b' c; decide
  right_inv p := by
    obtain ⟨r, b⟩ := p
    simp only [Prod.mk.injEq, true_and]
    generalize h r = c; generalize b = b'
    revert b' c; decide

theorem permMat_shear {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (h : Γ → ZMod 2) :
    permMat (shear h) = ctrl fun r => if h r = 0 then 1 else matX := by
  ext ⟨r, b⟩ ⟨r', b'⟩
  simp only [permMat, shear, Equiv.coe_fn_mk, Matrix.of_apply, ctrl_apply, Prod.mk.injEq]
  by_cases hr : r = r'
  · subst hr
    simp only [true_and, ite_true]
    by_cases hh : h r = 0
    · simp [hh, one_apply]
    · have : h r = 1 := by
        have := (ZMod.val_lt (h r)); revert hh; generalize h r = c; revert c; decide
      simp [this, matX]
  · simp [hr]

/-- **Flipping wire `i` by a bit `h` of the other wires.** -/
def flipW (i : W) (h : Rest i → ZMod 2) : Equiv.Perm (St W) :=
  ((split i).trans (shear h)).trans (split i).symm

theorem flipW_apply (i : W) (h : Rest i → ZMod 2) (x : St W) :
    flipW i h x = Function.update x i (x i + h fun w => x w.1) := by
  funext w
  simp only [flipW, Equiv.trans_apply, shear, Equiv.coe_fn_mk, split_symm_apply,
    Function.update_apply]
  by_cases hw : w = i
  · subst hw; simp
  · simp [hw]

theorem permMat_flipW (i : W) (h : Rest i → ZMod 2) :
    permMat (flipW i h) = ctrlW i fun r => if h r = 0 then 1 else matX := by
  rw [ctrlW, ← permMat_shear, permMat_submatrix]
  rfl

/-! ### The elementary gates -/

/-- **The elementary gates** of the manuscript. -/
inductive EG (W : Type*) where
  /-- The Hadamard gate on a wire. -/
  | H (i : W)
  /-- `T = diag(1, ω)` on a wire. -/
  | T (i : W)
  /-- `T† = diag(1, ω̄)` on a wire. -/
  | Tdg (i : W)
  /-- CNOT with control `c` and target `t` (the identity when `c = t`). -/
  | CNOT (c t : W)

/-- The CNOT permutation: flip `t` by `c` (the identity when `c = t`). -/
def cnotPerm (c t : W) : Equiv.Perm (St W) :=
  if h : c = t then 1 else flipW t fun r => r ⟨c, h⟩

theorem cnotPerm_apply {c t : W} (h : c ≠ t) (x : St W) :
    cnotPerm c t x = Function.update x t (x t + x c) := by
  rw [cnotPerm, dite_eq_right h, flipW_apply]

namespace EG

/-- The matrix of an elementary gate. -/
noncomputable def mat : EG W → Matrix (St W) (St W) ℂ
  | H i => onWire i matH
  | T i => onWire i matT
  | Tdg i => onWire i matTdg
  | CNOT c t => permMat (cnotPerm c t)

/-- The adjoint gate. -/
def adj : EG W → EG W
  | H i => H i
  | T i => Tdg i
  | Tdg i => T i
  | CNOT c t => CNOT c t

theorem mat_mem_unitaryGroup (g : EG W) : g.mat ∈ unitaryGroup (St W) ℂ := by
  cases g with
  | H i => exact onWire_mem_unitaryGroup matH_mem_unitaryGroup
  | T i => exact onWire_mem_unitaryGroup matT_mem_unitaryGroup
  | Tdg i => exact onWire_mem_unitaryGroup matTdg_mem_unitaryGroup
  | CNOT c t => exact permMat_mem_unitaryGroup _

theorem cnotPerm_mul_self (c t : W) : cnotPerm c t * cnotPerm c t = 1 := by
  ext x w
  by_cases h : c = t
  · simp [cnotPerm, h]
  · simp only [Equiv.Perm.mul_apply, cnotPerm_apply h, Equiv.Perm.one_apply, Function.update_idem,
      Function.update_self, Function.update_of_ne h, zmod2_add_add_self, Function.update_eq_self]

theorem cnotPerm_inv (c t : W) : (cnotPerm c t)⁻¹ = cnotPerm c t :=
  inv_eq_of_mul_eq_one_right (cnotPerm_mul_self c t)

theorem mat_adj (g : EG W) : g.adj.mat = g.matᴴ := by
  cases g with
  | H i => simp only [adj, mat, onWire_conjTranspose, matH_conjTranspose]
  | T i => simp only [adj, mat, onWire_conjTranspose, matTdg_eq]
  | Tdg i =>
    simp only [adj, mat, onWire_conjTranspose, matTdg_eq, conjTranspose_conjTranspose]
  | CNOT c t => simp only [adj, mat, permMat_conjTranspose, cnotPerm_inv]

end EG

/-! ### Circuits -/

/-- **An elementary circuit**: a list of elementary gates, the first applied first. -/
abbrev ECirc (W : Type*) := List (EG W)

namespace ECirc

/-- The matrix of a circuit: `eval (g₁ :: g₂ :: …) = … * mat g₂ * mat g₁`. -/
noncomputable def eval : ECirc W → Matrix (St W) (St W) ℂ
  | [] => 1
  | g :: c => eval c * g.mat

@[simp] theorem eval_nil : eval ([] : ECirc W) = 1 := rfl

@[simp] theorem eval_cons (g : EG W) (c : ECirc W) : eval (g :: c) = eval c * g.mat := rfl

theorem eval_append (c₁ c₂ : ECirc W) : eval (c₁ ++ c₂) = eval c₂ * eval c₁ := by
  induction c₁ with
  | nil => simp
  | cons g c ih => simp [ih, Matrix.mul_assoc]

theorem eval_singleton (g : EG W) : eval [g] = g.mat := by simp

theorem eval_mem_unitaryGroup (c : ECirc W) : eval c ∈ unitaryGroup (St W) ℂ := by
  induction c with
  | nil => exact Submonoid.one_mem _
  | cons g c ih => exact Submonoid.mul_mem _ ih g.mat_mem_unitaryGroup

/-- The adjoint circuit: the adjoint gates in reverse order. -/
def adj (c : ECirc W) : ECirc W := (c.map EG.adj).reverse

theorem eval_adj (c : ECirc W) : eval (adj c) = (eval c)ᴴ := by
  induction c with
  | nil => simp [adj]
  | cons g c ih =>
    simp only [adj, List.map_cons, List.reverse_cons] at ih ⊢
    rw [eval_append, ih, eval_singleton, EG.mat_adj, eval_cons, conjTranspose_mul]

theorem length_adj (c : ECirc W) : (adj c).length = c.length := by simp [adj]

/-- `n` copies of a circuit. -/
def rep (c : ECirc W) : ℕ → ECirc W
  | 0 => []
  | n + 1 => c ++ rep c n

theorem eval_rep (c : ECirc W) : ∀ n, eval (rep c n) = eval c ^ n
  | 0 => by simp [rep]
  | n + 1 => by rw [rep, eval_append, eval_rep c n, pow_succ]

theorem length_rep (c : ECirc W) : ∀ n, (rep c n).length = n * c.length
  | 0 => by simp [rep]
  | n + 1 => by rw [rep, List.length_append, length_rep c n]; ring

end ECirc

end Elem

end LinearQuerySynthesis
