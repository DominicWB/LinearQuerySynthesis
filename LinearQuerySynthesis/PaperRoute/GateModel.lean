/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.IntervalLookup

/-!
# Gate and circuit semantics for preparing labelled columns

Defines the elementary gates and classically controlled circuit templates used to realise the column preparations. Their semantics, non-Clifford gate count, adjoints and wire compaction are proved for every well-formed circuit.
-/

open scoped Matrix

namespace LinearQuerySynthesis

namespace Gates

open Matrix

/-- The all-zero assignment of a register. -/
def zeros (ι : Type*) : ι → Bool := fun _ => false

/-! ### Gates -/

/-- The gates of the Appendix F cost model on wires `W` (one qubit per wire). `H`, `S`, `X` and
`CNOT` are Clifford; `T`, `T†` and the Toffoli gate `CCX` are the non-Clifford gates counted in
Theorem F.1 ("non-Clifford gate count"; Toffolis). A Toffoli gate is a
Clifford+T circuit with seven `T`/`T†` gates, so counting it as one changes counts by at most a
factor seven. -/
inductive Gate (W : Type*) where
  /-- Hadamard on a wire. -/
  | H (i : W)
  /-- Phase gate `diag(1, i)` on a wire. -/
  | S (i : W)
  /-- Bit flip on a wire. -/
  | X (i : W)
  /-- `T = diag(1, e^{iπ/4})` on a wire. -/
  | T (i : W)
  /-- `T† = diag(1, e^{-iπ/4})` on a wire. -/
  | Tdg (i : W)
  /-- CNOT with control `c` and target `t`. -/
  | CNOT (c t : W)
  /-- Toffoli gate with controls `c₁, c₂` and target `t`. -/
  | CCX (c₁ c₂ t : W)

namespace Gate

variable {W W' W'' : Type*}

/-- A gate is well formed when its wires are distinct (then its matrix is unitary,
`Gate.mat_mem_unitaryGroup`). -/
def WF : Gate W → Prop
  | CNOT c t => c ≠ t
  | CCX c₁ c₂ t => c₁ ≠ c₂ ∧ c₁ ≠ t ∧ c₂ ≠ t
  | _ => True

/-- One for the non-Clifford gates `T`, `T†` and Toffoli, zero for `H`, `S`, `X` and CNOT. -/
def nonClifford : Gate W → ℕ
  | T _ => 1
  | Tdg _ => 1
  | CCX _ _ _ => 1
  | _ => 0

/-- The Hadamard matrix on one qubit (`false` is `|0⟩`). -/
noncomputable def matH : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a && b then -1 else 1)

/-- The phase gate `diag(1, i)`. -/
noncomputable def matS : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun a => if a then Complex.I else 1

/-- The bit flip. -/
def matX : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then 0 else 1

/-- `T = diag(1, e^{iπ/4})`. -/
noncomputable def matT : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun a => if a then Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) else 1

/-- `T† = diag(1, e^{-iπ/4})`. -/
noncomputable def matTdg : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun a => if a then Complex.exp (-(((Real.pi / 4 : ℝ) : ℂ) * Complex.I)) else 1

/-- Relabel the wires of a gate along `f`. -/
def map (f : W → W') : Gate W → Gate W'
  | H i => H (f i)
  | S i => S (f i)
  | X i => X (f i)
  | T i => T (f i)
  | Tdg i => Tdg (f i)
  | CNOT c t => CNOT (f c) (f t)
  | CCX c₁ c₂ t => CCX (f c₁) (f c₂) (f t)

/-- The adjoint of a gate as a gate list over the same alphabet: `H`, `X`, CNOT and Toffoli are
self-inverse, `T† ↔ T`, and `S† = S³`. -/
def adj : Gate W → List (Gate W)
  | H i => [H i]
  | S i => [S i, S i, S i]
  | X i => [X i]
  | T i => [Tdg i]
  | Tdg i => [T i]
  | CNOT c t => [CNOT c t]
  | CCX c₁ c₂ t => [CCX c₁ c₂ t]

/-- The wires a gate acts on. -/
def wires [DecidableEq W] : Gate W → Finset W
  | H i => {i}
  | S i => {i}
  | X i => {i}
  | T i => {i}
  | Tdg i => {i}
  | CNOT c t => {c, t}
  | CCX c₁ c₂ t => {c₁, c₂, t}

variable [Fintype W] [DecidableEq W]

/-- A one-qubit matrix `g` acting on wire `i` and as the identity on the other wires. -/
noncomputable def onWire (i : W) (g : Matrix Bool Bool ℂ) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if ∀ w, w ≠ i → x w = y w then g (x i) (y i) else 0

/-- The matrix of a map of basis states, `|y⟩ ↦ |f y⟩`. -/
def basisMap (f : (W → Bool) → (W → Bool)) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if x = f y then 1 else 0

/-- CNOT on basis states: the target is XORed with the control. -/
def cnotFun (c t : W) (y : W → Bool) : W → Bool :=
  Function.update y t (xor (y t) (y c))

/-- Toffoli on basis states: the target is XORed with the AND of the controls. -/
def ccxFun (c₁ c₂ t : W) (y : W → Bool) : W → Bool :=
  Function.update y t (xor (y t) (y c₁ && y c₂))

/-- The matrix of a gate on the whole register `W → Bool`. -/
noncomputable def mat : Gate W → Matrix (W → Bool) (W → Bool) ℂ
  | H i => onWire i matH
  | S i => onWire i matS
  | X i => onWire i matX
  | T i => onWire i matT
  | Tdg i => onWire i matTdg
  | CNOT c t => basisMap (cnotFun c t)
  | CCX c₁ c₂ t => basisMap (ccxFun c₁ c₂ t)

/-- A one-qubit matrix on wire `i` controlled by the other wires: `G y` acts on wire `i` when
the other wires hold the values of `y` (the split rotations of Appendix F.2 are of this form;
`onWire i g` is the constant case). -/
noncomputable def ctrlOnWire (i : W) (G : (W → Bool) → Matrix Bool Bool ℂ) :
    Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun x y => if ∀ w, w ≠ i → x w = y w then G y (x i) (y i) else 0

/-- `G` depends only on the wires other than `i`. -/
def OffWire (i : W) (G : (W → Bool) → Matrix Bool Bool ℂ) : Prop :=
  ∀ y b, G (Function.update y i b) = G y

end Gate

/-! ### Circuits -/

/-- A circuit: a list of gates, the first applied first. -/
abbrev Circ (W : Type*) := List (Gate W)

namespace Circ

variable {W W' : Type*}

/-- Every gate of the circuit is well formed. -/
def WF (c : Circ W) : Prop := ∀ g ∈ c, g.WF

/-- The non-Clifford count: the number of `T`, `T†` and Toffoli gates. -/
def nonClifford (c : Circ W) : ℕ := (c.map Gate.nonClifford).sum

/-- The matrix of a circuit: `eval (g₁ :: g₂ :: …) = … * mat g₂ * mat g₁`. -/
noncomputable def eval [Fintype W] [DecidableEq W] : Circ W → Matrix (W → Bool) (W → Bool) ℂ
  | [] => 1
  | g :: c => eval c * g.mat

/-- The adjoint circuit: the gates in reverse order, each replaced by its adjoint list. -/
def adjoint (c : Circ W) : Circ W := c.reverse.flatMap Gate.adj

/-- The circuit with its wires relabelled along `f`. -/
def relabel (f : W → W') (c : Circ W) : Circ W' := c.map (Gate.map f)

/-- The wires the circuit acts on. -/
def support [DecidableEq W] : Circ W → Finset W
  | [] => ∅
  | g :: c => g.wires ∪ support c

end Circ

/-! ### Templates reading a classical memory -/

/-- A gate of a template with classical memory `M`: a plain gate, or a gate applied exactly when
the memory bit at address `a` is one ("For every stored bit equal to one, apply a
CNOT"). -/
inductive MGate (W M : Type*) where
  /-- A gate applied unconditionally. -/
  | gate (g : Gate W)
  /-- A gate applied when the memory bit `a` is one. -/
  | ctl (a : M) (g : Gate W)

namespace MGate

variable {W M : Type*}

/-- The gates applied for the memory contents `mem`. -/
def inst (mem : M → Bool) : MGate W M → Circ W
  | gate g => [g]
  | ctl a g => if mem a then [g] else []

/-- Well formed: distinct wires, and memory-controlled gates are Clifford, so that the
non-Clifford count of a template does not depend on the memory. -/
def WF : MGate W M → Prop
  | gate g => g.WF
  | ctl _ g => g.WF ∧ g.nonClifford = 0

/-- The non-Clifford count of the underlying gate. -/
def nonClifford : MGate W M → ℕ
  | gate g => g.nonClifford
  | ctl _ g => g.nonClifford

/-- The adjoint of a template gate: the adjoint list of the gate, with the same memory control. -/
def adj : MGate W M → List (MGate W M)
  | gate g => g.adj.map gate
  | ctl a g => g.adj.map (ctl a)

end MGate

/-- A circuit template reading a classical memory with addresses `M`. -/
abbrev MCirc (W M : Type*) := List (MGate W M)

namespace MCirc

variable {W M : Type*}

/-- The circuit run for the memory contents `mem`. -/
def inst (T : MCirc W M) (mem : M → Bool) : Circ W := T.flatMap (MGate.inst mem)

/-- Every gate of the template is well formed. -/
def WF (T : MCirc W M) : Prop := ∀ g ∈ T, g.WF

/-- The non-Clifford count of the template (that of every instance, by `MCirc.nonClifford_inst`). -/
def nonClifford (T : MCirc W M) : ℕ := (T.map MGate.nonClifford).sum

/-- The adjoint template: the gates in reverse order, each replaced by its adjoint list. -/
def adjoint (T : MCirc W M) : MCirc W M := T.reverse.flatMap MGate.adj

end MCirc

/-! ### Unitarity -/

section Unitary

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A diagonal matrix with unit-modulus entries is unitary. -/
theorem diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → ℂ}
    (hv : ∀ i, v i * star (v i) = 1) : diagonal v ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
  have : (fun i => v i * (star v) i) = fun _ => (1 : ℂ) := funext hv
  rw [this, diagonal_one]

namespace Gate

theorem matH_mul_conjTranspose : matH * matHᴴ = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext a b
  cases a <;> cases b <;>
    simp [matH, Matrix.mul_apply, conjTranspose_apply, hs] <;>
    linear_combination 2 * h2

theorem matH_conjTranspose : matHᴴ = matH := by
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext a b
  cases a <;> cases b <;> simp [matH, conjTranspose_apply, hs]

theorem matX_conjTranspose : matXᴴ = matX := by
  ext a b; cases a <;> cases b <;> simp [matX, conjTranspose_apply]

theorem matX_mul_conjTranspose : matX * matXᴴ = 1 := by
  rw [matX_conjTranspose]
  ext a b; cases a <;> cases b <;> simp [matX, Matrix.mul_apply]

theorem matS_mem_unitaryGroup : matS ∈ unitaryGroup Bool ℂ :=
  diagonal_mem_unitaryGroup fun a => by cases a <;> simp

theorem star_exp_ofReal_mul_I (θ : ℝ) :
    star (Complex.exp ((θ : ℂ) * Complex.I)) = Complex.exp (-((θ : ℂ) * Complex.I)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg]

theorem exp_ofReal_mul_I_mul_star (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [star_exp_ofReal_mul_I, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem matT_conjTranspose : matTᴴ = matTdg := by
  rw [matT, matTdg, diagonal_conjTranspose]
  congr 1
  funext a
  cases a
  · simp
  · simp only [Pi.star_apply, ite_true]
    exact star_exp_ofReal_mul_I _

theorem matTdg_conjTranspose : matTdgᴴ = matT := by
  rw [← matT_conjTranspose, conjTranspose_conjTranspose]

theorem matT_mem_unitaryGroup : matT ∈ unitaryGroup Bool ℂ :=
  diagonal_mem_unitaryGroup fun a => by
    cases a
    · simp
    · simpa using exp_ofReal_mul_I_mul_star (Real.pi / 4)

theorem matTdg_mem_unitaryGroup : matTdg ∈ unitaryGroup Bool ℂ := by
  rw [← matT_conjTranspose, ← star_eq_conjTranspose]; exact Unitary.star_mem matT_mem_unitaryGroup

theorem matS_cube : matS * matS * matS = matSᴴ := by
  rw [matS, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext a
  cases a
  · simp
  · simp only [ite_true, Pi.star_apply, Complex.star_def, Complex.conj_I]
    rw [show Complex.I * Complex.I = -1 from Complex.I_mul_I]; ring

omit [Fintype W] [DecidableEq W] in
/-- The off-wire condition is symmetric. -/
theorem agree_symm {i : W} {x y : W → Bool} (h : ∀ w, w ≠ i → x w = y w) :
    ∀ w, w ≠ i → y w = x w := fun w hw => (h w hw).symm

omit [Fintype W] in
theorem eq_update_of_agree {i : W} {x y : W → Bool} (h : ∀ w, w ≠ i → x w = y w) :
    x = Function.update y i (x i) := by
  funext w
  by_cases hw : w = i
  · subst hw; simp
  · rw [Function.update_of_ne hw]; exact h w hw

theorem onWire_eq_ctrlOnWire (i : W) (g : Matrix Bool Bool ℂ) :
    onWire i g = ctrlOnWire i fun _ => g := rfl

omit [Fintype W] in
theorem offWire_const (i : W) (g : Matrix Bool Bool ℂ) : OffWire i fun _ : W → Bool => g :=
  fun _ _ => rfl

theorem ctrlOnWire_mul {i : W} {G G' : (W → Bool) → Matrix Bool Bool ℂ} (hG : OffWire i G) :
    ctrlOnWire i G * ctrlOnWire i G' = ctrlOnWire i fun y => G y * G' y := by
  ext x y
  simp only [ctrlOnWire, Matrix.mul_apply, Matrix.of_apply]
  by_cases hxy : ∀ w, w ≠ i → x w = y w
  · rw [ite_eq_left hxy]
    have hne : Function.update y i false ≠ Function.update y i true := by
      intro h; simpa using congrFun h i
    rw [Fintype.sum_eq_add (Function.update y i false) (Function.update y i true) hne]
    · have h1 : ∀ b, ∀ w, w ≠ i → x w = Function.update y i b w := fun b w hw => by
        rw [Function.update_of_ne hw]; exact hxy w hw
      have h2 : ∀ b, ∀ w, w ≠ i → Function.update y i b w = y w := fun b w hw =>
        Function.update_of_ne hw _ _
      rw [ite_eq_left (h1 false), ite_eq_left (h2 false), ite_eq_left (h1 true), ite_eq_left (h2 true), hG, hG,
        Fintype.sum_bool]
      simp only [Function.update_self]
      ring
    · rintro z ⟨hz1, hz2⟩
      by_cases hzx : ∀ w, w ≠ i → x w = z w
      · by_cases hzy : ∀ w, w ≠ i → z w = y w
        · exfalso
          have := eq_update_of_agree hzy
          cases hzi : z i
          · exact hz1 (by rw [this, hzi])
          · exact hz2 (by rw [this, hzi])
        · simp [hzy]
      · simp [hzx]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzx : ∀ w, w ≠ i → x w = z w
    · by_cases hzy : ∀ w, w ≠ i → z w = y w
      · exact absurd (fun w hw => (hzx w hw).trans (hzy w hw)) hxy
      · simp [hzy]
    · simp [hzx]

theorem ctrlOnWire_conjTranspose {i : W} {G : (W → Bool) → Matrix Bool Bool ℂ}
    (hG : OffWire i G) : (ctrlOnWire i G)ᴴ = ctrlOnWire i fun y => (G y)ᴴ := by
  ext x y
  simp only [ctrlOnWire, conjTranspose_apply, Matrix.of_apply]
  by_cases hxy : ∀ w, w ≠ i → x w = y w
  · rw [ite_eq_left (agree_symm hxy), ite_eq_left hxy,
      (congrArg G (eq_update_of_agree hxy)).trans (hG _ _)]
  · have : ¬ ∀ w, w ≠ i → y w = x w := fun h => hxy (agree_symm h)
    rw [ite_eq_right this, ite_eq_right hxy, star_zero]

theorem ctrlOnWire_one (i : W) : ctrlOnWire i (fun _ => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [ctrlOnWire, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : ∀ w, w ≠ i → x w = y w
  · rw [ite_eq_left hxy]
    by_cases hi : x i = y i
    · rw [ite_eq_left hi, ite_eq_left]
      funext w; by_cases hw : w = i
      · subst hw; exact hi
      · exact hxy w hw
    · rw [ite_eq_right hi, ite_eq_right]; intro h; exact hi (congrFun h i)
  · rw [ite_eq_right hxy, ite_eq_right]; rintro rfl; exact hxy fun _ _ => rfl

/-- A controlled one-qubit unitary is unitary. -/
theorem ctrlOnWire_mem_unitaryGroup {i : W} {G : (W → Bool) → Matrix Bool Bool ℂ}
    (hG : OffWire i G) (hU : ∀ y, G y ∈ unitaryGroup Bool ℂ) :
    ctrlOnWire i G ∈ unitaryGroup (W → Bool) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, ctrlOnWire_conjTranspose hG,
    ctrlOnWire_mul hG]
  have : (fun y => G y * (G y)ᴴ) = fun _ => (1 : Matrix Bool Bool ℂ) := funext fun y => by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff.1 (hU y))
  rw [this, ctrlOnWire_one]

theorem onWire_mem_unitaryGroup {i : W} {g : Matrix Bool Bool ℂ} (hg : g ∈ unitaryGroup Bool ℂ) :
    onWire i g ∈ unitaryGroup (W → Bool) ℂ :=
  ctrlOnWire_mem_unitaryGroup (offWire_const i g) fun _ => hg

theorem onWire_mul (i : W) (g g' : Matrix Bool Bool ℂ) :
    onWire i g * onWire i g' = onWire i (g * g') :=
  ctrlOnWire_mul (offWire_const i g)

theorem onWire_conjTranspose (i : W) (g : Matrix Bool Bool ℂ) : (onWire i g)ᴴ = onWire i gᴴ :=
  ctrlOnWire_conjTranspose (offWire_const i g)

omit [DecidableEq W] in
/-- `basisMap` of an involution is self-adjoint. -/
theorem basisMap_conjTranspose {f : (W → Bool) → (W → Bool)} (hf : Function.Involutive f) :
    (basisMap f)ᴴ = basisMap f := by
  ext x y
  simp only [basisMap, conjTranspose_apply, Matrix.of_apply]
  have : (y = f x) ↔ (x = f y) := ⟨fun h => by rw [h, hf], fun h => by rw [h, hf]⟩
  by_cases h : x = f y
  · rw [ite_eq_left (this.2 h), ite_eq_left h, star_one]
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h, star_zero]

omit [DecidableEq W] in
/-- `basisMap` of an involution is a permutation matrix. -/
theorem basisMap_eq_permMat {f : (W → Bool) → (W → Bool)} (hf : Function.Involutive f) :
    basisMap f = permMat hf.toPerm := rfl

omit [Fintype W] in
theorem cnotFun_involutive {c t : W} (h : c ≠ t) : Function.Involutive (cnotFun c t) := by
  intro y
  funext w
  simp only [cnotFun, Function.update_apply]
  by_cases hw : w = t
  · subst hw; simp [h]
  · simp [hw]

omit [Fintype W] in
theorem ccxFun_involutive {c₁ c₂ t : W} (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    Function.Involutive (ccxFun c₁ c₂ t) := by
  intro y
  funext w
  simp only [ccxFun, Function.update_apply]
  by_cases hw : w = t
  · subst hw; simp [h₁, h₂]
  · simp [hw]

/-- A well-formed gate is unitary. -/
theorem mat_mem_unitaryGroup {g : Gate W} (hg : g.WF) : g.mat ∈ unitaryGroup (W → Bool) ℂ := by
  cases g with
  | H i => exact onWire_mem_unitaryGroup (mem_unitaryGroup_iff.2 (by
      rw [star_eq_conjTranspose]; exact matH_mul_conjTranspose))
  | S i => exact onWire_mem_unitaryGroup matS_mem_unitaryGroup
  | X i => exact onWire_mem_unitaryGroup (mem_unitaryGroup_iff.2 (by
      rw [star_eq_conjTranspose]; exact matX_mul_conjTranspose))
  | T i => exact onWire_mem_unitaryGroup matT_mem_unitaryGroup
  | Tdg i => exact onWire_mem_unitaryGroup matTdg_mem_unitaryGroup
  | CNOT c t =>
    rw [mat, basisMap_eq_permMat (cnotFun_involutive hg)]; exact permMat_mem_unitaryGroup _
  | CCX c₁ c₂ t =>
    rw [mat, basisMap_eq_permMat (ccxFun_involutive hg.2.1 hg.2.2)]
    exact permMat_mem_unitaryGroup _

/-- The adjoint list of a well-formed gate evaluates to the conjugate transpose. -/
theorem eval_adj {g : Gate W} (hg : g.WF) : Circ.eval g.adj = g.matᴴ := by
  cases g with
  | H i => simp [adj, Circ.eval, mat, onWire_conjTranspose, matH_conjTranspose]
  | S i =>
    simp only [adj, Circ.eval, mat, Matrix.one_mul, onWire_mul, onWire_conjTranspose, matS_cube]
  | X i => simp [adj, Circ.eval, mat, onWire_conjTranspose, matX_conjTranspose]
  | T i => simp [adj, Circ.eval, mat, onWire_conjTranspose, matT_conjTranspose]
  | Tdg i => simp [adj, Circ.eval, mat, onWire_conjTranspose, matTdg_conjTranspose]
  | CNOT c t => simp [adj, Circ.eval, mat, basisMap_conjTranspose (cnotFun_involutive hg)]
  | CCX c₁ c₂ t =>
    simp [adj, Circ.eval, mat, basisMap_conjTranspose (ccxFun_involutive hg.2.1 hg.2.2)]

end Gate

namespace Circ

theorem eval_append (c₁ c₂ : Circ W) : eval (c₁ ++ c₂) = eval c₂ * eval c₁ := by
  induction c₁ with
  | nil => simp [eval]
  | cons g c ih => simp [eval, ih, Matrix.mul_assoc]

/-- **A well-formed circuit is unitary.** -/
theorem eval_mem_unitaryGroup {c : Circ W} (hc : c.WF) : c.eval ∈ unitaryGroup (W → Bool) ℂ := by
  induction c with
  | nil => exact (unitaryGroup _ ℂ).one_mem
  | cons g c ih =>
    exact (unitaryGroup _ ℂ).mul_mem (ih fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'))
      (Gate.mat_mem_unitaryGroup (hc g List.mem_cons_self))

omit [Fintype W] [DecidableEq W] in
theorem nonClifford_append (c₁ c₂ : Circ W) :
    nonClifford (c₁ ++ c₂) = nonClifford c₁ + nonClifford c₂ := by
  simp [nonClifford]

omit [Fintype W] [DecidableEq W] in
theorem nonClifford_cons (g : Gate W) (c : Circ W) :
    nonClifford (g :: c) = g.nonClifford + nonClifford c := by
  simp [nonClifford]

omit [Fintype W] [DecidableEq W] in
theorem adjoint_cons (g : Gate W) (c : Circ W) : adjoint (g :: c) = adjoint c ++ g.adj := by
  simp [adjoint]

/-- **The adjoint circuit evaluates to the conjugate transpose.** -/
theorem eval_adjoint {c : Circ W} (hc : c.WF) : c.adjoint.eval = c.evalᴴ := by
  induction c with
  | nil => simp [adjoint, eval]
  | cons g c ih =>
    rw [adjoint_cons, eval_append, Gate.eval_adj (hc g List.mem_cons_self),
      ih fun g' hg' => hc g' (List.mem_cons_of_mem _ hg'), eval, conjTranspose_mul]

omit [Fintype W] [DecidableEq W] in
theorem nonClifford_adj (g : Gate W) : nonClifford g.adj = g.nonClifford := by
  cases g <;> rfl

omit [Fintype W] [DecidableEq W] in
/-- The adjoint has the same non-Clifford count. -/
theorem nonClifford_adjoint (c : Circ W) : c.adjoint.nonClifford = c.nonClifford := by
  induction c with
  | nil => rfl
  | cons g c ih => rw [adjoint_cons, nonClifford_append, ih, nonClifford_adj, nonClifford_cons,
      add_comm]

omit [Fintype W] [DecidableEq W] in
theorem WF_adj {g : Gate W} (hg : g.WF) : ∀ g' ∈ g.adj, g'.WF := by
  cases g <;> simp_all [Gate.adj, Gate.WF]

omit [Fintype W] [DecidableEq W] in
theorem WF_adjoint {c : Circ W} (hc : c.WF) : c.adjoint.WF := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  exact WF_adj (hc g (List.mem_reverse.1 hg)) g' hg'

end Circ

namespace MCirc

variable {M : Type*}

omit [Fintype W] [DecidableEq W] in
theorem inst_cons (g : MGate W M) (T : MCirc W M) (mem : M → Bool) :
    inst (g :: T) mem = g.inst mem ++ inst T mem := by
  simp [inst]

omit [Fintype W] [DecidableEq W] in
theorem WF_inst {T : MCirc W M} (hT : T.WF) (mem : M → Bool) : (T.inst mem).WF := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  have := hT g hg
  cases g with
  | gate g₀ => simp only [MGate.inst, List.mem_singleton] at hg'; subst hg'; exact this
  | ctl a g₀ =>
    simp only [MGate.inst] at hg'
    split_ifs at hg' with h
    · simp only [List.mem_singleton] at hg'; subst hg'; exact this.1
    · simp at hg'

omit [Fintype W] [DecidableEq W] in
/-- **Instance-count identity**: every memory instance of a well-formed template has the
template's non-Clifford count. -/
theorem nonClifford_inst {T : MCirc W M} (hT : T.WF) (mem : M → Bool) :
    (T.inst mem).nonClifford = T.nonClifford := by
  induction T with
  | nil => rfl
  | cons g T ih =>
    rw [inst_cons, Circ.nonClifford_append, ih fun g' hg' => hT g' (List.mem_cons_of_mem _ hg')]
    have hg := hT g List.mem_cons_self
    simp only [nonClifford, List.map_cons, List.sum_cons]
    congr 1
    cases g with
    | gate g₀ => simp [MGate.inst, MGate.nonClifford, Circ.nonClifford]
    | ctl a g₀ =>
      simp only [MGate.inst, MGate.nonClifford]
      rw [hg.2]
      split_ifs <;> simp [Circ.nonClifford, hg.2]

omit [Fintype W] [DecidableEq W] in
theorem adj_inst (g : MGate W M) (mem : M → Bool) :
    (g.adj).flatMap (MGate.inst mem) = (g.inst mem).adjoint := by
  cases g with
  | gate g₀ =>
    simp only [MGate.adj, MGate.inst, Circ.adjoint, List.reverse_singleton, List.flatMap_singleton,
      List.flatMap_map]
    simp
  | ctl a g₀ =>
    simp only [MGate.adj, MGate.inst, Circ.adjoint, List.flatMap_map]
    split_ifs <;> simp

omit [Fintype W] [DecidableEq W] in
/-- **Adjoint after memory instantiation**: the instance of the adjoint template is the adjoint
of the instance. -/
theorem inst_adjoint (T : MCirc W M) (mem : M → Bool) :
    T.adjoint.inst mem = (T.inst mem).adjoint := by
  induction T with
  | nil => rfl
  | cons g T ih =>
    simp only [adjoint, List.reverse_cons, List.flatMap_append, List.flatMap_singleton] at ih ⊢
    rw [inst, List.flatMap_append, ← inst, ih, adj_inst, inst_cons, Circ.adjoint, Circ.adjoint,
      Circ.adjoint, List.reverse_append, List.flatMap_append]

omit [Fintype W] [DecidableEq W] in
theorem WF_adjoint {T : MCirc W M} (hT : T.WF) : T.adjoint.WF := by
  intro g' hg'
  obtain ⟨g, hg, hg'⟩ := List.mem_flatMap.1 hg'
  have h := hT g (List.mem_reverse.1 hg)
  cases g with
  | gate g₀ =>
    obtain ⟨g₁, h₁, rfl⟩ := List.mem_map.1 hg'
    exact Circ.WF_adj h g₁ h₁
  | ctl a g₀ =>
    obtain ⟨g₁, h₁, rfl⟩ := List.mem_map.1 hg'
    refine ⟨Circ.WF_adj h.1 g₁ h₁, ?_⟩
    have h2 := h.2
    cases g₀ <;> simp_all [Gate.adj, Gate.nonClifford]

omit [Fintype W] [DecidableEq W] in
theorem nonClifford_adjoint (T : MCirc W M) : T.adjoint.nonClifford = T.nonClifford := by
  have key : ∀ g : MGate W M, ((g.adj).map MGate.nonClifford).sum = g.nonClifford := by
    intro g; cases g with
    | gate g₀ => cases g₀ <;> rfl
    | ctl a g₀ => cases g₀ <;> rfl
  induction T with
  | nil => rfl
  | cons g T ih =>
    simp only [nonClifford, adjoint, List.reverse_cons, List.flatMap_append,
      List.flatMap_singleton, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at ih ⊢
    rw [ih, key, add_comm]

/-- **The adjoint template evaluates to the conjugate transpose on every memory.** -/
theorem eval_inst_adjoint {T : MCirc W M} (hT : T.WF) (mem : M → Bool) :
    (T.adjoint.inst mem).eval = ((T.inst mem).eval)ᴴ := by
  rw [inst_adjoint]; exact Circ.eval_adjoint (WF_inst hT mem)

end MCirc

end Unitary

/-! ### Relabelling and compaction -/

section Relabel

variable {W W' W'' : Type*}

namespace Gate

theorem map_map (f : W → W') (f' : W' → W'') (g : Gate W) :
    (g.map f).map f' = g.map (f' ∘ f) := by
  cases g <;> rfl

theorem map_id' (g : Gate W) : g.map id = g := by
  cases g <;> rfl

theorem map_congr [DecidableEq W] {f f' : W → W'} {g : Gate W}
    (h : ∀ w ∈ g.wires, f w = f' w) : g.map f = g.map f' := by
  cases g <;> simp_all [map, wires]

theorem nonClifford_map (f : W → W') (g : Gate W) : (g.map f).nonClifford = g.nonClifford := by
  cases g <;> rfl

theorem WF_of_WF_map {f : W → W'} {g : Gate W} (h : (g.map f).WF) : g.WF := by
  cases g with
  | CNOT c t => intro e; exact h (by simp [e])
  | CCX c₁ c₂ t =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun e => h1 (by rw [e]), fun e => h2 (by rw [e]), fun e => h3 (by rw [e])⟩
  | _ => trivial

theorem card_wires_le [DecidableEq W] (g : Gate W) : g.wires.card ≤ 3 := by
  cases g <;> simp only [wires]
  all_goals first
    | exact Finset.card_le_three
    | exact Finset.card_le_two.trans (by norm_num)
    | simp

end Gate

namespace Circ

theorem wires_subset_support [DecidableEq W] {c : Circ W} {g : Gate W} (hg : g ∈ c) :
    g.wires ⊆ c.support := by
  induction c with
  | nil => simp at hg
  | cons g' c ih =>
    rcases List.mem_cons.1 hg with rfl | hg
    · exact Finset.subset_union_left
    · exact (ih hg).trans Finset.subset_union_right

/-- A circuit with `g` gates acts on at most `3g` wires. -/
theorem card_support_le [DecidableEq W] (c : Circ W) : c.support.card ≤ 3 * c.length := by
  induction c with
  | nil => simp [support]
  | cons g c ih =>
    simp only [support, List.length_cons]
    calc (g.wires ∪ support c).card ≤ g.wires.card + (support c).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 * c.length := add_le_add g.card_wires_le ih
      _ = 3 * (c.length + 1) := by ring

theorem length_relabel (f : W → W') (c : Circ W) : (c.relabel f).length = c.length :=
  List.length_map _

theorem nonClifford_relabel (f : W → W') (c : Circ W) :
    (c.relabel f).nonClifford = c.nonClifford := by
  simp only [nonClifford, relabel, List.map_map]
  congr 1
  exact List.map_congr_left fun g _ => Gate.nonClifford_map f g

theorem relabel_relabel (f : W → W') (f' : W' → W'') (c : Circ W) :
    (c.relabel f).relabel f' = c.relabel (f' ∘ f) := by
  simp only [relabel, List.map_map]
  exact List.map_congr_left fun g _ => Gate.map_map f f' g

end Circ

variable [Fintype W] [DecidableEq W] [Fintype W'] [DecidableEq W']

/-- The matrix `M` on the wires in the range of `f`, tensored with the identity on the other
wires: the matrix of a circuit relabelled along an injection `f` (`Circ.eval_relabel`). -/
noncomputable def liftMat (f : W → W') (M : Matrix (W → Bool) (W → Bool) ℂ) :
    Matrix (W' → Bool) (W' → Bool) ℂ :=
  Matrix.of fun x y => if ∀ w', (∀ w, f w ≠ w') → x w' = y w' then M (x ∘ f) (y ∘ f) else 0

omit [DecidableEq W] in
theorem liftMat_one (f : W → W') :
    liftMat f (1 : Matrix (W → Bool) (W → Bool) ℂ) = 1 := by
  ext x y
  simp only [liftMat, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right hxy]
    by_cases h : ∀ w', (∀ w, f w ≠ w') → x w' = y w'
    · rw [ite_eq_left h, ite_eq_right]
      intro hc; apply hxy; funext w'
      by_cases hr : ∃ w, f w = w'
      · obtain ⟨w, rfl⟩ := hr; exact congrFun hc w
      · push Not at hr; exact h w' hr
    · rw [ite_eq_right h]

theorem liftMat_mul {f : W → W'} (hf : Function.Injective f)
    (M N : Matrix (W → Bool) (W → Bool) ℂ) :
    liftMat f M * liftMat f N = liftMat f (M * N) := by
  ext x y
  simp only [liftMat, Matrix.mul_apply, Matrix.of_apply]
  by_cases hxy : ∀ w', (∀ w, f w ≠ w') → x w' = y w'
  · rw [ite_eq_left hxy]
    classical
    let ext : (W → Bool) → (W' → Bool) := fun u w' =>
      if h : ∃ w, f w = w' then u h.choose else y w'
    have hext_comp : ∀ u, ext u ∘ f = u := fun u => funext fun w => by
      have h : ∃ w₀, f w₀ = f w := ⟨w, rfl⟩
      simp only [ext, Function.comp_apply, dite_eq_left h, hf h.choose_spec]
    have hext_off : ∀ u w', (∀ w, f w ≠ w') → ext u w' = y w' := fun u w' hw => by
      have : ¬ ∃ w, f w = w' := fun ⟨w, e⟩ => hw w e
      simp only [ext, dite_eq_right this]
    have hext_inj : Function.Injective ext := fun u v h => by
      rw [← hext_comp u, ← hext_comp v, h]
    set F : (W' → Bool) → ℂ := fun z =>
      (if ∀ w', (∀ w, f w ≠ w') → x w' = z w' then M (x ∘ f) (z ∘ f) else 0) *
        (if ∀ w', (∀ w, f w ≠ w') → z w' = y w' then N (z ∘ f) (y ∘ f) else 0) with hF
    symm
    calc ∑ u, M (x ∘ f) u * N u (y ∘ f) = ∑ u, F (ext u) := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hF]
          dsimp only
          rw [ite_eq_left (fun w' hw => (hxy w' hw).trans (hext_off u w' hw).symm),
            ite_eq_left (fun w' hw => hext_off u w' hw), hext_comp]
      _ = ∑ z ∈ Finset.univ.image ext, F z :=
          (Finset.sum_image fun u _ v _ h => hext_inj h).symm
      _ = ∑ z, F z := by
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
          rw [hF]
          dsimp only
          by_cases hzy : ∀ w', (∀ w, f w ≠ w') → z w' = y w'
          · exfalso; apply hz
            refine Finset.mem_image.2 ⟨z ∘ f, Finset.mem_univ _, funext fun w' => ?_⟩
            by_cases hr : ∃ w, f w = w'
            · simp only [ext, dite_eq_left hr, Function.comp_apply, hr.choose_spec]
            · simp only [ext, dite_eq_right hr]
              push Not at hr; exact (hzy w' hr).symm
          · rw [ite_eq_right hzy, mul_zero]
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hxz : ∀ w', (∀ w, f w ≠ w') → x w' = z w'
    · by_cases hzy : ∀ w', (∀ w, f w ≠ w') → z w' = y w'
      · exact absurd (fun w' hw => (hxz w' hw).trans (hzy w' hw)) hxy
      · rw [ite_eq_right hzy, mul_zero]
    · rw [ite_eq_right hxz, zero_mul]

namespace Gate

theorem onWire_map {f : W → W'} (hf : Function.Injective f) (i : W) (M : Matrix Bool Bool ℂ) :
    onWire (f i) M = liftMat f (onWire i M) := by
  ext x y
  simp only [onWire, liftMat, Matrix.of_apply, Function.comp_apply]
  by_cases h : ∀ w', w' ≠ f i → x w' = y w'
  · rw [ite_eq_left h, ite_eq_left (fun w' hw' => h w' (fun e => hw' i e.symm)),
      ite_eq_left (fun w hw => h (f w) (fun e => hw (hf e)))]
  · rw [ite_eq_right h]
    symm
    by_cases h1 : ∀ w', (∀ w, f w ≠ w') → x w' = y w'
    · rw [ite_eq_left h1, ite_eq_right]
      intro h2; apply h; intro w' hw'
      by_cases hr : ∃ w, f w = w'
      · obtain ⟨w, rfl⟩ := hr; exact h2 w (fun e => hw' (congrArg f e))
      · push Not at hr; exact h1 w' hr
    · rw [ite_eq_right h1]

omit [DecidableEq W] in
theorem basisMap_map {f : W → W'} {F : (W → Bool) → (W → Bool)}
    {F' : (W' → Bool) → (W' → Bool)}
    (h1 : ∀ y, F' y ∘ f = F (y ∘ f)) (h2 : ∀ y w', (∀ w, f w ≠ w') → F' y w' = y w') :
    basisMap F' = liftMat f (basisMap F) := by
  ext x y
  simp only [basisMap, liftMat, Matrix.of_apply]
  by_cases h : x = F' y
  · subst h
    rw [ite_eq_left rfl, ite_eq_left (fun w' hw => h2 y w' hw), ite_eq_left (h1 y)]
  · rw [ite_eq_right h]
    symm
    by_cases hoff : ∀ w', (∀ w, f w ≠ w') → x w' = y w'
    · rw [ite_eq_left hoff, ite_eq_right]
      intro hc; apply h; funext w'
      by_cases hr : ∃ w, f w = w'
      · obtain ⟨w, rfl⟩ := hr
        exact (congrFun hc w).trans (congrFun (h1 y) w).symm
      · push Not at hr; exact (hoff w' hr).trans (h2 y w' hr).symm
    · rw [ite_eq_right hoff]

/-- The matrix of a gate relabelled along an injection. -/
theorem mat_map {f : W → W'} (hf : Function.Injective f) (g : Gate W) :
    (g.map f).mat = liftMat f g.mat := by
  cases g with
  | H i => exact onWire_map hf i _
  | S i => exact onWire_map hf i _
  | X i => exact onWire_map hf i _
  | T i => exact onWire_map hf i _
  | Tdg i => exact onWire_map hf i _
  | CNOT c t =>
    refine basisMap_map (fun y => funext fun w => ?_) (fun y w' hw => ?_)
    · simp [cnotFun, Function.update_apply, hf.eq_iff]
    · exact Function.update_of_ne (fun e => hw t e.symm) _ _
  | CCX c₁ c₂ t =>
    refine basisMap_map (fun y => funext fun w => ?_) (fun y w' hw => ?_)
    · simp [ccxFun, Function.update_apply, hf.eq_iff]
    · exact Function.update_of_ne (fun e => hw t e.symm) _ _

end Gate

/-- **Relabelling along an injection** tensors the circuit with the identity on the other
wires. -/
theorem Circ.eval_relabel {f : W → W'} (hf : Function.Injective f) (c : Circ W) :
    (Circ.relabel f c).eval = liftMat f c.eval := by
  induction c with
  | nil => exact (liftMat_one f).symm
  | cons g c ih =>
    change (Circ.relabel f c).eval * (g.map f).mat = _
    rw [ih, Gate.mat_map hf, liftMat_mul hf]
    rfl

/-- **Compaction of the work register**. A circuit with `g` gates on registers `A`
and `w` work qubits can be relabelled onto `A` and at most `3g` work qubits, keeping its length,
non-Clifford count and well-formedness, and its action on every clean basis input: if it maps
`|x, 0⟩` to `|y, 0⟩`, so does the compacted circuit. The compacted circuit comes with its
scratch injection `e : Fin w' ↪ Fin w`, and relabelling it along `Sum.map id e` gives back `c`,
so by `Circ.eval_relabel`, `c.eval = liftMat (Sum.map id e) c'.eval` on every input, not only on
clean basis inputs. -/
theorem Circ.compact {A : Type*} [Fintype A] [DecidableEq A] {w : ℕ} (c : Circ (A ⊕ Fin w)) :
    ∃ (w' : ℕ) (e : Fin w' ↪ Fin w) (c' : Circ (A ⊕ Fin w')), w' ≤ 3 * c.length ∧
      c'.length = c.length ∧ c'.nonClifford = c.nonClifford ∧ (c.WF → c'.WF) ∧
      Circ.relabel (Sum.map id e) c' = c ∧
      ∀ x y : A → Bool,
        c.eval * ket (Sum.elim x (zeros (Fin w))) = ket (Sum.elim y (zeros (Fin w))) →
          c'.eval * ket (Sum.elim x (zeros (Fin w'))) = ket (Sum.elim y (zeros (Fin w'))) := by
  classical
  by_cases hc : c = []
  · subst hc
    refine ⟨0, Function.Embedding.ofIsEmpty, [], by simp, rfl, rfl, fun _ g h => by simp at h,
      rfl, fun x y h => ?_⟩
    have h1 := congrFun (congrFun h (Sum.elim x (zeros (Fin w)))) ()
    simp only [Circ.eval, Matrix.one_mul, ket, Matrix.of_apply, ite_true] at h1
    have h2 : Sum.elim x (zeros (Fin w)) = Sum.elim y (zeros (Fin w)) := by
      by_contra hne; rw [ite_eq_right hne] at h1; exact one_ne_zero h1
    have hxy : x = y := funext fun a => by simpa using congrFun h2 (Sum.inl a)
    subst hxy; simp [Circ.eval]
  · let S : Finset (Fin w) :=
      Finset.univ.filter fun j => (Sum.inr j : A ⊕ Fin w) ∈ Circ.support c
    let e := S.orderEmbOfFin rfl
    let f : A ⊕ Fin S.card → A ⊕ Fin w := Sum.map id e
    have hf : Function.Injective f := Function.injective_id.sumMap e.injective
    have hrange : ∀ u ∈ Circ.support c, ∃ v, f v = u := by
      rintro (a | j) hu
      · exact ⟨Sum.inl a, rfl⟩
      · have hj : j ∈ (S : Set (Fin w)) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
        rw [← Finset.range_orderEmbOfFin S rfl] at hj
        obtain ⟨i, hi⟩ := hj
        exact ⟨Sum.inr i, by simp [f, e, hi]⟩
    obtain ⟨g₀, hg₀⟩ := List.exists_mem_of_ne_nil c hc
    have hwire : ∃ u, u ∈ g₀.wires := by cases g₀ <;> simp [Gate.wires]
    obtain ⟨u₀, hu₀⟩ := hwire
    obtain ⟨v₀, -⟩ := hrange u₀ (Circ.wires_subset_support hg₀ hu₀)
    have : Nonempty (A ⊕ Fin S.card) := ⟨v₀⟩
    let φ := Function.invFun f
    have hφ : ∀ u ∈ Circ.support c, f (φ u) = u := fun u hu => Function.invFun_eq (hrange u hu)
    have hgate : ∀ g ∈ c, g.map (f ∘ φ) = g := fun g hg =>
      (Gate.map_congr (f' := id) fun u hu => hφ u (Circ.wires_subset_support hg hu)).trans
        (Gate.map_id' g)
    have hback : Circ.relabel f (Circ.relabel φ c) = c := by
      rw [Circ.relabel_relabel]
      conv_rhs => rw [← List.map_id c]
      exact List.map_congr_left hgate
    refine ⟨S.card, e.toEmbedding, Circ.relabel φ c, ?_, Circ.length_relabel _ _,
      Circ.nonClifford_relabel _ _, ?_, hback, ?_⟩
    · calc S.card ≤ (Circ.support c).card :=
            Finset.card_le_card_of_injOn Sum.inr (fun j hj => (Finset.mem_filter.1 hj).2)
              (Sum.inr_injective.injOn)
        _ ≤ 3 * c.length := Circ.card_support_le c
    · intro hcwf g' hg'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      apply Gate.WF_of_WF_map (f := f)
      rw [Gate.map_map, hgate g hg]
      exact hcwf g hg
    · intro x y h
      have hc_eval : c.eval = liftMat f (Circ.relabel φ c).eval := by
        conv_lhs => rw [← hback]
        exact Circ.eval_relabel hf _
      ext v t
      let xv : A ⊕ Fin w → Bool := fun u => if hu : ∃ s, f s = u then v hu.choose else false
      have hcomp : xv ∘ f = v := funext fun s => by
        have hs : ∃ s', f s' = f s := ⟨s, rfl⟩
        simp only [xv, Function.comp_apply, dite_eq_left hs, hf hs.choose_spec]
      have hx0 : Sum.elim x (zeros (Fin w)) ∘ f = Sum.elim x (zeros (Fin S.card)) := by
        funext s; rcases s with a | i <;> rfl
      have hy0 : Sum.elim y (zeros (Fin w)) ∘ f = Sum.elim y (zeros (Fin S.card)) := by
        funext s; rcases s with a | i <;> rfl
      have hoffx : ∀ u, (∀ s, f s ≠ u) → xv u = Sum.elim x (zeros (Fin w)) u := by
        intro u hu
        have hn : ¬ ∃ s, f s = u := fun ⟨s, hs⟩ => hu s hs
        rcases u with a | j
        · exact absurd rfl (hu (Sum.inl a))
        · simp only [xv, dite_eq_right hn]; rfl
      have key : (Circ.relabel φ c).eval v (Sum.elim x (zeros (Fin S.card))) =
          c.eval xv (Sum.elim x (zeros (Fin w))) := by
        rw [hc_eval]; simp only [liftMat, Matrix.of_apply]
        rw [ite_eq_left (fun u hu => hoffx u hu), hcomp, hx0]
      have hentry := congrFun (congrFun h xv) ()
      simp only [Matrix.mul_apply, ket, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hentry ⊢
      rw [key, hentry]
      have hiff : xv = Sum.elim y (zeros (Fin w)) ↔ v = Sum.elim y (zeros (Fin S.card)) := by
        constructor
        · intro hh; rw [← hcomp, hh, hy0]
        · intro hh; funext u
          by_cases hu : ∃ s, f s = u
          · obtain ⟨s, rfl⟩ := hu
            rw [← Function.comp_apply (f := xv), hcomp, hh, ← hy0]; rfl
          · simp only [xv, dite_eq_right hu]
            push Not at hu
            rcases u with a | j
            · exact absurd rfl (hu (Sum.inl a))
            · rfl
      by_cases hh : v = Sum.elim y (zeros (Fin S.card))
      · rw [ite_eq_left (hiff.2 hh), ite_eq_left hh]
      · rw [ite_eq_right (fun h' => hh (hiff.1 h')), ite_eq_right hh]

end Relabel

end Gates

end LinearQuerySynthesis
