/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.Compile

/-!
# Rotations from rotation synthesis

The fixed gates with continuous parameters are built from synthesised `R_z` rotations. Rotation
synthesis ([sk, rs]) gives a word `V` in `H, T, T†` with `‖V - e^{iγ} R_z(β)‖ ≤ η` for an unknown
phase `γ`. The phase cancels in the **twirl** `V X V† X`, which is within `2η` of
`R_z(β) X R_z(-β) X = R_z(2β)`, and in the **controlled twirl** `V X^c V† X^c` (`X^c` the CNOT
from the control `c`), which is within `2η` of the controlled `R_z(2β)`; a controlled `R_z(-2φ)`
on a clean ancilla is the phase `e^{iφ}` of the control (`phase_gadget_eq`).

* `OG`, `owEval`, `owAdj`: one-qubit words of `H, T, T†`, their matrices and adjoints; `onW i V`
  the word on wire `i` (`eval_onW`).
* `rz β = diag(e^{-iβ/2}, e^{iβ/2})`: `rz_mul`, `rz_conjTranspose`, `matX_rz_matX`.
* **`RzSynth`**: the rotation-synthesis hypothesis, with the total word length
  `≤ c (log₂(1/η) + 1)^e` (Ross–Selinger: `O(log(1/η))` `T` gates; Solovay–Kitaev: polylogarithmic total gate count).
* `twW`, **`twW_err`**: the twirl circuit is within `2η` of `R_z(2β)` on its wire.
* `ctwW`, **`ctwW_err`**: the controlled twirl is within `2η` of the controlled `R_z(2β)`.
* `phase_gadget_eq`: the controlled `R_z(-2φ)` as a diagonal matrix.
* `Impl.of_near`: an approximation of an exact implementation is an implementation.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Elem

open Matrix

/-! ### One-qubit words -/

/-- The gates of a one-qubit word. -/
inductive OG where
  | H
  | T
  | Tdg
  deriving DecidableEq

namespace OG

/-- The matrix of a one-qubit gate. -/
noncomputable def mat : OG → Matrix (ZMod 2) (ZMod 2) ℂ
  | H => matH
  | T => matT
  | Tdg => matTdg

/-- The adjoint gate. -/
def adj : OG → OG
  | H => H
  | T => Tdg
  | Tdg => T

/-- The gate on wire `i`. -/
def toEG {W : Type*} (i : W) : OG → EG W
  | H => EG.H i
  | T => EG.T i
  | Tdg => EG.Tdg i

theorem mat_adj (g : OG) : g.adj.mat = g.matᴴ := by
  cases g with
  | H => exact matH_conjTranspose.symm
  | T => exact matTdg_eq
  | Tdg => rw [adj, mat, mat, matTdg_eq, conjTranspose_conjTranspose]

theorem mat_mem_unitaryGroup (g : OG) : g.mat ∈ unitaryGroup (ZMod 2) ℂ := by
  cases g with
  | H => exact matH_mem_unitaryGroup
  | T => exact matT_mem_unitaryGroup
  | Tdg => exact matTdg_mem_unitaryGroup

theorem toEG_mat {W : Type*} [DecidableEq W] [Fintype W] (i : W) (g : OG) :
    (g.toEG i).mat = onWire i g.mat := by
  cases g <;> rfl

end OG

/-- The matrix of a one-qubit word, the first gate applied first. -/
noncomputable def owEval : List OG → Matrix (ZMod 2) (ZMod 2) ℂ
  | [] => 1
  | g :: l => owEval l * g.mat

/-- The adjoint word. -/
def owAdj (l : List OG) : List OG := (l.map OG.adj).reverse

@[simp] theorem length_owAdj (l : List OG) : (owAdj l).length = l.length := by
  simp [owAdj]

theorem owEval_append (l₁ l₂ : List OG) : owEval (l₁ ++ l₂) = owEval l₂ * owEval l₁ := by
  induction l₁ with
  | nil => simp [owEval]
  | cons g l ih => rw [List.cons_append, owEval, ih, owEval, Matrix.mul_assoc]

theorem owEval_adj (l : List OG) : owEval (owAdj l) = (owEval l)ᴴ := by
  induction l with
  | nil => simp [owAdj, owEval]
  | cons g l ih =>
    have e : owAdj (g :: l) = owAdj l ++ [g.adj] := by simp [owAdj]
    rw [e, owEval_append, ih, owEval, owEval, owEval, Matrix.one_mul, OG.mat_adj,
      conjTranspose_mul]

theorem owEval_mem_unitaryGroup : ∀ l : List OG, owEval l ∈ unitaryGroup (ZMod 2) ℂ
  | [] => Submonoid.one_mem _
  | g :: l => Submonoid.mul_mem _ (owEval_mem_unitaryGroup l) g.mat_mem_unitaryGroup

variable {W : Type*} [DecidableEq W] [Fintype W]

/-- **A one-qubit word on wire `i`.** -/
def onW (i : W) (l : List OG) : ECirc W := l.map (OG.toEG i)

@[simp] theorem length_onW (i : W) (l : List OG) : (onW i l).length = l.length := by
  simp [onW]

theorem eval_onW (i : W) (l : List OG) : (onW i l).eval = onWire i (owEval l) := by
  induction l with
  | nil => exact (onWire_one i).symm
  | cons g l ih =>
    simp only [onW] at ih ⊢
    rw [List.map_cons, ECirc.eval_cons, ih, OG.toEG_mat, onWire_mul, owEval]

/-! ### `R_z` -/

/-- `R_z(β) = diag(e^{-iβ/2}, e^{iβ/2})`. -/
noncomputable def rz (β : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  diagonal fun a => Complex.exp ((((if a = 1 then β / 2 else -(β / 2)) : ℝ) : ℂ) * Complex.I)

theorem rz_mul (s t : ℝ) : rz s * rz t = rz (s + t) := by
  rw [rz, rz, diagonal_mul_diagonal, rz]
  congr 1
  funext a
  rw [← Complex.exp_add]
  congr 1
  by_cases h : a = 1 <;> simp only [h, ite_true, ite_false] <;> push_cast <;> ring

theorem rz_conjTranspose (t : ℝ) : (rz t)ᴴ = rz (-t) := by
  rw [rz, diagonal_conjTranspose, rz]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  by_cases h : a = 1 <;> simp only [h, ite_true, ite_false] <;> push_cast <;> ring

theorem rz_zero : rz 0 = 1 := by
  rw [rz, ← diagonal_one]
  congr 1
  funext a
  by_cases h : a = 1 <;> simp [h]

theorem rz_mem_unitaryGroup (t : ℝ) : rz t ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, rz_conjTranspose, rz_mul, add_neg_cancel,
    rz_zero]

theorem addRight_one_mul_self : Equiv.addRight (1 : ZMod 2) * Equiv.addRight (1 : ZMod 2) = 1 := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.coe_addRight, Equiv.Perm.one_apply]
  revert x; decide

/-- **`X R_z(t) X = R_z(-t)`.** -/
theorem matX_rz_matX (t : ℝ) : matX * rz t * matX = rz (-t) := by
  rw [matX_eq, rz, permMat_diagonal_permMat _ addRight_one_mul_self, rz]
  congr 1
  funext a
  rcases zmod2_cases a with rfl | rfl
  · simp only [Equiv.coe_addRight, zero_add, ite_true, zero_ne_one, ite_false]
    push_cast; ring_nf
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [Equiv.coe_addRight, h11, zero_ne_one, ite_true, ite_false]
    push_cast; ring_nf

theorem norm_matX_le : ‖matX‖ ≤ 1 := by
  rw [matX_eq]; exact norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)

/-- **The phase cancels in the twirl**: `(e^{iγ} R_z(β)) X (e^{iγ} R_z(β))† X = R_z(2β)`. -/
theorem twirl_phase (γ β : ℝ) :
    (Complex.exp ((γ : ℂ) * Complex.I) • rz β) * matX *
        (Complex.exp ((γ : ℂ) * Complex.I) • rz β)ᴴ * matX = rz (2 * β) := by
  have hs : star (Complex.exp ((γ : ℂ) * Complex.I)) * Complex.exp ((γ : ℂ) * Complex.I) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add]
    ring_nf; exact Complex.exp_zero
  have hs' : Complex.exp ((γ : ℂ) * Complex.I) * star (Complex.exp ((γ : ℂ) * Complex.I)) = 1 := by
    rw [mul_comm]; exact hs
  rw [conjTranspose_smul, rz_conjTranspose]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  simp only [hs, one_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc matX (rz (-β)) matX, matX_rz_matX, neg_neg, rz_mul, two_mul]

/-- **The twirl error**: `V X V† X` is within `2 ‖V - R‖` of `R X R† X`. -/
theorem twirl_err {V R : Matrix (ZMod 2) (ZMod 2) ℂ} (hV : V ∈ unitaryGroup (ZMod 2) ℂ)
    (hR : ‖R‖ ≤ 1) :
    ‖V * matX * Vᴴ * matX - R * matX * Rᴴ * matX‖ ≤ 2 * ‖V - R‖ := by
  have e : V * matX * Vᴴ * matX - R * matX * Rᴴ * matX =
      (V - R) * (matX * Vᴴ * matX) + R * matX * (V - R)ᴴ * matX := by
    rw [conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have hXu : matX ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [matX_eq]; exact permMat_mem_unitaryGroup _
  have hVu : Vᴴ ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [← star_eq_conjTranspose]; exact Unitary.star_mem hV
  have h1 : ‖(V - R) * (matX * Vᴴ * matX)‖ ≤ ‖V - R‖ :=
    le_of_eq (norm_mul_unitary (Submonoid.mul_mem _ (Submonoid.mul_mem _ hXu hVu) hXu) _)
  have h2 : ‖R * matX * (V - R)ᴴ * matX‖ ≤ ‖V - R‖ := by
    rw [norm_mul_unitary hXu]
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_mul_unitary hXu, norm_conjTranspose']
    calc ‖R‖ * ‖V - R‖ ≤ 1 * ‖V - R‖ := mul_le_mul_of_nonneg_right hR (norm_nonneg _)
      _ = ‖V - R‖ := one_mul _
  rw [e]
  refine (norm_add_le _ _).trans ?_
  linarith

/-! ### Rotation synthesis -/

/-- **Rotation synthesis** ([vmw, Theorem 4.3] with [boykin, Sec. 3]; "synthesise the half-angle
rotation to `O(ξ/m)` up to scalar phase"): for every angle `β` and tolerance `0 < η ≤ 1` a one-qubit
word `V` of `H, T, T†` of length at most `c (log₂(1/η) + 1)^e` and a phase `γ` with
`‖V - e^{iγ} R_z(β)‖ ≤ η`. Derived from the two published statements in
`Cited.rzSynth_of_published`; the exponent `e = 4` from [sk, Sec. 3]
(`Cited.rzSynthWith_four_of_published`). Ross and Selinger give at most `K + 4 log₂(1/η)` `T`
gates. -/
def RzSynth : Prop :=
  ∃ (c : ℝ) (e : ℕ), ∀ (β η : ℝ), 0 < η → η ≤ 1 →
    ∃ (V : List OG) (γ : ℝ), (V.length : ℝ) ≤ c * (Real.logb 2 (1 / η) + 1) ^ e ∧
      ‖owEval V - Complex.exp ((γ : ℂ) * Complex.I) • rz β‖ ≤ η

theorem norm_phase_rz_le (γ β : ℝ) : ‖Complex.exp ((γ : ℂ) * Complex.I) • rz β‖ ≤ 1 := by
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_le_one_of_mem_unitaryGroup (rz_mem_unitaryGroup β)

/-! ### The twirl -/

theorem norm_ctrlW_le {i : W} {F : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hF : ∀ r, ‖F r‖ ≤ c) : ‖ctrlW i F‖ ≤ c :=
  (norm_submatrix_le _ (split i).injective (split i).injective).trans (norm_ctrl_le hc hF)

theorem norm_onWire_le (i : W) (g : Matrix (ZMod 2) (ZMod 2) ℂ) : ‖onWire i g‖ ≤ ‖g‖ :=
  norm_ctrlW_le (norm_nonneg g) fun _ => le_rfl

theorem ctrlW_sub (i : W) (F G : Rest i → Matrix (ZMod 2) (ZMod 2) ℂ) :
    ctrlW i F - ctrlW i G = ctrlW i fun r => F r - G r := by
  have h : (ctrl F - ctrl G : Matrix (Rest i × ZMod 2) (Rest i × ZMod 2) ℂ) =
      ctrl fun r => F r - G r := by
    ext p q
    simp only [Matrix.sub_apply, ctrl_apply]
    split_ifs <;> simp
  rw [ctrlW, ctrlW, ctrlW, ← submatrix_sub', h]

theorem onWire_sub (i : W) (g h : Matrix (ZMod 2) (ZMod 2) ℂ) :
    onWire i g - onWire i h = onWire i (g - h) := ctrlW_sub i _ _

/-- **The twirl** `V X V† X` on wire `i` (gates: `X`, `V†`, `X`, `V`). -/
def twW (i : W) (V : List OG) : ECirc W := xW i ++ onW i (owAdj V) ++ xW i ++ onW i V

theorem length_twW (i : W) (V : List OG) : (twW i V).length = 2 * V.length + 12 := by
  simp only [twW, List.length_append, length_xW, length_onW, length_owAdj]; omega

theorem eval_twW (i : W) (V : List OG) :
    (twW i V).eval = onWire i (owEval V * matX * (owEval V)ᴴ * matX) := by
  rw [twW, ECirc.eval_append, ECirc.eval_append, ECirc.eval_append, eval_xW, permMat_xPerm,
    eval_onW, eval_onW, owEval_adj, onWire_mul, onWire_mul, onWire_mul]
  simp only [Matrix.mul_assoc]

/-- **The twirl of a synthesised rotation is within `2η` of `R_z(2β)`**, with no phase. -/
theorem twW_err (i : W) {V : List OG} {γ β η : ℝ}
    (hV : ‖owEval V - Complex.exp ((γ : ℂ) * Complex.I) • rz β‖ ≤ η) :
    ‖(twW i V).eval - onWire i (rz (2 * β))‖ ≤ 2 * η := by
  rw [eval_twW, ← twirl_phase γ β, onWire_sub]
  refine (norm_onWire_le i _).trans ?_
  refine (twirl_err (owEval_mem_unitaryGroup V) (norm_phase_rz_le γ β)).trans ?_
  linarith

/-! ### The controlled twirl -/

theorem cnot_mat_eq {c t : W} (h : c ≠ t) :
    (EG.CNOT c t).mat = ctrlW t fun r => if r ⟨c, h⟩ = 0 then 1 else matX := by
  rw [EG.mat, cnotPerm, dite_eq_right h, permMat_flipW]

/-- **The controlled twirl** `V X^c V† X^c`: `R_z(2β)` on wire `i` when wire `c` is one. -/
def ctwW (c i : W) (V : List OG) : ECirc W :=
  [EG.CNOT c i] ++ onW i (owAdj V) ++ [EG.CNOT c i] ++ onW i V

theorem length_ctwW (c i : W) (V : List OG) : (ctwW c i V).length = 2 * V.length + 2 := by
  simp only [ctwW, List.length_append, List.length_singleton, length_onW, length_owAdj]; omega

theorem eval_ctwW {c i : W} (h : c ≠ i) (V : List OG) :
    (ctwW c i V).eval = ctrlW i fun r =>
      if r ⟨c, h⟩ = 0 then 1 else owEval V * matX * (owEval V)ᴴ * matX := by
  rw [ctwW, ECirc.eval_append, ECirc.eval_append, ECirc.eval_append, ECirc.eval_singleton,
    cnot_mat_eq h, eval_onW, eval_onW, owEval_adj, onWire, onWire, ctrlW_mul, ctrlW_mul, ctrlW_mul]
  congr 1
  funext r
  split_ifs with hr
  · simp only [Matrix.one_mul, Matrix.mul_one]
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.1 (owEval_mem_unitaryGroup V)
  · simp only [Matrix.mul_assoc]

/-- **The controlled twirl of a synthesised rotation is within `2η` of the controlled
`R_z(2β)`.** -/
theorem ctwW_err {c i : W} (h : c ≠ i) {V : List OG} {γ β η : ℝ}
    (hV : ‖owEval V - Complex.exp ((γ : ℂ) * Complex.I) • rz β‖ ≤ η) :
    ‖(ctwW c i V).eval - ctrlW i (fun r => if r ⟨c, h⟩ = 0 then 1 else rz (2 * β))‖ ≤ 2 * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hV
  rw [eval_ctwW h, ctrlW_sub]
  refine norm_ctrlW_le (by linarith) fun r => ?_
  split_ifs with hr
  · simp only [sub_self, norm_zero]; linarith
  · rw [← twirl_phase γ β]
    refine (twirl_err (owEval_mem_unitaryGroup V) (norm_phase_rz_le γ β)).trans ?_
    linarith

/-! ### The phase of a clean ancilla -/

theorem rz_apply_diag (t : ℝ) (a : ZMod 2) :
    rz t a a = Complex.exp ((((if a = 1 then t / 2 else -(t / 2)) : ℝ) : ℂ) * Complex.I) := by
  rw [rz, diagonal_apply_eq]

/-- **The controlled `R_z(-2φ)` is diagonal**: on a clean ancilla `a` it is the phase `e^{iφ}` of
the control `w`. -/
theorem phase_gadget_eq {w a : W} (h : w ≠ a) (φ : ℝ) :
    ctrlW a (fun r => if r ⟨w, h⟩ = 0 then 1 else rz (2 * -φ)) =
      diagonal fun x => if x w = 0 then 1 else
        Complex.exp ((((if x a = 1 then -φ else φ) : ℝ) : ℂ) * Complex.I) := by
  rw [diagonal_eq_ctrlW a]
  congr 1
  funext r
  have hw : ∀ b : ZMod 2, (split a).symm (r, b) w = r ⟨w, h⟩ := fun b => split_symm_apply_ne h r b
  simp only [hw, split_symm_apply_self]
  split_ifs with h1
  · exact diagonal_one.symm
  · rw [rz]
    congr 1
    funext b
    by_cases hb : b = 1
    · simp only [hb, ite_true]; push_cast; ring_nf
    · simp only [hb, ite_false]; push_cast; ring_nf

/-! ### Implementations by approximation -/

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- **An approximation of an exact implementation is an implementation.** -/
theorem Impl.of_near {E : Enc Y W} {M M₀ : Matrix (St W) (St W) ℂ} {G : Matrix Y Y ℂ} {δ : ℝ}
    (hM : ‖M - M₀‖ ≤ δ) (h₀ : M₀ * E.emb = E.emb * G) : Impl E M G δ := by
  unfold Impl
  rw [← h₀, ← Matrix.sub_mul]
  refine (norm_mul_le' _ _).trans ?_
  have hE : ‖E.emb‖ ≤ 1 := norm_basisEmb_le E.enc_injective
  calc ‖M - M₀‖ * ‖E.emb‖ ≤ δ * 1 :=
        mul_le_mul hM hE (norm_nonneg _) ((norm_nonneg _).trans hM)
    _ = δ := mul_one δ

theorem diagonal_mul_basisEmb {X Z : Type*} [Fintype Z] [DecidableEq Z] [DecidableEq X]
    [Fintype X] (d : Z → ℂ) (e : X → Z) :
    diagonal d * (basisEmb e : Matrix Z X ℂ) = basisEmb e * diagonal fun x => d (e x) := by
  ext p x
  simp only [Matrix.mul_apply, diagonal_apply, basisEmb, Matrix.of_apply, ite_mul, zero_mul,
    mul_ite, mul_one, mul_zero, one_mul]
  rw [Finset.sum_eq_single p, Finset.sum_eq_single x]
  · by_cases h : p = e x <;> simp [h]
  all_goals first
    | (intro q _ hq; simp [hq, Ne.symm hq])
    | simp

end Elem

end LinearQuerySynthesis
