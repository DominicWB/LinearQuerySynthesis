import LinearQuerySynthesis.Consistency.MixingPublished
import LinearQuerySynthesis.Consistency.CitedSources
import LinearQuerySynthesis.Consistency.CitedPublished
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Complex.Arg

/-!
# Two-qubit Clifford+T universality from single-qubit universality

This module derives two-qubit universality of `{H, T, T†, CNOT}` up to a global
scalar phase (`Published.CliffordTUniversal`) directly from single-qubit
density of `{H, T}` in `SU(2)` up to phase (`Cited.Boykin_Sec3`).

Proof outline:
1. Every `W ∈ SU(2)` admits an Euler ZYZ factorization `W = R_z(β) R_y(γ) R_z(δ)`.
2. By the standard three-gate controlled-unitary identity, every controlled
   two-qubit gate `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V` (`V ∈ U(2)`) factors into four
   single-qubit unitaries and two `CNOT_{0,1}` gates.
3. Conjugating by `id`, `CNOT_{1,0}`, and `X ⊗ I` produces all two-level
   unitaries on the three adjacent pairs `(10, 11)`, `(01, 10)`, and `(00, 01)`.
4. Five explicit `2 × 2` Givens eliminations reduce any `U ∈ U(4)` to a
   controlled-`W` gate on `(10, 11)`, expressing `U` as a product of six
   two-level unitaries.
5. Single-qubit approximation from `Cited.dense_of_boykin` transfers across
   finite unitary products to yield `Published.CliffordTUniversal`.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix Elem

/-! ### Helper: approximation predicate on two-qubit matrices -/

/-- A two-qubit matrix is approximable up to a global phase by `{H, T, T†, CNOT}` words. -/
def IsApprox2Q (V : Matrix Two Two ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (w : List (Elem.EG (Fin 2))) (θ : ℝ),
      ‖V - Complex.exp ((θ : ℂ) * Complex.I) • UndoBasis.eval Elem.EG.mat w‖ ≤ ε

theorem eval_append {W : Type*} [Fintype W] [DecidableEq W]
    (w₁ w₂ : List (EG W)) :
    UndoBasis.eval EG.mat (w₁ ++ w₂) = UndoBasis.eval EG.mat w₂ * UndoBasis.eval EG.mat w₁ := by
  induction w₁ with
  | nil => simp [UndoBasis.eval]
  | cons e w₁ ih =>
    simp only [List.cons_append, UndoBasis.eval, ih, Matrix.mul_assoc]

theorem eval_mem_unitaryGroup {W : Type*} [Fintype W] [DecidableEq W] (w : List (EG W)) :
    UndoBasis.eval EG.mat w ∈ unitaryGroup (Elem.St W) ℂ :=
  UndoBasis.eval_unitary (fun e => EG.mat_mem_unitaryGroup e) w

theorem isApprox2Q_one : IsApprox2Q (1 : Matrix Two Two ℂ) := by
  intro ε hε
  refine ⟨[], 0, ?_⟩
  simp [UndoBasis.eval, hε.le]

theorem isApprox2Q_eg (e : EG (Fin 2)) : IsApprox2Q e.mat := by
  intro ε hε
  refine ⟨[e], 0, ?_⟩
  simp [UndoBasis.eval, hε.le]

theorem isApprox2Q_mul {A B : Matrix Two Two ℂ}
    (_hA : A ∈ unitaryGroup Two ℂ) (hB : B ∈ unitaryGroup Two ℂ)
    (ha : IsApprox2Q A) (hb : IsApprox2Q B) : IsApprox2Q (A * B) := by
  intro ε hε
  obtain ⟨w₁, θ₁, h1⟩ := ha (ε / 2) (by positivity)
  obtain ⟨w₂, θ₂, h2⟩ := hb (ε / 2) (by positivity)
  refine ⟨w₂ ++ w₁, θ₁ + θ₂, ?_⟩
  rw [eval_append]
  set z₁ : ℂ := Complex.exp ((θ₁ : ℂ) * Complex.I)
  set z₂ : ℂ := Complex.exp ((θ₂ : ℂ) * Complex.I)
  have hz : Complex.exp (((θ₁ + θ₂ : ℝ) : ℂ) * Complex.I) = z₁ * z₂ := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hsplit : A * B - (z₁ * z₂) • (UndoBasis.eval EG.mat w₁ * UndoBasis.eval EG.mat w₂) =
      (A - z₁ • UndoBasis.eval EG.mat w₁) * B +
      (z₁ • UndoBasis.eval EG.mat w₁) * (B - z₂ • UndoBasis.eval EG.mat w₂) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm z₂ z₁]
    abel
  have hBn : ‖B‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hB
  have hW1n : ‖z₁ • UndoBasis.eval EG.mat w₁‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact norm_le_one_of_mem_unitaryGroup (eval_mem_unitaryGroup w₁)
  rw [hz, hsplit]
  calc ‖(A - z₁ • UndoBasis.eval EG.mat w₁) * B +
          (z₁ • UndoBasis.eval EG.mat w₁) * (B - z₂ • UndoBasis.eval EG.mat w₂)‖
      ≤ ‖(A - z₁ • UndoBasis.eval EG.mat w₁) * B‖ +
        ‖(z₁ • UndoBasis.eval EG.mat w₁) * (B - z₂ • UndoBasis.eval EG.mat w₂)‖ :=
        norm_add_le _ _
    _ ≤ ‖A - z₁ • UndoBasis.eval EG.mat w₁‖ * ‖B‖ +
        ‖z₁ • UndoBasis.eval EG.mat w₁‖ * ‖B - z₂ • UndoBasis.eval EG.mat w₂‖ :=
        add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ ≤ (ε / 2) * 1 + 1 * (ε / 2) := by
        refine add_le_add
          (mul_le_mul h1 hBn (norm_nonneg _) (by positivity))
          (mul_le_mul hW1n h2 (norm_nonneg _) (by positivity))
    _ = ε := by ring

/-! ### Single-qubit wire embedding lemmas -/

theorem onWire_one (i : Fin 2) :
    (onWire i (1 : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix Two Two ℂ) = 1 := by
  ext x y
  simp only [onWire, ctrlW, submatrix_apply, ctrl_apply, Matrix.one_apply]
  change (if (fun w : {k : Fin 2 // k ≠ i} => x w.1) = (fun w => y w.1) then
      if x i = y i then (1 : ℂ) else 0 else 0) = if x = y then 1 else 0
  have key : x = y ↔ (fun w : {k : Fin 2 // k ≠ i} => x w.1) = (fun w => y w.1) ∧ x i = y i := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; funext k
      by_cases hk : k = i
      · subst hk; exact h2
      · exact congrFun h1 ⟨k, hk⟩
  by_cases h1 : (fun w : {k : Fin 2 // k ≠ i} => x w.1) = (fun w => y w.1)
  · rw [ite_eq_left h1]
    by_cases h2 : x i = y i
    · rw [ite_eq_left h2, ite_eq_left (key.2 ⟨h1, h2⟩)]
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 (key.1 h).2)]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (key.1 h).1)]

theorem onWire_mul (i : Fin 2) (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire i (A * B) : Matrix Two Two ℂ) = onWire i A * onWire i B := by
  have hc : ctrl (fun _ : Rest i => A * B) =
      ctrl (fun _ : Rest i => A) * ctrl (fun _ : Rest i => B) := by
    ext ⟨r, a⟩ ⟨r', b⟩
    simp only [ctrl_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hrr : r = r'
    · subst hrr
      simp only [ite_true]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hs
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ r) h
    · rw [ite_eq_right hrr]
      refine (Finset.sum_eq_zero fun s _ => ?_).symm
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hrs : r = s
      · subst hrs; simp [hrr]
      · simp [hrs]
  unfold onWire ctrlW
  rw [hc, Matrix.submatrix_mul_equiv]

theorem onWire_sub (i : Fin 2) (A B : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire i (A - B) : Matrix Two Two ℂ) = onWire i A - onWire i B := by
  ext x y
  simp only [onWire, ctrlW, submatrix_apply, ctrl_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem onWire_smul (i : Fin 2) (c : ℂ) (A : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (onWire i (c • A) : Matrix Two Two ℂ) = c • onWire i A := by
  ext x y
  simp only [onWire, ctrlW, submatrix_apply, ctrl_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem onWire_mem_unitaryGroup (i : Fin 2) {A : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hA : A ∈ unitaryGroup (ZMod 2) ℂ) :
    (onWire i A : Matrix Two Two ℂ) ∈ unitaryGroup Two ℂ := by
  unfold onWire ctrlW
  exact WCirc.submatrix_equiv_mem_unitaryGroup (ctrl_mem_unitaryGroup fun _ => hA) _

/-- Operator norm of `onWire i M` is at most the operator norm of `M`. -/
theorem norm_onWire_le (i : Fin 2) (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
    ‖(onWire i M : Matrix Two Two ℂ)‖ ≤ ‖M‖ := by
  rw [← Channels.norm_toOp, ← Channels.norm_toOp]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have hsq : ‖Channels.toOp (onWire i M) v‖ ^ 2 ≤ (‖Channels.toOp M‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    let e := (split i : Two ≃ Rest i × ZMod 2)
    have hL : ∑ x : Two, ‖(Channels.toOp (onWire i M) v) x‖ ^ 2 =
        ∑ r : Rest i, ∑ b : ZMod 2,
          ‖(M *ᵥ fun c => v (e.symm (r, c))) b‖ ^ 2 := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
      congr 2
      simp only [Channels.toOp_apply, Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp only [onWire, ctrlW, Matrix.submatrix_apply, ctrl_apply, e, Equiv.apply_symm_apply,
          ite_true]
      · intro s _ hs
        refine Finset.sum_eq_zero fun c _ => ?_
        simp only [onWire, ctrlW, Matrix.submatrix_apply, ctrl_apply, e, Equiv.apply_symm_apply,
          ite_eq_right (Ne.symm hs), zero_mul]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hR : ∑ x : Two, ‖v x‖ ^ 2 = ∑ r : Rest i, ∑ c : ZMod 2, ‖v (e.symm (r, c))‖ ^ 2 := by
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [hL, hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    exact Channels.sum_norm_sq_mulVec_le M (fun c => v (e.symm (r, c)))
  have h1 : 0 ≤ ‖Channels.toOp (onWire i M) v‖ := norm_nonneg _
  have h2 : 0 ≤ ‖Channels.toOp M‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem isApprox2Q_onWire (hB : Cited.Boykin_Sec3) (i : Fin 2)
    {U : Matrix (ZMod 2) (ZMod 2) ℂ} (hU : U ∈ unitaryGroup (ZMod 2) ℂ) :
    IsApprox2Q (onWire i U : Matrix Two Two ℂ) := by
  classical
  intro ε hε
  obtain ⟨l, θ, hl, herr⟩ := Cited.dense_of_boykin hB U hU ε hε
  let toEG : Matrix (ZMod 2) (ZMod 2) ℂ → EG (Fin 2) := fun g =>
    if g = matH then .H i else if g = matT then .T i else .Tdg i
  have hmat : ∀ g ∈ Cited.htSet, (toEG g).mat = onWire i g := by
    intro g hg
    simp only [Cited.htSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · simp [toEG, EG.mat]
    · have hne : matT ≠ matH := by
        intro h
        have h01 := congrFun (congrFun h 0) 1
        simp [matT, matH, sgn] at h01
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; norm_num
        exact hs2 h01.symm
      simp [toEG, hne, EG.mat]
    · have hne1 : matTdg ≠ matH := by
        intro h
        have h01 := congrFun (congrFun h 0) 1
        simp [matTdg, matH, sgn] at h01
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; norm_num
        exact hs2 h01.symm
      have hne2 : matTdg ≠ matT := by
        intro h
        have h11 := congrFun (congrFun h 1) 1
        simp only [matTdg, matT, Matrix.diagonal_apply_eq, tph,
          show (1 : ZMod 2).val = 1 from rfl, pow_one] at h11
        have him := congrArg Complex.im h11
        have hω : ω = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
          rw [ω]; congr 1; push_cast; ring
        rw [hω, Complex.star_def, ← Complex.exp_conj] at him
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.exp_ofReal_mul_I_im,
          show (Real.pi / 4 : ℝ) * -Complex.I = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Real.sin_neg] at him
        have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
        linarith
      simp [toEG, hne1, hne2, EG.mat]
  have heval : ∀ xs : List (Matrix (ZMod 2) (ZMod 2) ℂ),
      (∀ g ∈ xs, g ∈ Cited.htSet) →
      UndoBasis.eval EG.mat (xs.reverse.map toEG) = onWire i xs.prod := by
    intro xs
    induction xs with
    | nil =>
      intro _
      simp [UndoBasis.eval, onWire_one]
    | cons x xs ih =>
      intro hxs
      rw [List.reverse_cons, List.map_append, eval_append, List.map_singleton,
        UndoBasis.eval, UndoBasis.eval, Matrix.one_mul,
        ih (fun g hg => hxs g (List.mem_cons_of_mem _ hg)),
        hmat x (hxs x List.mem_cons_self), List.prod_cons, onWire_mul]
  refine ⟨l.reverse.map toEG, θ, ?_⟩
  rw [heval l hl, ← onWire_smul, ← onWire_sub]
  exact (norm_onWire_le i _).trans herr

/-! ### Euler ZYZ decomposition of `SU(2)` and controlled-`V` identity -/

def matX : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b => if a = b then 0 else 1

def ry (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b =>
    if a = 0 then (if b = 0 then (Real.cos (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ))
    else (if b = 0 then (Real.sin (θ / 2) : ℂ) else (Real.cos (θ / 2) : ℂ))

def rzS (θ : ℝ) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.diagonal fun a =>
    if a = 0 then Complex.exp ((-(θ / 2) : ℝ) * Complex.I)
    else Complex.exp ((θ / 2 : ℝ) * Complex.I)

private theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by revert a; decide

private theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ a : ZMod 2, f a = f 0 + f 1 := Fin.sum_univ_two f

theorem matX_mem_unitaryGroup : matX ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_apply, sum_zmod2, matX, Matrix.of_apply,
    Matrix.one_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

theorem ry_mem_unitaryGroup (θ : ℝ) : ry θ ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_apply, sum_zmod2, ry, Matrix.of_apply,
    Matrix.one_apply, Complex.star_def, apply_ite (starRingEnd ℂ), map_neg, Complex.conj_ofReal]
  have hcs : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
    have h := Real.cos_sq_add_sin_sq (θ / 2)
    rw [sq, sq] at h
    exact_mod_cast h
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [ite_true, show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide,
      ite_false]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

theorem rzS_mem_unitaryGroup (θ : ℝ) : rzS θ ∈ unitaryGroup (ZMod 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  ext a b
  simp only [Matrix.mul_apply, Matrix.star_apply, sum_zmod2, rzS, Matrix.diagonal_apply,
    Matrix.one_apply]
  have h1 (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) * star (Complex.exp ((t : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]; norm_num
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simpa using h1 (-(θ / 2))
  · simp
  · simp
  · simpa using h1 (θ / 2)

theorem ry_mul (θ₁ θ₂ : ℝ) : ry θ₁ * ry θ₂ = ry (θ₁ + θ₂) := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod2, ry, Matrix.of_apply]
  have hc : (Real.cos ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.cos (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) - Real.sin (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.cos_add]; push_cast; ring
  have hs : (Real.sin ((θ₁ + θ₂) / 2) : ℂ) =
      (Real.sin (θ₁ / 2) : ℂ) * Real.cos (θ₂ / 2) + Real.cos (θ₁ / 2) * Real.sin (θ₂ / 2) := by
    rw [show (θ₁ + θ₂) / 2 = θ₁ / 2 + θ₂ / 2 by ring, Real.sin_add]; push_cast; ring
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [ite_true, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
  · rw [hc]; ring
  · rw [hs]; ring
  · rw [hs]
  · rw [hc]; ring

theorem rzS_mul (θ₁ θ₂ : ℝ) : rzS θ₁ * rzS θ₂ = rzS (θ₁ + θ₂) := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod2, rzS, Matrix.diagonal_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp only [ite_true, show (0 : ZMod 2) ≠ 1 by decide, ite_false, zero_mul, add_zero,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  · simp
  · simp
  · simp only [show (1 : ZMod 2) ≠ 0 by decide, ite_false, ite_true, zero_mul, zero_add,
      ← Complex.exp_add]
    congr 1; push_cast; ring

theorem ry_zero : ry 0 = 1 := by
  ext a b
  simp only [ry, Matrix.of_apply, Matrix.one_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

theorem rzS_zero : rzS 0 = 1 := by
  ext a b
  simp only [rzS, Matrix.diagonal_apply, Matrix.one_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> simp

theorem matX_ry_matX (θ : ℝ) : matX * ry θ * matX = ry (-θ) := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod2, matX, ry, Matrix.of_apply]
  have hc : Real.cos (-θ / 2) = Real.cos (θ / 2) := by rw [neg_div, Real.cos_neg]
  have hs : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by rw [neg_div, Real.sin_neg]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [hc, hs]

theorem matX_rzS_matX (θ : ℝ) : matX * rzS θ * matX = rzS (-θ) := by
  ext a b
  simp only [Matrix.mul_apply, sum_zmod2, matX, rzS, Matrix.of_apply, Matrix.diagonal_apply]
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp only [ite_true, ite_false, show (1 : ZMod 2) ≠ 0 by decide,
      show (0 : ZMod 2) ≠ 1 by decide, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
  · congr 1; push_cast; ring
  · congr 1; push_cast; ring

/-- Euler ZYZ decomposition of any element of `SU(2)`. -/
theorem exists_zyz {W : Matrix (ZMod 2) (ZMod 2) ℂ} (hW : W ∈ specialUnitaryGroup (ZMod 2) ℂ) :
    ∃ β γ δ : ℝ, W = rzS β * ry γ * rzS δ := by
  obtain ⟨h11, h10, hnorm⟩ := Cited.su2_entries hW
  set a := W 0 0
  set b := W 0 1
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ha, hb, ← Complex.ofReal_add] at hnorm
    exact_mod_cast hnorm
  have ha0 : 0 ≤ ‖a‖ := norm_nonneg a
  have ha1 : ‖a‖ ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  let γ : ℝ := 2 * Real.arccos ‖a‖
  have hcos : Real.cos (γ / 2) = ‖a‖ := by
    dsimp only [γ]; rw [mul_div_cancel_left₀ _ (by norm_num), Real.cos_arccos (by linarith) ha1]
  have hsin : Real.sin (γ / 2) = ‖b‖ := by
    dsimp only [γ]
    rw [mul_div_cancel_left₀ _ (by norm_num), Real.sin_arccos]
    have hsq : 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq (norm_nonneg b)]
  let φ₀ : ℝ := Complex.arg a
  let φ₁ : ℝ := Complex.arg (-b)
  let β : ℝ := -(φ₀ + φ₁)
  let δ : ℝ := φ₁ - φ₀
  refine ⟨β, γ, δ, ?_⟩
  have ha_eq : (‖a‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) = a := Complex.norm_mul_exp_arg_mul_I a
  have hb_eq : (‖b‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I) = -b := by
    simpa [norm_neg] using Complex.norm_mul_exp_arg_mul_I (-b)
  have hb_eq' : -((‖b‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) = b := by
    rw [hb_eq, neg_neg]
  have has_eq : (‖a‖ : ℂ) * Complex.exp (((-φ₀ : ℝ) : ℂ) * Complex.I) = star a := by
    have h := congrArg star ha_eq
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_I] at h
    calc (‖a‖ : ℂ) * Complex.exp (((-φ₀ : ℝ) : ℂ) * Complex.I)
        = (‖a‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * -Complex.I) := by
            congr 2; push_cast; ring
      _ = star a := by simpa only [Complex.star_def] using h
  have hbs_eq : (‖b‖ : ℂ) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) = -star b := by
    have h := congrArg star hb_eq
    simp only [star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, Complex.conj_I] at h
    calc (‖b‖ : ℂ) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I)
        = (‖b‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * -Complex.I) := by
            congr 2; push_cast; ring
      _ = -star b := by simpa only [Complex.star_def] using h
  ext r c
  simp only [Matrix.mul_apply, sum_zmod2, rzS, ry, Matrix.diagonal_apply, Matrix.of_apply, hcos, hsin]
  rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl
  · simp only [ite_true, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      ite_false, mul_zero, zero_mul, add_zero]
    calc a = (‖a‖ : ℂ) * Complex.exp ((φ₀ : ℂ) * Complex.I) := ha_eq.symm
      _ = Complex.exp ((-(β / 2) : ℝ) * Complex.I) * (‖a‖ : ℂ) *
            Complex.exp ((-(δ / 2) : ℝ) * Complex.I) := by
          rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          congr 2; dsimp only [β, δ]; push_cast; ring
  · simp only [ite_true, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      ite_false, mul_zero, zero_mul, add_zero, zero_add]
    calc b = -((‖b‖ : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) := hb_eq'.symm
      _ = Complex.exp ((-(β / 2) : ℝ) * Complex.I) * -(‖b‖ : ℂ) *
            Complex.exp ((δ / 2 : ℝ) * Complex.I) := by
          rw [mul_neg, neg_mul, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          congr 3; dsimp only [β, δ]; push_cast; ring
  · simp only [ite_true, show (1 : ZMod 2) ≠ 0 by decide,
      ite_false, mul_zero, zero_mul, add_zero, zero_add]
    calc W 1 0 = -star b := h10
      _ = (‖b‖ : ℂ) * Complex.exp (((-φ₁ : ℝ) : ℂ) * Complex.I) := hbs_eq.symm
      _ = Complex.exp ((β / 2 : ℝ) * Complex.I) * (‖b‖ : ℂ) *
            Complex.exp ((-(δ / 2) : ℝ) * Complex.I) := by
          rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          congr 2; dsimp only [β, δ]; push_cast; ring
  · simp only [ite_true, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      ite_false, mul_zero, zero_mul, zero_add]
    calc W 1 1 = star a := h11
      _ = (‖a‖ : ℂ) * Complex.exp (((-φ₀ : ℝ) : ℂ) * Complex.I) := has_eq.symm
      _ = Complex.exp ((β / 2 : ℝ) * Complex.I) * (‖a‖ : ℂ) *
            Complex.exp ((δ / 2 : ℝ) * Complex.I) := by
          rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
          congr 2; dsimp only [β, δ]; push_cast; ring

/-- Controlled-`V` on qubit 1 controlled by qubit 0: `|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V`. -/
def ctrl0 (V : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix Two Two ℂ :=
  Matrix.of fun x y =>
    if x 0 = y 0 then (if x 0 = 0 then (if x 1 = y 1 then 1 else 0) else V (x 1) (y 1)) else 0

theorem ctrl0_mem_unitaryGroup {V : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hV : V ∈ unitaryGroup (ZMod 2) ℂ) : ctrl0 V ∈ unitaryGroup Two ℂ := by
  have hVV : V * Vᴴ = 1 := mem_unitaryGroup_iff.1 hV
  rw [mem_unitaryGroup_iff]
  ext x y
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply]
  have hsum : ∀ f : Two → ℂ, ∑ z : Two, f z =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    rw [show (Finset.univ : Finset Two) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
    simp [add_assoc]
  rw [hsum]
  have hxx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  have hyy : y = ![y 0, y 1] := by funext i; fin_cases i <;> rfl
  have hrow (a b : ZMod 2) : V a 0 * star (V b 0) + V a 1 * star (V b 1) = if a = b then 1 else 0 := by
    have e := congrFun (congrFun hVV a) b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, sum_zmod2, Matrix.one_apply] using e
  rw [hxx, hyy]
  rcases zmod2_cases (x 0) with h0 | h0 <;> rcases zmod2_cases (x 1) with h1 | h1 <;>
    rcases zmod2_cases (y 0) with h2 | h2 <;> rcases zmod2_cases (y 1) with h3 | h3 <;>
    rw [h0, h1, h2, h3]
  all_goals
    simp only [ctrl0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      ite_true, ite_false, show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide,
      mul_zero, zero_mul, add_zero, zero_add, star_zero, star_one, mul_one]
    try (simp (config := { decide := true }); done)
  · simpa using hrow 0 0
  · simpa using hrow 0 1
  · simpa using hrow 1 0
  · simpa using hrow 1 1

/-- Barenco-style factorization of `ctrl0 V` into single-qubit gates and two `CNOT_{0,1}` gates. -/
theorem ctrl0_factor {V : Matrix (ZMod 2) (ZMod 2) ℂ} (hV : V ∈ unitaryGroup (ZMod 2) ℂ) :
    ∃ (A B C Ph : Matrix (ZMod 2) (ZMod 2) ℂ),
      A ∈ unitaryGroup (ZMod 2) ℂ ∧ B ∈ unitaryGroup (ZMod 2) ℂ ∧
      C ∈ unitaryGroup (ZMod 2) ℂ ∧ Ph ∈ unitaryGroup (ZMod 2) ℂ ∧
      ctrl0 V = onWire 1 A * (EG.CNOT (0 : Fin 2) 1).mat * onWire 1 B *
        (EG.CNOT (0 : Fin 2) 1).mat * onWire 1 C * onWire 0 Ph := by
  -- Factor out global phase so W ∈ SU(2)
  have hdet : ‖V.det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hV)
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff V.det).1 hdet
  set α : ℝ := φ / 2
  set a : ℂ := Complex.exp (((-α : ℝ) : ℂ) * Complex.I)
  have hna : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I (-α)
  have haa : a * star a = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hna]; norm_num
  have hW : a • V ∈ specialUnitaryGroup (ZMod 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, haa, one_smul]
      exact mem_unitaryGroup_iff.1 hV
    · rw [Matrix.det_smul, ZMod.card, ← hφ, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have hexp0 : ((2 : ℕ) : ℂ) * (((-α : ℝ) : ℂ) * Complex.I) + (φ : ℂ) * Complex.I = 0 := by
        dsimp only [α]; push_cast; ring
      rw [hexp0, Complex.exp_zero]
  obtain ⟨β, γ, δ, hzyz⟩ := exists_zyz hW
  let A := rzS β * ry (γ / 2)
  let B := ry (-(γ / 2)) * rzS (-((δ + β) / 2))
  let C := rzS ((δ - β) / 2)
  let Ph : Matrix (ZMod 2) (ZMod 2) ℂ :=
    Matrix.diagonal fun k => if k = 0 then 1 else Complex.exp ((α : ℂ) * Complex.I)
  have hA : A ∈ unitaryGroup (ZMod 2) ℂ :=
    (unitaryGroup (ZMod 2) ℂ).mul_mem (rzS_mem_unitaryGroup _) (ry_mem_unitaryGroup _)
  have hB : B ∈ unitaryGroup (ZMod 2) ℂ :=
    (unitaryGroup (ZMod 2) ℂ).mul_mem (ry_mem_unitaryGroup _) (rzS_mem_unitaryGroup _)
  have hC : C ∈ unitaryGroup (ZMod 2) ℂ := rzS_mem_unitaryGroup _
  have hPh : Ph ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext r c
    simp only [Matrix.mul_apply, Matrix.star_apply, sum_zmod2, Ph, Matrix.diagonal_apply,
      Matrix.one_apply]
    have hexp : Complex.exp ((α : ℂ) * Complex.I) * star (Complex.exp ((α : ℂ) * Complex.I)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]; norm_num
    rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl
    · simp
    · simp
    · simp
    · simpa [show (1 : ZMod 2) ≠ 0 by decide] using hexp
  have hABC : A * B * C = 1 := by
    dsimp only [A, B, C]
    calc rzS β * ry (γ / 2) * (ry (-(γ / 2)) * rzS (-((δ + β) / 2))) * rzS ((δ - β) / 2)
        = rzS β * (ry (γ / 2) * ry (-(γ / 2))) * (rzS (-((δ + β) / 2)) * rzS ((δ - β) / 2)) := by
          simp only [Matrix.mul_assoc]
      _ = rzS β * ry 0 * rzS (-β) := by
          rw [ry_mul, rzS_mul]
          congr 2 <;> ring_nf
      _ = 1 := by rw [ry_zero, Matrix.mul_one, rzS_mul, add_neg_cancel, rzS_zero]
  have hAXBXC : A * matX * B * matX * C = a • V := by
    rw [hzyz]
    dsimp only [A, B, C]
    have hXBX : matX * (ry (-(γ / 2)) * rzS (-((δ + β) / 2))) * matX =
        ry (γ / 2) * rzS ((δ + β) / 2) := by
      have hXX : matX * matX = 1 := by
        ext r c
        simp only [Matrix.mul_apply, sum_zmod2, matX, Matrix.of_apply, Matrix.one_apply]
        rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;> simp
      calc matX * (ry (-(γ / 2)) * rzS (-((δ + β) / 2))) * matX
          = (matX * ry (-(γ / 2)) * matX) * (matX * rzS (-((δ + β) / 2)) * matX) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc matX matX, hXX, Matrix.one_mul]
        _ = ry (γ / 2) * rzS ((δ + β) / 2) := by
            rw [matX_ry_matX, matX_rzS_matX, neg_neg, neg_neg]
    calc rzS β * ry (γ / 2) * matX * (ry (-(γ / 2)) * rzS (-((δ + β) / 2))) * matX * rzS ((δ - β) / 2)
        = rzS β * ry (γ / 2) * (matX * (ry (-(γ / 2)) * rzS (-((δ + β) / 2))) * matX) * rzS ((δ - β) / 2) := by
          simp only [Matrix.mul_assoc]
      _ = rzS β * (ry (γ / 2) * ry (γ / 2)) * (rzS ((δ + β) / 2) * rzS ((δ - β) / 2)) := by
          rw [hXBX]; simp only [Matrix.mul_assoc]
      _ = rzS β * ry γ * rzS δ := by
          rw [ry_mul, rzS_mul]
          congr 2 <;> ring_nf
  have hV_eq : Complex.exp ((α : ℂ) * Complex.I) • (A * matX * B * matX * C) = V := by
    rw [hAXBXC, smul_smul]
    have hexp0 : Complex.exp ((α : ℂ) * Complex.I) * a = 1 := by
      dsimp only [a]; rw [← Complex.exp_add]
      have h0 : (α : ℂ) * Complex.I + ((-α : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [hexp0, one_smul]
  refine ⟨A, B, C, Ph, hA, hB, hC, hPh, ?_⟩
  -- Compare both sides as block-diagonal matrices indexed by qubit 0
  have hCNOT : (EG.CNOT (0 : Fin 2) 1).mat = ctrl0 matX := by
    ext x y
    show permMat (cnotPerm (0 : Fin 2) 1) x y = ctrl0 matX x y
    rw [Elem.permMat_apply, Elem.cnotPerm_apply (by decide : (0 : Fin 2) ≠ 1)]
    have hx := (show x = ![x 0, x 1] by funext i; fin_cases i <;> rfl)
    have hy := (show y = ![y 0, y 1] by funext i; fin_cases i <;> rfl)
    rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
      rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1
    all_goals
      rw [hx, hy, hx0, hx1, hy0, hy1]
      simp (config := { decide := true }) [ctrl0, matX, Matrix.of_apply]
  have hblk (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
      (onWire 1 M : Matrix Two Two ℂ) =
      Matrix.of fun x y => if x 0 = y 0 then M (x 1) (y 1) else 0 := by
    ext x y
    simp only [onWire, ctrlW, submatrix_apply, ctrl_apply, Matrix.of_apply]
    change (if (fun w : {k : Fin 2 // k ≠ 1} => x w.1) = (fun w => y w.1) then M (x 1) (y 1) else 0) = _
    have key : (fun w : {k : Fin 2 // k ≠ 1} => x w.1) = (fun w => y w.1) ↔ x 0 = y 0 := by
      constructor
      · intro h; exact congrFun h ⟨0, by decide⟩
      · intro h; funext ⟨k, hk⟩
        have hk0 : k = 0 := by fin_cases k <;> simp_all
        subst hk0; exact h
    by_cases h0 : x 0 = y 0
    · rw [ite_eq_left (key.2 h0), ite_eq_left h0]
    · rw [ite_eq_right (fun h => h0 (key.1 h)), ite_eq_right h0]
  have hblk0 : (onWire 0 Ph : Matrix Two Two ℂ) =
      Matrix.of fun x y => if x 0 = y 0 then
        ((if x 0 = 0 then (1 : ℂ) else Complex.exp ((α : ℂ) * Complex.I)) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) (x 1) (y 1) else 0 := by
    ext x y
    simp only [onWire, ctrlW, submatrix_apply, ctrl_apply, Ph, Matrix.diagonal_apply,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    change (if (fun w : {k : Fin 2 // k ≠ 0} => x w.1) = (fun w => y w.1) then
        if x 0 = y 0 then (if x 0 = 0 then 1 else Complex.exp (↑α * Complex.I)) else 0 else 0) = _
    have key : (fun w : {k : Fin 2 // k ≠ 0} => x w.1) = (fun w => y w.1) ↔ x 1 = y 1 := by
      constructor
      · intro h; exact congrFun h ⟨1, by decide⟩
      · intro h; funext ⟨k, hk⟩
        have hk1 : k = 1 := by fin_cases k <;> simp_all
        subst hk1; exact h
    by_cases h1 : x 1 = y 1
    · rw [ite_eq_left (key.2 h1), ite_eq_left h1]
      by_cases h0 : x 0 = y 0 <;> simp [h0]
    · rw [ite_eq_right (fun h => h1 (key.1 h)), ite_eq_right h1]
      split_ifs <;> simp
  have hbmul (f g : ZMod 2 → Matrix (ZMod 2) (ZMod 2) ℂ) :
      (Matrix.of fun x y : Two => if x 0 = y 0 then f (x 0) (x 1) (y 1) else 0) *
      (Matrix.of fun x y : Two => if x 0 = y 0 then g (x 0) (x 1) (y 1) else 0) =
      Matrix.of fun x y : Two => if x 0 = y 0 then (f (x 0) * g (x 0)) (x 1) (y 1) else 0 := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let e : Two ≃ ZMod 2 × ZMod 2 :=
      ⟨fun z => (z 0, z 1), fun p => ![p.1, p.2],
       fun z => by funext i; fin_cases i <;> rfl,
       fun p => by ext <;> rfl⟩
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    by_cases hxy : x 0 = y 0
    · rw [ite_eq_left hxy]
      rw [Finset.sum_eq_single (x 0)]
      · refine Finset.sum_congr rfl fun c _ => ?_
        simp [e, hxy]
      · intro r _ hr
        refine Finset.sum_eq_zero fun c _ => ?_
        simp [e, Ne.symm hr]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hxy]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun c _ => ?_
      by_cases hxr : x 0 = r
      · subst hxr; simp [e, hxy]
      · simp [e, hxr]
  have hctrl0_eq (M : Matrix (ZMod 2) (ZMod 2) ℂ) :
      ctrl0 M = Matrix.of fun x y : Two =>
        if x 0 = y 0 then (if x 0 = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else M) (x 1) (y 1) else 0 := by
    ext x y; simp only [ctrl0, Matrix.of_apply]
    split_ifs <;> simp [Matrix.one_apply, *]
  rw [hCNOT, hctrl0_eq V, hctrl0_eq matX, hblk A, hblk B, hblk C, hblk0]
  have h1 := hbmul (fun _ => A) (fun k => if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX)
  have h2 := hbmul (fun k => A * if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX) (fun _ => B)
  have h3 := hbmul (fun k => A * (if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX) * B)
    (fun k => if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX)
  have h4 := hbmul (fun k => A * (if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX) * B *
    (if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX)) (fun _ => C)
  have h5 := hbmul (fun k => A * (if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX) * B *
    (if k = 0 then (1 : Matrix (ZMod 2) (ZMod 2) ℂ) else matX) * C)
    (fun k => (if k = 0 then (1 : ℂ) else Complex.exp ((α : ℂ) * Complex.I)) •
      (1 : Matrix (ZMod 2) (ZMod 2) ℂ))
  rw [h1, h2, h3, h4, h5]
  ext x y
  simp only [Matrix.of_apply]
  by_cases hxy : x 0 = y 0
  · rw [ite_eq_left hxy, ite_eq_left hxy]
    by_cases h0 : x 0 = 0
    · simp only [ite_eq_left h0, Matrix.mul_one, one_smul, hABC]
    · simp only [ite_eq_right h0, Matrix.mul_smul, Matrix.mul_one, hV_eq]
  · rw [ite_eq_right hxy, ite_eq_right hxy]

theorem isApprox2Q_ctrl0 (hB : Cited.Boykin_Sec3) {V : Matrix (ZMod 2) (ZMod 2) ℂ}
    (hV : V ∈ unitaryGroup (ZMod 2) ℂ) : IsApprox2Q (ctrl0 V) := by
  obtain ⟨A, B, C, Ph, hA, hB', hC, hPh, heq⟩ := ctrl0_factor hV
  rw [heq]
  have h1 := onWire_mem_unitaryGroup 1 hA
  have h2 := EG.mat_mem_unitaryGroup (EG.CNOT (0 : Fin 2) 1)
  have h3 := onWire_mem_unitaryGroup 1 hB'
  have h4 := onWire_mem_unitaryGroup 1 hC
  have h5 := onWire_mem_unitaryGroup 0 hPh
  refine isApprox2Q_mul
    ((unitaryGroup Two ℂ).mul_mem
      ((unitaryGroup Two ℂ).mul_mem
        ((unitaryGroup Two ℂ).mul_mem
          ((unitaryGroup Two ℂ).mul_mem h1 h2) h3) h2) h4)
    h5 ?_ (isApprox2Q_onWire hB 0 hPh)
  refine isApprox2Q_mul
    ((unitaryGroup Two ℂ).mul_mem
      ((unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem h1 h2) h3) h2)
    h4 ?_ (isApprox2Q_onWire hB 1 hC)
  refine isApprox2Q_mul
    ((unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem h1 h2) h3)
    h2 ?_ (isApprox2Q_eg (.CNOT 0 1))
  refine isApprox2Q_mul ((unitaryGroup Two ℂ).mul_mem h1 h2) h3 ?_ (isApprox2Q_onWire hB 1 hB')
  exact isApprox2Q_mul h1 h2 (isApprox2Q_onWire hB 1 hA) (isApprox2Q_eg (.CNOT 0 1))

/-! ### Two-level unitaries on the three adjacent basis pairs and Givens elimination -/

/-- A `2 × 2` unitary embedded on distinct basis states `p` and `q` of `Two`. -/
def twoLevel (p q : Two) (G : Matrix (ZMod 2) (ZMod 2) ℂ) : Matrix Two Two ℂ :=
  Matrix.of fun x y =>
    if x = p then
      if y = p then G 0 0 else if y = q then G 0 1 else 0
    else if x = q then
      if y = p then G 1 0 else if y = q then G 1 1 else 0
    else if x = y then 1 else 0

theorem twoLevel_conjTranspose {p q : Two} (hpq : p ≠ q) (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (twoLevel p q G)ᴴ = twoLevel p q Gᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, twoLevel, Matrix.of_apply]
  by_cases hxp : x = p
  · subst hxp
    by_cases hyp : y = x
    · subst hyp; simp
    · by_cases hyq : y = q
      · subst hyq; simp [hpq.symm]
      · simp [hyp, hyq]
  · by_cases hxq : x = q
    · subst hxq
      by_cases hyp : y = p
      · subst hyp; simp [hpq.symm]
      · by_cases hyq : y = x
        · subst hyq; simp [hpq.symm]
        · simp [hyp, hyq]
    · by_cases hyp : y = p
      · subst hyp; simp [hxp, hxq]
      · by_cases hyq : y = q
        · subst hyq; simp [hxp, hxq]
        · by_cases hxy : x = y
          · subst hxy; simp [hxp, hxq]
          · simp [hxp, hxq, hyp, hyq, hxy, Ne.symm hxy]

theorem twoLevel_mul_eq {p q : Two} (hpq : p ≠ q) (G : Matrix (ZMod 2) (ZMod 2) ℂ)
    (U : Matrix Two Two ℂ) (x y : Two) :
    (twoLevel p q G * U) x y =
      if x = p then G 0 0 * U p y + G 0 1 * U q y
      else if x = q then G 1 0 * U p y + G 1 1 * U q y
      else U x y := by
  rw [Matrix.mul_apply]
  by_cases hxp : x = p
  · subst hxp
    rw [ite_eq_left rfl]
    have hsum : ∑ z : Two, twoLevel x q G x z * U z y =
        ∑ z ∈ ({x, q} : Finset Two), twoLevel x q G x z * U z y := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [twoLevel, hz.1, hz.2]
    rw [hsum, Finset.sum_pair hpq]
    simp [twoLevel, hpq.symm]
  · by_cases hxq : x = q
    · subst hxq
      rw [ite_eq_right hxp, ite_eq_left rfl]
      have hsum : ∑ z : Two, twoLevel p x G x z * U z y =
          ∑ z ∈ ({p, x} : Finset Two), twoLevel p x G x z * U z y := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        simp [twoLevel, hxp, hz.1, hz.2]
      rw [hsum, Finset.sum_pair hpq]
      simp [twoLevel, hpq.symm]
    · rw [ite_eq_right hxp, ite_eq_right hxq]
      rw [Finset.sum_eq_single x]
      · simp [twoLevel, hxp, hxq]
      · intro z _ hzx
        simp [twoLevel, hxp, hxq, Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ _) h

theorem twoLevel_10_11_eq_ctrl0 (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    twoLevel ![1, 0] ![1, 1] G = ctrl0 G := by
  ext x y
  have hx := (show x = ![x 0, x 1] by funext i; fin_cases i <;> rfl)
  have hy := (show y = ![y 0, y 1] by funext i; fin_cases i <;> rfl)
  rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1
  all_goals
    rw [hx, hy, hx0, hx1, hy0, hy1]
    simp (config := { decide := true }) [twoLevel, ctrl0, Matrix.of_apply]

theorem twoLevel_01_10_eq_conj (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    twoLevel ![0, 1] ![1, 0] G =
      (EG.CNOT (1 : Fin 2) 0).mat *
        ctrl0 (matX * G * matX) *
        (EG.CNOT (1 : Fin 2) 0).mat := by
  have hP : (EG.CNOT (1 : Fin 2) 0).mat = permMat (cnotPerm (1 : Fin 2) 0) := rfl
  rw [hP]
  have hsum : ∀ f : Two → ℂ, ∑ z : Two, f z =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    rw [show (Finset.univ : Finset Two) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
    simp [add_assoc]
  ext x y
  have hx := (show x = ![x 0, x 1] by funext i; fin_cases i <;> rfl)
  have hy := (show y = ![y 0, y 1] by funext i; fin_cases i <;> rfl)
  rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1
  all_goals
    rw [hx, hy, hx0, hx1, hy0, hy1]
    simp only [Matrix.mul_apply, hsum, sum_zmod2, twoLevel, ctrl0, matX, permMat,
      Matrix.of_apply, cnotPerm, dite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    simp (config := { decide := true })

theorem twoLevel_00_01_eq_conj (G : Matrix (ZMod 2) (ZMod 2) ℂ) :
    twoLevel ![0, 0] ![0, 1] G =
      onWire 0 matX * ctrl0 G * onWire 0 matX := by
  have hsum : ∀ f : Two → ℂ, ∑ z : Two, f z =
      f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    rw [show (Finset.univ : Finset Two) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
    simp [add_assoc]
  have hX0 (u v : Two) : (onWire 0 matX : Matrix Two Two ℂ) u v =
      if u 1 = v 1 then (if u 0 = v 0 then 0 else 1) else 0 := by
    simp only [onWire, ctrlW, submatrix_apply, ctrl_apply, matX, Matrix.of_apply]
    change (if (fun w : {k : Fin 2 // k ≠ 0} => u w.1) = (fun w => v w.1) then
        if u 0 = v 0 then 0 else 1 else 0) = _
    have key : (fun w : {k : Fin 2 // k ≠ 0} => u w.1) = (fun w => v w.1) ↔ u 1 = v 1 := by
      constructor
      · intro h; exact congrFun h ⟨1, by decide⟩
      · intro h; funext ⟨k, hk⟩
        have hk1 : k = 1 := by fin_cases k <;> simp_all
        subst hk1; exact h
    by_cases h1 : u 1 = v 1
    · rw [ite_eq_left (key.2 h1), ite_eq_left h1]
    · rw [ite_eq_right (fun h => h1 (key.1 h)), ite_eq_right h1]
  ext x y
  have hx := (show x = ![x 0, x 1] by funext i; fin_cases i <;> rfl)
  have hy := (show y = ![y 0, y 1] by funext i; fin_cases i <;> rfl)
  rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
    rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1
  all_goals
    rw [hx, hy, hx0, hx1, hy0, hy1]
    simp only [Matrix.mul_apply, hsum, twoLevel, ctrl0, hX0, Matrix.of_apply]
    simp (config := { decide := true })

theorem twoLevel_10_11_unitary_approx (hB : Cited.Boykin_Sec3)
    {G : Matrix (ZMod 2) (ZMod 2) ℂ} (hG : G ∈ unitaryGroup (ZMod 2) ℂ) :
    twoLevel ![1, 0] ![1, 1] G ∈ unitaryGroup Two ℂ ∧
      IsApprox2Q (twoLevel ![1, 0] ![1, 1] G) := by
  rw [twoLevel_10_11_eq_ctrl0]
  exact ⟨ctrl0_mem_unitaryGroup hG, isApprox2Q_ctrl0 hB hG⟩

theorem twoLevel_01_10_unitary_approx (hB : Cited.Boykin_Sec3)
    {G : Matrix (ZMod 2) (ZMod 2) ℂ} (hG : G ∈ unitaryGroup (ZMod 2) ℂ) :
    twoLevel ![0, 1] ![1, 0] G ∈ unitaryGroup Two ℂ ∧
      IsApprox2Q (twoLevel ![0, 1] ![1, 0] G) := by
  rw [twoLevel_01_10_eq_conj]
  have hP := EG.mat_mem_unitaryGroup (EG.CNOT (1 : Fin 2) 0)
  have hM : matX * G * matX ∈ unitaryGroup (ZMod 2) ℂ :=
    (unitaryGroup (ZMod 2) ℂ).mul_mem
      ((unitaryGroup (ZMod 2) ℂ).mul_mem matX_mem_unitaryGroup hG) matX_mem_unitaryGroup
  have hC := ctrl0_mem_unitaryGroup hM
  refine ⟨(unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem hP hC) hP, ?_⟩
  exact isApprox2Q_mul ((unitaryGroup Two ℂ).mul_mem hP hC) hP
    (isApprox2Q_mul hP hC (isApprox2Q_eg (.CNOT 1 0)) (isApprox2Q_ctrl0 hB hM))
    (isApprox2Q_eg (.CNOT 1 0))

theorem twoLevel_00_01_unitary_approx (hB : Cited.Boykin_Sec3)
    {G : Matrix (ZMod 2) (ZMod 2) ℂ} (hG : G ∈ unitaryGroup (ZMod 2) ℂ) :
    twoLevel ![0, 0] ![0, 1] G ∈ unitaryGroup Two ℂ ∧
      IsApprox2Q (twoLevel ![0, 0] ![0, 1] G) := by
  rw [twoLevel_00_01_eq_conj]
  have hP := onWire_mem_unitaryGroup 0 matX_mem_unitaryGroup
  have hC := ctrl0_mem_unitaryGroup hG
  refine ⟨(unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem hP hC) hP, ?_⟩
  exact isApprox2Q_mul ((unitaryGroup Two ℂ).mul_mem hP hC) hP
    (isApprox2Q_mul hP hC (isApprox2Q_onWire hB 0 matX_mem_unitaryGroup) (isApprox2Q_ctrl0 hB hG))
    (isApprox2Q_onWire hB 0 matX_mem_unitaryGroup)

/-- A `2 × 2` Givens unitary mapping `(a, b)` to `(√(|a|²+|b|²), 0)`. -/
theorem exists_givens (a b : ℂ) :
    ∃ G ∈ unitaryGroup (ZMod 2) ℂ,
      G 0 0 * a + G 0 1 * b = ((Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℝ) : ℂ) ∧
      G 1 0 * a + G 1 1 * b = 0 := by
  set r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) with hr_def
  by_cases hr : r = 0
  · have h0 : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 0 := by
      have hsq := Real.sq_sqrt (show 0 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 by positivity)
      rw [← hr_def, hr] at hsq; linarith
    have ha : a = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖])
    have hb : b = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖])
    refine ⟨1, (unitaryGroup (ZMod 2) ℂ).one_mem, ?_, ?_⟩
    · simp [ha, hb, hr]
    · simp [ha, hb]
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hrSq : (r : ℂ) ^ 2 = star a * a + star b * b := by
      have h1 : r ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [hr_def]; exact Real.sq_sqrt (by positivity)
      have ha : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hb : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [ha, hb, ← Complex.ofReal_add, ← h1, Complex.ofReal_pow]
    let G : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun i j =>
      if i = 0 then (if j = 0 then star a / r else star b / r)
      else (if j = 0 then -b / r else a / r)
    refine ⟨G, ?_, ?_, ?_⟩
    · rw [mem_unitaryGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, Matrix.star_apply, sum_zmod2, G, Matrix.of_apply,
        Matrix.one_apply]
      rcases zmod2_cases i with rfl | rfl <;> rcases zmod2_cases j with rfl | rfl <;>
        simp only [ite_true, show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide,
          ite_false, star_div₀, star_neg, star_star]
      · simp only [Complex.star_def, Complex.conj_ofReal] at hrSq ⊢
        field_simp [hrC]; linear_combination -hrSq
      · simp only [Complex.star_def, Complex.conj_ofReal]
        field_simp [hrC]; ring
      · simp only [Complex.star_def, Complex.conj_ofReal]
        field_simp [hrC]; ring
      · simp only [Complex.star_def, Complex.conj_ofReal] at hrSq ⊢
        field_simp [hrC]; linear_combination -hrSq
    · simp only [G, Matrix.of_apply, ite_true, show (1 : ZMod 2) ≠ 0 by decide, ite_false]
      field_simp [hrC]
      rw [hrSq]
    · simp only [G, Matrix.of_apply, show (1 : ZMod 2) ≠ 0 by decide, ite_false, ite_true]
      field_simp [hrC]; ring

/-- If a unitary matrix has `(p, p)` entry equal to `1`, all other entries in row `p` vanish. -/
theorem unitary_row_zero_of_diag_one {U : Matrix Two Two ℂ} (hU : U ∈ unitaryGroup Two ℂ)
    {p : Two} (hp : U p p = 1) {j : Two} (hjp : j ≠ p) : U p j = 0 := by
  have h1 : (U * Uᴴ) p p = 1 := by
    rw [← Matrix.star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have hsum : ∑ k : Two, ‖U p k‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Matrix.conjTranspose_apply, Complex.one_re] at hre
    convert hre using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hle : ‖U p p‖ ^ 2 + ‖U p j‖ ^ 2 ≤ ∑ k : Two, ‖U p k‖ ^ 2 := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : Two => ‖U p k‖ ^ 2)
      (s := {p, j}) (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hjp.symm] at hsub
  rw [hp, norm_one, one_pow, hsum] at hle
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖U p j‖])

/-- If a unitary matrix has column `p` vanishing everywhere except `p`, then `‖U p p‖ = 1`. -/
theorem unitary_col_norm_one {U : Matrix Two Two ℂ} (hU : U ∈ unitaryGroup Two ℂ)
    {p : Two} (hzero : ∀ i, i ≠ p → U i p = 0) : ‖U p p‖ = 1 := by
  have h1 : (Uᴴ * U) p p = 1 := by
    have := Unitary.star_mul_self_of_mem hU
    rw [Matrix.star_eq_conjTranspose] at this
    rw [this, Matrix.one_apply_eq]
  rw [Matrix.mul_apply, Finset.sum_eq_single p] at h1
  · simp only [Matrix.conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have hsq : ‖U p p‖ ^ 2 = 1 := by exact_mod_cast h1
    nlinarith [norm_nonneg (U p p)]
  · intro i _ hip; simp [hzero i hip]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Main theorem of this module:** Two-qubit Clifford+T universality up to global phase
(`Published.CliffordTUniversal`) follows from single-qubit universality (`Cited.Boykin_Sec3`). -/
theorem cliffordTUniversal_of_boykin (hB : Cited.Boykin_Sec3) : CliffordTUniversal := by
  intro U hU
  have hne10 : (![1, 0] : Two) ≠ ![1, 1] := by decide
  have hne01 : (![0, 1] : Two) ≠ ![1, 0] := by decide
  have hne00 : (![0, 0] : Two) ≠ ![0, 1] := by decide
  -- Step 1: eliminate (11, 00) using (10, 11)
  obtain ⟨G₁, hG₁, -, hz1⟩ := exists_givens (U ![1, 0] ![0, 0]) (U ![1, 1] ![0, 0])
  let T₁ := twoLevel ![1, 0] ![1, 1] G₁
  have hT₁u := (twoLevel_10_11_unitary_approx hB hG₁).1
  let U₁ := T₁ * U
  have hU₁ : U₁ ∈ unitaryGroup Two ℂ := (unitaryGroup Two ℂ).mul_mem hT₁u hU
  have hU₁_11_00 : U₁ ![1, 1] ![0, 0] = 0 := by
    change (twoLevel ![1, 0] ![1, 1] G₁ * U) ![1, 1] ![0, 0] = 0
    rw [twoLevel_mul_eq hne10]; simpa [hne10.symm] using hz1
  -- Step 2: eliminate (10, 00) using (01, 10)
  obtain ⟨G₂, hG₂, -, hz2⟩ := exists_givens (U₁ ![0, 1] ![0, 0]) (U₁ ![1, 0] ![0, 0])
  let T₂ := twoLevel ![0, 1] ![1, 0] G₂
  have hT₂u := (twoLevel_01_10_unitary_approx hB hG₂).1
  let U₂ := T₂ * U₁
  have hU₂ : U₂ ∈ unitaryGroup Two ℂ := (unitaryGroup Two ℂ).mul_mem hT₂u hU₁
  have hU₂_10_00 : U₂ ![1, 0] ![0, 0] = 0 := by
    change (twoLevel ![0, 1] ![1, 0] G₂ * U₁) ![1, 0] ![0, 0] = 0
    rw [twoLevel_mul_eq hne01]; simpa [hne01.symm] using hz2
  have hU₂_11_00 : U₂ ![1, 1] ![0, 0] = 0 := by
    change (twoLevel ![0, 1] ![1, 0] G₂ * U₁) ![1, 1] ![0, 0] = 0
    rw [twoLevel_mul_eq hne01]
    simp [show (![1, 1] : Two) ≠ ![0, 1] by decide, show (![1, 1] : Two) ≠ ![1, 0] by decide,
      hU₁_11_00]
  -- Step 3: eliminate (01, 00) using (00, 01), setting (00, 00) = 1
  obtain ⟨G₃, hG₃, hr_s3, hz3⟩ := exists_givens (U₂ ![0, 0] ![0, 0]) (U₂ ![0, 1] ![0, 0])
  let T₃ := twoLevel ![0, 0] ![0, 1] G₃
  have hT₃u := (twoLevel_00_01_unitary_approx hB hG₃).1
  let U₃ := T₃ * U₂
  have hU₃ : U₃ ∈ unitaryGroup Two ℂ := (unitaryGroup Two ℂ).mul_mem hT₃u hU₂
  have hU₃_01_00 : U₃ ![0, 1] ![0, 0] = 0 := by
    change (twoLevel ![0, 0] ![0, 1] G₃ * U₂) ![0, 1] ![0, 0] = 0
    rw [twoLevel_mul_eq hne00]; simpa [hne00.symm] using hz3
  have hU₃_10_00 : U₃ ![1, 0] ![0, 0] = 0 := by
    change (twoLevel ![0, 0] ![0, 1] G₃ * U₂) ![1, 0] ![0, 0] = 0
    rw [twoLevel_mul_eq hne00]
    simp [show (![1, 0] : Two) ≠ ![0, 0] by decide, show (![1, 0] : Two) ≠ ![0, 1] by decide,
      hU₂_10_00]
  have hU₃_11_00 : U₃ ![1, 1] ![0, 0] = 0 := by
    change (twoLevel ![0, 0] ![0, 1] G₃ * U₂) ![1, 1] ![0, 0] = 0
    rw [twoLevel_mul_eq hne00]
    simp [show (![1, 1] : Two) ≠ ![0, 0] by decide, show (![1, 1] : Two) ≠ ![0, 1] by decide,
      hU₂_11_00]
  have hU₃_00_00 : U₃ ![0, 0] ![0, 0] = 1 := by
    have hval : U₃ ![0, 0] ![0, 0] =
        ((Real.sqrt (‖U₂ ![0, 0] ![0, 0]‖ ^ 2 + ‖U₂ ![0, 1] ![0, 0]‖ ^ 2) : ℝ) : ℂ) := by
      change (twoLevel ![0, 0] ![0, 1] G₃ * U₂) ![0, 0] ![0, 0] = _
      rw [twoLevel_mul_eq hne00]; simpa using hr_s3
    have hnorm1 : ‖U₃ ![0, 0] ![0, 0]‖ = 1 := by
      apply unitary_col_norm_one hU₃
      intro i hi
      have hix := (show i = ![i 0, i 1] by funext k; fin_cases k <;> rfl)
      rcases zmod2_cases (i 0) with h0 | h0 <;> rcases zmod2_cases (i 1) with h1 | h1
      · rw [hix, h0, h1] at hi; exact absurd rfl hi
      · rw [hix, h0, h1]; exact hU₃_01_00
      · rw [hix, h0, h1]; exact hU₃_10_00
      · rw [hix, h0, h1]; exact hU₃_11_00
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm1
    rw [hval, hnorm1, Complex.ofReal_one]
  have hU₃_row0 : ∀ j : Two, j ≠ ![0, 0] → U₃ ![0, 0] j = 0 :=
    fun j hj => unitary_row_zero_of_diag_one hU₃ hU₃_00_00 hj
  -- Step 4: eliminate (11, 01) using (10, 11)
  obtain ⟨G₄, hG₄, -, hz4⟩ := exists_givens (U₃ ![1, 0] ![0, 1]) (U₃ ![1, 1] ![0, 1])
  let T₄ := twoLevel ![1, 0] ![1, 1] G₄
  have hT₄u := (twoLevel_10_11_unitary_approx hB hG₄).1
  let U₄ := T₄ * U₃
  have hU₄ : U₄ ∈ unitaryGroup Two ℂ := (unitaryGroup Two ℂ).mul_mem hT₄u hU₃
  have hU₄_00 : ∀ j : Two, U₄ ![0, 0] j = if j = ![0, 0] then 1 else 0 := by
    intro j
    change (twoLevel ![1, 0] ![1, 1] G₄ * U₃) ![0, 0] j = _
    rw [twoLevel_mul_eq hne10]
    simp only [show (![0, 0] : Two) ≠ ![1, 0] by decide, show (![0, 0] : Two) ≠ ![1, 1] by decide,
      ite_false]
    split_ifs with hj
    · subst hj; exact hU₃_00_00
    · exact hU₃_row0 j hj
  have hU₄_11_01 : U₄ ![1, 1] ![0, 1] = 0 := by
    change (twoLevel ![1, 0] ![1, 1] G₄ * U₃) ![1, 1] ![0, 1] = 0
    rw [twoLevel_mul_eq hne10]; simpa [hne10.symm] using hz4
  -- Step 5: eliminate (10, 01) using (01, 10), setting (01, 01) = 1
  obtain ⟨G₅, hG₅, hr5, hz5⟩ := exists_givens (U₄ ![0, 1] ![0, 1]) (U₄ ![1, 0] ![0, 1])
  let T₅ := twoLevel ![0, 1] ![1, 0] G₅
  have hT₅u := (twoLevel_01_10_unitary_approx hB hG₅).1
  let U₅ := T₅ * U₄
  have hU₅ : U₅ ∈ unitaryGroup Two ℂ := (unitaryGroup Two ℂ).mul_mem hT₅u hU₄
  have hU₅_00 : ∀ j : Two, U₅ ![0, 0] j = if j = ![0, 0] then 1 else 0 := by
    intro j
    change (twoLevel ![0, 1] ![1, 0] G₅ * U₄) ![0, 0] j = _
    rw [twoLevel_mul_eq hne01]
    simp only [show (![0, 0] : Two) ≠ ![0, 1] by decide, show (![0, 0] : Two) ≠ ![1, 0] by decide,
      ite_false]
    exact hU₄_00 j
  have hU₅_10_01 : U₅ ![1, 0] ![0, 1] = 0 := by
    change (twoLevel ![0, 1] ![1, 0] G₅ * U₄) ![1, 0] ![0, 1] = 0
    rw [twoLevel_mul_eq hne01]; simpa [hne01.symm] using hz5
  have hU₅_11_01 : U₅ ![1, 1] ![0, 1] = 0 := by
    change (twoLevel ![0, 1] ![1, 0] G₅ * U₄) ![1, 1] ![0, 1] = 0
    rw [twoLevel_mul_eq hne01]
    simp [show (![1, 1] : Two) ≠ ![0, 1] by decide, show (![1, 1] : Two) ≠ ![1, 0] by decide,
      hU₄_11_01]
  have hU₅_01_01 : U₅ ![0, 1] ![0, 1] = 1 := by
    have hval : U₅ ![0, 1] ![0, 1] =
        ((Real.sqrt (‖U₄ ![0, 1] ![0, 1]‖ ^ 2 + ‖U₄ ![1, 0] ![0, 1]‖ ^ 2) : ℝ) : ℂ) := by
      change (twoLevel ![0, 1] ![1, 0] G₅ * U₄) ![0, 1] ![0, 1] = _
      rw [twoLevel_mul_eq hne01]; simpa using hr5
    have hnorm1 : ‖U₅ ![0, 1] ![0, 1]‖ = 1 := by
      apply unitary_col_norm_one hU₅
      intro i hi
      have hix := (show i = ![i 0, i 1] by funext k; fin_cases k <;> rfl)
      rcases zmod2_cases (i 0) with h0 | h0 <;> rcases zmod2_cases (i 1) with h1 | h1
      · rw [hix, h0, h1]; simpa using hU₅_00 ![0, 1]
      · rw [hix, h0, h1] at hi; exact absurd rfl hi
      · rw [hix, h0, h1]; exact hU₅_10_01
      · rw [hix, h0, h1]; exact hU₅_11_01
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hnorm1
    rw [hval, hnorm1, Complex.ofReal_one]
  -- Now U₅ has first two rows and columns equal to I₂, so U₅ = ctrl0 W for W ∈ U(2)
  have hU₅_col0 : ∀ i : Two, i ≠ ![0, 0] → U₅ i ![0, 0] = 0 := by
    intro i hi
    have h1 := unitary_row_zero_of_diag_one (Unitary.star_mem hU₅)
      (by simpa [Matrix.star_apply] using congrArg star (hU₅_00 ![0, 0])) hi
    simpa [Matrix.star_apply] using congrArg star h1
  have hU₅_row1 : ∀ j : Two, j ≠ ![0, 1] → U₅ ![0, 1] j = 0 :=
    fun j hj => unitary_row_zero_of_diag_one hU₅ hU₅_01_01 hj
  let W : Matrix (ZMod 2) (ZMod 2) ℂ := Matrix.of fun a b => U₅ ![1, a] ![1, b]
  have hU₅_eq : U₅ = ctrl0 W := by
    ext x y
    have hx := (show x = ![x 0, x 1] by funext i; fin_cases i <;> rfl)
    have hy := (show y = ![y 0, y 1] by funext i; fin_cases i <;> rfl)
    rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
      rcases zmod2_cases (y 0) with hy0 | hy0 <;> rcases zmod2_cases (y 1) with hy1 | hy1
    all_goals rw [hx, hy, hx0, hx1, hy0, hy1]
    · simpa [ctrl0] using hU₅_00 ![0, 0]
    · simpa [ctrl0] using hU₅_00 ![0, 1]
    · simpa [ctrl0] using hU₅_00 ![1, 0]
    · simpa [ctrl0] using hU₅_00 ![1, 1]
    · simpa [ctrl0] using hU₅_row1 ![0, 0] (by decide)
    · simpa [ctrl0] using hU₅_01_01
    · simpa [ctrl0] using hU₅_row1 ![1, 0] (by decide)
    · simpa [ctrl0] using hU₅_row1 ![1, 1] (by decide)
    · simpa [ctrl0] using hU₅_col0 ![1, 0] (by decide)
    · simpa [ctrl0] using hU₅_10_01
    · simp [ctrl0, W]
    · simp [ctrl0, W]
    · simpa [ctrl0] using hU₅_col0 ![1, 1] (by decide)
    · simpa [ctrl0] using hU₅_11_01
    · simp [ctrl0, W]
    · simp [ctrl0, W]
  have hW : W ∈ unitaryGroup (ZMod 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext a b
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU₅) ![1, a]) ![1, b]
    rw [hU₅_eq] at h
    have hsum : ∀ f : Two → ℂ, ∑ z : Two, f z =
        f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
      intro f
      rw [show (Finset.univ : Finset Two) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} by decide]
      simp [add_assoc]
    simp only [Matrix.mul_apply, hsum, sum_zmod2, Matrix.star_apply, Matrix.one_apply,
      ctrl0, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
      simpa [show (1 : ZMod 2) ≠ 0 by decide, show (0 : ZMod 2) ≠ 1 by decide] using h
  -- Recover U = T₁ᴴ * T₂ᴴ * T₃ᴴ * T₄ᴴ * T₅ᴴ * U₅
  have hU_eq : U = T₁ᴴ * T₂ᴴ * T₃ᴴ * T₄ᴴ * T₅ᴴ * U₅ := by
    have hmul : ∀ {X Y : Matrix Two Two ℂ}, X ∈ unitaryGroup Two ℂ → Xᴴ * (X * Y) = Y := by
      intro X Y hX
      rw [← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem hX,
        Matrix.one_mul]
    simp only [U₅, U₄, U₃, U₂, U₁, Matrix.mul_assoc]
    rw [hmul hT₅u, hmul hT₄u, hmul hT₃u, hmul hT₂u, hmul hT₁u]
  rw [hU_eq, hU₅_eq]
  have ha1 := twoLevel_10_11_unitary_approx hB (Unitary.star_mem hG₁)
  have ha2 := twoLevel_01_10_unitary_approx hB (Unitary.star_mem hG₂)
  have ha3 := twoLevel_00_01_unitary_approx hB (Unitary.star_mem hG₃)
  have ha4 := twoLevel_10_11_unitary_approx hB (Unitary.star_mem hG₄)
  have ha5 := twoLevel_01_10_unitary_approx hB (Unitary.star_mem hG₅)
  change IsApprox2Q (T₁ᴴ * T₂ᴴ * T₃ᴴ * T₄ᴴ * T₅ᴴ * ctrl0 W)
  have ht1 : T₁ᴴ = twoLevel ![1, 0] ![1, 1] (star G₁) := twoLevel_conjTranspose hne10 G₁
  have ht2 : T₂ᴴ = twoLevel ![0, 1] ![1, 0] (star G₂) := twoLevel_conjTranspose hne01 G₂
  have ht3 : T₃ᴴ = twoLevel ![0, 0] ![0, 1] (star G₃) := twoLevel_conjTranspose hne00 G₃
  have ht4 : T₄ᴴ = twoLevel ![1, 0] ![1, 1] (star G₄) := twoLevel_conjTranspose hne10 G₄
  have ht5 : T₅ᴴ = twoLevel ![0, 1] ![1, 0] (star G₅) := twoLevel_conjTranspose hne01 G₅
  rw [ht1, ht2, ht3, ht4, ht5]
  have h1 := ha1.1; have h2 := ha2.1; have h3 := ha3.1; have h4 := ha4.1; have h5 := ha5.1
  have h6 := ctrl0_mem_unitaryGroup hW
  refine isApprox2Q_mul
    ((unitaryGroup Two ℂ).mul_mem
      ((unitaryGroup Two ℂ).mul_mem
        ((unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem h1 h2) h3) h4) h5)
    h6 ?_ (isApprox2Q_ctrl0 hB hW)
  refine isApprox2Q_mul
    ((unitaryGroup Two ℂ).mul_mem
      ((unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem h1 h2) h3) h4)
    h5 ?_ ha5.2
  refine isApprox2Q_mul
    ((unitaryGroup Two ℂ).mul_mem ((unitaryGroup Two ℂ).mul_mem h1 h2) h3)
    h4 ?_ ha4.2
  refine isApprox2Q_mul ((unitaryGroup Two ℂ).mul_mem h1 h2) h3 ?_ ha3.2
  exact isApprox2Q_mul h1 h2 ha1.2 ha2.2

end
end LinearQuerySynthesis.RandomSubcubic.Published
