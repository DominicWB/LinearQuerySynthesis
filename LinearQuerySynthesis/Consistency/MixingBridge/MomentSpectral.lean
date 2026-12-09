import LinearQuerySynthesis.Consistency.MixingBridge.MixingOrbit
import LinearQuerySynthesis.Consistency.MixingBridge.HaarSU
import LinearQuerySynthesis.Consistency.MixingBridge.DiamondHS
import LinearQuerySynthesis.Consistency.MixingU3
import LinearQuerySynthesis.Consistency.MixingU4
import LinearQuerySynthesis.Consistency.MixingU5
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Moment representation and local-to-global spectral comparison

This module proves:
1. The balanced `t`-copy conjugation representation `repU` on Hilbert-Schmidt
   matrix space `VecSpace τ t`, its unitarity, homomorphism, continuity, and
   scalar-phase invariance.
2. The local two-qubit edge embeddings `embedEdge a e : U(Two) →* U(Fin (2^a))`
   matching `Published.siteGate G11 a (11 * e + k)`.
3. Identification of the local `U(4)` Haar operator `localHaarOp a t e` with the
   local `SU(4)` Haar operator (via `RandomSubcubic.Published.integral_unitary_eq_specialUnitary` (`MixingBridge/HaarSU.lean`)),
   and its orthogonal projection properties.
4. Transfer of the Bourgain-Gamburd scalar eigenvalue bound `L < 22` and the
   idle lower bound `-9 / 11` (via `RandomSubcubic.Published.g11_local_eigenvalue` (`MixingBridge/MixingOrbit.lean`) and the
   finite-dimensional spectral theorem on `ker (localHaarOp a t e)`) to the
   local quadratic-form bounds on every adjacent edge `e`, and by averaging to
   the global walk step `globalGateOp` versus the Haar local step `globalHaarOp`.
5. Two-sided contraction of `(globalGateOp - globalHaarProj)^g` and
   identification with `walkTwirl (walk G11 a g) t - haarTwirl (2^a) t μ`.
-/

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Kronecker ComplexOrder

noncomputable section
namespace LinearQuerySynthesis.RandomSubcubic.Published
open Matrix Channels TwirlChannel TwirlTrace

local instance instMBMomentSpectralMeasGroupM (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance instMBMomentSpectralBorelGroupM (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩
local instance instMBMomentSpectralMeasUnitaryTwo : MeasurableSpace (Matrix.unitaryGroup Two ℂ) := borel _
local instance instMBMomentSpectralBorelUnitaryTwo : BorelSpace (Matrix.unitaryGroup Two ℂ) := ⟨rfl⟩
local instance instMBMomentSpectralMeasLocalSU : MeasurableSpace LocalSU := borel _
local instance instMBMomentSpectralBorelLocalSU : BorelSpace LocalSU := ⟨rfl⟩

/-! ### Section 1: Hilbert-Schmidt vectorization and unitary representation `repU` -/

/-- Hilbert-Schmidt space of `t`-copy matrices on `τ`, realized as `EuclideanSpace`. -/
abbrev VecSpace (τ : Type) (t : ℕ) := EuclideanSpace ℂ (Slots τ t × Slots τ t)

/-- Vectorization `Space τ t ≃ₗ[ℂ] VecSpace τ t`. -/
def vecOfMat {τ : Type} [Fintype τ] {t : ℕ} : Space τ t ≃ₗ[ℂ] VecSpace τ t where
  toFun X := WithLp.toLp 2 (fun p => X p.1 p.2)
  invFun v := Matrix.of fun r c => v (r, c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by ext r c; rfl
  right_inv v := by ext ⟨r, c⟩; rfl

theorem vecOfMat_apply {τ : Type} [Fintype τ] {t : ℕ} (X : Space τ t) (p : Slots τ t × Slots τ t) :
    vecOfMat X p = X p.1 p.2 := rfl

theorem vecOfMat_symm_apply {τ : Type} [Fintype τ] {t : ℕ} (v : VecSpace τ t) (r c : Slots τ t) :
    vecOfMat.symm v r c = v (r, c) := rfl

theorem inner_vecOfMat {τ : Type} [Fintype τ] {t : ℕ} (X Y : Space τ t) :
    ⟪vecOfMat X, vecOfMat Y⟫_ℂ = (Xᴴ * Y).trace := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [vecOfMat_apply, RCLike.inner_apply, Matrix.conjTranspose_apply, Complex.star_def,
    mul_comm]

theorem norm_sq_vecOfMat {τ : Type} [Fintype τ] {t : ℕ} (X : Space τ t) :
    ‖vecOfMat X‖ ^ 2 = ∑ p : Slots τ t × Slots τ t, ‖X p.1 p.2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; rfl

theorem conjMap_tensor_inner {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ)
    (U : Matrix.unitaryGroup τ ℂ) (X Y : Space τ t) :
    ⟪vecOfMat (conjMap (tensor U.1 t) X), vecOfMat (conjMap (tensor U.1 t) Y)⟫_ℂ =
      ⟪vecOfMat X, vecOfMat Y⟫_ℂ := by
  rw [inner_vecOfMat, inner_vecOfMat]
  have hU1 : (tensor U.1 t)ᴴ * tensor U.1 t = 1 := by
    rw [← tensor_star, ← tensor_mul]
    have hu : U.1ᴴ * U.1 = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
    rw [hu, tensor_one]
  change ((tensor U.1 t * X * (tensor U.1 t)ᴴ)ᴴ * (tensor U.1 t * Y * (tensor U.1 t)ᴴ)).trace = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc (tensor U.1 t * (Xᴴ * (tensor U.1 t)ᴴ) * (tensor U.1 t * Y * (tensor U.1 t)ᴴ)).trace
      = (tensor U.1 t * Xᴴ * ((tensor U.1 t)ᴴ * tensor U.1 t) * Y * (tensor U.1 t)ᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (tensor U.1 t * (Xᴴ * Y) * (tensor U.1 t)ᴴ).trace := by
          rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ((tensor U.1 t)ᴴ * (tensor U.1 t * (Xᴴ * Y))).trace := Matrix.trace_mul_comm _ _
    _ = (Xᴴ * Y).trace := by rw [← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- The balanced `t`-copy unitary representation `X ↦ U^{⊗t} X (U^{⊗t})ᴴ` on `VecSpace τ t`. -/
def repU {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ) (U : Matrix.unitaryGroup τ ℂ) :
    VecSpace τ t ≃ₗᵢ[ℂ] VecSpace τ t where
  toLinearEquiv :=
    { toFun := fun v => vecOfMat (conjMap (tensor U.1 t) (vecOfMat.symm v))
      invFun := fun v => vecOfMat (conjMap (tensor U.1ᴴ t) (vecOfMat.symm v))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul]
      left_inv := fun v => by
        have hU1 : U.1ᴴ * U.1 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
        simp only [LinearEquiv.symm_apply_apply]
        have h : conjMap (tensor U.1ᴴ t) (conjMap (tensor U.1 t) (vecOfMat.symm v)) =
            vecOfMat.symm v := by
          change tensor U.1ᴴ t * (tensor U.1 t * vecOfMat.symm v * (tensor U.1 t)ᴴ) *
            (tensor U.1ᴴ t)ᴴ = vecOfMat.symm v
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← tensor_mul, hU1, tensor_one,
            Matrix.one_mul, Matrix.mul_assoc, ← tensor_star, ← tensor_star, ← tensor_mul,
            Matrix.conjTranspose_conjTranspose, hU1, tensor_one, Matrix.mul_one]
        rw [h, LinearEquiv.apply_symm_apply]
      right_inv := fun v => by
        have hU2 : U.1 * U.1ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem U.2
        simp only [LinearEquiv.symm_apply_apply]
        have h : conjMap (tensor U.1 t) (conjMap (tensor U.1ᴴ t) (vecOfMat.symm v)) =
            vecOfMat.symm v := by
          change tensor U.1 t * (tensor U.1ᴴ t * vecOfMat.symm v * (tensor U.1ᴴ t)ᴴ) *
            (tensor U.1 t)ᴴ = vecOfMat.symm v
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← tensor_mul, hU2, tensor_one,
            Matrix.one_mul, Matrix.mul_assoc, ← tensor_star, ← tensor_star, ← tensor_mul,
            Matrix.conjTranspose_conjTranspose, hU2, tensor_one, Matrix.mul_one]
        rw [h, LinearEquiv.apply_symm_apply] }
  norm_map' v := by
    change ‖vecOfMat (conjMap (tensor U.1 t) (vecOfMat.symm v))‖ = ‖v‖
    have hsq : ‖vecOfMat (conjMap (tensor U.1 t) (vecOfMat.symm v))‖ ^ 2 = ‖v‖ ^ 2 := by
      have hin := conjMap_tensor_inner t U (vecOfMat.symm v) (vecOfMat.symm v)
      rw [LinearEquiv.apply_symm_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
      exact_mod_cast hin
    nlinarith [norm_nonneg (vecOfMat (conjMap (tensor U.1 t) (vecOfMat.symm v))), norm_nonneg v]

theorem repU_apply {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ)
    (U : Matrix.unitaryGroup τ ℂ) (v : VecSpace τ t) :
    repU t U v = vecOfMat (conjMap (tensor U.1 t) (vecOfMat.symm v)) := rfl

theorem repU_one {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ) (v : VecSpace τ t) :
    repU t 1 v = v := by
  rw [repU_apply]
  have h : conjMap (tensor (1 : Matrix τ τ ℂ) t) (vecOfMat.symm v) = vecOfMat.symm v := by
    change tensor (1 : Matrix τ τ ℂ) t * vecOfMat.symm v * (tensor (1 : Matrix τ τ ℂ) t)ᴴ = _
    rw [tensor_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  change vecOfMat (conjMap (tensor (1 : Matrix τ τ ℂ) t) (vecOfMat.symm v)) = v
  rw [h, LinearEquiv.apply_symm_apply]

theorem repU_mul {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ)
    (U V : Matrix.unitaryGroup τ ℂ) (v : VecSpace τ t) :
    repU t (U * V) v = repU t U (repU t V v) := by
  simp only [repU_apply, LinearEquiv.symm_apply_apply]
  congr 1
  change conjMap (tensor (U.1 * V.1) t) (vecOfMat.symm v) =
    conjMap (tensor U.1 t) (conjMap (tensor V.1 t) (vecOfMat.symm v))
  rw [tensor_mul, conjMap_mul]; rfl

theorem repU_inner_left {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ)
    (U : Matrix.unitaryGroup τ ℂ) (x y : VecSpace τ t) :
    ⟪repU t U x, y⟫_ℂ = ⟪x, repU t U⁻¹ y⟫_ℂ := by
  calc ⟪repU t U x, y⟫_ℂ
      = ⟪repU t U⁻¹ (repU t U x), repU t U⁻¹ y⟫_ℂ := ((repU t U⁻¹).inner_map_map _ _).symm
    _ = ⟪repU t (U⁻¹ * U) x, repU t U⁻¹ y⟫_ℂ := by rw [← repU_mul]
    _ = ⟪x, repU t U⁻¹ y⟫_ℂ := by rw [inv_mul_cancel, repU_one]

theorem tensor_smul {τ : Type} [Fintype τ] [DecidableEq τ] (c : ℂ) (A : Matrix τ τ ℂ) (t : ℕ) :
    tensor (c • A) t = (c ^ t) • tensor A t := by
  induction t with
  | zero =>
    rw [pow_zero, one_smul]; rfl
  | succ t ih =>
    ext x y
    change (c • A) x.1 y.1 * tensor (c • A) t x.2 y.2 =
      ((c ^ (t + 1)) • tensor A (t + 1)) x y
    rw [ih]
    change c * A x.1 y.1 * (c ^ t * tensor A t x.2 y.2) =
      c ^ (t + 1) * (A x.1 y.1 * tensor A t x.2 y.2)
    rw [pow_succ']
    ring

theorem repU_smul_eq {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ)
    (z : unitary ℂ) (U V : Matrix.unitaryGroup τ ℂ) (h : U.1 = z.1 • V.1) (v : VecSpace τ t) :
    repU t U v = repU t V v := by
  simp only [repU_apply, h]
  congr 1
  change tensor (z.1 • V.1) t * vecOfMat.symm v * (tensor (z.1 • V.1) t)ᴴ =
    tensor V.1 t * vecOfMat.symm v * (tensor V.1 t)ᴴ
  rw [tensor_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]
  have hz : star (z.1 ^ t) * z.1 ^ t = 1 := by
    rw [star_pow, ← mul_pow, Unitary.star_mul_self_of_mem z.2, one_pow]
  rw [hz, one_smul]

theorem continuous_tensor_mat {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ) :
    Continuous (fun A : Matrix τ τ ℂ => tensor A t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    apply continuous_pi; intro i; apply continuous_pi; intro j
    have h1 : Continuous (fun A : Matrix τ τ ℂ => A i.1 j.1) :=
      (continuous_apply j.1).comp (continuous_apply i.1)
    have h2 : Continuous (fun A : Matrix τ τ ℂ => tensor A t i.2 j.2) :=
      (continuous_apply j.2).comp ((continuous_apply i.2).comp ih)
    exact h1.mul h2

theorem continuous_repU {τ : Type} [Fintype τ] [DecidableEq τ] (t : ℕ) (v : VecSpace τ t) :
    Continuous (fun U : Matrix.unitaryGroup τ ℂ => repU t U v) := by
  have h1 : Continuous (fun U : Matrix.unitaryGroup τ ℂ =>
      conjMap (tensor U.1 t) (vecOfMat.symm v)) := by
    change Continuous (fun U : Matrix.unitaryGroup τ ℂ =>
      tensor U.1 t * vecOfMat.symm v * (tensor U.1 t)ᴴ)
    have ht : Continuous (fun U : Matrix.unitaryGroup τ ℂ => tensor U.1 t) :=
      (continuous_tensor_mat t).comp continuous_subtype_val
    exact (ht.mul continuous_const).mul ht.matrix_conjTranspose
  change Continuous (vecOfMat.toLinearMap ∘ fun U : Matrix.unitaryGroup τ ℂ =>
    conjMap (tensor U.1 t) (vecOfMat.symm v))
  exact vecOfMat.toLinearMap.continuous_of_finiteDimensional.comp h1

/-! ### Section 2: Local two-qubit edge embeddings -/

theorem pairGate_mul {a : ℕ} {l r : Fin a} (hlr : l ≠ r) (A B : Matrix Two Two ℂ) :
    pairGate l r (A * B) = pairGate l r A * pairGate l r B := by
  rw [pairGate_eq_ctrl hlr, pairGate_eq_ctrl hlr, pairGate_eq_ctrl hlr]
  have hc : ctrl (fun _ : PairRest l r => A * B) =
      ctrl (fun _ : PairRest l r => A) * ctrl (fun _ : PairRest l r => B) := by
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [ctrl_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hpq : p = q
    · subst hpq
      simp only [ite_true]
      rw [Finset.sum_eq_single p]
      · simp
      · intro s _ hs
        apply Finset.sum_eq_zero; intro z _
        simp [Ne.symm hs]
      · intro h; exact absurd (Finset.mem_univ p) h
    · rw [ite_eq_right hpq]
      symm
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro z _
      by_cases hps : p = s
      · subst hps; simp [hpq]
      · simp [hps]
  rw [hc, Matrix.submatrix_mul_equiv]

/-- Embedding of a two-qubit unitary on adjacent wires `(e, e + 1)` of an `a`-qubit register. -/
def embedEdge (a : ℕ) (e : Fin (a - 1)) :
    Matrix.unitaryGroup Two ℂ →* Matrix.unitaryGroup (Fin (2 ^ a)) ℂ where
  toFun U :=
    let l : Fin a := ⟨e.1, by omega⟩
    let r : Fin a := ⟨e.1 + 1, by omega⟩
    have hlr : l ≠ r := fun h => by have := congrArg Fin.val h; dsimp [l, r] at this; omega
    ⟨(pairGate l r U.1).submatrix (wordEquiv a).symm (wordEquiv a).symm,
      WCirc.submatrix_equiv_mem_unitaryGroup (pairGate_mem_unitaryGroup hlr U.2) _⟩
  map_one' := by
    apply Subtype.ext
    dsimp only
    rw [show (1 : Matrix.unitaryGroup Two ℂ).1 = 1 from rfl, pairGate_one,
      Matrix.submatrix_one_equiv]
    rfl
  map_mul' U V := by
    apply Subtype.ext
    dsimp only
    have hlr : (⟨e.1, by omega⟩ : Fin a) ≠ ⟨e.1 + 1, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [show (U * V).1 = U.1 * V.1 from rfl, pairGate_mul hlr,
      ← Matrix.submatrix_mul_equiv (pairGate _ _ U.1) (pairGate _ _ V.1)
        (wordEquiv a).symm (wordEquiv a).symm (wordEquiv a).symm]
    rfl

theorem continuous_embedEdge (a : ℕ) (e : Fin (a - 1)) : Continuous (embedEdge a e) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro x; apply continuous_pi; intro y
  change Continuous (fun U : Matrix.unitaryGroup Two ℂ =>
    if ∀ k : Fin a, k ≠ ⟨e.1, by omega⟩ → k ≠ ⟨e.1 + 1, by omega⟩ →
        (wordEquiv a).symm x k = (wordEquiv a).symm y k
    then U.1 ![(wordEquiv a).symm x ⟨e.1, by omega⟩, (wordEquiv a).symm x ⟨e.1 + 1, by omega⟩]
             ![(wordEquiv a).symm y ⟨e.1, by omega⟩, (wordEquiv a).symm y ⟨e.1 + 1, by omega⟩]
    else 0)
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)
  · exact continuous_const

theorem embedEdge_g11 (a : ℕ) (e : Fin (a - 1)) (k : Fin 11) :
    (embedEdge a e ⟨G11 k, g11_mem_unitaryGroup k⟩).1 = siteGate G11 a (11 * e.1 + k.1) := by
  have he := e.2
  have hk := k.2
  have hlt : (11 * e.1 + k.1) / 11 + 1 < a := by omega
  have hdiv : (11 * e.1 + k.1) / 11 = e.1 := by omega
  have hmod : Fin.ofNat 11 (11 * e.1 + k.1) = k := by
    apply Fin.ext
    change (11 * e.1 + k.1) % 11 = k.1
    omega
  have hl : (⟨(11 * e.1 + k.1) / 11, by omega⟩ : Fin a) = ⟨e.1, by omega⟩ := Fin.ext hdiv
  have hr : (⟨(11 * e.1 + k.1) / 11 + 1, hlt⟩ : Fin a) = ⟨e.1 + 1, by omega⟩ :=
    Fin.ext (by simp [hdiv])
  unfold siteGate embedEdge
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, dite_eq_left hlt, hl, hr, hmod]

/-- Local `U(4)` representation on edge `e` of `a` qubits. -/
def localRepU (a t : ℕ) (e : Fin (a - 1)) (U : Matrix.unitaryGroup Two ℂ) :
    VecSpace (Fin (2 ^ a)) t ≃ₗᵢ[ℂ] VecSpace (Fin (2 ^ a)) t :=
  repU t (embedEdge a e U)

/-- Local `SU(4)` representation on edge `e` of `a` qubits. -/
def localRepSU (a t : ℕ) (e : Fin (a - 1)) (g : LocalSU) :
    VecSpace (Fin (2 ^ a)) t ≃ₗᵢ[ℂ] VecSpace (Fin (2 ^ a)) t :=
  localRepU a t e (suToU g)

theorem continuous_localRepU (a t : ℕ) (e : Fin (a - 1)) (v : VecSpace (Fin (2 ^ a)) t) :
    Continuous (fun U => localRepU a t e U v) :=
  (continuous_repU t v).comp (continuous_embedEdge a e)

theorem continuous_localRepSU (a t : ℕ) (e : Fin (a - 1)) (v : VecSpace (Fin (2 ^ a)) t) :
    Continuous (fun g => localRepSU a t e g v) :=
  (continuous_localRepU a t e v).comp (continuous_induced_rng.mpr continuous_subtype_val)

theorem localRepU_phaseMul (a t : ℕ) (e : Fin (a - 1)) (z : unitary ℂ) (g : LocalSU)
    (v : VecSpace (Fin (2 ^ a)) t) :
    localRepU a t e (phaseMul Two (z, g)) v = localRepSU a t e g v := by
  apply repU_smul_eq t z _ (embedEdge a e (suToU g))
  ext x y
  simp only [embedEdge, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply, pairGate,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  change (if _ then (z.1 • g.1) _ _ else 0) = z.1 * if _ then g.1 _ _ else 0
  split_ifs <;> simp

private theorem suToU_inv (g : LocalSU) : suToU g⁻¹ = (suToU g)⁻¹ :=
  Subtype.ext rfl

/-! ### Section 3: Local operators `T_e`, `P_e`, and local spectral comparison -/

/-- Local eleven-slot gate operator `T_e = (1/11) ∑_k ρ_e(liftSlot k)` on edge `e`. -/
def localGateOp (a t : ℕ) (e : Fin (a - 1)) :
    VecSpace (Fin (2 ^ a)) t →ₗ[ℂ] VecSpace (Fin (2 ^ a)) t :=
  ((11 : ℂ)⁻¹) • ∑ k : Fin 11, (localRepSU a t e (liftSlot k)).toLinearEquiv.toLinearMap

theorem localGateOp_isSymmetric (a t : ℕ) (e : Fin (a - 1)) :
    (localGateOp a t e).IsSymmetric := by
  intro x y
  simp only [localGateOp, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  have h11 : starRingEnd ℂ ((11 : ℂ)⁻¹) = (11 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  rw [h11]
  congr 1
  have heach (k : Fin 11) :
      ⟪localRepSU a t e (liftSlot k) x, y⟫_ℂ =
        ⟪x, localRepSU a t e (liftSlot (inversePerm k)) y⟫_ℂ := by
    have h1 : ⟪localRepSU a t e (liftSlot k) x, y⟫_ℂ =
        ⟪x, localRepSU a t e (liftSlot k)⁻¹ y⟫_ℂ := by
      dsimp only [localRepSU, localRepU]
      rw [repU_inner_left, ← map_inv, ← suToU_inv]
    rw [h1, liftSlot_inv]; rfl
  simp only [heach]
  exact Equiv.sum_comp inversePerm (fun k => ⟪x, localRepSU a t e (liftSlot k) y⟫_ℂ)

/-- Local Haar projector `P_e = ∫_{U(4)} ρ_e(U) dμ_U` on edge `e`. -/
def localHaarOp (a t : ℕ) (e : Fin (a - 1)) :
    VecSpace (Fin (2 ^ a)) t →ₗ[ℂ] VecSpace (Fin (2 ^ a)) t where
  toFun v := ∫ U : Matrix.unitaryGroup Two ℂ, localRepU a t e U v ∂(haarProb _)
  map_add' x y := by
    have hx := (continuous_localRepU a t e x).integrable_of_hasCompactSupport
      (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
    have hy := (continuous_localRepU a t e y).integrable_of_hasCompactSupport
      (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
    simpa only [map_add] using integral_add hx hy
  map_smul' c x := by
    simpa only [map_smul, RingHom.id_apply] using integral_smul c _

theorem localHaarOp_eq_su (a t : ℕ) (e : Fin (a - 1)) (v : VecSpace (Fin (2 ^ a)) t) :
    localHaarOp a t e v = ∫ g : LocalSU, localRepSU a t e g v ∂(haarProb LocalSU) :=
  integral_unitary_eq_specialUnitary (haarProb _) (haarProb LocalSU)
    (fun U => localRepU a t e U v) (continuous_localRepU a t e v)
    (fun z g => localRepU_phaseMul a t e z g v)

theorem localHaarOp_isSymmetric (a t : ℕ) (e : Fin (a - 1)) :
    (localHaarOp a t e).IsSymmetric := by
  intro x y
  rw [localHaarOp_eq_su, localHaarOp_eq_su]
  have hx := (continuous_localRepSU a t e x).integrable_of_hasCompactSupport
    (μ := haarProb LocalSU) (HasCompactSupport.of_compactSpace _)
  have hy := (continuous_localRepSU a t e y).integrable_of_hasCompactSupport
    (μ := haarProb LocalSU) (HasCompactSupport.of_compactSpace _)
  have hL : ⟪∫ g : LocalSU, localRepSU a t e g x ∂(haarProb LocalSU), y⟫_ℂ =
      ∫ g : LocalSU, ⟪localRepSU a t e g x, y⟫_ℂ ∂(haarProb LocalSU) := by
    have hconj := congrArg (starRingEnd ℂ)
      (ContinuousLinearMap.integral_comp_comm (innerSL ℂ y) hx)
    simp only [innerSL_apply_apply, inner_conj_symm] at hconj
    rw [← hconj]
    have hstep : (starRingEnd ℂ) (∫ g : LocalSU, ⟪y, localRepSU a t e g x⟫_ℂ ∂(haarProb LocalSU)) =
        ∫ g : LocalSU, (starRingEnd ℂ) ⟪y, localRepSU a t e g x⟫_ℂ ∂(haarProb LocalSU) :=
      integral_conj.symm
    simpa only [inner_conj_symm] using hstep
  have hR : ⟪x, ∫ g : LocalSU, localRepSU a t e g y ∂(haarProb LocalSU)⟫_ℂ =
      ∫ g : LocalSU, ⟪x, localRepSU a t e g y⟫_ℂ ∂(haarProb LocalSU) := by
    simpa only [innerSL_apply_apply] using
      (ContinuousLinearMap.integral_comp_comm (innerSL ℂ x) hy).symm
  rw [hL, hR]
  have heq : (fun g : LocalSU => ⟪localRepSU a t e g x, y⟫_ℂ) =
      fun g : LocalSU => ⟪x, localRepSU a t e g⁻¹ y⟫_ℂ := by
    funext g
    dsimp only [localRepSU, localRepU]
    rw [repU_inner_left, ← map_inv, ← suToU_inv]
  rw [heq]
  exact integral_inv_eq_self (fun g : LocalSU => ⟪x, localRepSU a t e g y⟫_ℂ) (haarProb LocalSU)

theorem localRepSU_comp_localHaarOp (a t : ℕ) (e : Fin (a - 1)) (h : LocalSU)
    (v : VecSpace (Fin (2 ^ a)) t) :
    localRepSU a t e h (localHaarOp a t e v) = localHaarOp a t e v := by
  rw [localHaarOp_eq_su]
  have hv := (continuous_localRepSU a t e v).integrable_of_hasCompactSupport
    (μ := haarProb LocalSU) (HasCompactSupport.of_compactSpace _)
  change (localRepSU a t e h).toContinuousLinearEquiv.toContinuousLinearMap
    (∫ g : LocalSU, localRepSU a t e g v ∂(haarProb LocalSU)) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hv]
  have hmul : ∀ g : LocalSU, localRepSU a t e h (localRepSU a t e g v) =
      localRepSU a t e (h * g) v := by
    intro g; dsimp only [localRepSU, localRepU]
    rw [← repU_mul, ← map_mul]; rfl
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    hmul] using integral_mul_left_eq_self (μ := haarProb LocalSU)
    (fun g : LocalSU => localRepSU a t e g v) h

theorem localHaarOp_comp_localRepSU (a t : ℕ) (e : Fin (a - 1)) (h : LocalSU)
    (v : VecSpace (Fin (2 ^ a)) t) :
    localHaarOp a t e (localRepSU a t e h v) = localHaarOp a t e v := by
  rw [localHaarOp_eq_su, localHaarOp_eq_su]
  have hmul : ∀ g : LocalSU, localRepSU a t e g (localRepSU a t e h v) =
      localRepSU a t e (g * h) v := by
    intro g; dsimp only [localRepSU, localRepU]
    rw [← repU_mul, ← map_mul]; rfl
  simpa only [hmul] using integral_mul_right_eq_self (μ := haarProb LocalSU)
    (fun g : LocalSU => localRepSU a t e g v) h

theorem localHaarOp_idemp (a t : ℕ) (e : Fin (a - 1)) (v : VecSpace (Fin (2 ^ a)) t) :
    localHaarOp a t e (localHaarOp a t e v) = localHaarOp a t e v := by
  rw [localHaarOp_eq_su (v := localHaarOp a t e v)]
  simp only [localRepSU_comp_localHaarOp, integral_const, probReal_univ, one_smul]

theorem localGateOp_comp_localHaarOp (a t : ℕ) (e : Fin (a - 1)) (v : VecSpace (Fin (2 ^ a)) t) :
    localGateOp a t e (localHaarOp a t e v) = localHaarOp a t e v := by
  simp only [localGateOp, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, localRepSU_comp_localHaarOp,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

theorem localHaarOp_comp_localGateOp (a t : ℕ) (e : Fin (a - 1)) (v : VecSpace (Fin (2 ^ a)) t) :
    localHaarOp a t e (localGateOp a t e v) = localHaarOp a t e v := by
  simp only [localGateOp, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, localHaarOp_comp_localRepSU,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

/-- For any self-adjoint operator on a finite-dimensional complex inner product space,
if every nonzero eigenvector has real eigenvalue in `[lo, hi]`, then its quadratic form lies
in `[lo * ‖w‖^2, hi * ‖w‖^2]`. -/
private theorem isSymmetric_quad_bounds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (hA : LinearMap.IsSymmetric (𝕜 := ℂ) A)
    {lo hi : ℝ} (hev : ∀ (v : E) (μ : ℝ), v ≠ 0 → A v = (μ : ℂ) • v → lo ≤ μ ∧ μ ≤ hi) (w : E) :
    lo * ‖w‖ ^ 2 ≤ (⟪w, A w⟫_ℂ).re ∧ (⟪w, A w⟫_ℂ).re ≤ hi * ‖w‖ ^ 2 := by
  let n := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin n) ℂ E := hA.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hA.eigenvalues rfl
  have hbi_inner (i : Fin n) : ⟪b i, b i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_cast
  have hev_b (i : Fin n) : lo ≤ ev i ∧ ev i ≤ hi := by
    have hne : b i ≠ 0 := by
      intro h0
      have h1 := b.orthonormal.1 i
      rw [h0, norm_zero] at h1; norm_num at h1
    exact hev (b i) (ev i) hne (hA.apply_eigenvectorBasis rfl i)
  have hw_exp : w = ∑ i : Fin n, ⟪b i, w⟫_ℂ • b i := (b.sum_repr' w).symm
  have hAw_exp : A w = ∑ i : Fin n, (⟪b i, w⟫_ℂ * (ev i : ℂ)) • b i := by
    conv_lhs => rw [hw_exp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAb : A (b i) = (ev i : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
    rw [map_smul, hAb, smul_smul]
  have hinner : ⟪w, A w⟫_ℂ = ∑ i : Fin n, (ev i : ℂ) * ((‖⟪b i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hstep : ⟪w, A w⟫_ℂ =
        ⟪∑ i : Fin n, ⟪b i, w⟫_ℂ • b i, ∑ i : Fin n, (⟪b i, w⟫_ℂ * (ev i : ℂ)) • b i⟫_ℂ := by
      rw [← hw_exp, ← hAw_exp]
    rw [hstep, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, hbi_inner i, mul_one]
      have hsq : starRingEnd ℂ ⟪b i, w⟫_ℂ * ⟪b i, w⟫_ℂ = ((‖⟪b i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      linear_combination (ev i : ℂ) * hsq
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hji.symm, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hquad : (⟪w, A w⟫_ℂ).re = ∑ i : Fin n, ev i * ‖⟪b i, w⟫_ℂ‖ ^ 2 := by
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hparseval : ∑ i : Fin n, ‖⟪b i, w⟫_ℂ‖ ^ 2 = ‖w‖ ^ 2 := b.sum_sq_norm_inner_right w
  rw [hquad, ← hparseval, Finset.mul_sum, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hev_b i).1 (sq_nonneg _)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hev_b i).2 (sq_nonneg _)

/-- Abstract orthogonal-projection spectral comparison: for self-adjoint operators `P, T`
with `P^2 = P`, `T P = P T = P`, if every nonzero eigenvector of `T` in `ker P` has real
eigenvalue in `[lo, hi]` with `lo ≤ 1`, then `(1 - hi) Re ⟪x, x - P x⟫ ≤ Re ⟪x, x - T x⟫`
and `lo ‖x‖^2 ≤ Re ⟪x, T x⟫`. -/
private theorem proj_comparison_of_ker_eig {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {P T : E →ₗ[ℂ] E}
    (hPs : P.IsSymmetric) (hTs : T.IsSymmetric)
    (hPP : ∀ v, P (P v) = P v) (hTP : ∀ v, T (P v) = P v) (hPT : ∀ v, P (T v) = P v)
    {lo hi : ℝ} (hlo1 : lo ≤ 1)
    (hev : ∀ (v : E) (μ : ℝ), v ≠ 0 → P v = 0 → T v = (μ : ℂ) • v → lo ≤ μ ∧ μ ≤ hi) (x : E) :
    (1 - hi) * (⟪x, x - P x⟫_ℂ).re ≤ (⟪x, x - T x⟫_ℂ).re ∧
    lo * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
  let W : Submodule ℂ E := LinearMap.ker P
  have hT_maps : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [hPT, hw]
  let TW : W →ₗ[ℂ] W := T.restrict hT_maps
  have hTW_symm : LinearMap.IsSymmetric (𝕜 := ℂ) TW := fun (u v : W) => hTs u.1 v.1
  have hevW : ∀ (v : W) (μ : ℝ), v ≠ 0 → TW v = (μ : ℂ) • v → lo ≤ μ ∧ μ ≤ hi := by
    intro v μ hv heigW
    exact hev v.1 μ (fun h0 => hv (Subtype.ext h0)) (LinearMap.mem_ker.mp v.2)
      (congrArg Subtype.val heigW)
  let px := P x
  let wx : E := x - P x
  have hwx_mem : wx ∈ W := by
    rw [LinearMap.mem_ker]
    change P (x - P x) = 0
    rw [map_sub, hPP, sub_self]
  let w : W := ⟨wx, hwx_mem⟩
  have horth_pw : ∀ u ∈ W, ⟪px, u⟫_ℂ = 0 := by
    intro u hu
    calc ⟪P x, u⟫_ℂ = ⟪x, P u⟫_ℂ := hPs x u
      _ = ⟪x, 0⟫_ℂ := by rw [LinearMap.mem_ker.mp hu]
      _ = 0 := inner_zero_right x
  have hpx_w : ⟪px, wx⟫_ℂ = 0 := horth_pw wx hwx_mem
  have hw_px : ⟪wx, px⟫_ℂ = 0 := by rw [← inner_conj_symm, hpx_w, map_zero]
  have hpx_Tw : ⟪px, T wx⟫_ℂ = 0 := horth_pw (T wx) (hT_maps wx hwx_mem)
  have hx_eq : x = px + wx := (add_sub_cancel _ _).symm
  have hnorm_split : ‖x‖ ^ 2 = ‖px‖ ^ 2 + ‖wx‖ ^ 2 := by
    conv_lhs => rw [hx_eq]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero px wx hpx_w
  have hinner_T : (⟪x, T x⟫_ℂ).re = ‖px‖ ^ 2 + (⟪w, TW w⟫_ℂ).re := by
    have hTx : T x = px + T wx := by
      conv_lhs => rw [hx_eq]
      rw [map_add, hTP]
    have hstep : ⟪x, T x⟫_ℂ = ⟪px + wx, px + T wx⟫_ℂ := by rw [← hx_eq, ← hTx]
    rw [hstep, inner_add_left, inner_add_right, inner_add_right, hpx_Tw, hw_px, add_zero, zero_add]
    have h1 : (⟪px, px⟫_ℂ).re = ‖px‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    simp only [Complex.add_re, h1]
    rfl
  have hinner_P : (⟪x, x - P x⟫_ℂ).re = ‖wx‖ ^ 2 := by
    change (⟪x, wx⟫_ℂ).re = ‖wx‖ ^ 2
    conv_lhs => rw [hx_eq]
    rw [inner_add_left, hpx_w, zero_add, inner_self_eq_norm_sq_to_K]; norm_cast
  have hinner_IT : (⟪x, x - T x⟫_ℂ).re = ‖wx‖ ^ 2 - (⟪w, TW w⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re, hinner_T]
    have hx_re : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hx_re, hnorm_split]; ring
  obtain ⟨hlo, hhi⟩ := isSymmetric_quad_bounds hTW_symm hevW w
  have hw_norm : ‖w‖ = ‖wx‖ := rfl
  rw [hw_norm] at hlo hhi
  rw [hinner_P, hinner_IT, hinner_T, hnorm_split]
  constructor
  · nlinarith
  · nlinarith [sq_nonneg ‖px‖]

/-- Local quadratic-form comparison on edge `e`: from the Bourgain-Gamburd scalar bound `L < 22`
on `liftSlot`, we obtain both the upper Dirichlet comparison with `δ = 1 - L / 22` and the
idle lower bound `-9 / 11`. -/
theorem local_spectral_comparison (a t : ℕ) (e : Fin (a - 1))
    (L : ℝ) (hL : L < 22)
    (hBG : ∀ (μ : Measure LocalSU) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
      ∀ (f : LocalSU → ℂ), Continuous f → MemLp f 2 μ → ¬(f =ᵐ[μ] 0) →
        (∫ g, f g ∂μ) = 0 → ∀ b : ℝ,
        (∀ g, (∑ j, (f (liftSlot j * g) + f ((liftSlot j)⁻¹ * g))) = (b : ℂ) * f g) →
        b ≤ L)
    (x : VecSpace (Fin (2 ^ a)) t) :
    (1 - L / 22) * (⟪x, x - localHaarOp a t e x⟫_ℂ).re ≤
      (⟪x, x - localGateOp a t e x⟫_ℂ).re ∧
    -(9 / 11 : ℝ) * ‖x‖ ^ 2 ≤ (⟪x, localGateOp a t e x⟫_ℂ).re := by
  refine proj_comparison_of_ker_eig
    (localHaarOp_isSymmetric a t e) (localGateOp_isSymmetric a t e)
    (localHaarOp_idemp a t e) (localGateOp_comp_localHaarOp a t e)
    (localHaarOp_comp_localGateOp a t e) (by norm_num : -(9 / 11 : ℝ) ≤ 1) ?_ x
  intro v μ hv_ne hPv heigT
  have horth : ∀ u : VecSpace (Fin (2 ^ a)) t,
      (∀ g : LocalSU, localRepSU a t e g u = u) → ⟪u, v⟫_ℂ = 0 := by
    intro u hu
    have hPu : localHaarOp a t e u = u := by
      rw [localHaarOp_eq_su]
      simp only [hu, integral_const, probReal_univ, one_smul]
    calc ⟪u, v⟫_ℂ
        = ⟪localHaarOp a t e u, v⟫_ℂ := by rw [hPu]
      _ = ⟪u, localHaarOp a t e v⟫_ℂ := localHaarOp_isSymmetric a t e u v
      _ = ⟪u, 0⟫_ℂ := by rw [hPv]
      _ = 0 := inner_zero_right u
  have heig_sum : (∑ k : Fin 11, localRepSU a t e (liftSlot k) v) = ((11 * μ : ℝ) : ℂ) • v := by
    have h11 := congrArg (fun z : VecSpace (Fin (2 ^ a)) t => (11 : ℂ) • z) heigT
    simp only [localGateOp, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, smul_smul] at h11
    rw [mul_inv_cancel₀ (by norm_num : (11 : ℂ) ≠ 0), one_smul] at h11
    simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using h11
  have hone : ∀ z, localRepSU a t e 1 z = z := fun z => by
    dsimp only [localRepSU, localRepU]
    have h1 : embedEdge a e (suToU 1) = 1 := by
      change embedEdge a e 1 = 1; exact map_one _
    rw [h1, repU_one]
  have hact : ∀ g h z, localRepSU a t e (g * h) z =
      localRepSU a t e g (localRepSU a t e h z) := fun g h z => by
    dsimp only [localRepSU, localRepU]
    have hm : embedEdge a e (suToU (g * h)) =
        embedEdge a e (suToU g) * embedEdge a e (suToU h) := by
      rw [← map_mul]; rfl
    rw [hm, repU_mul]
  have hloc := g11_local_eigenvalue (localRepSU a t e) hone (haarProb LocalSU)
    (continuous_localRepSU a t e) hact L hL (hBG (haarProb LocalSU))
    v hv_ne horth (11 * μ) heig_sum
  have hdiv : (11 * μ) / 11 = μ := by ring
  rw [hdiv] at hloc
  exact ⟨by linarith [hloc.1], hloc.2.1⟩

/-! ### Section 4: Global operators `M`, `M_H`, `P_Haar`, edge sum, and walk powers -/

/-- Global one-step finite-gate operator `M = (a - 1)⁻¹ ∑_e T_e`. -/
def globalGateOp (a t : ℕ) : VecSpace (Fin (2 ^ a)) t →ₗ[ℂ] VecSpace (Fin (2 ^ a)) t :=
  (((a - 1 : ℕ) : ℂ)⁻¹) • ∑ e : Fin (a - 1), localGateOp a t e

/-- Global one-step Haar local-walk operator `M_H = (a - 1)⁻¹ ∑_e P_e`. -/
def globalHaarOp (a t : ℕ) : VecSpace (Fin (2 ^ a)) t →ₗ[ℂ] VecSpace (Fin (2 ^ a)) t :=
  (((a - 1 : ℕ) : ℂ)⁻¹) • ∑ e : Fin (a - 1), localHaarOp a t e

/-- Global Haar projector `P_Haar` on `VecSpace (Fin (2^a)) t`. -/
def globalHaarProj (a t : ℕ) : VecSpace (Fin (2 ^ a)) t →ₗ[ℂ] VecSpace (Fin (2 ^ a)) t :=
  vecOfMat.toLinearMap ∘ₗ haarTwirl (2 ^ a) t (haarProb (HaarMatrix.GroupM (2 ^ a))) ∘ₗ
    vecOfMat.symm.toLinearMap

theorem globalHaarProj_apply_eq (a t : ℕ)
    (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (v : VecSpace (Fin (2 ^ a)) t) :
    globalHaarProj a t v = vecOfMat (haarTwirl (2 ^ a) t μ (vecOfMat.symm v)) := by
  have hμ : μ = haarProb (HaarMatrix.GroupM (2 ^ a)) := eq_haarProb_of_rightInvariant μ
  change vecOfMat (∫ U : HaarMatrix.GroupM (2 ^ a),
      conjMap (tensor U.1 t) (vecOfMat.symm v) ∂(haarProb _)) =
    vecOfMat (∫ U : HaarMatrix.GroupM (2 ^ a),
      conjMap (tensor U.1 t) (vecOfMat.symm v) ∂μ)
  rw [hμ]

theorem globalHaarProj_eq_integral (a t : ℕ) (v : VecSpace (Fin (2 ^ a)) t) :
    globalHaarProj a t v =
      ∫ U : HaarMatrix.GroupM (2 ^ a), repU t U v ∂(haarProb (HaarMatrix.GroupM (2 ^ a))) := by
  change vecOfMat (∫ U : HaarMatrix.GroupM (2 ^ a),
    conjMap (tensor U.1 t) (vecOfMat.symm v) ∂(haarProb _)) = _
  let f : Space (Fin (2 ^ a)) t →L[ℂ] VecSpace (Fin (2 ^ a)) t :=
    vecOfMat.toLinearMap.toContinuousLinearMap
  change f (∫ U : HaarMatrix.GroupM (2 ^ a),
    conjMap (tensor U.1 t) (vecOfMat.symm v) ∂(haarProb _)) = _
  rw [← f.integral_comp_comm (HaarMatrix.integral (haarProb _) t (vecOfMat.symm v))]
  rfl

theorem globalHaarProj_isSymmetric (a t : ℕ) : (globalHaarProj a t).IsSymmetric := by
  intro x y
  rw [globalHaarProj_eq_integral, globalHaarProj_eq_integral]
  have hx := (continuous_repU t x).integrable_of_hasCompactSupport
    (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
  have hy := (continuous_repU t y).integrable_of_hasCompactSupport
    (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
  have hL : ⟪∫ U, repU t U x ∂(haarProb _), y⟫_ℂ =
      ∫ U, ⟪repU t U x, y⟫_ℂ ∂(haarProb _) := by
    have hconj := congrArg (starRingEnd ℂ) (ContinuousLinearMap.integral_comp_comm (innerSL ℂ y) hx)
    simp only [innerSL_apply_apply, inner_conj_symm] at hconj
    rw [← hconj]
    have hstep : (starRingEnd ℂ) (∫ U, ⟪y, repU t U x⟫_ℂ ∂(haarProb _)) =
        ∫ U, (starRingEnd ℂ) ⟪y, repU t U x⟫_ℂ ∂(haarProb _) :=
      integral_conj.symm
    simpa only [inner_conj_symm] using hstep
  have hR : ⟪x, ∫ U, repU t U y ∂(haarProb _)⟫_ℂ =
      ∫ U, ⟪x, repU t U y⟫_ℂ ∂(haarProb _) := by
    simpa only [innerSL_apply_apply] using
      (ContinuousLinearMap.integral_comp_comm (innerSL ℂ x) hy).symm
  rw [hL, hR]
  have heq : (fun U : HaarMatrix.GroupM (2 ^ a) => ⟪repU t U x, y⟫_ℂ) =
      fun U => ⟪x, repU t U⁻¹ y⟫_ℂ := funext fun U => repU_inner_left t U x y
  rw [heq]
  exact integral_inv_eq_self (fun U => ⟪x, repU t U y⟫_ℂ) (haarProb _)

theorem repU_comp_globalHaarProj (a t : ℕ) (V : HaarMatrix.GroupM (2 ^ a))
    (v : VecSpace (Fin (2 ^ a)) t) :
    repU t V (globalHaarProj a t v) = globalHaarProj a t v := by
  rw [globalHaarProj_eq_integral]
  have hv := (continuous_repU t v).integrable_of_hasCompactSupport
    (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
  change (repU t V).toContinuousLinearEquiv.toContinuousLinearMap
    (∫ U, repU t U v ∂(haarProb _)) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hv]
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ← repU_mul] using integral_mul_left_eq_self (μ := haarProb _) (fun U => repU t U v) V

theorem globalHaarProj_comp_repU (a t : ℕ) (V : HaarMatrix.GroupM (2 ^ a))
    (v : VecSpace (Fin (2 ^ a)) t) :
    globalHaarProj a t (repU t V v) = globalHaarProj a t v := by
  rw [globalHaarProj_eq_integral, globalHaarProj_eq_integral]
  simpa only [← repU_mul] using integral_mul_right_eq_self (μ := haarProb _) (fun U => repU t U v) V

theorem globalHaarProj_idemp (a t : ℕ) (v : VecSpace (Fin (2 ^ a)) t) :
    globalHaarProj a t (globalHaarProj a t v) = globalHaarProj a t v := by
  rw [globalHaarProj_eq_integral (v := globalHaarProj a t v)]
  simp only [repU_comp_globalHaarProj, integral_const, probReal_univ, one_smul]

theorem globalGateOp_isSymmetric (a t : ℕ) : (globalGateOp a t).IsSymmetric := by
  intro x y
  simp only [globalGateOp, LinearMap.smul_apply, LinearMap.sum_apply,
    inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  have hc : starRingEnd ℂ (((a - 1 : ℕ) : ℂ)⁻¹) = ((a - 1 : ℕ) : ℂ)⁻¹ := by
    rw [map_inv₀, map_natCast]
  rw [hc]
  congr 1
  exact Finset.sum_congr rfl fun e _ => localGateOp_isSymmetric a t e x y

theorem globalGateOp_comp_globalHaarProj {a : ℕ} (ha : 2 ≤ a) (t : ℕ)
    (v : VecSpace (Fin (2 ^ a)) t) :
    globalGateOp a t (globalHaarProj a t v) = globalHaarProj a t v := by
  have ha1 : ((a - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a - 1 ≠ 0 by omega)
  have hloc (e : Fin (a - 1)) : localGateOp a t e (globalHaarProj a t v) = globalHaarProj a t v := by
    simp only [localGateOp, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, localRepSU, localRepU,
      repU_comp_globalHaarProj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  simp only [globalGateOp, LinearMap.smul_apply, LinearMap.sum_apply, hloc,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ ha1, one_smul]

theorem globalHaarProj_comp_globalGateOp {a : ℕ} (ha : 2 ≤ a) (t : ℕ)
    (v : VecSpace (Fin (2 ^ a)) t) :
    globalHaarProj a t (globalGateOp a t v) = globalHaarProj a t v := by
  have ha1 : ((a - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a - 1 ≠ 0 by omega)
  have hloc (e : Fin (a - 1)) : globalHaarProj a t (localGateOp a t e v) = globalHaarProj a t v := by
    simp only [localGateOp, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, localRepSU, localRepU,
      globalHaarProj_comp_repU, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    norm_num
  simp only [globalGateOp, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, hloc,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ ha1, one_smul]

/-- Operator-norm bound for a self-adjoint linear map from a two-sided quadratic-form bound. -/
theorem norm_le_of_isSymmetric_quad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {r : ℝ} (hr : 0 ≤ r)
    (hquad : ∀ x : E, |((⟪x, A x⟫_ℂ).re)| ≤ r * ‖x‖ ^ 2) (x : E) :
    ‖A x‖ ≤ r * ‖x‖ := by
  let n := Module.finrank ℂ E
  let b : OrthonormalBasis (Fin n) ℂ E := hA.eigenvectorBasis rfl
  let ev : Fin n → ℝ := hA.eigenvalues rfl
  have hbi_inner (i : Fin n) : ⟪b i, b i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; norm_cast
  have hev (i : Fin n) : |ev i| ≤ r := by
    have hq := hquad (b i)
    have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : ⟪b i, A (b i)⟫_ℂ = (ev i : ℂ) := by
      have hAb : A (b i) = (ev i : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
      rw [hAb, inner_smul_right, hbi_inner i, mul_one]
    rw [h1, Complex.ofReal_re, hbi, one_pow, mul_one] at hq
    exact hq
  have hx : x = ∑ i : Fin n, ⟪b i, x⟫_ℂ • b i := (b.sum_repr' x).symm
  have hAx : A x = ∑ i : Fin n, (⟪b i, x⟫_ℂ * (ev i : ℂ)) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAb : A (b i) = (ev i : ℂ) • b i := hA.apply_eigenvectorBasis rfl i
    rw [map_smul, hAb, smul_smul]
  have hsq : ‖A x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    have hL : ‖A x‖ ^ 2 = ∑ i : Fin n, (ev i) ^ 2 * ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      rw [← b.sum_sq_norm_inner_right (A x)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hcoord : ⟪b i, A x⟫_ℂ = ⟪b i, x⟫_ℂ * (ev i : ℂ) := by
        rw [hAx, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right, hbi_inner i, mul_one]
        · intro j _ hji; rw [inner_smul_right, b.orthonormal.2 hji.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hcoord, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    rw [hL, mul_pow, ← b.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hev2 : (ev i) ^ 2 ≤ r ^ 2 := by
      rw [← sq_abs (ev i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hev i) 2
    exact mul_le_mul_of_nonneg_right hev2 (sq_nonneg _)
  have h1 : 0 ≤ ‖A x‖ := norm_nonneg _
  have h2 : 0 ≤ r * ‖x‖ := mul_nonneg hr (norm_nonneg _)
  nlinarith

/-- Local-to-global two-sided spectral contraction on `globalGateOp a t - globalHaarProj a t`. -/
theorem global_contraction_of_haar_gap {a : ℕ} (ha : 2 ≤ a) (t : ℕ)
    (L : ℝ) (hL : L < 22)
    (hBG : ∀ (μ : Measure LocalSU) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
      ∀ (f : LocalSU → ℂ), Continuous f → MemLp f 2 μ → ¬(f =ᵐ[μ] 0) →
        (∫ g, f g ∂μ) = 0 → ∀ b : ℝ,
        (∀ g, (∑ j, (f (liftSlot j * g) + f ((liftSlot j)⁻¹ * g))) = (b : ℂ) * f g) →
        b ≤ L)
    (F : ℝ) (hF : 1 ≤ F)
    (hBHH : ∀ x : VecSpace (Fin (2 ^ a)) t,
      ‖(globalHaarOp a t - globalHaarProj a t) x‖ ≤ (1 - 1 / F) * ‖x‖) :
    let δ' := min (1 - L / 22) (2 / 11 : ℝ)
    0 < δ' ∧ δ' / F ≤ 1 ∧
    ∀ x : VecSpace (Fin (2 ^ a)) t,
      ‖(globalGateOp a t - globalHaarProj a t) x‖ ≤ (1 - δ' / F) * ‖x‖ := by
  set δ : ℝ := 1 - L / 22
  set δ' : ℝ := min δ (2 / 11 : ℝ)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ'_pos : 0 < δ' := lt_min hδ_pos (by norm_num)
  have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
  have hδ'_le_2 : δ' ≤ 2 / 11 := min_le_right _ _
  have hδ'F_le : δ' / F ≤ 2 / 11 := by
    rw [div_le_iff₀ (by linarith : 0 < F)]
    nlinarith
  refine ⟨hδ'_pos, by linarith, ?_⟩
  have hsymm : (globalGateOp a t - globalHaarProj a t).IsSymmetric :=
    (globalGateOp_isSymmetric a t).sub (globalHaarProj_isSymmetric a t)
  refine norm_le_of_isSymmetric_quad hsymm (by linarith) fun x => ?_
  let P := globalHaarProj a t
  let M := globalGateOp a t
  let MH := globalHaarOp a t
  let px := P x
  let w := x - P x
  have hPw : P w = 0 := by
    dsimp only [w, P]; rw [map_sub, globalHaarProj_idemp, sub_self]
  have hpx_w : ⟪px, w⟫_ℂ = 0 := by
    calc ⟪P x, w⟫_ℂ = ⟪x, P w⟫_ℂ := globalHaarProj_isSymmetric a t x w
      _ = 0 := by rw [hPw, inner_zero_right]
  have hnorm_split : ‖x‖ ^ 2 = ‖px‖ ^ 2 + ‖w‖ ^ 2 := by
    conv_lhs => rw [show x = px + w from (add_sub_cancel _ _).symm]
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero px w hpx_w
  have hw_le : ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖px‖]
  have hMPx : (M - P) x = M w := by
    change M x - P x = M (x - P x)
    rw [map_sub, globalGateOp_comp_globalHaarProj ha]
  have hinner_eq : ⟪x, (M - P) x⟫_ℂ = ⟪w, M w⟫_ℂ := by
    rw [hMPx]
    conv_lhs => rw [show x = px + w from (add_sub_cancel _ _).symm]
    rw [inner_add_left]
    have h0 : ⟪px, M w⟫_ℂ = 0 := by
      calc ⟪P x, M w⟫_ℂ = ⟪x, P (M w)⟫_ℂ := globalHaarProj_isSymmetric a t x (M w)
        _ = ⟪x, P w⟫_ℂ := by rw [globalHaarProj_comp_globalGateOp ha]
        _ = 0 := by rw [hPw, inner_zero_right]
    rw [h0, zero_add]
  -- Sum the local inequalities over the a - 1 edges on w
  have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
  have hloc (e : Fin (a - 1)) := local_spectral_comparison a t e L hL hBG w
  have hM_re : (⟪w, M w⟫_ℂ).re =
      (((a - 1 : ℕ) : ℝ)⁻¹) * ∑ e : Fin (a - 1), (⟪w, localGateOp a t e w⟫_ℂ).re := by
    dsimp only [M, globalGateOp]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
    have hcast : (((a - 1 : ℕ) : ℂ)⁻¹) = ((((a - 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  have hMH_re : (⟪w, MH w⟫_ℂ).re =
      (((a - 1 : ℕ) : ℝ)⁻¹) * ∑ e : Fin (a - 1), (⟪w, localHaarOp a t e w⟫_ℂ).re := by
    dsimp only [MH, globalHaarOp]
    rw [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_right, inner_sum]
    have hcast : (((a - 1 : ℕ) : ℂ)⁻¹) = ((((a - 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) := by simp
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
  have hw_sq : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hlower : -(9 / 11 : ℝ) * ‖w‖ ^ 2 ≤ (⟪w, M w⟫_ℂ).re := by
    rw [hM_re]
    have hsum : ∑ e : Fin (a - 1), (-(9 / 11 : ℝ) * ‖w‖ ^ 2) ≤
        ∑ e : Fin (a - 1), (⟪w, localGateOp a t e w⟫_ℂ).re :=
      Finset.sum_le_sum fun e _ => (hloc e).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ha1_pos.le)
    rw [← mul_assoc, inv_mul_cancel₀ ha1_pos.ne', one_mul] at hmul
    exact hmul
  have hupper_dir : δ * (‖w‖ ^ 2 - (⟪w, MH w⟫_ℂ).re) ≤ ‖w‖ ^ 2 - (⟪w, M w⟫_ℂ).re := by
    have hsum : ∑ e : Fin (a - 1), δ * (‖w‖ ^ 2 - (⟪w, localHaarOp a t e w⟫_ℂ).re) ≤
        ∑ e : Fin (a - 1), (‖w‖ ^ 2 - (⟪w, localGateOp a t e w⟫_ℂ).re) := by
      refine Finset.sum_le_sum fun e _ => ?_
      have he := (hloc e).1
      simpa only [inner_sub_right, Complex.sub_re, hw_sq] using he
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ha1_pos.le)
    rw [hMH_re, hM_re]
    have h1 : (((a - 1 : ℕ) : ℝ)⁻¹) * (δ * (((a - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 -
          ∑ e : Fin (a - 1), (⟪w, localHaarOp a t e w⟫_ℂ).re)) =
        δ * (‖w‖ ^ 2 - (((a - 1 : ℕ) : ℝ)⁻¹) *
          ∑ e : Fin (a - 1), (⟪w, localHaarOp a t e w⟫_ℂ).re) := by
      field_simp [ha1_pos.ne']
    have h2 : (((a - 1 : ℕ) : ℝ)⁻¹) * (((a - 1 : ℕ) : ℝ) * ‖w‖ ^ 2 -
          ∑ e : Fin (a - 1), (⟪w, localGateOp a t e w⟫_ℂ).re) =
        ‖w‖ ^ 2 - (((a - 1 : ℕ) : ℝ)⁻¹) *
          ∑ e : Fin (a - 1), (⟪w, localGateOp a t e w⟫_ℂ).re := by
      field_simp [ha1_pos.ne']
    linarith
  have hMH_le : (⟪w, MH w⟫_ℂ).re ≤ (1 - 1 / F) * ‖w‖ ^ 2 := by
    have hcs := norm_inner_le_norm (𝕜 := ℂ) w ((MH - P) w)
    have hre : (⟪w, (MH - P) w⟫_ℂ).re ≤ ‖⟪w, (MH - P) w⟫_ℂ‖ := Complex.re_le_norm _
    have hPw' : (MH - P) w = MH w := by simp [hPw]
    rw [hPw'] at hre hcs
    have hb := hBHH w
    rw [hPw'] at hb
    calc (⟪w, MH w⟫_ℂ).re ≤ ‖w‖ * ‖MH w‖ := hre.trans hcs
      _ ≤ ‖w‖ * ((1 - 1 / F) * ‖w‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg w)
      _ = (1 - 1 / F) * ‖w‖ ^ 2 := by ring
  have hupper : (⟪w, M w⟫_ℂ).re ≤ (1 - δ' / F) * ‖w‖ ^ 2 := by
    have h1 : (1 / F) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 - (⟪w, MH w⟫_ℂ).re := by linarith
    have h2 : (δ / F) * ‖w‖ ^ 2 ≤ δ * (‖w‖ ^ 2 - (⟪w, MH w⟫_ℂ).re) := by
      rw [show (δ / F) * ‖w‖ ^ 2 = δ * ((1 / F) * ‖w‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left h1 hδ_pos.le
    have h3 : (δ' / F) * ‖w‖ ^ 2 ≤ (δ / F) * ‖w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ'_le_δ (by linarith)) (sq_nonneg _)
    linarith
  rw [hinner_eq, abs_le]
  constructor
  · have h9 : -(1 - δ' / F) ≤ -(9 / 11 : ℝ) := by linarith
    nlinarith [sq_nonneg ‖w‖]
  · nlinarith [sq_nonneg ‖w‖]

private theorem flatMap_singleton_eq_map {α : Type*} (xs : List α) :
    xs.flatMap (fun x => [[x]]) = xs.map (fun x => [x]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, ih]

private theorem words_one_eq (m a : ℕ) :
    words m a 1 = (List.range (m * (a - 1))).map (fun j => [j]) := by
  change (List.range (m * (a - 1))).flatMap (fun x => ([[]] : List (List ℕ)).map (x :: ·)) = _
  simpa using flatMap_singleton_eq_map (List.range (m * (a - 1)))

/-- Identifying one step of `walk G11 a 1` with `globalGateOp a t`. -/
theorem walkTwirl_one_eq_globalGateOp {a : ℕ} (_ha : 2 ≤ a) (t : ℕ) (X : Space (Fin (2 ^ a)) t) :
    vecOfMat (walkTwirl (walk G11 a 1) t X) = globalGateOp a t (vecOfMat X) := by
  have hwords := words_one_eq 11 a
  have hlen : (words 11 a 1).length = 11 * (a - 1) := by
    rw [hwords, List.length_map, List.length_range]
  have htw : walkTwirl (walk G11 a 1) t X =
      ((11 * (a - 1) : ℕ) : ℂ)⁻¹ •
        ∑ j : Fin (11 * (a - 1)), conjMap (tensor (siteGate G11 a j.1) t) X := by
    unfold walkTwirl
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Fintype.card_fin, hlen]
    congr 1
    let e : Fin (words 11 a 1).length ≃ Fin (11 * (a - 1)) := finCongr hlen
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hget : (words 11 a 1).get i = [(e i).1] := by
      have h1 : (words 11 a 1)[i.1] = [i.1] := by
        simp [hwords]
      exact h1
    change conjMap (tensor (WalkPhase.product (siteGate G11 a) ((words 11 a 1).get i)) t) X = _
    rw [hget]
    simp [WalkPhase.product]
  rw [htw, map_smul, map_sum]
  let idxEquiv : Fin (a - 1) × Fin 11 ≃ Fin (11 * (a - 1)) :=
    { toFun := fun p => ⟨11 * p.1.1 + p.2.1, by omega⟩
      invFun := fun j => (⟨j.1 / 11, by omega⟩, ⟨j.1 % 11, by omega⟩)
      left_inv := fun p => by
        ext
        · change (11 * p.1.1 + p.2.1) / 11 = p.1.1; omega
        · change (11 * p.1.1 + p.2.1) % 11 = p.2.1; omega
      right_inv := fun j => by
        apply Fin.ext; change 11 * (j.1 / 11) + j.1 % 11 = j.1; omega }
  rw [← Equiv.sum_comp idxEquiv, Fintype.sum_prod_type]
  simp only [globalGateOp, localGateOp, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.smul_sum, smul_smul, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
  have hscalar : (((11 * (a - 1) : ℕ) : ℂ)⁻¹) = (((a - 1 : ℕ) : ℂ)⁻¹) * ((11 : ℂ)⁻¹) := by
    push_cast; rw [mul_inv, mul_comm]
  rw [hscalar]
  congr 1
  change vecOfMat (conjMap (tensor (siteGate G11 a (11 * e.1 + k.1)) t) X) =
    repU t (embedEdge a e (suToU (liftSlot k))) (vecOfMat X)
  rw [repU_apply, LinearEquiv.symm_apply_apply]
  congr 1
  have hsg : (embedEdge a e (suToU (liftSlot k))).1 = siteGate G11 a (11 * e.1 + k.1) :=
    embedEdge_g11 a e k
  rw [hsg]

/-- For every length `g`, `walkTwirl (walk G11 a g) t` corresponds to `(globalGateOp a t)^g`. -/
theorem walkTwirl_pow_eq_globalGateOp {a : ℕ} (ha : 2 ≤ a) (t g : ℕ)
    (X : Space (Fin (2 ^ a)) t) :
    vecOfMat (walkTwirl (walk G11 a g) t X) =
      ((globalGateOp a t) ^ g) (vecOfMat X) := by
  induction g generalizing X with
  | zero =>
    have htw : walkTwirl (walk G11 a 0) t X = X := by
      unfold walkTwirl
      have hlen : (words 11 a 0).length = 1 := rfl
      simp only [LinearMap.sum_apply, Fintype.card_fin, hlen,
        Nat.cast_one, inv_one, one_smul]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (words 11 a 0).length)]
      · change tensor (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) t * X *
          (tensor (1 : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ) t)ᴴ = X
        rw [tensor_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      · intro i _ hi
        exfalso; apply hi; apply Fin.ext; exact Nat.lt_one_iff.mp i.2
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htw, pow_zero, Module.End.one_apply]
  | succ g ih =>
    rw [walkTwirl_walk_succ,
      walkTwirl_mul (walk G11 a g)
        (fun k : Fin (List.range (11 * (a - 1))).length =>
          siteGate G11 a ((List.range (11 * (a - 1))).get k)) t,
      LinearMap.comp_apply, ih, pow_succ, Module.End.mul_apply]
    congr 1
    have hstep : walkTwirl (fun k : Fin (List.range (11 * (a - 1))).length =>
        siteGate G11 a ((List.range (11 * (a - 1))).get k)) t X =
        walkTwirl (walk G11 a 1) t X := by
      have hwords := words_one_eq 11 a
      have hlen : (words 11 a 1).length = (List.range (11 * (a - 1))).length := by
        rw [hwords, List.length_map]
      unfold walkTwirl
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, Fintype.card_fin, hlen]
      congr 1
      let e : Fin (List.range (11 * (a - 1))).length ≃ Fin (words 11 a 1).length :=
        finCongr hlen.symm
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have hget : (words 11 a 1).get (e i) = [(List.range (11 * (a - 1))).get i] := by
        simp [hwords, e]
      change conjMap (tensor (siteGate G11 a ((List.range (11 * (a - 1))).get i)) t) X =
        conjMap (tensor (WalkPhase.product (siteGate G11 a) ((words 11 a 1).get (e i))) t) X
      rw [hget]; simp [WalkPhase.product]
    rw [hstep, walkTwirl_one_eq_globalGateOp ha t X]

/-- For `1 ≤ g`, `(M - P_Haar)^g = M^g - P_Haar`. -/
theorem globalGateOp_sub_pow {a : ℕ} (ha : 2 ≤ a) (t g : ℕ) (hg : 1 ≤ g) :
    (globalGateOp a t - globalHaarProj a t) ^ g =
      (globalGateOp a t) ^ g - globalHaarProj a t := by
  have hMP : globalGateOp a t * globalHaarProj a t = globalHaarProj a t :=
    LinearMap.ext (globalGateOp_comp_globalHaarProj ha t)
  have hPM : globalHaarProj a t * globalGateOp a t = globalHaarProj a t :=
    LinearMap.ext (globalHaarProj_comp_globalGateOp ha t)
  have hPP : globalHaarProj a t * globalHaarProj a t = globalHaarProj a t :=
    LinearMap.ext (globalHaarProj_idemp a t)
  have hMkP : ∀ k : ℕ, (globalGateOp a t) ^ k * globalHaarProj a t = globalHaarProj a t := by
    intro k
    induction k with
    | zero => simp
    | succ m ihm => rw [pow_succ, mul_assoc, hMP, ihm]
  induction g, hg using Nat.le_induction with
  | base => simp
  | succ k _ ih =>
    rw [pow_succ, ih, mul_sub, sub_mul, sub_mul, hMkP k, hPM, hPP, pow_succ]
    abel

/-- `2 → 2` Hilbert-Schmidt operator norm bound for `g ≥ 1` steps of the eleven-slot walk. -/
theorem walk_hsOpNorm_le {a : ℕ} (ha : 2 ≤ a) (t g : ℕ) (hg : 1 ≤ g)
    (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {r : ℝ} (hr : 0 ≤ r)
    (hstep : ∀ v : VecSpace (Fin (2 ^ a)) t,
      ‖(globalGateOp a t - globalHaarProj a t) v‖ ≤ r * ‖v‖)
    (X : Space (Fin (2 ^ a)) t) :
    ‖vecOfMat ((walkTwirl (walk G11 a g) t - haarTwirl (2 ^ a) t μ) X)‖ ≤
      r ^ g * ‖vecOfMat X‖ := by
  have hpow : ∀ k : ℕ, ∀ v : VecSpace (Fin (2 ^ a)) t,
      ‖((globalGateOp a t - globalHaarProj a t) ^ k) v‖ ≤ r ^ k * ‖v‖ := by
    intro k
    induction k with
    | zero => intro v; simp
    | succ k ih =>
      intro v
      rw [pow_succ', Module.End.mul_apply, pow_succ']
      calc ‖(globalGateOp a t - globalHaarProj a t)
              (((globalGateOp a t - globalHaarProj a t) ^ k) v)‖
          ≤ r * ‖((globalGateOp a t - globalHaarProj a t) ^ k) v‖ := hstep _
        _ ≤ r * (r ^ k * ‖v‖) := mul_le_mul_of_nonneg_left (ih v) hr
        _ = (r * r ^ k) * ‖v‖ := by ring
  have hdiff : vecOfMat ((walkTwirl (walk G11 a g) t - haarTwirl (2 ^ a) t μ) X) =
      ((globalGateOp a t - globalHaarProj a t) ^ g) (vecOfMat X) := by
    have hP : vecOfMat (haarTwirl (2 ^ a) t μ X) = globalHaarProj a t (vecOfMat X) := by
      rw [globalHaarProj_apply_eq a t μ (vecOfMat X), LinearEquiv.symm_apply_apply]
    rw [LinearMap.sub_apply, map_sub, walkTwirl_pow_eq_globalGateOp ha t g X, hP,
      globalGateOp_sub_pow ha t g hg, LinearMap.sub_apply]
  rw [hdiff]
  exact hpow g (vecOfMat X)

end LinearQuerySynthesis.RandomSubcubic.Published
end
