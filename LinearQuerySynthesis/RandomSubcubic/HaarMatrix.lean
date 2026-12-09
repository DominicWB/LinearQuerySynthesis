import LinearQuerySynthesis.RandomSubcubic.HaarOrbit
import LinearQuerySynthesis.RandomSubcubic.LocalDesign

/-! # The Haar estimates in matrix coordinates -/

namespace LinearQuerySynthesis.RandomSubcubic.HaarMatrix
noncomputable section
open MeasureTheory Metric Set
open HaarOrbit

abbrev GroupM (q : ℕ) : Type := Matrix.unitaryGroup (Fin q) ℂ

def equivalence (q : ℕ) : GroupM q ≃* GroupU q :=
  let e := Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)
  (Unitary.mapEquiv {e.toAlgEquiv.toRingEquiv.toMulEquiv with map_star' := fun A => map_star e A}).toMulEquiv

theorem eq_act (q : ℕ) (g : GroupM q) :
    (equivalence q g).val = Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) g.val := rfl

theorem equiv_continuous (q : ℕ) : Continuous (equivalence q) := by
  apply continuous_induced_rng.mpr
  exact (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val

private theorem push_right {G H : Type*} [Group G] [Group H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul G] [MeasurableMul H]
    (μ : Measure G) [μ.IsMulRightInvariant] (e : G ≃* H) (he : Measurable e) :
    (μ.map e).IsMulRightInvariant where
  map_mul_right_eq_self h := by
    have hm : Measurable (fun x : H => x*h) := measurable_id.mul_const h
    rw [Measure.map_map hm he]
    have hfun : (fun x => x * h) ∘ e = e ∘ (fun y => y * e.symm h) := by
      funext y; simp
    have hg : Measurable (fun x : G => x*e.symm h) := measurable_id.mul_const _
    rw [hfun, ← Measure.map_map he hg, map_mul_right_eq_self]

variable {q : ℕ} [MeasurableSpace (GroupM q)] [BorelSpace (GroupM q)] [MeasurableMul (GroupM q)]

/-- Haar matrix-unitary coordinate bound. Both internal Borel structures
are fixed locally; no probability coupling is assumed. -/
theorem coordinate_bound (μ : Measure (GroupM q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (j : Fin q) (x z : Space q) (hx : ‖x‖=1) (hz : ‖z‖=1) :
    μ.real {g | (1:ℝ)/16 < ‖inner ℂ z (Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) g.val x)‖} ≤ 4*(575/576:ℝ)^q := by
  borelize (Space q)
  borelize (GroupU q)
  let e := equivalence q
  have he : Measurable e := (equiv_continuous q).measurable
  have hm : MeasurableMul (GroupU q) := by
    constructor
    · intro g; apply Continuous.measurable; apply continuous_induced_rng.mpr
      exact continuous_const.mul continuous_subtype_val
    · intro g; apply Continuous.measurable; apply continuous_induced_rng.mpr
      exact continuous_subtype_val.mul continuous_const
  let _ := hm
  let _ := (Measure.isProbabilityMeasure_map_iff he.aemeasurable).mpr (inferInstance : IsProbabilityMeasure μ)
  let _ := push_right μ e he
  have hb := HaarOrbit.coordinate_bound (μ.map e) j x z hx hz
  have hs : MeasurableSet {g : GroupU q | (1:ℝ)/16 < ‖inner ℂ z (g.val x)‖} :=
    (isOpen_lt continuous_const ((Continuous.inner (𝕜 := ℂ) continuous_const
      (continuous_subtype_val.clm_apply continuous_const)).norm)).measurableSet
  rwa [map_measureReal_apply he hs] at hb

theorem compressed_tail (μ : Measure (GroupM q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (s : ℕ) (hq : 4096 ≤ q) (small : 32768*s ≤ q)
    (J Y : Space s →L[ℂ] Space q) (hj : ‖J‖ ≤ 1) (hy : ‖Y‖ ≤ 1) :
    μ.real {g | (1:ℝ)/8 < ‖(ContinuousLinearMap.adjoint J).comp
      ((Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) g.val).comp Y)‖} ≤ Real.exp (-(q:ℝ)/1024) := by
  apply Cone.compressed_tail μ q s hq small (fun g => Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) g.val) J Y hj hy
  intro x z hx hz
  simp_rw [norm_inner_symm (x := Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) (_ : GroupM q).val x) (y := z)]
  exact coordinate_bound μ ⟨0, by omega⟩ x z hx hz

open Matrix Channels TwirlTrace
open scoped Matrix Matrix.Norms.L2Operator

/-- The Haar-tail field of LocalDesign.Setup, in its exact matrix syntax. -/
theorem product_tail (μ : Measure (GroupM q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (s : ℕ) (hq : 4096 ≤ q) (small : 32768*s ≤ q)
    (P : Matrix (Fin s) (Fin q) ℂ) (Y : Matrix (Fin q) (Fin s) ℂ)
    (hP : P*Pᴴ = 1) (hY : ‖Y‖ ≤ 1) :
    μ.real {g | (1:ℝ)/8 < ‖P*g.val*Y‖} ≤ Real.exp (-(q:ℝ)/1024) := by
  have hn : ‖Pᴴ‖ ≤ 1 := norm_le_one_of_isometry (by simpa using hP : (Pᴴ)ᴴ * Pᴴ = 1)
  have he : ∀ g : GroupM q, ‖P*g.val*Y‖ =
      ‖(ContinuousLinearMap.adjoint (toOp Pᴴ)).comp
        ((Matrix.toEuclideanCLM (n := Fin q) (𝕜 := ℂ) g.val).comp (toOp Y))‖ := by
    intro g
    rw [← norm_toOp, ← toOp_conjTranspose, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, toOp_mul, toOp_mul]
    rfl
  simpa only [he] using compressed_tail μ s hq small (toOp Pᴴ) (toOp Y)
      ((norm_toOp _).le.trans hn) ((norm_toOp _).le.trans hY)

private theorem tensor_cont {q : ℕ} (t : ℕ) :
    Continuous (fun g : GroupM q => tensor g.val t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    apply continuous_pi; intro i; apply continuous_pi; intro j
    change Continuous (fun g : GroupM q => g.val i.1 j.1 * tensor g.val t i.2 j.2)
    apply Continuous.mul
    · exact (continuous_apply j.1).comp ((continuous_apply i.1).comp continuous_subtype_val)
    · exact (continuous_apply j.2).comp ((continuous_apply i.2).comp ih)

omit [MeasurableMul (GroupM q)] in
theorem integral (μ : Measure (GroupM q)) [IsFiniteMeasure μ] (t : ℕ)
    (X : Matrix (Slots (Fin q) t) (Slots (Fin q) t) ℂ) :
    Integrable (fun g : GroupM q => conjMap (tensor g.val t) X) μ := by
  apply Integrable.of_bound (C := ‖X‖)
  · change AEStronglyMeasurable (fun g : GroupM q => tensor g.val t * X * (tensor g.val t)ᴴ) μ
    apply Continuous.aestronglyMeasurable
    exact ((tensor_cont t).mul continuous_const).mul (tensor_cont t).matrix_conjTranspose
  · apply Filter.Eventually.of_forall
    intro g
    have hh : g.valᴴ * g.val = 1 := g.property.1
    have he : (tensor g.val t)ᴴ * tensor g.val t = 1 := by
      rw [← tensor_star, ← tensor_mul, hh, tensor_one]
    have ht : ‖tensor g.val t‖ ≤ 1 := norm_le_one_of_isometry he
    have hs : ‖(tensor g.val t)ᴴ‖ ≤ 1 := (Matrix.l2_opNorm_conjTranspose _).le.trans ht
    change ‖tensor g.val t * X * (tensor g.val t)ᴴ‖ ≤ ‖X‖
    calc
      _ ≤ ‖tensor g.val t * X‖ * ‖(tensor g.val t)ᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖tensor g.val t‖ * ‖X‖) * ‖(tensor g.val t)ᴴ‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * ‖X‖) * 1 := by gcongr
      _ = _ := by simp

/-- Construct the entire local screen setup for genuine matrix Haar. The
only measure-comparison hypothesis left is the finite-word design bound,
stated at the specified tensor order and accuracy. -/
def setup {W : Type} (μ : Measure (GroupM q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    (s k g : ℕ) (hq : 4096 ≤ q) (small : 32768*s ≤ q) (spos : 0 < s)
    (hk : k = Nat.clog 2 (s+1)) (hg : g+1 = 3*k)
    (P : Matrix (Fin s) (Fin q) ℂ) (Y : Matrix (Fin q) (Fin s) ℂ)
    (hP : P*Pᴴ = 1) (hY : ‖Y‖ ≤ 1)
    (words : List W) (hw : 0 < words.length) (word : W → Matrix (Fin q) (Fin q) ℂ)
    (hd : Channels.DiamondNormLE
      (TwirlChannel.walkTwirl (fun i : Fin words.length => word (words.get i)) (g+1) -
       TwirlChannel.lawTwirl μ (fun u : GroupM q => u.val) (g+1) (integral μ (g+1)))
      (HaarCutoff.twirlTolerance s (g+1))) :
    LocalDesign.Setup W (GroupM q) μ q s k g where
  words := words
  nonempty := hw
  word := word
  Q := fun u => u.val
  P := P
  Y := Y
  proj := hP
  Ybound := hY
  Qbound u := norm_le_one_of_mem_unitaryGroup u.property
  spos := spos
  size := by omega
  k_eq := hk
  order_eq := hg
  meas := (isOpen_lt continuous_const (((continuous_const.matrix_mul continuous_subtype_val).matrix_mul
    continuous_const).norm)).measurableSet
  integral := integral μ (g+1)
  haar := product_tail μ s hq small P Y hP hY
  design := hd

end
end LinearQuerySynthesis.RandomSubcubic.HaarMatrix
