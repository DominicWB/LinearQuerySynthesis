import LinearQuerySynthesis.Consistency.MixingBridge.ZariskiSU
import LinearQuerySynthesis.Consistency.MixingBridge.MomentSpectral
import LinearQuerySynthesis.Consistency.MixingBridge.DiamondHS
import LinearQuerySynthesis.Consistency.MixingU6
import LinearQuerySynthesis.Consistency.MixingU7
import LinearQuerySynthesis.Consistency.ElemJ1V7Cor

/-!
# Published mixing closure for the eleven-slot scheduled walk

This module closes the mixing premise `ClosedMixing.MixingHolds` and the pure-mixing
Theorem J.1 endpoints (`probability_of_published`, `oracle_of_published`, `strassen_of_published`)
from three explicit published results alone, while `quantum_and_product_of_published` additionally
takes `Exponent.RationalNineQuarters` and `0 < γ`, and `j1_elementary_of_published` additionally
takes `Elem.RzSynth`:

1. `Cited.Boykin_Sec3`: density of single-qubit Clifford+T in `SU(2)` up to a global phase
   (`exp(θ i) • owEval l`, used to
   prove two-qubit `CliffordTUniversal` in `CliffordT2Q` and complex Zariski
   density of the eleven determinant-one physical slots in `ZariskiSU`).
2. `BourgainGamburd_Theorem1`: Bourgain and Gamburd (2012), Theorem 1
   (J. Eur. Math. Soc. 14(5), pp. 1455-1456; arXiv:1108.6264, Section 0),
   stated verbatim in `ZariskiSU`.
3. `BHH_Theorem5_Item1`: Brandão, Harrow, and Horodecki (2016), Theorem 5,
   item 1 (Commun. Math. Phys. 346(2); arXiv:1208.0692v4), for the `2 → 2`
   Hilbert-Schmidt spectral gap of Haar-random nearest-neighbor two-qudit
   circuits in `U(d^n)`, restricted to the Lemma 18 regime `⌈2.5 log_d(4t)⌉ ≤ n`
   used in their proof.

Every intermediate step proved in the paper is proved in Lean:
- Local two-qubit spectral comparison (`MixingOrbit`: `g11_local_eigenvalue`, `g11_idle_lower` + `MomentSpectral`)
- Averaging over the `a - 1` adjacent edges and two-sided contraction
  `(1 - δ'/F)^g` (`MomentSpectral`)
- Elementary Hilbert-Schmidt `2 → 2` to diamond-norm conversion (`DiamondHS`),
  yielding full diamond error `≤ 2^{a t} (1 - δ'/F)^g ≤ (64 s)^{-t}` directly
  without needing external conversion lemmas.
-/

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace

noncomputable section
namespace LinearQuerySynthesis.RandomSubcubic.Published
open Matrix Channels TwirlChannel TwirlTrace

local instance instMBMixingClosureMeasGroupM (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance instMBMixingClosureBorelGroupM (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩
local instance instMBMixingClosureMeasUnitaryTwo : MeasurableSpace (Matrix.unitaryGroup Two ℂ) := borel _
local instance instMBMixingClosureBorelUnitaryTwo : BorelSpace (Matrix.unitaryGroup Two ℂ) := ⟨rfl⟩
local instance instMBMixingClosureMeasLocalSU : MeasurableSpace LocalSU := borel _
local instance instMBMixingClosureBorelLocalSU : BorelSpace LocalSU := ⟨rfl⟩

/-! ### Section 1: Brandão-Harrow-Horodecki (2016), Theorem 5, item 1 -/

/-- Embed a two-qudit matrix `A` on neighboring qudits `(e, e + 1)` of an `n`-qudit register
of local dimension `d`, acting as the identity on all other qudits. -/
def quditPairGate (d n : ℕ) (e : Fin (n - 1))
    (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun x y =>
    if ∀ k : Fin n, k.1 ≠ e.1 → k.1 ≠ e.1 + 1 → x k = y k then
      A (x ⟨e.1, by omega⟩, x ⟨e.1 + 1, by omega⟩)
        (y ⟨e.1, by omega⟩, y ⟨e.1 + 1, by omega⟩)
    else 0

/-- Denominator of the local-random-circuit spectral gap in Brandão-Harrow-Horodecki (2016),
Theorem 5, item 1: `42500 * n * ⌈log_d(4t)⌉² * d² * t⁵ * t^{3.1 / log d}`. -/
def bhhThm5Denom (d n t : ℕ) : ℝ :=
  42500 * (n : ℝ) * (Nat.clog d (4 * t) : ℝ) ^ 2 * (d : ℝ) ^ 2 *
    (t : ℝ) ^ 5 * (t : ℝ) ^ ((3.1 : ℝ) / Real.log (d : ℝ))

/-- **Brandão, Harrow, and Horodecki (2016), Theorem 5, item 1** (Commun. Math. Phys. 346(2);
arXiv:1208.0692v4), restricted to the Lemma 18 regime `⌈2.5 log_d(4t)⌉ ≤ n` used in their proof:

For local dimension `d ≥ 2`, system size `n ≥ 2`, design order `t ≥ 1` with
`⌈2.5 log_d(4t)⌉ ≤ n`, let `M_H` be the one-step `t`-copy twirl of the Haar-random
nearest-neighbor two-qudit local random circuit `ν_{LR}` on `U(d^n)`, and let `P_H` be the
global Haar twirl on `U(d^n)`. Then the `2 → 2` Hilbert-Schmidt operator norm satisfies
`‖M_H - P_H‖_{2→2} ≤ 1 - (42500 * n * ⌈log_d(4t)⌉² * d² * t⁵ * t^{3.1 / log d})⁻¹`.

Note: The printed Theorem 5 omits an explicit side condition relating `n` and `t`, while its
proof invokes Lemma 18 ("For every integers `n, t` with `n ≥ ⌈2.5 log_d(4t)⌉`"); this
hypothesis records that exact regime explicitly. -/
def BHH_Theorem5_Item1 : Prop :=
  ∀ (d n t : ℕ), 2 ≤ d → 2 ≤ n → 1 ≤ t →
    ⌈(2.5 : ℝ) * Real.logb (d : ℝ) (4 * t)⌉₊ ≤ n →
    letI : MeasurableSpace (Matrix.unitaryGroup (Fin d × Fin d) ℂ) := borel _
    letI : MeasurableSpace (Matrix.unitaryGroup (Fin n → Fin d) ℂ) := borel _
    ∀ (μ_loc : Measure (Matrix.unitaryGroup (Fin d × Fin d) ℂ))
      [IsProbabilityMeasure μ_loc] [μ_loc.IsMulRightInvariant],
    ∀ (μ_glob : Measure (Matrix.unitaryGroup (Fin n → Fin d) ℂ))
      [IsProbabilityMeasure μ_glob] [μ_glob.IsMulRightInvariant],
    ∀ X : Space (Fin n → Fin d) t,
      let M_H : Space (Fin n → Fin d) t :=
        (((n - 1 : ℕ) : ℂ)⁻¹) • ∑ e : Fin (n - 1),
          ∫ U : Matrix.unitaryGroup (Fin d × Fin d) ℂ,
            conjMap (tensor (quditPairGate d n e U.1) t) X ∂μ_loc
      let P_H : Space (Fin n → Fin d) t :=
        ∫ V : Matrix.unitaryGroup (Fin n → Fin d) ℂ,
          conjMap (tensor V.1 t) X ∂μ_glob
      ‖vecOfMat (M_H - P_H)‖ ≤ (1 - (bhhThm5Denom d n t)⁻¹) * ‖vecOfMat X‖

/-! ### Section 2: Basis reindexing from `Fin a → Fin 2` to `Fin (2 ^ a)` -/

/-- Lift a basis equivalence `φ : α ≃ β` to `t`-copy slots `Slots α t ≃ Slots β t`. -/
def slotsEquiv {α β : Type} (φ : α ≃ β) : (t : ℕ) → Slots α t ≃ Slots β t
  | 0 => Equiv.refl Unit
  | t + 1 => Equiv.prodCongr φ (slotsEquiv φ t)

theorem tensor_submatrix {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (φ : α ≃ β) (A : Matrix β β ℂ) (t : ℕ) :
    tensor (A.submatrix φ φ) t = (tensor A t).submatrix (slotsEquiv φ t) (slotsEquiv φ t) := by
  induction t with
  | zero => ext x y; rfl
  | succ t ih =>
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    change A (φ x₁) (φ y₁) * tensor (A.submatrix φ φ) t x₂ y₂ =
      A (φ x₁) (φ y₁) * tensor A t (slotsEquiv φ t x₂) (slotsEquiv φ t y₂)
    rw [ih]; rfl

theorem conjMap_submatrix {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (φ : α ≃ β) (A : Matrix β β ℂ) (t : ℕ) (X : Space β t) :
    (conjMap (tensor A t) X).submatrix (slotsEquiv φ t) (slotsEquiv φ t) =
      conjMap (tensor (A.submatrix φ φ) t) (X.submatrix (slotsEquiv φ t) (slotsEquiv φ t)) := by
  change (tensor A t * X * (tensor A t)ᴴ).submatrix (slotsEquiv φ t) (slotsEquiv φ t) =
    tensor (A.submatrix φ φ) t * X.submatrix (slotsEquiv φ t) (slotsEquiv φ t) *
      (tensor (A.submatrix φ φ) t)ᴴ
  rw [tensor_submatrix, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul_equiv (tensor A t * X) (tensor A t)ᴴ _ (slotsEquiv φ t) _,
    ← Matrix.submatrix_mul_equiv (tensor A t) X _ (slotsEquiv φ t) _]

theorem norm_vecOfMat_submatrix {α β : Type} [Fintype α] [Fintype β]
    (φ : α ≃ β) (t : ℕ) (X : Space β t) :
    ‖vecOfMat (X.submatrix (slotsEquiv φ t) (slotsEquiv φ t))‖ = ‖vecOfMat X‖ := by
  have hsq : ‖vecOfMat (X.submatrix (slotsEquiv φ t) (slotsEquiv φ t))‖ ^ 2 = ‖vecOfMat X‖ ^ 2 := by
    rw [norm_sq_vecOfMat, norm_sq_vecOfMat]
    exact Equiv.sum_comp (Equiv.prodCongr (slotsEquiv φ t) (slotsEquiv φ t))
      (fun p : Slots β t × Slots β t => ‖X p.1 p.2‖ ^ 2)
  nlinarith [norm_nonneg (vecOfMat (X.submatrix (slotsEquiv φ t) (slotsEquiv φ t))),
    norm_nonneg (vecOfMat X)]

/-- Reindexing isomorphism `U(α) ≃* U(β)` induced by a basis equivalence `φ : α ≃ β`. -/
def unitaryReindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (φ : α ≃ β) : Matrix.unitaryGroup α ℂ ≃* Matrix.unitaryGroup β ℂ where
  toFun U := ⟨U.1.submatrix φ.symm φ.symm, WCirc.submatrix_equiv_mem_unitaryGroup U.2 φ.symm⟩
  invFun V := ⟨V.1.submatrix φ φ, WCirc.submatrix_equiv_mem_unitaryGroup V.2 φ⟩
  left_inv U := by apply Subtype.ext; ext x y; simp [Matrix.submatrix_apply]
  right_inv V := by apply Subtype.ext; ext x y; simp [Matrix.submatrix_apply]
  map_mul' U V := by
    apply Subtype.ext
    exact (Matrix.submatrix_mul_equiv U.1 V.1 φ.symm φ.symm φ.symm).symm

theorem continuous_unitaryReindex {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (φ : α ≃ β) : Continuous (unitaryReindex φ) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi; intro r; apply continuous_pi; intro c
  exact (continuous_apply (φ.symm c)).comp ((continuous_apply (φ.symm r)).comp continuous_subtype_val)

/-- Canonical equivalence `(Fin 2 × Fin 2) ≃ Two` (note `ZMod 2 = Fin 2` definitionally). -/
def twoPairEquiv : (Fin 2 × Fin 2) ≃ Two where
  toFun p := ![p.1, p.2]
  invFun f := (f 0, f 1)
  left_inv p := by ext <;> rfl
  right_inv f := by funext i; fin_cases i <;> rfl

/-- `wordEquiv a` typed on `Fin a → Fin 2` (definitionally equal to `Elem.St (Fin a)`). -/
def wordEquivFin2 (a : ℕ) : (Fin a → Fin 2) ≃ Fin (2 ^ a) := wordEquiv a

/-- Matching `quditPairGate 2 a e` with `embedEdge a e` via `wordEquivFin2 a` and `twoPairEquiv`. -/
theorem embedEdge_submatrix_eq_quditPairGate (a : ℕ) (e : Fin (a - 1))
    (U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    (embedEdge a e (unitaryReindex twoPairEquiv U)).1.submatrix
        (wordEquivFin2 a) (wordEquivFin2 a) =
      quditPairGate 2 a e U.1 := by
  ext x y
  let x' : Elem.St (Fin a) := x
  let y' : Elem.St (Fin a) := y
  change (if ∀ k : Fin a, k ≠ ⟨e.1, by omega⟩ → k ≠ ⟨e.1 + 1, by omega⟩ →
        (wordEquiv a).symm ((wordEquiv a) x') k = (wordEquiv a).symm ((wordEquiv a) y') k
      then U.1 (twoPairEquiv.symm ![(wordEquiv a).symm ((wordEquiv a) x') ⟨e.1, by omega⟩,
          (wordEquiv a).symm ((wordEquiv a) x') ⟨e.1 + 1, by omega⟩])
        (twoPairEquiv.symm ![(wordEquiv a).symm ((wordEquiv a) y') ⟨e.1, by omega⟩,
          (wordEquiv a).symm ((wordEquiv a) y') ⟨e.1 + 1, by omega⟩])
      else 0) =
    if ∀ k : Fin a, k.1 ≠ e.1 → k.1 ≠ e.1 + 1 → x k = y k then
      U.1 (x ⟨e.1, by omega⟩, x ⟨e.1 + 1, by omega⟩)
        (y ⟨e.1, by omega⟩, y ⟨e.1 + 1, by omega⟩)
    else 0
  simp only [Equiv.symm_apply_apply]
  have hcond : (∀ k : Fin a, k ≠ ⟨e.1, by omega⟩ → k ≠ ⟨e.1 + 1, by omega⟩ → x' k = y' k) ↔
      (∀ k : Fin a, k.1 ≠ e.1 → k.1 ≠ e.1 + 1 → x k = y k) := by
    constructor
    · intro h k h1 h2
      exact h k (fun hk => h1 (congrArg Fin.val hk)) (fun hk => h2 (congrArg Fin.val hk))
    · intro h k h1 h2
      exact h k (fun hk => h1 (Fin.ext hk)) (fun hk => h2 (Fin.ext hk))
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h3) h1
  · rfl

/-- Pushforward of a right-invariant Borel probability measure along a continuous group
isomorphism is a right-invariant Borel probability measure. -/
private theorem isMulRightInvariant_map_mulEquiv {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsMulRightInvariant] (e : G ≃* H) (he : Continuous e) :
    (μ.map e).IsMulRightInvariant where
  map_mul_right_eq_self h := by
    have hm : Measurable e := he.measurable
    have ha : Measurable (fun x : H => x * h) := (continuous_id.mul continuous_const).measurable
    have hb : Measurable (fun x : G => x * e.symm h) :=
      (continuous_id.mul continuous_const).measurable
    rw [Measure.map_map ha hm]
    have hfun : (fun x : H => x * h) ∘ e = e ∘ (fun y : G => y * e.symm h) := by
      funext y; simp [map_mul]
    rw [hfun, ← Measure.map_map hm hb, map_mul_right_eq_self]

/-- Specialize `BHH_Theorem5_Item1` at `d = 2` to `globalHaarOp a t - globalHaarProj a t` on
`VecSpace (Fin (2 ^ a)) t`. -/
theorem globalHaarOp_contraction_of_bhh5 (hBHH5 : BHH_Theorem5_Item1)
    {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) (hlem18 : ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ a) :
    ∀ v : VecSpace (Fin (2 ^ a)) t,
      ‖(globalHaarOp a t - globalHaarProj a t) v‖ ≤
        (1 - 1 / bhhThm5Denom 2 a t) * ‖v‖ := by
  let : MeasurableSpace (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) := ⟨rfl⟩
  let : MeasurableSpace (Matrix.unitaryGroup (Fin a → Fin 2) ℂ) := borel _
  have : BorelSpace (Matrix.unitaryGroup (Fin a → Fin 2) ℂ) := ⟨rfl⟩
  let μ_loc := haarProb (Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ)
  let μ_glob := haarProb (Matrix.unitaryGroup (Fin a → Fin 2) ℂ)
  let e2 := unitaryReindex twoPairEquiv
  let eReg := unitaryReindex (wordEquivFin2 a)
  have he2_cont : Continuous e2 := continuous_unitaryReindex twoPairEquiv
  have heReg_cont : Continuous eReg := continuous_unitaryReindex (wordEquivFin2 a)
  have hprob_e2 : IsProbabilityMeasure (μ_loc.map e2) :=
    (Measure.isProbabilityMeasure_map_iff he2_cont.measurable.aemeasurable).mpr inferInstance
  have hright_e2 : (μ_loc.map e2).IsMulRightInvariant :=
    isMulRightInvariant_map_mulEquiv μ_loc e2 he2_cont
  have hmap_e2 : μ_loc.map e2 = haarProb (Matrix.unitaryGroup Two ℂ) :=
    eq_haarProb_of_rightInvariant (μ_loc.map e2)
  have hprob_eReg : IsProbabilityMeasure (μ_glob.map eReg) :=
    (Measure.isProbabilityMeasure_map_iff heReg_cont.measurable.aemeasurable).mpr inferInstance
  have hright_eReg : (μ_glob.map eReg).IsMulRightInvariant :=
    isMulRightInvariant_map_mulEquiv μ_glob eReg heReg_cont
  have hmap_eReg : μ_glob.map eReg = haarProb (HaarMatrix.GroupM (2 ^ a)) :=
    eq_haarProb_of_rightInvariant (μ_glob.map eReg)
  -- Continuous linear map reindexing Space (Fin (2^a)) t → Space (Fin a → Fin 2) t
  let reidxLin : Space (Fin (2 ^ a)) t →ₗ[ℂ] Space (Fin a → Fin 2) t :=
    { toFun := fun Y => Y.submatrix (slotsEquiv (wordEquivFin2 a) t) (slotsEquiv (wordEquivFin2 a) t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let reidxCLM : Space (Fin (2 ^ a)) t →L[ℂ] Space (Fin a → Fin 2) t :=
    reidxLin.toContinuousLinearMap
  let vecToMatCLM : VecSpace (Fin (2 ^ a)) t →L[ℂ] Space (Fin (2 ^ a)) t :=
    vecOfMat.symm.toLinearMap.toContinuousLinearMap
  intro v
  let X0 : Space (Fin (2 ^ a)) t := vecOfMat.symm v
  let X : Space (Fin a → Fin 2) t := reidxCLM X0
  have hbound := hBHH5 2 a t (by decide) ha ht (by simpa using hlem18) μ_loc μ_glob X
  -- Identify reidxCLM (vecOfMat.symm (localHaarOp a t e v)) with the d=2 local integral
  have hloc_eq (e : Fin (a - 1)) :
      reidxCLM (vecOfMat.symm (localHaarOp a t e v)) =
        ∫ U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ,
          conjMap (tensor (quditPairGate 2 a e U.1) t) X ∂μ_loc := by
    have hint_v := (continuous_localRepU a t e v).integrable_of_hasCompactSupport
      (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
    have hcomp := (reidxCLM.comp vecToMatCLM).integral_comp_comm hint_v
    change (reidxCLM.comp vecToMatCLM)
      (∫ U : Matrix.unitaryGroup Two ℂ, localRepU a t e U v ∂(haarProb _)) = _
    rw [← hcomp, ← hmap_e2]
    have hcont_f : Continuous (fun W : Matrix.unitaryGroup Two ℂ =>
        (reidxCLM.comp vecToMatCLM) (localRepU a t e W v)) :=
      (reidxCLM.comp vecToMatCLM).continuous.comp (continuous_localRepU a t e v)
    rw [integral_map he2_cont.measurable.aemeasurable hcont_f.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    change (conjMap (tensor (embedEdge a e (e2 U)).1 t) X0).submatrix
        (slotsEquiv (wordEquivFin2 a) t) (slotsEquiv (wordEquivFin2 a) t) = _
    rw [conjMap_submatrix (wordEquivFin2 a), embedEdge_submatrix_eq_quditPairGate]
    rfl
  -- Identify reidxCLM (vecOfMat.symm (globalHaarProj a t v)) with the d=2 global integral
  have hglob_eq :
      reidxCLM (vecOfMat.symm (globalHaarProj a t v)) =
        ∫ V : Matrix.unitaryGroup (Fin a → Fin 2) ℂ, conjMap (tensor V.1 t) X ∂μ_glob := by
    rw [globalHaarProj_eq_integral]
    have hint_v := (continuous_repU t v).integrable_of_hasCompactSupport
      (μ := haarProb _) (HasCompactSupport.of_compactSpace _)
    have hcomp := (reidxCLM.comp vecToMatCLM).integral_comp_comm hint_v
    change (reidxCLM.comp vecToMatCLM)
      (∫ W : HaarMatrix.GroupM (2 ^ a), repU t W v ∂(haarProb _)) = _
    rw [← hcomp, ← hmap_eReg]
    have hcont_f : Continuous (fun W : HaarMatrix.GroupM (2 ^ a) =>
        (reidxCLM.comp vecToMatCLM) (repU t W v)) :=
      (reidxCLM.comp vecToMatCLM).continuous.comp (continuous_repU t v)
    rw [integral_map heReg_cont.measurable.aemeasurable hcont_f.aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
    change (conjMap (tensor (eReg V).1 t) X0).submatrix
        (slotsEquiv (wordEquivFin2 a) t) (slotsEquiv (wordEquivFin2 a) t) = _
    rw [conjMap_submatrix (wordEquivFin2 a)]
    have hV : (eReg V).1.submatrix (wordEquivFin2 a) (wordEquivFin2 a) = V.1 := by
      ext x y; simp [eReg, unitaryReindex, Matrix.submatrix_apply]
    rw [hV]
    rfl
  -- Identify reidxCLM (vecOfMat.symm ((globalHaarOp a t - globalHaarProj a t) v))
  have hdiff_eq :
      reidxCLM (vecOfMat.symm ((globalHaarOp a t - globalHaarProj a t) v)) =
        ((((a - 1 : ℕ) : ℂ)⁻¹) • ∑ e : Fin (a - 1),
          ∫ U : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ,
            conjMap (tensor (quditPairGate 2 a e U.1) t) X ∂μ_loc) -
        (∫ V : Matrix.unitaryGroup (Fin a → Fin 2) ℂ, conjMap (tensor V.1 t) X ∂μ_glob) := by
    rw [LinearMap.sub_apply, map_sub, map_sub, hglob_eq]
    congr 1
    simp only [globalHaarOp, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun e _ => hloc_eq e
  have hnorm_lhs : ‖(globalHaarOp a t - globalHaarProj a t) v‖ =
      ‖vecOfMat (reidxCLM (vecOfMat.symm ((globalHaarOp a t - globalHaarProj a t) v)))‖ := by
    change ‖(globalHaarOp a t - globalHaarProj a t) v‖ =
      ‖vecOfMat ((vecOfMat.symm ((globalHaarOp a t - globalHaarProj a t) v)).submatrix
        (slotsEquiv (wordEquivFin2 a) t) (slotsEquiv (wordEquivFin2 a) t))‖
    rw [norm_vecOfMat_submatrix (wordEquivFin2 a) t, LinearEquiv.apply_symm_apply]
  have hnorm_rhs : ‖v‖ = ‖vecOfMat X‖ := by
    change ‖v‖ = ‖vecOfMat (X0.submatrix (slotsEquiv (wordEquivFin2 a) t) (slotsEquiv (wordEquivFin2 a) t))‖
    rw [norm_vecOfMat_submatrix (wordEquivFin2 a) t]
    exact (congrArg norm (LinearEquiv.apply_symm_apply vecOfMat v)).symm
  rw [hnorm_lhs, hdiff_eq, hnorm_rhs]
  simpa only [one_div] using hbound

/-! ### Section 3: Parameter bounds and `ClosedMixing.MixingHolds` -/

theorem card_slots (τ : Type) [Fintype τ] (t : ℕ) :
    Fintype.card (Slots τ t) = (Fintype.card τ) ^ t := by
  induction t with
  | zero =>
    change Fintype.card Unit = (Fintype.card τ) ^ 0
    simp
  | succ t ih =>
    change Fintype.card (τ × Slots τ t) = (Fintype.card τ) ^ (t + 1)
    rw [Fintype.card_prod, ih, pow_succ']

theorem bhhThm5Denom_ge_one {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t) :
    1 ≤ bhhThm5Denom 2 a t := by
  unfold bhhThm5Denom
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hc : (1 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) := by
    have h1 : 0 < Nat.clog 2 (4 * t) := Nat.clog_pos (by decide) (by omega)
    exact_mod_cast h1
  have hr : (1 : ℝ) ≤ (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) :=
    Real.one_le_rpow ht' (div_nonneg (by norm_num) (by linarith [Real.log_two_gt_d9]))
  have hc2 : (1 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) ^ 2 := one_le_pow₀ hc
  have ht5 : (1 : ℝ) ≤ (t : ℝ) ^ 5 := one_le_pow₀ ht'
  have hprod : (1 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) ^ 2 * (2 : ℝ) ^ 2 *
      (t : ℝ) ^ 5 * (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) := by
    have h1 : (1 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) ^ 2 * (2 : ℝ) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ (t : ℝ) ^ 5 * (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) := by nlinarith
    nlinarith
  nlinarith

theorem bhhThm5Denom_le {a t : ℕ} (ht : 1 ≤ t) :
    bhhThm5Denom 2 a t ≤ 170000 * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12 := by
  have hm := moment_factor_le t ht
  have ha : (a : ℝ) ≤ (a : ℝ) + 1 := by linarith
  have hm0 : (0 : ℝ) ≤ (Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 *
      (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hshape : bhhThm5Denom 2 a t =
      170000 * (a : ℝ) * ((Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 *
        (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2)) := by
    unfold bhhThm5Denom; norm_num; ring
  rw [hshape]
  have h1 : (170000 : ℝ) * (a : ℝ) ≤ 170000 * ((a : ℝ) + 1) := by linarith
  exact mul_le_mul h1 hm hm0 (by positivity)

/-- **Main mixing closure:** From `Cited.Boykin_Sec3`, verbatim `BourgainGamburd_Theorem1`,
and `BHH_Theorem5_Item1`, the eleven-slot scheduled walk satisfies `ClosedMixing.MixingHolds`. -/
theorem mixingHolds_of_published
    (hB : Cited.Boykin_Sec3) (hBG : BourgainGamburd_Theorem1) (hBHH5 : BHH_Theorem5_Item1) :
    ClosedMixing.MixingHolds := by
  obtain ⟨L, hL, hbg⟩ := g11_bg_gap hB hBG
  set δ' : ℝ := min (1 - L / 22) (2 / 11 : ℝ)
  have hδ'_pos : 0 < δ' := lt_min (by linarith) (by norm_num)
  let C₀ : ℕ := max 1 ⌈(170000 : ℝ) / δ'⌉₊
  have hC₀_ge1 : 1 ≤ C₀ := le_max_left 1 _
  have hC₀_ge : (170000 : ℝ) / δ' ≤ (C₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈(170000 : ℝ) / δ'⌉₊)
  have hC₀δ' : (170000 : ℝ) ≤ (C₀ : ℝ) * δ' := by
    rwa [div_le_iff₀ hδ'_pos] at hC₀_ge
  have hwalk : ∀ (a s : ℕ), 30 ≤ a → 0 < s → 32768 * s ≤ 2 ^ a →
      3 * Nat.clog 2 (4 * HaarCutoff.order s) ≤ a →
      Nonempty (PhysicalDesign.WalkInput a s (WalkParams.steps C₀ a (HaarCutoff.order s))) := by
    intro a s ha hs hsa hsize
    have ha2 : 2 ≤ a := by omega
    have hsq : s ≤ 2 ^ a := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) hsa
    set t : ℕ := HaarCutoff.order s
    have ht : 1 ≤ t := by
      have hk : 0 < Nat.clog 2 (s + 1) := Nat.clog_pos (by decide) (by omega)
      dsimp only [t, HaarCutoff.order]
      omega
    set g : ℕ := WalkParams.steps C₀ a t
    have hg_pos : 1 ≤ g := by
      have h1 : 1 ≤ C₀ * (a + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : 1 ≤ (t + 1) ^ 12 := Nat.one_le_pow 12 (t + 1) (by omega)
      have h3 : 1 ≤ 1 + a * t + WalkParams.precision a t := by omega
      dsimp only [g, WalkParams.steps]
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    set F : ℝ := bhhThm5Denom 2 a t
    have hF_ge1 : 1 ≤ F := bhhThm5Denom_ge_one ha2 ht
    have hF_le : F ≤ 170000 * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12 := bhhThm5Denom_le ht
    have hlem18 : ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ a := published_size a t ht hsize
    have hBHH : ∀ v : VecSpace (Fin (2 ^ a)) t,
        ‖(globalHaarOp a t - globalHaarProj a t) v‖ ≤ (1 - 1 / F) * ‖v‖ :=
      globalHaarOp_contraction_of_bhh5 hBHH5 ha2 ht hlem18
    obtain ⟨_, hδ'F_le, hstep⟩ := global_contraction_of_haar_gap ha2 t L hL hbg F hF_ge1 hBHH
    obtain ⟨μ, hprob, hinv⟩ := haar_exists (2 ^ a)
    have hr0 : 0 ≤ 1 - δ' / F := by linarith
    -- Step 1: HS 2 → 2 bound for the g-step walk
    have hhs : ∀ X : Space (Fin (2 ^ a)) t,
        ∑ p : Slots (Fin (2 ^ a)) t × Slots (Fin (2 ^ a)) t,
          ‖(walkTwirl (walk G11 a g) t - haarTwirl (2 ^ a) t μ) X p.1 p.2‖ ^ 2 ≤
          ((1 - δ' / F) ^ g) ^ 2 *
            ∑ p : Slots (Fin (2 ^ a)) t × Slots (Fin (2 ^ a)) t, ‖X p.1 p.2‖ ^ 2 := by
      intro X
      have h1 := walk_hsOpNorm_le ha2 t g hg_pos μ hr0 hstep X
      rw [← norm_sq_vecOfMat, ← norm_sq_vecOfMat, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    -- Step 2: Convert HS 2 → 2 bound to full diamond-norm bound via DiamondHS
    have hdiam_raw : DiamondNormLE (walkTwirl (walk G11 a g) t - haarTwirl (2 ^ a) t μ)
        ((Fintype.card (Slots (Fin (2 ^ a)) t) : ℝ) * (1 - δ' / F) ^ g) :=
      diamondNormLE_of_hsOpNorm _ (pow_nonneg hr0 g) hhs
    have hcard : (Fintype.card (Slots (Fin (2 ^ a)) t) : ℝ) = (2 : ℝ) ^ (a * t) := by
      rw [card_slots, Fintype.card_fin, ← pow_mul]
      push_cast; rfl
    rw [hcard] at hdiam_raw
    -- Step 3: Show 2^{a t} * (1 - δ' / F)^g ≤ twirlTolerance s t
    have hdecay : (2 : ℝ) ^ (a * t) * (1 - δ' / F) ^ g ≤ HaarCutoff.twirlTolerance s t := by
      set τ : ℝ := HaarCutoff.twirlTolerance s t
      have hτ0 : 0 < τ := by
        dsimp only [τ, HaarCutoff.twirlTolerance]
        have : (0 : ℝ) < s := by exact_mod_cast hs
        positivity
      have hpow_exp : (1 - δ' / F) ^ g ≤ Real.exp (-((g : ℝ) * (δ' / F))) := by
        have h1 : 1 - δ' / F ≤ Real.exp (-(δ' / F)) := by
          linarith [Real.add_one_le_exp (-(δ' / F))]
        calc (1 - δ' / F) ^ g
            ≤ (Real.exp (-(δ' / F))) ^ g := pow_le_pow_left₀ hr0 h1 g
          _ = Real.exp ((g : ℝ) * (-(δ' / F))) := (Real.exp_nat_mul _ g).symm
          _ = Real.exp (-((g : ℝ) * (δ' / F))) := by ring_nf
      have hF_le_C₀ : F ≤ ((C₀ : ℝ) * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12) * δ' := by
        have hpos : (0 : ℝ) ≤ ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12 := by positivity
        calc F ≤ 170000 * (((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12) := by linarith
          _ ≤ ((C₀ : ℝ) * δ') * (((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12) :=
              mul_le_mul_of_nonneg_right hC₀δ' hpos
          _ = ((C₀ : ℝ) * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12) * δ' := by ring
      have hratio : 1 ≤ ((C₀ : ℝ) * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12) * (δ' / F) := by
        rw [← mul_div_assoc, one_le_div (by linarith)]
        exact hF_le_C₀
      have hg_cast : (g : ℝ) = ((C₀ : ℝ) * ((a : ℝ) + 1) * ((t : ℝ) + 1) ^ 12) *
          ((1 + a * t + WalkParams.precision a t : ℕ) : ℝ) := by
        dsimp only [g, WalkParams.steps]; push_cast; ring
      have hgδ : ((1 + a * t + WalkParams.precision a t : ℕ) : ℝ) ≤ (g : ℝ) * (δ' / F) := by
        rw [hg_cast]
        have h1 := mul_le_mul_of_nonneg_right hratio
          (Nat.cast_nonneg (1 + a * t + WalkParams.precision a t))
        linarith
      have hlog_fit := (log_factor_le hs hsq t).2
      have hlog_τ : Real.log (1 / τ) ≤ Real.log (1 / (τ / 4)) := by
        apply Real.log_le_log (by positivity)
        rw [div_le_div_iff₀ hτ0 (by positivity)]
        linarith
      have hexp_arg : (a : ℝ) * t * Real.log 2 + Real.log (1 / τ) ≤ (g : ℝ) * (δ' / F) := by
        linarith
      have h2pow : Real.exp ((a : ℝ) * t * Real.log 2) = (2 : ℝ) ^ (a * t) := by
        rw [show (a : ℝ) * t * Real.log 2 = ((a * t : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
          ← Real.log_pow, Real.exp_log (by positivity)]
      have hexp_le : Real.exp (-((g : ℝ) * (δ' / F))) ≤ ((2 : ℝ) ^ (a * t))⁻¹ * τ := by
        calc Real.exp (-((g : ℝ) * (δ' / F)))
            ≤ Real.exp (-((a : ℝ) * t * Real.log 2 + Real.log (1 / τ))) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (-((a : ℝ) * t * Real.log 2)) * Real.exp (-(Real.log (1 / τ))) := by
              rw [neg_add, Real.exp_add]
          _ = (Real.exp ((a : ℝ) * t * Real.log 2))⁻¹ * (Real.exp (Real.log (1 / τ)))⁻¹ := by
              rw [Real.exp_neg, Real.exp_neg]
          _ = ((2 : ℝ) ^ (a * t))⁻¹ * τ := by
              rw [h2pow, Real.exp_log (by positivity), one_div, inv_inv]
      calc (2 : ℝ) ^ (a * t) * (1 - δ' / F) ^ g
          ≤ (2 : ℝ) ^ (a * t) * Real.exp (-((g : ℝ) * (δ' / F))) :=
            mul_le_mul_of_nonneg_left hpow_exp (by positivity)
        _ ≤ (2 : ℝ) ^ (a * t) * (((2 : ℝ) ^ (a * t))⁻¹ * τ) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ = τ := by field_simp
    have hdiam : DiamondNormLE (walkTwirl (walk G11 a g) t - haarTwirl (2 ^ a) t μ)
        (HaarCutoff.twirlTolerance s t) :=
      hdiam_raw.mono hdecay
    rw [walkTwirl_walk_g11] at hdiam
    exact ⟨BHHLift.walkInput a s g (by omega) μ hdiam⟩
  exact ⟨C₀, ⟨fun a s ha hs hsa hsize => Classical.choice (hwalk a s ha hs hsa hsize)⟩⟩

/-! ### Section 4: Theorem J.1 endpoints from `Boykin_Sec3`, `BourgainGamburd_Theorem1`, and `BHH_Theorem5_Item1` -/

open JointOutputSchedule RecursiveSchedule RecordPrecision OracleRecords in
/-- `ClosedMixing.probability` with `MixingHolds` discharged by `mixingHolds_of_published`. -/
theorem probability_of_published
    (hB : Cited.Boykin_Sec3) (hBG : BourgainGamburd_Theorem1) (hBHH5 : BHH_Theorem5_Item1) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ‖Exec.cm X.get - U‖ ≤ PrecisionSchedule.budget (u n p + 8) (scheduled C₀ n p).J →
      ∀ {ε δ : ℝ}, (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p X U ε) : ℝ) /
        2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ClosedMixing.probability (mixingHolds_of_published hB hBG hBHH5)

section Endpoints
open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit
  JointOutputSchedule

/-- `ClosedMixing.oracle` with `MixingHolds` discharged by `mixingHolds_of_published`. -/
theorem oracle_of_published
    (hB : Cited.Boykin_Sec3) (hBG : BourgainGamburd_Theorem1) (hBHH5 : BHH_Theorem5_Item1) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ),
      3 * singleBudget C₀ n p ≤ 11010048 * n + 786462 ∧
      (let C := final C₀ n p
       letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
       let g := ScheduledBank.steps (scheduled C₀ n p) C₀
       Nat.clog 2 (Fintype.card (QuantumRegisterCount.one C PublicDepth.cutoff g)) ≤
          QuantumRegisterCount.envelope C₀ n p ∧
       Nat.clog 2 (Fintype.card (QuantumRegisterCount.three C PublicDepth.cutoff g)) ≤
          QuantumRegisterCount.envelope C₀ n p) ∧
      inputBits C₀ n p ≤ 655369 * n + 4 * p + 4 * Nat.clog 2 (RecursiveAccuracy.lipBound
        (FixedTerminal.rounds PublicDepth.cutoff) + 33) + 108 ∧
      ∀ (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ {ε δ : ℝ}, (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
      StageWidths.Fits (inputBits C₀ n p) 2 (DenseInputGuarantee.data y).get ∧
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p (DenseInputGuarantee.data y) U ε) : ℝ) /
        2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ClosedMixing.oracle (mixingHolds_of_published hB hBG hBHH5)

/-- `ClosedMixing.strassen` with `MixingHolds` discharged by `mixingHolds_of_published`. -/
theorem strassen_of_published
    (hB : Cited.Boykin_Sec3) (hBG : BourgainGamburd_Theorem1) (hBHH5 : BHH_Theorem5_Item1) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J), U ∈ unitaryGroup _ ℂ →
    let D := scheduled C₀ n p
    let g := ScheduledBank.steps D C₀
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let bits := ScheduledBank.seedBits C₀ n
    let X := rounded C₀ n p U
    let S := PhysicalBank.setup C g bits X
    let R := D.K * (D.L + 1) * D.J + Nat.clog 2 (D.J + 1) + r + 2
    let bad := fun t => @decide (¬RecursiveAccuracy.Passes Strassen.formula (by decide) g
      (SampledCodeBank.fill S t) PublicDepth.cutoff (11010048 * n + 786462) p X U) (Classical.propDecidable _)
    2 ^ r * Pipeline.paths (List.range (2 ^ bits)) R (fun t => History.bit (bad t)) D.J [] ≤
      (((List.range (2 ^ bits)).length) ^ R) ^ D.J :=
  ClosedMixing.strassen (mixingHolds_of_published hB hBG hBHH5)

/-- `ClosedMixing.quantum_and_product` with `MixingHolds` discharged by `mixingHolds_of_published`. -/
theorem quantum_and_product_of_published
    (hB : Cited.Boykin_Sec3) (hBG : BourgainGamburd_Theorem1) (hBHH5 : BHH_Theorem5_Item1)
    (extRank : Exponent.RationalNineQuarters) (γ : ℝ) (hg : 0 < γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9 / 4 + γ)), ∀ (n p r : ℕ) (U : Target C₀ n p),
      U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ (ε δ : ℝ), (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
      (badCount C₀ n p r (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε) : ℝ) /
        2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ClosedMixing.quantum_and_product (mixingHolds_of_published hB hBG hBHH5) extRank γ hg

end Endpoints

end LinearQuerySynthesis.RandomSubcubic.Published
end

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/-- Theorem J.1 in elementary gates with `MixingHolds` discharged by
`Published.mixingHolds_of_published` (from `Cited.Boykin_Sec3`, verbatim
`BourgainGamburd_Theorem1`, and `BHH_Theorem5_Item1`). -/
theorem j1_elementary_of_published (hRz : Elem.RzSynth)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X X3 : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype X3)
      (_ : DecidableEq X3)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ι : X ↪ X3) (ops : List (Elem.EOp Unit 1 X))
      (ops3 : List (Elem.EOp Unit 1 X3))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St X3),
      DataPort dW e ∧ DataPort (dW.trans ι) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks ops3 = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ ops3, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans ι)) ∧
      Fintype.card X3 ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops3 ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p + 1) + 8) D.J →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ι ops ops3 e e3 U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  j1_elementary_closed hRz (Published.mixingHolds_of_published hB hBG hBHH5)

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
