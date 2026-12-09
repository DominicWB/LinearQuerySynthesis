import LinearQuerySynthesis.Elem.RzGen

/-! # Theorem F.1: the cited rotation-synthesis results as published, and the package form derived -/

/-!
* `Cited.VMW_Theorem_4_3`: van Melkebeek and Watson, Theorem 4.3 (existence clause), as published.
* `Cited.Boykin_Sec3`: Boykin, Mor, Pulver, Roychowdhury and Vatan, Sec. 3 (first step), as published
  (density of products of `H` and `T` in `SU(2)`, up to a scalar phase).
* `Cited.rzSynth_of_published`: derives `Elem.RzSynth` from `VMW_Theorem_4_3` and `Boykin_Sec3`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Cited

open Matrix Elem

/-- **[vmw, Theorem 4.3], existence clause, as published.** "For each constant integer `d ≥ 2` the
following holds. Suppose `S ⊆ U(d)` is a finite set closed under adjoint such that for every
`U ∈ U(d)` and every `ε > 0` there exists a sequence `U_1, …, U_k ∈ S` and a global phase factor
`e^{iθ}` such that `‖U - e^{iθ} U_k ⋯ U_1‖ ≤ ε`. Then for every `U ∈ U(d)` and every `ε > 0` there
exists a sequence `U_1, …, U_k ∈ S` with `k ≤ polylog(1/ε)` and a global phase factor `e^{iθ}` such
that `‖U - e^{iθ} U_k ⋯ U_1‖ ≤ ε`." (Theorem 4.3.)

Reading of the notation: `‖·‖` is the operator norm on `ℂ^d`; the list `l` is
`[U_k, …, U_1]`, so `l.prod = U_k ⋯ U_1`; `k ≤ polylog(1/ε)` is `k ≤ c (log₂(1/ε))^e` on
`0 < ε ≤ 1/2` with `c, e` depending on `d` and `S` only ("the constant factors in the efficiency
parameters depend on `S`"); the theorem states no value of `e`; `ℂ^d` is `ι → ℂ` for a finite
index type `ι` with `d` elements (the statement does not depend on the names of the basis
vectors; the package's one-qubit matrices are indexed by `ZMod 2`). The algorithmic clause ("Moreover,
such a sequence can be computed by a deterministic algorithm running in time `polylog(1/ε)` …") is
stated separately in the indexed bit-cost model in `Consistency/VMWPolyTimeGen.lean`
(`Cited.VMW_Theorem_4_3_IBC`, `Cited.VMW_PolyTimeGen`). -/
def VMW_Theorem_4_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], 2 ≤ Fintype.card ι →
    ∀ S : Set (Matrix ι ι ℂ), S.Finite →
    (∀ g ∈ S, g ∈ unitaryGroup ι ℂ) → (∀ g ∈ S, gᴴ ∈ S) →
    (∀ U ∈ unitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ (l : List (Matrix ι ι ℂ)) (θ : ℝ), (∀ g ∈ l, g ∈ S) ∧
        ‖U - Complex.exp ((θ : ℂ) * Complex.I) • l.prod‖ ≤ ε) →
    ∃ (c : ℝ) (e : ℕ), ∀ U ∈ unitaryGroup ι ℂ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ (l : List (Matrix ι ι ℂ)) (θ : ℝ), (∀ g ∈ l, g ∈ S) ∧
        (l.length : ℝ) ≤ c * Real.logb 2 (1 / ε) ^ e ∧
        ‖U - Complex.exp ((θ : ℂ) * Complex.I) • l.prod‖ ≤ ε

/-- **[boykin, Sec. 3], first step, as published.** "we show that `H` and `σ_z^{1/4}` form a dense
set in `SU(2)`; i.e. for any element of `SU(2)` and desired degree of precision, there exists a
finite product of `H` and `σ_z^{1/4}` that approximates it to this desired degree of precision."
(Boykin et al., Sec. 3; `σ_z^{1/4} = diag(1, e^{iπ/4}) = T` by the source's convention
`σ_j^α = e^{iπα/2} e^{-iπασ_j/2}`.)

Reading: neither `H` nor `T` has determinant one, so the approximation is up to a scalar phase
(the manuscript's "projectively universal", Appendix E.5, `eq:synthesislength`). The word uses `H` and `T` only. -/
def Boykin_Sec3 : Prop :=
  ∀ U ∈ specialUnitaryGroup (ZMod 2) ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ (l : List OG) (θ : ℝ), (∀ g ∈ l, g ≠ OG.Tdg) ∧
      ‖U - Complex.exp ((θ : ℂ) * Complex.I) • owEval l‖ ≤ ε

/-- The alphabet `{H, T, T†}` as a set of `2 × 2` matrices. -/
def htSet : Set (Matrix (ZMod 2) (ZMod 2) ℂ) := {matH, matT, matTdg}

theorem owEval_eq_prod : ∀ l : List OG, owEval l = ((l.map OG.mat).reverse).prod
  | [] => by simp [owEval]
  | g :: l => by
    rw [owEval, owEval_eq_prod l, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_singleton]

theorem mat_mem_htSet (g : OG) : g.mat ∈ htSet := by
  cases g <;> simp [htSet, OG.mat]

/-- Every one-qubit unitary is approximated by words of `H`, `T` up to phase: the hypothesis of
[vmw, Theorem 4.3] for `S = {H, T, T†}`, from [boykin] (a unitary is a phase times an element of
`SU(2)`). -/
theorem dense_of_boykin (hB : Boykin_Sec3) :
    ∀ U ∈ unitaryGroup (ZMod 2) ℂ, ∀ ε : ℝ, 0 < ε →
      ∃ (l : List (Matrix (ZMod 2) (ZMod 2) ℂ)) (θ : ℝ), (∀ g ∈ l, g ∈ htSet) ∧
        ‖U - Complex.exp ((θ : ℂ) * Complex.I) • l.prod‖ ≤ ε := by
  intro U hU ε hε
  have hdet : ‖U.det‖ = 1 := by
    have h := Matrix.det_of_mem_unitary hU
    exact CStarRing.norm_of_mem_unitary h
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff (U.det)).1 hdet
  set a : ℂ := Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) with ha
  have hna : ‖a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have haa : a * star a = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hna]; norm_num
  have hV : a • U ∈ specialUnitaryGroup (ZMod 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, haa, one_smul]
      exact mem_unitaryGroup_iff.1 hU
    · rw [Matrix.det_smul, ZMod.card, ← hφ, ha, ← Complex.exp_nat_mul, ← Complex.exp_add]
      rw [show ((2 : ℕ) : ℂ) * (((-(φ / 2) : ℝ) : ℂ) * Complex.I) + (φ : ℂ) * Complex.I = 0 by
        push_cast; ring]
      exact Complex.exp_zero
  obtain ⟨l, θ, -, herr⟩ := hB (a • U) hV ε hε
  refine ⟨(l.map OG.mat).reverse, θ + φ / 2, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hg)
    exact mat_mem_htSet g'
  · rw [← owEval_eq_prod]
    have e : U - Complex.exp (((θ + φ / 2 : ℝ) : ℂ) * Complex.I) • owEval l =
        star a • (a • U - Complex.exp ((θ : ℂ) * Complex.I) • owEval l) := by
      have hsa : star a = Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [ha, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
        congr 1
        push_cast; ring
      rw [smul_sub, smul_smul, smul_smul, mul_comm (star a) a, haa, one_smul, hsa,
        ← Complex.exp_add]
      congr 3
      push_cast; ring
    rw [e, norm_smul, norm_star, hna, one_mul]
    exact herr

/-- **`Elem.RzSynth` from the published statements** (item 3, existence form with the exponent the
source gives: unspecified). -/
theorem rzSynth_of_published (hV : VMW_Theorem_4_3) (hB : Boykin_Sec3) : RzSynth := by
  classical
  have hS : htSet.Finite := by simp [htSet]
  have hU : ∀ g ∈ htSet, g ∈ unitaryGroup (ZMod 2) ℂ := by
    intro g hg
    simp only [htSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact matH_mem_unitaryGroup
    · exact matT_mem_unitaryGroup
    · exact matTdg_mem_unitaryGroup
  have hadj : ∀ g ∈ htSet, gᴴ ∈ htSet := by
    intro g hg
    simp only [htSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg ⊢
    rcases hg with rfl | rfl | rfl
    · exact Or.inl matH_conjTranspose
    · exact Or.inr (Or.inr matTdg_eq.symm)
    · exact Or.inr (Or.inl (by rw [matTdg_eq, conjTranspose_conjTranspose]))
  obtain ⟨c, e, h⟩ := hV (ZMod 2) (by simp [ZMod.card]) htSet hS hU hadj (dense_of_boykin hB)
  refine ⟨c, e, fun β η hη hη1 => ?_⟩
  obtain ⟨l, θ, hl, hlen, herr⟩ := h (rz β) (rz_mem_unitaryGroup β) (η / 2) (by positivity)
    (by linarith)
  set toOG : Matrix (ZMod 2) (ZMod 2) ℂ → OG := fun g =>
    if h : ∃ o : OG, o.mat = g then h.choose else OG.H with htoOG
  have hmat : ∀ g ∈ htSet, (toOG g).mat = g := by
    intro g hg
    have hex : ∃ o : OG, o.mat = g := by
      simp only [htSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨OG.H, rfl⟩
      · exact ⟨OG.T, rfl⟩
      · exact ⟨OG.Tdg, rfl⟩
    rw [htoOG]
    simp only [dite_eq_left hex]
    exact hex.choose_spec
  refine ⟨(l.map toOG).reverse, -θ, ?_, ?_⟩
  · rw [List.length_reverse, List.length_map]
    have e1 : Real.logb 2 (1 / (η / 2)) = Real.logb 2 (1 / η) + 1 := by
      rw [show 1 / (η / 2) = (1 / η) * 2 by field_simp,
        Real.logb_mul (by positivity) (by norm_num), Real.logb_self_eq_one (by norm_num)]
    rw [← e1]; exact hlen
  · rw [owEval_eq_prod, List.map_reverse, List.reverse_reverse, List.map_map]
    have : l.map (OG.mat ∘ toOG) = l := by
      conv_rhs => rw [← List.map_id l]
      exact List.map_congr_left fun g hg => hmat g (hl g hg)
    rw [this]
    have e2 : l.prod - Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) • rz β =
        -(Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) •
          (rz β - Complex.exp ((θ : ℂ) * Complex.I) • l.prod)) := by
      rw [smul_sub, smul_smul, ← Complex.exp_add]
      rw [show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.exp_zero, one_smul]
      abel
    rw [e2, norm_neg, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_trans herr (by linarith)

end Cited

end LinearQuerySynthesis
