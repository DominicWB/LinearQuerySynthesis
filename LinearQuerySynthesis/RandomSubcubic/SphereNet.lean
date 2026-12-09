import LinearQuerySynthesis.RandomSubcubic.Nets
import LinearQuerySynthesis.RandomSubcubic.HaarCutoff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum

/-! A quarter-net on the complex unit sphere can have at most 9^(2s)
points. Pack disjoint open balls about separated points, then maximize the
cardinality of such a finite set to obtain a covering net. -/
namespace LinearQuerySynthesis.RandomSubcubic.SphereNet
open Metric Set MeasureTheory Module
open scoped Function ENNReal
open LinearQuerySynthesis.RandomSubcubic.Nets
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem separated_bound (S : Finset E) (unit : ∀ x ∈ S, ‖x‖ = 1)
    (sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1:ℝ)/4 ≤ ‖x-y‖) :
    S.card ≤ 9 ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  let V := μ.real (ball (0:E) 1)
  have vpos : 0 < V :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have value (x:E) (r:ℝ) (hr : 0 < r) :
      μ.real (ball x r) = r ^ finrank ℝ E * V := by
    simp [measureReal_def, μ.addHaar_ball_of_pos x hr, ENNReal.toReal_ofReal (pow_nonneg hr.le _), V]
  have dis : (S : Set E).Pairwise (Disjoint on fun x => ball x ((1:ℝ)/8)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    rw [dist_eq_norm]
    linarith [sep x hx y hy hxy]
  have sub : (⋃ x ∈ S, ball x ((1:ℝ)/8)) ⊆ ball (0:E) (9/8) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right, unit x hx]; norm_num
  have hvol : (S.card:ℝ) * ((1/8:ℝ) ^ finrank ℝ E * V) ≤
      (9/8:ℝ) ^ finrank ℝ E * V := calc
    _ = ∑ x ∈ S, μ.real (ball x ((1:ℝ)/8)) := by
      simp_rw [value _ ((1:ℝ)/8) (by norm_num)]
      simp
    _ = μ.real (⋃ x ∈ S, ball x ((1:ℝ)/8)) := by
      symm
      apply measureReal_biUnion_finset dis (fun _ _ => measurableSet_ball)
    _ ≤ _ := (measureReal_mono sub measure_ball_lt_top.ne).trans_eq (value _ _ (by norm_num))
  have h := (mul_le_mul_iff_of_pos_right vpos).mp (by simpa only [mul_assoc] using hvol :
    ((S.card:ℝ) * (1/8:ℝ)^finrank ℝ E) * V ≤ (9/8:ℝ)^finrank ℝ E * V)
  have h' : (S.card:ℝ) ≤ (9:ℝ)^finrank ℝ E := by
    apply (mul_le_mul_iff_of_pos_right (show (0:ℝ)<(1/8:ℝ)^finrank ℝ E by positivity)).mp
    rw [← mul_pow, show (9:ℝ) * (1/8) = 9/8 by ring]
    exact h
  exact_mod_cast h'

theorem exists_quarter_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ S : Finset E, Nonempty (QuarterNet E S) ∧ S.card ≤ 9 ^ finrank ℝ E := by
  classical
  let M := 9 ^ finrank ℝ E
  let Good := fun (S : Finset E) => (∀ x ∈ S, ‖x‖ = 1) ∧
    (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1:ℝ)/4 ≤ ‖x-y‖)
  let P := fun k => ∃ S : Finset E, Good S ∧ S.card = k
  have hzero : P 0 := ⟨∅, by simp [Good], rfl⟩
  obtain ⟨S, hgood, hs⟩ := Nat.findGreatest_spec (P:=P) (Nat.zero_le M) hzero
  have hcover (x:E) (hx : ‖x‖ = 1) : ∃ i : S, ‖x - i.val‖ ≤ (1:ℝ)/4 := by
    by_contra! miss
    have newpt : x ∉ S := fun hxS => by
      have hh := miss ⟨x,hxS⟩
      simp only [sub_self, norm_zero] at hh
      linarith
    have fresh : Good (insert x S) := by
      constructor
      · simpa using And.intro hx hgood.1
      · intro y hy z hz ne
        rcases Finset.mem_insert.mp hy with ey|hyIn
        · rcases Finset.mem_insert.mp hz with ez|hzIn
          · exact (ne (ey.trans ez.symm)).elim
          · subst y; exact (miss ⟨z,hzIn⟩).le
        · rcases Finset.mem_insert.mp hz with ez|hzIn
          · subst z; rw [norm_sub_rev]; exact (miss ⟨y,hyIn⟩).le
          · exact hgood.2 y hyIn z hzIn ne
    have cap := separated_bound (insert x S) fresh.1 fresh.2
    have hle := Nat.le_findGreatest (P:=P) (n:=M) cap ⟨_, fresh, rfl⟩
    rw [Finset.card_insert_of_notMem newpt, hs] at hle
    omega
  exact ⟨S, ⟨⟨Subtype.val, fun i => hgood.1 _ i.property, hcover⟩⟩,
    separated_bound S hgood.1 hgood.2⟩

/-- The two net cardinality hypotheses of `HaarCutoff.net_union` hold in
the s-dimensional complex Hilbert spaces used in the appendix. -/
theorem complex_sphere_net (s : ℕ) :
    ∃ S : Finset (EuclideanSpace ℂ (Fin s)),
      Nonempty (QuarterNet (EuclideanSpace ℂ (Fin s)) S) ∧ S.card ≤ 9 ^ (2*s) := by
  obtain ⟨S,h,hcard⟩ := exists_quarter_net (EuclideanSpace ℂ (Fin s))
  exact ⟨S,h,by simpa [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin s)),
    Complex.finrank_real_complex, finrank_euclideanSpace_fin] using hcard⟩

/-- Joint endpoint for the geometric part: the only distribution-specific
assumption is the tail for *each fixed pair of unit vectors*. Existence
and cardinalities of both nets, detection and the numerical cutoff are
conclusions, not assumptions. -/
theorem norm_tail_raw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (A : Ω → EuclideanSpace ℂ (Fin s) →L[ℂ] EuclideanSpace ℂ (Fin s))
    (coord : ∀ x y : EuclideanSpace ℂ (Fin s), ‖x‖ = 1 → ‖y‖ = 1 →
      μ.real {w | (1:ℝ)/16 < ‖inner ℂ (A w x) y‖} ≤ b) :
    μ.real {w | (1:ℝ)/8 < ‖A w‖} ≤ (9:ℝ)^(4*s)*b := by
  classical
  obtain ⟨S,⟨net⟩,hsize⟩ := complex_sphere_net s
  let hit := fun uv : S × S =>
    {w | (1:ℝ)/16 < ‖inner ℂ (A w (net.vec uv.1)) (net.vec uv.2)‖}
  have n : Fintype.card S ≤ 9^(2*s) := by simpa using hsize
  apply HaarCutoff.net_union_raw μ _ hit hb n n
  · intro w hw
    by_contra hn
    have h := double_net net net (A w) (by norm_num : (0:ℝ)≤1/16)
      (fun i j => le_of_not_gt (fun h => hn (Set.mem_iUnion.mpr ⟨(i,j),h⟩)))
    change (1:ℝ)/8 < ‖A w‖ at hw
    linarith
  · intro uv
    exact coord _ _ (net.unit _) (net.unit _)

theorem norm_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (q s : ℕ) (hq : 2 ≤ q) (small : 32768 * s ≤ q)
    (A : Ω → EuclideanSpace ℂ (Fin s) →L[ℂ] EuclideanSpace ℂ (Fin s))
    (coord : ∀ x y : EuclideanSpace ℂ (Fin s), ‖x‖ = 1 → ‖y‖ = 1 →
      μ.real {w | (1:ℝ)/16 < ‖inner ℂ (A w x) y‖} ≤ ((255:ℝ)/256)^(q-1)) :
    μ.real {w | (1:ℝ)/8 < ‖A w‖} ≤ Real.exp (-(q:ℝ)/1024) := by
  exact (norm_tail_raw μ s (by positivity) A coord).trans (HaarCutoff.net_prefactor small hq)

end LinearQuerySynthesis.RandomSubcubic.SphereNet
