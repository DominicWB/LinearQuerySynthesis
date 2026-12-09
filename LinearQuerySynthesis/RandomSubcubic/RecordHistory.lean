import LinearQuerySynthesis.RandomSubcubic.OracleRecords

/-! # Precision down the actual selected, capped history
The reachability predicate is indexed by BOTH the numerical array and the
ideal comparator computed using the *same* choices. Its successor creates
the two next matrices: there is no premise equating one stage's output
with the next stage's input. Coverage is required only on reachable,
accurate prefixes of a fixed root and sampled tape, not for all unitaries.
-/
namespace LinearQuerySynthesis.RandomSubcubic.RecordHistory
open OracleRecords Matrix Exec
open scoped Matrix Matrix.Norms.L2Operator
variable {C : Config}

abbrev Mat (C : Config) (i : ℕ) := Matrix (Fin (dim C i)) (Fin (dim C i)) ℂ
abbrev Rot (C : Config) := (i : ℕ) → Code C → Matrix (Split C i) (Split C i) ℂ

def split (i : ℕ) (V : Mat C (i+1)) : Matrix (Split C i) (Split C i) ℂ :=
  V.submatrix finSumFinEquiv finSumFinEquiv

noncomputable def idealChild (F : Rot C) (i : ℕ) (w : Code C) (V : Mat C (i+1))
    (z : Grid (2^C.K) C.L) : Mat C i :=
  feedback (F i w * split i V) (gridPhase C.prime z)

/-- Start at one fixed root. A child exists only for a literal selected
code and working array. The phase label is arbitrary, including when the
same code is selected at many histories. -/
inductive Reach (b : Bank C) (F : Rot C) (X₀ : ArrayAt C C.J) (V₀ : Mat C C.J) :
    (i : ℕ) → ArrayAt C i → Mat C i → Prop where
  | root : Reach b F X₀ V₀ C.J X₀ V₀
  | descend {i : ℕ} {X : ArrayAt C (i+1)} {V : Mat C (i+1)} {w A}
      (earlier : Reach b F X₀ V₀ (i+1) X V)
      (pick : choose b i X = some (w,A)) (z : Grid (2^C.K) C.L) :
      Reach b F X₀ V₀ i (child b i A z) (idealChild F i w V z)

namespace Reach
theorem index_le {b : Bank C} {F : Rot C} {X₀ V₀ i X V} (h : Reach b F X₀ V₀ i X V) : i ≤ C.J := by
  induction h with
  | root => exact le_rfl
  | descend _ _ _ ih => omega
end Reach

/-- Conditions on the public precision schedule and physical word decoder;
the working-array approximation is relative to the incoming *stored*
array, not to the ideal comparator. Missing candidates are handled by the
separate coverage hypothesis of `follow_all`. -/
structure Accuracy (b : Bank C) (F : Rot C) (X₀ : ArrayAt C C.J) (V₀ : Mat C C.J)
    (budget : ℕ → ℝ) : Prop where
  input : ‖cm X₀.get - V₀‖ ≤ budget C.J
  unitary : V₀ ∈ unitaryGroup _ ℂ
  cap : ∀ i ≤ C.J, budget i ≤ 1
  rot : ∀ i < C.J, ∀ w, F i w ∈ unitaryGroup _ ℂ
  u : ∀ i < C.J, power C i ≠ 0
  test : ∀ i < C.J,
    (2*(C.drop (i+1):ℝ))*(1/2:ℝ)^(C.testBits i)
      + (budget (i+1) + (1/2:ℝ)^(C.tolerance i)/32) ≤ 1/64
  step : ∀ i < C.J, 16*budget (i+1)+(1/2:ℝ)^(C.tolerance i) ≤ budget i
  round : ∀ i X V, Reach b F X₀ V₀ (i+1) X V → ‖cm X.get - V‖ ≤ budget (i+1) →
    fits X = true → ∀ w A, choose b i X = some (w,A) →
      ‖cm (working b i A) - F i w * split i (cm X.get)‖ ≤ (1/2:ℝ)^(C.tolerance i)/32

theorem invariant {b : Bank C} {F : Rot C} {X₀ V₀} {budget : ℕ → ℝ}
    (H : Accuracy b F X₀ V₀ budget) {i X V} (h : Reach b F X₀ V₀ i X V) :
    V ∈ unitaryGroup _ ℂ ∧ ‖cm X.get - V‖ ≤ budget i ∧ fits X = true := by
  induction h with
  | root =>
    exact ⟨H.unitary,H.input,fits_near_unitary _ H.unitary (H.input.trans (H.cap _ le_rfl))⟩
  | @descend j X V w A earlier pick z ih =>
    obtain ⟨hV,err,hfit⟩ := ih
    have top : j < C.J := earlier.index_le
    let R := F j w
    let V₁ := split j V
    let V₂ := split j (cm X.get)
    let δ := (1/2:ℝ)^(C.tolerance j)/32
    have hr := H.rot j top w
    have hreal : V₁ ∈ unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hV _
    have hn : ‖V₂ - V₁‖ ≤ budget (j+1) := by
      change ‖(cm X.get - V).submatrix finSumFinEquiv finSumFinEquiv‖ ≤ _
      exact (norm_submatrix_le _ finSumFinEquiv.injective finSumFinEquiv.injective).trans err
    have hw : ‖cm (working b j A) - R * V₂‖ ≤ δ := H.round j X V earlier err hfit w A pick
    have hz : ‖R * V₂ - R * V₁‖ ≤ budget (j+1) := by
      rw [← Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one (norm_le_one_of_mem_unitaryGroup hr) hn
    have ha := norm_add_le (cm (working b j A) - R * V₂) (R * V₂ - R * V₁)
    rw [sub_add_sub_cancel] at ha
    have hfull : ‖cm (working b j A) - R * V₁‖ ≤ budget (j+1) + δ := by linarith
    have hcopy := (coarse_error b j A (R * V₁)).trans
      ((add_le_add le_rfl hfull).trans (H.test j top))
    have hsafe : budget (j+1) + δ ≤ 1/16 := by
      have := H.test j top
      have hz0 : 0 ≤ (2*(C.drop (j+1):ℝ))*(1/2:ℝ)^(C.testBits j) := by positivity
      dsimp only [δ]; linarith
    obtain ⟨hcon, hout⟩ := chosen_child pick hr hreal hn hw hsafe (H.u j top) hcopy
      (le_refl δ) z
    have hU : idealChild F j w V z ∈ unitaryGroup _ ℂ :=
      feedback_mem_unitaryGroup ((unitaryGroup _ ℂ).mul_mem hr hreal)
        (gridPhase_mem_unitaryGroup C.prime z) hcon (by norm_num)
    have hε : ‖cm (child b j A z).get - idealChild F j w V z‖ ≤ budget j :=
      hout.trans (H.step j top)
    exact ⟨hU,hε,fits_near_unitary _ hU (hε.trans (H.cap j top.le))⟩

def PhasePath (C : Config) : ℕ → Type
  | 0 => Unit
  | i+1 => Grid (2^C.K) C.L × PhasePath C i

/-- This evaluates just the given sequence of grid points, and stops at
the first cap failure or sampling miss. -/
def follow (b : Bank C) : (i : ℕ) → ArrayAt C i → PhasePath C i → Option (ArrayAt C 0)
  | 0, X, _ => if fits X then some X else none
  | i+1, X, zs =>
    if fits X then
      match choose b i X with
      | none => none
      | some (_,A) => follow b i (child b i A zs.1) zs.2
    else none

theorem follow_all {b : Bank C} {F : Rot C} {X₀ V₀} {budget : ℕ → ℝ}
    (H : Accuracy b F X₀ V₀ budget)
    (hit : ∀ i X V, Reach b F X₀ V₀ (i+1) X V → ‖cm X.get - V‖ ≤ budget (i+1) →
      choose b i X ≠ none) (zs : PhasePath C C.J) :
    ∃ A B, follow b C.J X₀ zs = some A ∧ Reach b F X₀ V₀ 0 A B ∧
      B ∈ unitaryGroup _ ℂ ∧ ‖cm A.get - B‖ ≤ budget 0 := by
  have go (i : ℕ) : ∀ (X : ArrayAt C i) (V : Mat C i), Reach b F X₀ V₀ i X V →
      ∀ ps : PhasePath C i, ∃ A B, follow b i X ps = some A ∧ Reach b F X₀ V₀ 0 A B ∧
        B ∈ unitaryGroup _ ℂ ∧ ‖cm A.get - B‖ ≤ budget 0 := by
    induction i with
    | zero =>
      intro X V h _
      obtain ⟨hu,he,hf⟩ := invariant H h
      exact ⟨X,V,by simp [follow,hf],h,hu,he⟩
    | succ i ih =>
      intro X V h ps
      obtain ⟨_,he,hf⟩ := invariant H h
      cases eq : choose b i X with
      | none => exact (hit i X V h he eq).elim
      | some v =>
        obtain ⟨w,M⟩ := v
        obtain ⟨A,B,found,rest⟩ := ih _ _ (h.descend eq ps.1) ps.2
        exact ⟨A,B,by simpa [follow, hf, eq] using found,rest⟩
  exact go _ _ _ .root zs

end LinearQuerySynthesis.RandomSubcubic.RecordHistory
