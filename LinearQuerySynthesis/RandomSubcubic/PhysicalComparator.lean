import LinearQuerySynthesis.RandomSubcubic.PhysicalBank
import LinearQuerySynthesis.RandomSubcubic.PrefixComparator

/-! The numerical comparator assumption eliminated for the actual physical
bank at the explicit public schedule, including every tested word on every
active prefix of every tape. -/
namespace LinearQuerySynthesis.RandomSubcubic.PhysicalComparator
open OracleRecords RecordHistory SampledRecords GateFactor PrecisionSchedule
open scoped Matrix Matrix.Norms.L2Operator

theorem word_bound (C : Config) (u n : ℕ) (steps : ℕ → ℕ) (bits : ℕ)
    (X : ArrayAt C C.J) (hd : ∀ i<C.J, dim C (i+1) ≤ 2^n) :
    let C' := configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    PrefixComparator.WordBound S (GateBank.mixer (C := C') steps (front C')) := by
  let C' := configure C u n steps
  dsimp only
  intro i hi w A hf
  have hh := GateBank.working_accurate (C := C') steps (fun _ => []) (front C') i w A hf
    (hd i hi) (t := tol u i+5) (le_refl _)
  refine hh.trans_eq ?_
  change (1/2:ℝ)^(tol u i+5) = (1/2:ℝ)^(tol u i)/32
  rw [pow_add]; ring

theorem coarse_close (C : Config) (u n : ℕ) (hu : 8 ≤ u) (steps : ℕ → ℕ) (bits : ℕ)
    (X : ArrayAt C C.J) (U : Mat C C.J) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ budget u C.J)
    (hd : ∀ i < C.J, dim C (i+1) ≤ 2^n) (hs : ∀ i < C.J, 0 < C.drop (i+1))
    {p : Pipeline.SeedPrefix} (hp : p.length<C.J) (ys : List (Phase C)) (w : List ℕ) :
    let C' := configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (front C')
    let D := data S (PrefixComparator.target S F U)
    ‖Exec.cm (D.coarseBlock p ys w).get - D.exactBlock p ys w‖ ≤ 1/64 :=
  PrefixComparator.coarse_close _ _ _ _
    (PhysicalBank.accuracy C u n hu steps bits X U hU hin hd hs)
    (word_bound C u n steps bits X hd) hp ys w

theorem input_contract (C : Config) (u n : ℕ) (hu : 8 ≤ u) (steps : ℕ → ℕ) (bits : ℕ)
    (X : ArrayAt C C.J) (U : Mat C C.J) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ budget u C.J)
    (hd : ∀ i < C.J, dim C (i+1) ≤ 2^n) (hs : ∀ i < C.J, 0 < C.drop (i+1))
    {p : Pipeline.SeedPrefix} (hp : p.length<C.J) (ys : List (Phase C)) :
    let C' := configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (front C')
    let i := level C' p
    let V := split i (PrefixComparator.exactAt S F U p ys)
    let Y := (GateFactor.input (activeLayout C' i) V).submatrix (wordEquiv (GateBank.wires C' i)).symm id
    ‖Y‖ ≤ 1 := by
  dsimp only
  let C' := configure C u n steps
  have h := PrefixComparator.exact_contract (PhysicalBank.setup C' steps bits X)
    (GateBank.mixer (C := C') steps (front C')) U _
    (PhysicalBank.accuracy C u n hu steps bits X U hU hin hd hs) hp ys
  exact (norm_submatrix_le _ (wordEquiv _).symm.injective Function.injective_id).trans
    (GateFactor.input_contract _ _ h)

end LinearQuerySynthesis.RandomSubcubic.PhysicalComparator
