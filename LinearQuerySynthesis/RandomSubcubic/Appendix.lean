import LinearQuerySynthesis.RandomSubcubic.Addressed
import LinearQuerySynthesis.RandomSubcubic.LocalDesign

/-! The appendix's random seed works for every registered phase history. The
local walk hypotheses describe its twirl for *one target-independent law* at
a depth, tested on different incoming matrices. The statement allows that law to
depend on preceding seed lists and requires estimates only on good prefixes. -/
namespace LinearQuerySynthesis.RandomSubcubic.Appendix
open MeasureTheory History Pipeline
open scoped Matrix Matrix.Norms.L2Operator
universe v
variable {W : Type} {Y : Type v}

/-- A joined endpoint from finite walk/twirl data to all addressed selected
transcripts. The closed predicate at the conclusion refers to words decoded and
tested by the deterministic reader on the sampled tape. The constructor, the
actual base change, and the bit-time bound for a complete oracle are separate. -/
theorem from_local_walks (D : Certified.Data W Y) (H e r J : Nat) (hj : J ≤ 2^e)
    (Ω : SeedPrefix → Type) [∀ p, MeasurableSpace (Ω p)]
    (μ : (p : SeedPrefix) → Measure (Ω p)) [∀ p, IsProbabilityMeasure (μ p)]
    (q g : SeedPrefix → Nat)
    (S : ∀ p, Certified.Good D p → ∀ y ∈ D.hist p,
      LocalDesign.Setup W (Ω p) (μ p) (q p) (D.s p) (D.k p) (g p))
    (gateWord : (p : SeedPrefix) → W → Matrix (Fin (q p)) (Fin (q p)) ℂ)
    (shared : ∀ p hp y hy, (S p hp y hy).words = D.ws p)
    (sameWord : ∀ p hp y hy w, (S p hp y hy).word w = gateWord p w)
    (targets : ∀ p hp y hy w, D.exactBlock p y w =
      (S p hp y hy).P * gateWord p w * (S p hp y hy).Y)
    (cut : ∀ p, Certified.Good D p → LocalDesign.cutoff ≤ q p)
    (size : ∀ p, Certified.Good D p → 0 < D.s p ∧ D.s p ≤ 2^(D.k p) ∧ 0 < D.k p ∧
      0 < (D.ws p).length ∧ 4*(D.ws p).length ≤ 2^D.bits ∧ (D.hist p).length ≤ 2^H)
    (accuracy : ∀ p, Certified.Good D p → ∀ y ∈ D.hist p, ∀ w ∈ D.ws p,
      ‖Exec.cm (D.coarseBlock p y w).get - D.exactBlock p y w‖ ≤ 1/64) :
    let seeds := List.range (2^D.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (∃ ys, Addressed.Legal D p ys ∧
      ¬ ∃ xs, Addressed.read D p ys = some xs ∧ Addressed.Contracts D p ys xs)
       (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) J [] ≤ (seeds.length^R)^J := by
  apply Addressed.oracle_transcripts D _ e r J hj
  refine ⟨size, accuracy, ?_⟩
  intro p hp y hy
  have h := LocalDesign.mean (S p hp y hy) (cut p hp)
  rw [← shared p hp y hy]
  have heq : D.exactBlock p y = fun w =>
      (S p hp y hy).P * (S p hp y hy).word w * (S p hp y hy).Y :=
    funext (fun w => (targets p hp y hy w).trans (by rw [sameWord p hp y hy w]))
  rw [heq]
  exact h

end LinearQuerySynthesis.RandomSubcubic.Appendix
