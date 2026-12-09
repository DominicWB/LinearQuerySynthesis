import LinearQuerySynthesis.RandomSubcubic.JoinedHistory
import LinearQuerySynthesis.RandomSubcubic.GateFactor

/-! One physical bank, precision schedule, input and random tape. The
numerical success event below is about the actual terminal array on each phase
path. Its probability input is still the single-walk/design and comparator
interface; it is not a Boolean compiler time theorem. -/
namespace LinearQuerySynthesis.RandomSubcubic.PhysicalBank
open OracleRecords SampledRecords SampledCodeBank GateFields
open scoped Matrix Matrix.Norms.L2Operator
variable {C : Config}

/-- j counts down from the root in the tape; i counts up from the terminal
in the matrix evaluator. The public permutation takes the front s rows. -/
def setup (C : Config) (steps : ℕ → ℕ) (bits : ℕ) (X : ArrayAt C C.J) : Setup C where
  bank := GateBank.bank C steps (fun _ => []) (GateFactor.front C)
  schedule := SampledCodes.schedule (fun j => GateBank.wires C (depth C j)) (fun j => steps (depth C j))
  bits := bits
  encode := fun j w => code (GateBank.wires C (depth C j)) (C.K₁+C.K₂) w
  root := X

/-- The executable raw oracle bit for a given classical tape and dyadic root. -/
def oracle (C : Config) [NeZero C.Q] (steps : ℕ → ℕ) (bits : ℕ) (X : ArrayAt C C.J)
    (tape : Pipeline.SeedPrefix) := bit (fill (setup C steps bits X) tape) X

/-- For each tape the filled bank still has exactly the public gate rows and
permutation, so changing the hardwired lists never changes the error budget. -/
theorem accuracy (C : Config) (u n : ℕ) (hu : 8 ≤ u) (steps : ℕ → ℕ) (bits : ℕ)
    (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget u C.J)
    (hd : ∀ i < C.J, dim C (i+1) ≤ 2^n) (hs : ∀ i < C.J, 0 < C.drop (i+1))
    (tape : Pipeline.SeedPrefix) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := setup C' steps bits X
    RecordHistory.Accuracy (fill S tape)
      (GateBank.mixer (C := C') steps (GateFactor.front C')) X U (PrecisionSchedule.budget u) := by
  let C' := PrecisionSchedule.configure C u n steps
  let S := setup C' steps bits X
  exact PrecisionSchedule.actual_accuracy C u n hu steps (fill S tape).codes
    (GateFactor.front C') X U hU hin hd hs

/-- Directly identify the calculation on *all raw addresses* with the one
using rank-formula products, even for losing seeds. -/
theorem fast_oracle {k r : ℕ} (scheme : Bilinear.Scheme k r)
    (hq : Bilinear.BaseIdentity scheme) (hk : 1 < k) [NeZero C.Q]
    (steps : ℕ → ℕ) (bits : ℕ) (X : ArrayAt C C.J) (tape : Pipeline.SeedPrefix) :
    fastBit scheme hk (fill (setup C steps bits X) tape) X = oracle C steps bits X tape :=
  fastBit_eq scheme hq hk _ _


/-- Failure probability for terminal accuracy of the concrete sampled gate
bank, with no assumption that stored approximate matrices on future levels
are accurate. Only one-word test statistics are needed at active prefixes. -/
theorem numerical_synthesis (C : Config) (u n : ℕ) (hu : 8 ≤ u) (steps : ℕ → ℕ) (bits : ℕ)
    (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget u C.J)
    (hd : ∀ i < C.J, dim C (i+1) ≤ 2^n) (hs : ∀ i < C.J, 0 < C.drop (i+1))
    (H e r : ℕ) (hj : C.J ≤ 2^e) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := setup C' steps bits X
    ∀ target : Exact C',
    (∀ p, Certified.Good (data S target) p → p.length < C.J → FiniteHorizon.Step (data S target) H p) →
    let bad := fun tape => @decide (¬JoinedHistory.AllPaths S
      (GateBank.mixer (C := C') steps (GateFactor.front C')) U (PrecisionSchedule.budget u) tape)
        (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) (H+e+r+2) (fun p => History.bit (bad p)) C.J [] ≤
      (((List.range (2^bits)).length)^(H+e+r+2))^C.J := by
  dsimp only
  intro target h
  exact JoinedHistory.terminal_failure _ target _ U _ (accuracy C u n hu steps bits X U hU hin hd hs)
    H e r hj h

end LinearQuerySynthesis.RandomSubcubic.PhysicalBank
