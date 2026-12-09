import LinearQuerySynthesis.RandomSubcubic.JointOutputRoot
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape

/-! The manuscript's two output conventions, on the same random tape and
for a supplied numerical array (not an exact-real matrix supplied to the oracle).
The probability is over a finite collection of equally likely fair-bit tapes. -/
namespace LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit RecursiveSchedule RecordPrecision
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000

def bad (P : Pipeline.SeedPrefix → Prop) (t : Pipeline.SeedPrefix) :=
  History.bit (@decide (¬P t) (Classical.propDecidable _))

private theorem count_le (A : List ℕ) (R J : ℕ) (F G : Pipeline.SeedPrefix → Prop)
    (I : ∀ t,t.length=J → F t → G t) (j : ℕ) (v : Pipeline.SeedPrefix) (h : v.length+j=J) :
    Pipeline.paths A R (bad G) j v ≤ Pipeline.paths A R (bad F) j v := by
  classical
  induction j generalizing v with
  | zero =>
    simp only [Pipeline.paths]
    by_cases hf : F v
    · simp [bad,hf,I v (by simpa using h) hf]
    · by_cases hg : G v <;> simp [bad,hf,hg,History.bit]
  | succ j ih =>
    exact History.draws_mono _ _ fun w => ih (w::v) (by simp only [List.length_cons]; omega)

def singleBudget (C₀ n p : ℕ) := 28*(scheduled C₀ n p).J+2*(2*FixedTerminal.rounds PublicDepth.cutoff+1)
theorem queries (C₀ n p : ℕ) : 3*singleBudget C₀ n p ≤ 11010048*n+786462 :=
  RecursiveAccuracy.calls n

abbrev Data (C₀ n p : ℕ) := ArrayAt (scheduled C₀ n p) (scheduled C₀ n p).J
abbrev Target (C₀ n p : ℕ) := Mat (scheduled C₀ n p) (scheduled C₀ n p).J

/-- The user supplies X once; the computed Boolean bit depends on X and the
tape, whereas U occurs only in the statement of target accuracy. -/
def event {k rank : ℕ} (s : Bilinear.Scheme k rank) (hk : 1<k) (C₀ n p : ℕ)
    (X : Data C₀ n p) (U : Target C₀ n p) (ε : ℝ) (t : Pipeline.SeedPrefix) : Prop :=
  let D := scheduled C₀ n p
  let C := final C₀ n p
  letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
  let g := ScheduledBank.steps D C₀
  let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) X
  JointOutputRoot.outputs s hk g (fill S t) PublicDepth.cutoff X U (singleBudget C₀ n p) ε

def badCount (C₀ n p r : ℕ) (P : Pipeline.SeedPrefix → Prop) :=
  Pipeline.paths (List.range (2^ScheduledBank.seedBits C₀ n)) (RecursiveTape.candidates C₀ n p r)
    (bad P) (scheduled C₀ n p).J []

theorem supplied {k rank : ℕ} (s : Bilinear.Scheme k rank) (correct : Bilinear.BaseIdentity s)
    (hk : 1<k) (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀)
    (X : Data C₀ n p) (U : Target C₀ n p) (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J)
    {ε : ℝ} (hp : (1/2:ℝ)^p ≤ ε) :
    2^r * badCount C₀ n p r (event s hk C₀ n p X U ε) ≤ 2^(RecursiveTape.fairBits C₀ n p r) := by
  let D := scheduled C₀ n p
  let C := final C₀ n p
  let g := ScheduledBank.steps D C₀
  let B := PrecisionSchedule.budget (u n p+8)
  let bits := ScheduledBank.seedBits C₀ n
  let S := PhysicalBank.setup C g bits X
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
  let F := GateBank.mixer (C:=C) g (GateFactor.front C)
  have prm := parameters C₀ n p
  have imp (t : Pipeline.SeedPrefix) (ht : t.length=D.J) (ha : JoinedHistory.AllPaths S F U B t) :
      event s hk C₀ n p X U ε t := by
    have H := PhysicalBank.accuracy D (u n p+8) n (by omega) g bits X U hU hin
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1)
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).2.2.2.1) t
    have G := StageRecordPaths.of_allPaths S t g H prm.terminal prm.stages ha ht
    have er := RecursiveAccuracy.error C PublicDepth.cutoff p (precision n p)
      (show trunc n p≤trunc n p from le_rfl) (Nat.le_add_left _ _)
    exact JointOutputRoot.whole s correct hk g (fill S t) _ prm.circuit X U hU G (er.trans hp)
  have ub := ScheduledBank.seed_terminal (config n p) C₀ n (u n p) r mix X U hU hin
  rw [← RecursiveTape.denominator]
  exact (Nat.mul_le_mul_left (2^r) (count_le _ _ D.J _ _ imp D.J [] (by simp))).trans ub

theorem probability (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀) (X : Data C₀ n p)
    (U : Target C₀ n p) (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J)
    {ε δ : ℝ} (hp : (1/2:ℝ)^p ≤ ε) (hr : (1/2:ℝ)^r ≤ δ) :
    (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p X U ε) : ℝ) /
      2^(RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  have hn := supplied Strassen.formula (Bilinear.base_of_certificate _ Strassen.certificate)
    (by decide) C₀ n p r mix X U hU hin hp
  refine le_trans ?_ hr
  rw [one_div,inv_pow,←one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul,mul_comm]
  exact_mod_cast hn
end
end LinearQuerySynthesis.RandomSubcubic.JointOutputSchedule
