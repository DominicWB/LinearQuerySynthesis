import LinearQuerySynthesis.Consistency.SubcubicEnvelope
import LinearQuerySynthesis.Consistency.SubcubicLevel
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram
import LinearQuerySynthesis.RandomSubcubic.JointOutputFile
import LinearQuerySynthesis.RandomSubcubic.SameFormula
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape
import LinearQuerySynthesis.RandomSubcubic.PhysicalBank

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.Defs` (`walk`, `tapeBank`, `LegalTape`, `rank_pos`, `recipe`, `frame`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

local instance instQ (C₀ n p : ℕ) : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)

/-- Walk lengths of the scheduled configuration (as in `JointOutputSchedule.event`). -/
def walk (C₀ n p : ℕ) : ℕ → ℕ := ScheduledBank.steps (scheduled C₀ n p) C₀

/-- The bank the quantum theorem uses on a tape (`JointOutputSchedule.event`, `PhysicalBank.oracle`). -/
def tapeBank (C₀ n p : ℕ) (X : ArrayAt (final C₀ n p) (final C₀ n p).J)
    (tape : Pipeline.SeedPrefix) : Bank (final C₀ n p) :=
  SampledCodeBank.fill (PhysicalBank.setup (final C₀ n p) (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X) tape

/-- A legal tape: every stored row draws exactly the public number of candidates
(`oracle_synthesis_10-12-26.tex:2914`, `R_list`; `RecursiveSchedule.Legal` constrains only rows
present in `tape`, so `H.ds.length` is tape-dependent). -/
def LegalTape (C₀ n p r : ℕ) (tape : Pipeline.SeedPrefix) : Prop :=
  RecursiveSchedule.Legal (List.range (2^ScheduledBank.seedBits C₀ n)) (RecursiveTape.candidates C₀ n p r) tape

theorem rank_pos {x : ℝ} (f : Fixed x) : 0<f.r :=
  Nat.zero_lt_of_lt (lt_of_lt_of_le (Nat.one_lt_pow (by decide : (2:ℕ)≠0) f.side)
    (by simpa [pow_two] using f.dense))

section
variable {x : ℝ} (f : Fixed x) (cf S C₀ n p : ℕ)
  (X : ArrayAt (final C₀ n p) (final C₀ n p).J) (tape : Pipeline.SeedPrefix)

/-- Formula, coefficient bounds, sampled lists and the public front permutation. -/
def recipe : Recipe (final C₀ n p) :=
  ⟨f.k,f.r,Rational.clear f.formula,f.side,rank_pos f,cf,S,
    (tapeBank C₀ n p X tape).codes,GateFactor.front (final C₀ n p)⟩

/-- The frame of level `i`: the recipe and that level's sampled list. -/
def frame (i : ℕ) : ChildFrame C₀ n p i (final C₀ n p) :=
  ⟨recipe f cf S C₀ n p X tape,(tapeBank C₀ n p X tape).codes i⟩

/--  standalone check: the frame's bank is the tape bank of the quantum theorem. -/
theorem frame_bank (i : ℕ) : (frame f cf S C₀ n p X tape i).F.bank=tapeBank C₀ n p X tape := rfl

/-- The fast engine of the tape bank with the cleared formula. -/
abbrev engine' := engine (tapeBank C₀ n p X tape) (ExactQArr.fastKernel (Rational.clear f.formula) f.side)
end
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
