import LinearQuerySynthesis.RandomSubcubic.RecursiveRoot
import LinearQuerySynthesis.RandomSubcubic.ScheduledBank
import LinearQuerySynthesis.RandomSubcubic.StageRecordPaths
/-! For each admissible target and public precision/grid budget, the same tape
which is successful in the all-history numerical theorem gives a raw-Boolean
quantum circuit with the claimed joint-output accuracy. No assumption about
any individual record, intermediate matrix, history, or compiled circuit
block occurs in the final statement. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveConfidence
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- Quantum action under an *actual* sampled bank. Writing the event this
way does not require enumeration of any history by the quantum circuit. -/
def Quantum {C : Config} [NeZero C.Q] {k r : ℕ} (S : Bilinear.Scheme k r) (hk : 1<k)
    (length : ℕ → ℕ) (b : Bank C) (cut : ℕ) (ν η : ℝ) (X : ArrayAt C C.J)
    (U : Mat C C.J) : Prop :=
  let core := ext C cut length
  let E := outPort C cut length
  let fa := (routing C cut length).append ((false,false) : QuantumAssembly.Aux)
  let enc := Equiv.refl (Fin (card C C.J))
  let circuit := ProjectedAddress.recompile fa enc (QuantumAssembly.clean core E E)
  let A := ProjectedAddress.port fa enc * withAncillas E
  circuit.queries = 3*(28*C.J+2*(2*FixedTerminal.rounds cut+1)) ∧
    Channels.DiamondNormLE (Channels.conjMap (circuit.eval (fastBit S hk b X) * A) -
      Channels.conjMap (A*U)) (4*Real.sqrt 2*err C cut ν η C.J)

/-- Two complementary public budgets: encoder circuit/phase-grid size and
the record-writer precision with which those circuit hypotheses are attained. -/
structure Parameters (C : Config) (B : ℕ → ℝ) (cut : ℕ) (ν η δ : ℝ) : Prop where
  circuit : Public C cut ν η δ
  terminal : TerminalFamily.Budget C cut (B 0) ν
  stages : ∀ i<C.J, StageRecordGood.Budget C i (StageRecordGood.eIn C i B) η

private theorem bad_mono (seeds : List ℕ) (R : ℕ) (f g : Pipeline.SeedPrefix → Prop)
    (h : ∀ p, f p → g p) (j : ℕ) (p : Pipeline.SeedPrefix) :
    Pipeline.paths seeds R (fun t => History.bit (@decide (¬g t) (Classical.propDecidable _))) j p ≤
    Pipeline.paths seeds R (fun t => History.bit (@decide (¬f t) (Classical.propDecidable _))) j p := by
  classical
  induction j generalizing p with
  | zero =>
    simp only [Pipeline.paths]
    by_cases hf : f p
    · simp [hf,h p hf]
    · by_cases hg : g p <;> simp [hf,hg,History.bit]
  | succ j ih => exact History.draws_mono _ _ (fun w => ih (w::p))

/-- Public source-register width, geometric dimension schedule and finite walk
length exactly as in ScheduledBank. The failure fraction counts *whole tapes*
on which the actual quantum/root statement fails, for a fixed target. -/
theorem compiled (C : Config) [NeZero C.Q] {k rank : ℕ}
    (sch : Bilinear.Scheme k rank) (hq : Bilinear.BaseIdentity sch) (hk : 1<k)
    (C₀ n u r : ℕ) (mix : ScheduledBank.Mixing C₀)
    (X : ArrayAt (ScheduledBank.config C C₀ n) (ScheduledBank.config C C₀ n).J)
    (U : Mat (ScheduledBank.config C C₀ n) (ScheduledBank.config C C₀ n).J)
    (hU : U∈unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u+8) (ScheduledBank.config C C₀ n).J)
    (ν η δ : ℝ) :
    let D := ScheduledBank.config C C₀ n
    let g := ScheduledBank.steps D C₀
    let D' := PrecisionSchedule.configure D (u+8) n g
    letI : NeZero D'.Q := ‹NeZero C.Q›
    let bits := ScheduledBank.seedBits C₀ n
    let S := PhysicalBank.setup D' g bits X
    let H := (D.K*(D.L+1))*D.J
    let e := Nat.clog 2 (D.J+1)
    Parameters D' (PrecisionSchedule.budget (u+8)) PublicDepth.cutoff ν η δ →
    let bad := fun t => @decide (¬(t.length = D.J →
      Quantum sch hk g (fill S t) PublicDepth.cutoff ν η X U)) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) (H+e+r+2) (fun t => History.bit (bad t)) D.J [] ≤
      (((List.range (2^bits)).length)^(H+e+r+2))^D.J := by
  let D := ScheduledBank.config C C₀ n
  let g := ScheduledBank.steps D C₀
  let D' := PrecisionSchedule.configure D (u+8) n g
  let _ : NeZero D'.Q := ‹NeZero C.Q›
  let B := PrecisionSchedule.budget (u+8)
  let S := PhysicalBank.setup D' g (ScheduledBank.seedBits C₀ n) X
  let F := GateBank.mixer (C:=D') g (GateFactor.front D')
  dsimp only
  intro P
  have imp (t : Pipeline.SeedPrefix) (all : JoinedHistory.AllPaths S F U B t) (hl : t.length=D.J) :
      Quantum sch hk g (fill S t) PublicDepth.cutoff ν η X U := by
    have H := PhysicalBank.accuracy D (u+8) n (by omega) g (ScheduledBank.seedBits C₀ n) X U hU hin
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad C C₀ n) n i hi).1)
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad C C₀ n) n i hi).2.2.2.1) t
    have cert := StageRecordPaths.of_allPaths S t g H P.terminal P.stages all hl
    exact whole sch hq hk g (fill S t) _ P.circuit X U hU cert
  have hi := ScheduledBank.seed_terminal C C₀ n u r mix X U hU hin
  exact (Nat.mul_le_mul_left (2^r) (bad_mono _ _ _ _ imp D.J [])).trans hi

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveConfidence
