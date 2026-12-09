import LinearQuerySynthesis.RandomSubcubic.StageRecordGood
import LinearQuerySynthesis.RandomSubcubic.TerminalFamily
import LinearQuerySynthesis.RandomSubcubic.RecursiveError

/-! Complete independent numerical paths imply the single *recursive*
certificate consumed by the circuit proof, without a union bound over
downstream stages, and without postulating that the numerical encoder
records already meet the preparation specification. -/
namespace LinearQuerySynthesis.RandomSubcubic.StageRecordPaths
noncomputable section
open Matrix OracleRecords RecordHistory Exec
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
variable {C : Config} [NeZero C.Q]

private def neutral (C : Config) : (i : ℕ) → PhasePath C i
  | 0 => ()
  | i+1 => (0,neutral C i)

/-- Each reached child inherits coverage by extending the particular phase
path. Choosing a canonical suffix extracts a hit at the current node even
when the root is already terminal. -/
theorem localGood (b : Bank C) (length : ℕ → ℕ) {X₀ : ArrayAt C C.J} {U₀ : Mat C C.J} {B : ℕ → ℝ}
    (H : Accuracy b (GateBank.mixer length b.perm) X₀ U₀ B)
    {cut : ℕ} {η ν : ℝ} (terminal : TerminalFamily.Budget C cut (B 0) ν)
    (stage : ∀ i<C.J, StageRecordGood.Budget C i (StageRecordGood.eIn C i B) η)
    (all : ∀ ps : PhasePath C C.J, follow b C.J X₀ ps ≠ none) :
    RecursiveCircuit.localGood length b η ν C.J X₀ U₀ := by
  have go (i : ℕ) : ∀ (X : ArrayAt C i) (V : Mat C i),
      Reach b (GateBank.mixer length b.perm) X₀ U₀ i X V →
      (∀ ps : PhasePath C i, follow b i X ps≠none) → RecursiveCircuit.localGood length b η ν i X V := by
    induction i with
    | zero =>
      intro X V h _
      obtain ⟨hv,he,hf⟩ := invariant H h
      let _ : NeZero C.d₀ := ⟨by have := C.positive; omega⟩
      refine ⟨hf,?_⟩
      exact termRecsQ_good (L:=C.L) (U:=V) hv terminal.e₀ terminal.e₁ he
        terminal.prec terminal.bits terminal.phase terminal.coarse terminal.combined
    | succ i ih =>
      intro X V hr hc
      have hf := (invariant H hr).2.2
      cases sel : choose b i X with
      | none =>
        have abs := hc (neutral C (i+1))
        simp [follow,hf,sel] at abs
      | some a =>
        obtain ⟨w,A⟩ := a
        refine ⟨hf,w,A,sel,StageRecordGood.selected b length H hr sel (stage i hr.index_le),?_⟩
        intro z
        rw [StageRecordGood.stage_target]
        apply ih _ _ (hr.descend sel z)
        intro ps
        have keep := hc (z,ps)
        simpa only [follow,hf,ite_true,sel] using keep
  exact go C.J X₀ U₀ .root all

/-- AllPaths already controls the very same tape and reaches all terminal
arrays, so no separate interior coverage promise is needed. -/
theorem of_allPaths (S : SampledRecords.Setup C) (tape : Pipeline.SeedPrefix)
    (length : ℕ → ℕ) {U : Mat C C.J} {B : ℕ → ℝ}
    (H : Accuracy (SampledCodeBank.fill S tape) (GateBank.mixer length (SampledCodeBank.fill S tape).perm)
      S.root U B) {cut : ℕ} {η ν : ℝ} (terminal : TerminalFamily.Budget C cut (B 0) ν)
    (stage : ∀ i<C.J, StageRecordGood.Budget C i (StageRecordGood.eIn C i B) η)
    (all : JoinedHistory.AllPaths S (GateBank.mixer length (SampledCodeBank.fill S tape).perm) U B tape)
    (len : tape.length=C.J) :
    RecursiveCircuit.localGood length (SampledCodeBank.fill S tape) η ν C.J S.root U := by
  apply localGood _ _ H terminal stage
  intro ps
  obtain ⟨A,_,h,_,_,_⟩ := all len ps
  rw [h]
  exact Option.some_ne_none _

end
end LinearQuerySynthesis.RandomSubcubic.StageRecordPaths
