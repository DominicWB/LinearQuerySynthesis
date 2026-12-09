import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.PayDefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`readsG`, `plan0`, `plan1`, `adjB`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

variable {C₀ n p i : ℕ}

/-! ## Definitions -/

/-- Auxiliary specification `readsG`. -/
def readsG (C : Config) (es : ℕ → ℕ) (i b : ℕ) : List Gt :=
  rdT C es i b ++ (rdO C es i b ++ (rdL C es i b ++ clG C es i b))

/-- Auxiliary specification `plan0`. -/
def plan0 (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :=
  pl₀ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.chosen b

/-- Auxiliary specification `plan1`. -/
def plan1 (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) :=
  pl₁ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.F.layout.outW H.chosen b

/-- Stage 5's gates: the negation layer, then `plan1`. -/
def adjB (H : ChildFrame C₀ n p i (final C₀ n p)) (b : ℕ) : List Gt :=
  adjG H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.F.layout.outW H.chosen b

/-! Phase-array twins (`phase_twin`, `refs_twin`) are exported in `W5ae/ColSubJS.lean`. -/

/-! Field-read and clamp twins (`reads_twin`, `idx_twin`, `pinO_twin`, `pinL_twin`, `ctl_twin`) are exported in `W5ae/ColSubJS.lean`. -/

/-! Internal-column word constructions are assembled in `W5al/` and `W5as/`–`W5au/`. -/

/-! Kept and padded column twins (`KeptExport.kept_twin`, `kept0_twin`, `kept1_twin`) are exported in `W5am/KeptExport.lean`. -/

end

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
