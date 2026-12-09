import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadPublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aj.A1Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubDefs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`phase_twin`, `refs_twin`, `reads_twin`, `idx_twin`, `pinO_twin`, `pinL_twin`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

variable {C₀ n p i : ℕ}

/-!  ## A1: the phase array -/

/-- **The phase block** `(phS b).full` (`ZPhase.record`: the public division of the register, then
the phase circuit). -/
theorem phase_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := A1.phase_twin

/-- **The phase output words** `(phS b).phase.refs`. -/
theorem refs_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := A1.refs_twin

/-!  ## A2: the three field reads and the clamp -/

/-- **The reads and the clamp** `rdT ++ rdO ++ rdL ++ clG` at `b`. -/
theorem reads_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := A2Public.reads_checked

/-- **The clamped internal index** `idxP b`. -/
theorem idx_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := idx_twin_lt

/-- **The offset word** `pinO b`. -/
theorem pinO_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := pinO_twin_lt

/-- **The label word** `pinL b`. -/
theorem pinL_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := pinL_twin_lt

/-- **The control wire of the multiplexers** `ctl b` (the low pin of the internal flag). -/
theorem ctl_twin : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => [((ctl (final C₀ n p) (exponent C₀ n p) i b : ℕ) : ℤ)])
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)) := ctl_twin_lt

/-! Internal-column word twins are assembled in `W5al/` and `W5as/`–`W5au/`. -/

/-! Kept and padded column twins (`KeptExport.kept_twin`, `kept0_twin`, `kept1_twin`) are proved in `W5am/KeptExport.lean`. -/




end

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
