import LinearQuerySynthesis.Consistency.SubcubicCounts.Kinds
import LinearQuerySynthesis.RandomSubcubic.RecordWordPermAddress
import LinearQuerySynthesis.RandomSubcubic.RecordRootSchedule
import LinearQuerySynthesis.RandomSubcubic.GateFactor
import LinearQuerySynthesis.Consistency.SubcubicCounts.PermKinds

/-! Supporting definitions and lemmas (`demo`). -/
namespace LinearQuerySynthesis.RandomSubcubic.PermKinds
open SLC Exec OracleRecords WiredProduct RecordDispatchStage RecordLevelBody FrontPermutation
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000

/-
 `Refined.instEnumPiFin` is in scope through `RecordRootSchedule`; the package's registers
use `Enum.instPi`, so the former is erased here (see `FieldRead`).
-/
attribute [-instance] Refined.instEnumPiFin

section
variable (C : Config) (es : ℕ→ℕ) (i : ℕ)



end

/-- An admissible state at every level (zero array, register zero). -/
theorem demo (C : Config) [NeZero C.Q] (es : ℕ→ℕ) (j : ℕ) :
    RecordRoot.admissible C es j ((QArr.ofMat 0,recordTag C j 0,0) : WiredChainOracle.State C j) := by
  refine ⟨?_,AssembledBit.card_pos C j⟩
  rw [QArr.get_ofMat]
  exact fun _ _ => ⟨DenC.zero _,by simp [QC.toC_zero]⟩







/- The block's gate and pin lists are fully determined by the configuration, so a definitional
check that unfolds them makes Lean evaluate `final C₀ n p` (`PublicDepth.levels`, `Nat.find`)
and time out. They are irreducible from here on; use the lemmas above (or `unfold`). -/

end LinearQuerySynthesis.RandomSubcubic.PermKinds

