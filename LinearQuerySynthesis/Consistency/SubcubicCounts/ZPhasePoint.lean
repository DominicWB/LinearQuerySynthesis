import LinearQuerySynthesis.RandomSubcubic.WiredPhaseAddressIndex
import LinearQuerySynthesis.RandomSubcubic.LocalRecordWords

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhasePoint` (`point_local`). -/
namespace LinearQuerySynthesis.RandomSubcubic.ZPhase
open OracleRecords

theorem point_local (C : Config) (i v : ℕ) (valid : v/card C i < WiredPhaseAddressIndex.count C i) :
    WiredPhaseAddressIndex.point C i v valid =
      (Enum.equiv.symm ⟨v/card C i, valid⟩ : LocalRecordWords.Reg C i).2.1.1.1 := rfl

end LinearQuerySynthesis.RandomSubcubic.ZPhase
