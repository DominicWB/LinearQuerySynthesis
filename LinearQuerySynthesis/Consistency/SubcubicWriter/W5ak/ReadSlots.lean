import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadCode

set_option autoImplicit false
set_option maxRecDepth 8192
namespace LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ
noncomputable section

theorem targetVals (C₀ n p i b aR : ℕ) : argVals (E62 C₀ n p i b aR) targetA =
    [(pos₁ (final C₀ n p) (exponent C₀ n p) i b:ℤ),(AssembledBit.W (final C₀ n p):ℤ),
     (FieldRead.Div.target (final C₀ n p) i:ℤ),(Enum.card (TgtT (final C₀ n p) i):ℤ),(aR:ℤ)] := by
  rw [target_div];rfl

theorem offsetVals (C₀ n p i b aR : ℕ) : argVals (E62 C₀ n p i b aR) offsetA =
    [(pos₂ (final C₀ n p) (exponent C₀ n p) i b:ℤ),(AssembledBit.W (final C₀ n p):ℤ),
     (FieldRead.Div.wct (final C₀ n p) i:ℤ),((final C₀ n p).Q:ℤ),(aR:ℤ)] := by rfl

theorem labelVals (C₀ n p i b aR : ℕ) : argVals (E62 C₀ n p i b aR) labelA =
    [(pos₃ (final C₀ n p) (exponent C₀ n p) i b:ℤ),(AssembledBit.W (final C₀ n p):ℤ),
     (lDiv (final C₀ n p) i:ℤ),((2^(final C₀ n p).K₁:ℕ):ℤ),(aR:ℤ)] := by rfl

theorem positions (C : Config) (es : ℕ → ℕ) (i b : ℕ) : pos₁ C es i b ≤ pos₄ C es i b ∧
    pos₂ C es i b ≤ pos₄ C es i b ∧ pos₃ C es i b ≤ pos₄ C es i b := by
  unfold pos₄ pos₃ pos₂;omega

end
end LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
