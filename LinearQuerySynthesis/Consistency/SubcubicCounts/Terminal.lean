import LinearQuerySynthesis.Consistency.SubcubicCounts.ZPhaseSite
import LinearQuerySynthesis.Consistency.SubcubicCounts.LeafSpec
import LinearQuerySynthesis.Consistency.SubcubicCounts.Defs
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchProgram
import LinearQuerySynthesis.RandomSubcubic.JointOutputFile
import LinearQuerySynthesis.RandomSubcubic.SameFormula
import LinearQuerySynthesis.RandomSubcubic.RecursiveTape
import LinearQuerySynthesis.RandomSubcubic.PhysicalBank

/-! The terminal circuit definition, its specification `terminal_spec`, and an explicit length bound.

The circuit (`RecordTerminalLeaf.circuit`) reads the level-0 state pins only: an array-size guard,
two tag tests, three field reads of the numbered register (column, offset, label), the column
selection, the package's terminal stack, and a final mask by the guard flag. The recipe is not
used: the leaf word does not depend on the bank or the engine.

Dependencies: `FieldRead.spec` in
`LinearQuerySynthesis/Consistency/SubcubicCounts/FieldRead.lean`. -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
--
open RecursiveSchedule RecordRoot RecordDispatchStage Exponent
set_option synthInstance.maxSize 8192

-- `instQ`, `walk`: from `LinearQuerySynthesis.Consistency.SubcubicCounts.Defs`.
attribute [local instance] instQ

/-- Unit TERM: the terminal circuit on the level-0 state pins. -/
def terminal {C₀ n p : ℕ} (_R : Recipe (final C₀ n p)) : Circuit :=
  RecordTerminalLeaf.circuit (final C₀ n p) (exponent C₀ n p)


theorem final_prec (C₀ n p : ℕ) : 7≤(final C₀ n p).prec ∧ 1≤(final C₀ n p).Bbits := by
  have v := _root_.LinearQuerySynthesis.RandomSubcubic.ZPhase.final_values C₀ n p
  rw [v.prec,v.bbits]
  unfold RecordPrecision.bits
  omega

/-- The terminal circuit is well formed and computes the leaf word on every admissible level-0
state, for every bank (including bad tapes). -/
theorem terminal_spec {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) :
    let C := final C₀ n p
    let b := GateBank.bank C (walk C₀ n p) R.lists R.perm
    let E := engine b (ExactQArr.fastKernel R.formula R.hk)
    CircuitOK (width C (exponent C₀ n p) 0) (AssembledBit.K C) (terminal R) ∧
    ∀ x, admissible C (exponent C₀ n p) 0 x →
      evaluate (width C (exponent C₀ n p) 0) (terminal R) (state C (exponent C₀ n p) 0 x)=
        List.ofFn (WiredChainOracle.leaf b E x) := by
  intro C b E
  obtain ⟨hp,hb⟩ := final_prec C₀ n p
  exact RecordTerminalLeaf.leaf_spec C (exponent C₀ n p) hp hb b E

/-- Explicit gate budget of the terminal circuit: guard, two tag tests, three field reads,
column selection, terminal stack and output mask (`RecordTerminalLeaf.bound`). -/
theorem terminal_length {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) :
    (terminal R).code.length≤RecordTerminalLeaf.bound (final C₀ n p) (exponent C₀ n p) := by
  obtain ⟨hp,hb⟩ := final_prec C₀ n p
  exact (RecordTerminalLeaf.shape _ _ hp hb).2.2.2

end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
