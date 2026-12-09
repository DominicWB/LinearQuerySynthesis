import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bs.LayerMain
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bq.PayAll
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0

set_option autoImplicit false

/-!
# B3L: unconditional proved interface statement

Instantiates `layer_twin_of` with the proved `W5bq.payCode_twin` and `GateTwin.link_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5bs

open IBC IBC.LP SLC TwinRC

/--  **B3L: `layer_twin`**. -/
theorem layer_twin : ∃ (T : LProg) (c j : ℕ), ∀ (a d Q B z b b0 aF wF aA wA : ℕ) (F A : ℕ → List ℕ),
    IsTwin T 11 (fun xs m => xs = layArgs a d Q B z b b0 aF wF aA wA ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => encGtL (RecordTerminalBatch.layer a Q B b (RecordTerminalPort.data d a z b0 F A) (d + 1)))
      (fun _ => c * (d + 1) * (a + 1) ^ j)
      (fun _ => (b + b0 + Q + B + c * (d + 1) * (a + 1) ^ j).size + c) :=
  layer_twin_of W5bq.payCode_twin GateTwin.link_twin

end W5bs

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis

