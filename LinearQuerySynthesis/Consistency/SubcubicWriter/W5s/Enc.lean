import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.CLib2
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Enc

set_option autoImplicit false

/-!
An expression with *atoms* for its constants, variables and shift amounts (`SE`) has a fixed template
of atoms whose values are TwinLX's `encWE` of the expression instantiated in the
environment (`tmpl_ev`). The connector's two let-programs are written once as such expressions:

* `encIdx_twin`: `RecordTerminalIndex.es W d Q` (prefix counter by a loop, enable test, second index);
* `encPay_twin`: `[RecordTerminalPayload.payload W a Q B]`, from the powers `2^a`, `2^(5a)`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5

/-! ## Expressions with atoms -/


namespace SE
















end SE




/-- `TW5.argsLmax` of an appended list. -/
theorem argsLmax_append (a b : List Atom) : TW5.argsLmax (a ++ b) = max (TW5.argsLmax a) (TW5.argsLmax b) := by
  induction a with
  | nil => simp [TW5.argsLmax]
  | cons x l ih =>
    simp only [TW5.argsLmax, List.cons_append, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
