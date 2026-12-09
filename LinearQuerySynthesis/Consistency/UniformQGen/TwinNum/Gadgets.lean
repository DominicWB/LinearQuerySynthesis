import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Stage
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Arith
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Arith
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Gadgets
import LinearQuerySynthesis.Consistency.TerminalRows.TwinNum.Gadgets

set_option autoImplicit false

/-!
* `powG`: `2^K` (doubling `K` times);
* `sizeG`: `Nat.size x` for `x < 2^K` (halving `K` times, counting the nonzero halvings);
* `schedG`: from `2^n`, `K ≥ J` schedule steps: `d₀` and `J`;
* `twin_forall`, `loopG`: a loop whose body is a twin at every value of the counter;
* `outG`: write one value.

Each gadget appends its two results to the environment and calls the rest.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen

theorem letsWS_nil (d : ℕ) : LetsWS d [] := trivial

























end TN

end LP

end IBC

end LinearQuerySynthesis

