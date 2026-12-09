import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Gadgets
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.Base

set_option autoImplicit false

/-!
`baseP T` computes, from `[n, p]`, the environment `baseV n p` of twelve values
`[n, p, 2^n, 0, 180 n, d₀, J, 0, size J, p + 10, p + 10 + size J, L]` (`size J = ⌈log₂(J + 1)⌉`), then
runs `T`. `base_twin`: work `43 + 6134 n` plus `T`'s; values below `2^B` for `B ≥ n + p + 9`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TN

open Exec Gen





theorem baseV_length (n p : ℕ) : (baseV n p).length = 12 := rfl





end TN

end LP

end IBC

end LinearQuerySynthesis

