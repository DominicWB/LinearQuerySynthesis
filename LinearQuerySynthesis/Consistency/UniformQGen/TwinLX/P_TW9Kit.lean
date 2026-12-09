import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit

set_option autoImplicit false

/-!
* `isTwin_of`: a twin from its run, work and fits facts (the bit bound of the result from `memB_run`).
* `getD_flatMap_w`, `length_flatMap_w`: lists of constant-width blocks.
* `HeapAt.read`, `HeapAt.mono'`: cells of a list on the heap; the heap only grows.
* `toNat` of a sum of casts.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC










theorem lt_pow_of_le {x y Z : ℕ} (h : x ≤ y) (hy : y < 2 ^ Z) : x < 2 ^ Z := lt_of_le_of_lt h hy

end TW9

end TwinLX

end LinearQuerySynthesis
