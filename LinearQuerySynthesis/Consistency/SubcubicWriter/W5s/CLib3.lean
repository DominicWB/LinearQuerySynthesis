import LinearQuerySynthesis.Consistency.SubcubicWriter.W5s.CLib2
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib3

set_option autoImplicit false

/-!
Inside one instance the parameters of a twin are a known list `E` (heap addresses enter as
universally quantified numbers, `letP`), so a precondition is `Pin E H`: the parameters are `E` and
the memory satisfies the heap condition `H`. Binds, reads, lets and loops extend `E` by the value
they bind; each step is then a statement about explicit lists.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC






theorem hm_true : HM (fun _ => True) := fun _ _ _ _ => trivial

section Pinned

variable {E : List ℤ} {H : Mem → Prop} {k : ℕ}











end Pinned










end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

