import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalPrep.W3i.TwinIfaceDefs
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


theorem getD_ofFn {N : ℕ} (g : Fin N → ℕ) {i : ℕ} (hi : i < N) :
    (List.ofFn g).getD i 0 = g ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]


end TW9

end TwinLX

end LinearQuerySynthesis
