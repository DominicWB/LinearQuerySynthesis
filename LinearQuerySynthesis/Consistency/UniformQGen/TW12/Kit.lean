import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TwinNum.Stage
import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit

set_option autoImplicit false

/-! Generic, reusable pieces (namespace `IBC.LP.TW12K`, so that they never clash with their sources) (see `getD_mem_le`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW12K

open Exec Gen





















/-! ### Runs of a table on the heap (new) -/







theorem getD_mem_le {V : List ℕ} {i : ℕ} (hi : i < V.length) {x : ℕ} (hx : ∀ y ∈ V, y ≤ x) :
    V.getD i 0 ≤ x := by
  rw [List.getD_eq_getElem _ _ hi]; exact hx _ (List.getElem_mem hi)


























variable {s t : ℕ}








end TW12K

end LP

end IBC

end LinearQuerySynthesis

