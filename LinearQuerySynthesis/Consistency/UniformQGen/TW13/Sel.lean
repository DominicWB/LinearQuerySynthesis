import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Params
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Sel

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
`selP is d body`: read the cells `is` of the list whose address is the variable `4` (two bound values
per cell: its address, its value), then run `body`. **`np_sel`**: a twin `T` over `|is|` parameters,
called on the cells `is` of an `NPTwin` list `L`, is an `NPTwin` (the call reads the values at the
variables `6, 8, 10, …`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW



theorem selEnv_length (hP : ℕ) (vP : List ℤ) (is : List ℕ) : (selEnv hP vP is).length = 2 * is.length := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [selEnv, List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega







end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
