import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Parts5
import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Parts6
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Leaf

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`prepLeaf_np`, `prepLeaf_pf`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Elem Elem.GenQ NumL


/-- **The column preparation of the terminal, numbered, as an `NPTwin`.** -/
theorem prepLeaf_np : NPTwin fun n p =>
    encNLU tgP ((RS.tPrepOpsX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)
      (Prm.d₀ n) ((0 : Fin (Prm.J n + 1)), (0 : Fin 8)) ((0 : Fin (Prm.J n + 1)), (1 : Fin 8))).map
        (EOp.num (νT n p))) :=
  np_congr (npTwin_append parts_np mix_np) fun n p => (prepLeaf_val n p).symm

/--  **(T-trm/prep) `PrepLeaf`**, the interface statement of TrmIface. -/
theorem prepLeaf_pf : PrepLeaf := prepLeaf_np

end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis

