import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts5
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Parts6
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
# The terminal preparation program

The numbered preparation at `νT` concatenates fourteen preparation components and the mixed exchange.
Its list program has polynomial work in `n + p + 1` and linear width.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Elem Elem.GenQ NumL

/-- **The parts of the canonical preparation** at `νTP`, as one `NPTwin`. -/
theorem parts_np : NPTwin fun n p => prepParts (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) (rCh n p)
    (Prm.D n p + 3) (MixW (Prm.K₁ n p) 0) (νTP n p) tgP ((0 : Fin (Prm.J n + 1)), (0 : Fin 8))
    ((0 : Fin (Prm.J n + 1)), (1 : Fin 8)) :=
  npTwin_append off_np (npTwin_append lookL_np (npTwin_append sub_np (npTwin_append flip_np'
    (npTwin_append crA_np (npTwin_append hh_np (npTwin_append ni_np (npTwin_append hh_np
    (npTwin_append crP_np (npTwin_append ru_np (npTwin_append crA_np (npTwin_append hh_np
    (npTwin_append ph_np lookP_np))))))))))))

end TW13

open TW13 in
/-- The list program for the numbered terminal preparation has polynomial work and linear width. -/
theorem prepLeaf : PrepLeaf :=
  np_congr (npTwin_append parts_np mix_np) fun n p => (prepLeaf_val n p).symm

end GenA2

end RS

end Refined

end LinearQuerySynthesis

