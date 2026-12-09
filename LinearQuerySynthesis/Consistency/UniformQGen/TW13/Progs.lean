import LinearQuerySynthesis.Consistency.UniformQGen.TW13.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.TW13.Progs

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`subFAtoms_length`, `subF_twin`). -/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW13

open IBC IBC.LP Exec Gen Elem Elem.GenQ NumL SLC Refined.LX TwinRC TwinLX PrepGW







set_option maxRecDepth 20000 in
theorem subFAtoms_length : subFAtoms.length = 8 := rfl

set_option maxRecDepth 20000 in
theorem subF_twin (q : ℕ) (B : ℕ) (hB : 5 ≤ B) :
    IsTwin (outsP subFAtoms) 1 (fun xs _ => xs = [(0 : ℤ)] ∧ True)
      (fun _ _ => encLEs (subWProg q false)) (fun _ => 16) (fun _ => B) :=
  (isTwin_outs (B := fun _ => B) subFAtoms (atoms_ws (by rfl))
      (fun _ Z hZ => atoms_lit (by rfl) Z (le_trans hB hZ))).mono (fun _ _ _ h => h)
    (fun _ _ _ hp => by rw [hp.1]; exact subFAtoms_ev ..) (fun _ => by rw [subFAtoms_length])
    (fun _ => le_refl _)














































end TW13

end GenA2

end RS

end Refined

end LinearQuerySynthesis
