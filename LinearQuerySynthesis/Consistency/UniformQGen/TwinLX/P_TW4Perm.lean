import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW19Main
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9Out
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9LE
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW9Pos
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4PermA
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Perm

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

/-!
`permP` computes the sizes `n K`, `n Wd`, `n (Wd - K)` and the block starts, writes the four index
tables (ranges, `rangeT_twin`), the two compiled circuits (`lcircLE_twin_of`), their wire maps
(`lwordPos_twin`) and output wires (`TwinLX.TW9.lprogOut_twin_of`), the lowered permutation circuit on wire numbers
(`perm_twin`), and relabels it through the table `labels.map ν` with padding (`relab_twin`);
`lpermCan_map` identifies the result. The environment is tracked by slots (`permS`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW4





theorem length_encL_range' (s len : ℕ) : (encL (List.range' s len)).length = len := by simp [encL]



noncomputable section

variable (Wd K n G : ℕ) (dflt : LocW Wd K n G) (xsF xsI : List LE) (oF oI : Fin (n * K) → ℕ × ℕ)
  (ν : LocW Wd K n G → ℕ) (z aν aF aI aoF aoI : ℕ)








end


theorem div3 (g : ℕ) : Op.div.app ((3 * g : ℕ) : ℤ) 3 = (g : ℤ) := by
  simp only [Op.app]; push_cast; omega








end TW4

end TwinLX

end LinearQuerySynthesis
