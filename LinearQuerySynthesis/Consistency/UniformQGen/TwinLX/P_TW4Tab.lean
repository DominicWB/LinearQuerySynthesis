import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.IfaceBCore
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Util
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4Tab

set_option autoImplicit false

/-!
* `rangeP`, `rangeT_twin`: the table `[s, s + 1, …, s + len - 1]` (`encL (List.range' s len)`), for
  `s + len ≤ M` (`M` bounds the values written).
* `relabP`, `relab_twin`: a numbered circuit on the heap, relabelled through a table `l` on the heap
  (`w ↦ l[w]`) and padded by `z` zeros per gate: `encCz z (ECirc.map (fun w => l.getD w 0) c)`, when
  every wire of `c` is below `|l|`.
* `labels_getD`: the table `labels.map ν` read at the enumeration index of `a` is `ν a`, so
  `ECirc.map ν c = ECirc.map (fun w => (labels.map ν).getD w 0) (ECirc.map idx c)`.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem

namespace TW4





/-! ### Relabelling a numbered circuit through a table -/







theorem encCz_eq (z : ℕ) (c : ECirc ℕ) :
    encCz z c = (List.range c.length).flatMap fun i =>
      IBC.LP.encG (c.getD i (EG.H 0)) ++ List.replicate z 0 := by
  induction c with
  | nil => rfl
  | cons g c ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [encCz, List.flatMap_cons, List.getD_cons_zero, List.getD_cons_succ] at ih ⊢
    rw [ih]





noncomputable section











end

end TW4

end TwinLX

end LinearQuerySynthesis
