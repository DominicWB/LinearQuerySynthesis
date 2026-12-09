import LinearQuerySynthesis.Consistency.UniformQGen.TW10.Prog
import LinearQuerySynthesis.Consistency.TerminalPrep.TW10.BenPf

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-! Supporting definitions and lemmas (`div3`, `hav`). -/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW10L Elem Elem.GenQ SLC Refined Refined.LX Refined.RS TwinRC

namespace TW10

/-! ### Lengths and small arithmetic -/





theorem div3 (g : ℕ) : Op.div.app ((3 * g : ℕ) : ℤ) 3 = (g : ℤ) := by
  simp only [Op.app]; push_cast; omega


/-! ### The slots -/






theorem hav (ys : List ℤ) (args : List Atom) : argVals ys args = args.map (Atom.ev ys) := rfl



end TW10

end TwinLX

end LinearQuerySynthesis
