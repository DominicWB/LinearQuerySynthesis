import LinearQuerySynthesis.Consistency.UniformQGen.W3f.NatLX
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.GadNat

/-!
# Naturality of the gadget round `CoefG.roundW`

* `hW_map`, `selHead_map`, `tailW_map`, `flipC_map`, `refl0W_map`, `refl1W_map`, `vW_map`,
  **`roundW_map`**: relabelling the record wires of a round by an embedding `e`, the workspace kept,
  is the round on the record wires `cw.trans e`.
* **`roundW_gψ`**: the round placed among wires `W` by `gψ gw` and then relabelled by `F: W ↪ W'`
  is the round placed by `gψ gw'`, whenever `F` carries the workspace `gw` to `gw'` and the record
  wires `cw` to `cw'`.
* `refl0W0`, `refl1W0`, `roundW0`, `gψF`: the package's `noncomputable` round and its reflections,
  with the same bodies, compiled (`roundW0_eq`: `rfl`), and the placement `gψ` as the computable
  function `Sum.elim Subtype.val gw` (`gψF_eq`).
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace NatW

open Elem Elem.GenQ CoefG

section Round

variable {X Y : Type*} {r : ℕ}





variable [DecidableEq X] [DecidableEq Y]






end Round

section Place

variable {W W' : Type*} [DecidableEq W] [DecidableEq W'] {r : ℕ}




end Place

/-! ### Computable copies -/

section Copies

variable {X : Type*} [DecidableEq X] {r : ℕ}


theorem refl0W0_eq : (refl0W0 : ECirc (Wg X r)) = CoefG.refl0W := rfl


theorem refl1W0_eq : (refl1W0 : ECirc (Wg X r)) = CoefG.refl1W := rfl



end Copies

end NatW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

