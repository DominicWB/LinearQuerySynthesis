import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

/-! Supporting definitions and lemmas (`BcW`). -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/--  **Every block has at most `W` outputs** (`BcW`; a block's word is its outputs padded to `W`). -/
def BcW (W : ℕ) (ys : List YC.YE) : Prop :=
  ∀ (args : List (ℕ × ℕ)) (gs : List Gt) (os : List ℕ), YC.YE.bc args gs os ∈ ys → os.length ≤ W


end D11G

end IBC

end LinearQuerySynthesis
