import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.Copies
import LinearQuerySynthesis.Consistency.GenA2ExDefs
/-!
# Numbered, counted generators of the unamplified encoders `unInOpsG` / `unOutOpsG` (with the preparations `pOpsW` of the column and row words)

* `prepN`: the canonical preparation (`pOpsW` with the ancillas `refl`, compiled as
  `CopyW.pOpsW0`) on the numbers `νP` of its wires, then the numbered exchange `exN`.
  **`pOpsW_num`**: every numbered preparation is `prepN` of the numbers of its wires (any
  numbering; through `NatW.pOpsW_relabel`).
* `mixXN`, `decXN`, `g4XN`: the canonical exchanges and degree test on numbers; `lpMixC_num`,
  `lpDecC_num`, `g4X_num`.
* `colXN`, `rowXN`; **`colPX_num`**, **`rowOpsX_num`**.
* `unInXN`, `unOutXN`; **`unInOpsG_num`**, **`unOutOpsG_num`**: for every numbering `ν` of the
  stage wires the numbered encoder is the numbered transforms `c₅`, `c₂` (`c₆`), the numbered
  preparations and the numbered degree test.
* `unInXC`, `unOutXC` (counted, from the counted transforms), `_val`, **`unInXC_cost_le`**,
  **`unOutXC_cost_le`**: for transforms of at most `qq` gates (`2 qq` for `c₆`), at most
  `unInBq qq + 4` (`+ 2 qq`) entries, each charged `emit b + c0Lin · arith b`, plus the cost of the
  counted transforms.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ NatW NumL PrepGW

/-! ### The preparation -/

section Prep

variable (K₁ q Kh r β : ℕ) (WT : Type*) [Fintype WT] [DecidableEq WT] {T : Type}

/-- **The numbered preparation**: the canonical preparation on the numbers `νP` of its wires, then
the numbered exchange `exN`. -/
def prepN (νP : XWg K₁ q Kh r β WT (PrepA K₁ q Kh r β) → ℕ) (exN : ECirc ℕ) (t₁ t₂ : T) :
    List (NOp T) :=
  (CopyW.pOpsW0 K₁ q Kh r β WT (Function.Embedding.refl (PrepA K₁ q Kh r β))
      ([] : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ PrepA K₁ q Kh r β)) t₁ t₂).map (EOp.num νP) ++
    nofCirc exN

/-- **A numbered preparation is `prepN`** of the numbers of its wires, for every numbering. -/
theorem pOpsW_num {P : Type*} [Fintype P] [DecidableEq P] (pa : PrepA K₁ q Kh r β ↪ P)
    (ex : ECirc (PW WT (ppW K₁ q Kh r β) ⊕ P)) (t₁ t₂ : T) (ν : XWg K₁ q Kh r β WT P → ℕ) :
    (pOpsW K₁ Kh β WT pa ex t₁ t₂).map (EOp.num ν) =
      prepN K₁ q Kh r β WT (ν ∘ xwE pa) (ECirc.map (ν ∘ Sum.inl) ex) t₁ t₂ := by
  rw [pOpsW_relabel, List.map_append, map_num_map, map_num_ofCirc, prepN, CopyW.pOpsW0_eq,
    GenQX.emap_map]


end Prep


section Lin


variable {P : Type*} [Fintype P] [DecidableEq P]


end Lin

/-! ### The column and row preparations, the degree test of a stage -/

section Stage

variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP) {T : Type}


end Stage

/-! ### The unamplified encoders -/

section Enc

variable {T : Type}


variable (K₁ q Kh r β L nR mb s : ℕ) (κ : Type*) [Fintype κ] [DecidableEq κ] [Enum κ]
  (Wch : Type*) [Fintype Wch] [DecidableEq Wch] (WP : Type*) [Fintype WP] [DecidableEq WP]
  (ιS : StPoolX K₁ q Kh r β L nR mb ↪ WP)


end Enc

end GenA2

end RS

end Refined

end LinearQuerySynthesis

