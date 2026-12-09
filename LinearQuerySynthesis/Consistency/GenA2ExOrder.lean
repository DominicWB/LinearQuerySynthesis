import LinearQuerySynthesis.Consistency.GenA2ExDefs

/-! # Theorem A.2, explicit chain: the explicit orders, stated -/

/-!
Hand-written companion of the generated `Ex.Defs`: what the three replaced orders are,
as definitional equations for uniform circuit generation.

* `ιTestX_apply_eq`: the `i`-th tested wire is the `i`-th encoder wire with `fr w = false`, in the
  order of the enumeration `Enum` of the encoder wires;
* `ιWkX_apply_eq`: the `i`-th work wire of the terminal is the `i`-th label of `Enum`;
* `convA_eq`: the address computation of a lookup sets the address wires in increasing order.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace Explicit

open Matrix SLC Elem PrepX PrepG PrepGW Bin WireA

theorem ιTestX_apply_eq {K₁ q Kh r β L nR mb : ℕ} {P' : Type*} [Fintype P'] [DecidableEq P']
    (fr : EWX K₁ q Kh r β L nR mb → Bool) (i : Fin (Fintype.card {w // fr w = false})) :
    ιTestX K₁ q Kh r β L nR mb P' fr i =
      Sum.inl ((subList fun w => fr w = false).get (Fin.cast (card_subList _) i)) := rfl

theorem ιWkX_apply_eq {K₁ q Kh r β : ℕ} {PT : Type*} [Fintype PT] [DecidableEq PT]
    (i : Fin (nWTX K₁ q Kh r β)) :
    ιWkX K₁ q Kh r β PT i = .inl (.inr (Enum.equiv.symm (Fin.cast Enum.card_eq i))) := rfl

theorem convA_eq {n p r : ℕ} {WR WP : Type} [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]
    (lw : Fin (Prm.J n + 1) × Fin 8 → Fin (OW.locW n p) → Option WR) (t : Fin (Prm.J n + 1) × Fin 8) :
    convA (r := r) (WP := WP) lw t =
      setRC (srcA (WP := WP) lw t) (List.finRange (OW.jW n + 3 + OW.locW n p)) := rfl

end Explicit

end RS

end Refined

end LinearQuerySynthesis
