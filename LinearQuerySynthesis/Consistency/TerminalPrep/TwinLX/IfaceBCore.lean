import LinearQuerySynthesis.Refined.LinMix
import LinearQuerySynthesis.Refined.StgW3
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.Iface
set_option autoImplicit false

/-!
The lowered permutation circuits of two let-programs (`RCirc.lower (lwordPermRC …)`) that the label
exchange `lpDecC` (T-perm), the mixed exchange `lpMixC` and the degree test `dtCX` (T-unIn, T-unOut)
are made of, in one canonical form:

* `LocW Wd K n G`: the local wires of such a circuit (data, copies, padding row by row, work), and
  `lpermCan`: the circuit on them, the default wire `dflt` given;
* Defines `LocW` and `lpermCan` (encodings as in `TwinLX/Iface.lean`); the circuit equality `lpMixC_eq`
  is proved in `TerminalPrep/TwinLX/IfaceB.lean`, while `lpermCan_twin`, `lpDecC_eq`, and `dtCX_eq`
  are proved in `UniformQGen/TwinLX/IfaceB.lean`. This module contains definitions only.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP Elem SLC Refined Refined.LX Refined.RS TwinRC

/-- **The local wires of a permutation circuit of two let-programs**: the `n K` data bits, their
`n K` copies, the padding `Fin n × Fin (Wd - K)`, the `G` work wires. -/
abbrev LocW (Wd K n G : ℕ) : Type := Fin (n * K) ⊕ (Fin (n * K) ⊕ ((Fin n × Fin (Wd - K)) ⊕ Fin G))

/-- **The canonical permutation circuit** on its local wires, lowered. -/
def lpermCan (Wd K n G : ℕ) (dflt : LocW Wd K n G) (xsF xsI : List LE)
    (oF oI : Fin (n * K) → ℕ × ℕ) : ECirc (LocW Wd K n G) :=
  RCirc.lower (lwordPermRC Wd K ⟨Sum.inl, Sum.inl_injective⟩
    ⟨fun j => Sum.inr (Sum.inl j), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (Sum.inr (Sum.inl p))) (fun g => Sum.inr (Sum.inr (Sum.inr g))) dflt
    xsF xsI oF oI)


end TwinLX

end LinearQuerySynthesis
