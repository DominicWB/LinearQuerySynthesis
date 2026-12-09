import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Tab
import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW4Wf
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinLX.P_TW4PermA

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

/-!
* `twin_bind_slotW` (a binding whose value is bounded through the environment or the work bound),
  `twin_mat_slotV` (a copy to the heap that also records the length of the copy).
* `lix`: the enumeration index of a wire of `LocW`, and its value on the four blocks; `map_labels`:
  a circuit numbered by `ν` is its index image relabelled through the table `labels.map ν`.
* `lpermCan_map`: the canonical permutation circuit numbered by `ν` is the table relabelling of the
  lowered `permRC` on wire numbers, whose wire maps are `lwordPos` of the index tables (ranges).
* `ofFn_add`, `rows_eq`: the index tables as ranges.
-/

namespace LinearQuerySynthesis

namespace TwinLX

open IBC IBC.LP IBC.LP.TW4L Elem SLC Refined Refined.LX Refined.RS TwinRC

namespace TW4


section SlotTwins

variable {k : ℕ} {Q : Prop} {S : List Slot} {out : List ℤ → Mem → List ℤ} {W Bc : ℕ}




end SlotTwins








/-! ### Enumeration indices of the local wires -/


theorem lix_lt (Wd K n G : ℕ) (w : LocW Wd K n G) : lix Wd K n G w < Enum.card (LocW Wd K n G) :=
  (Enum.equiv w).2


theorem card_locW (Wd K n G : ℕ) :
    Enum.card (LocW Wd K n G) = n * K + (n * K + (n * (Wd - K) + G)) := rfl

theorem lix_data (Wd K n G : ℕ) (d : Fin (n * K)) : lix Wd K n G (.inl d) = d := rfl

theorem lix_copy (Wd K n G : ℕ) (d : Fin (n * K)) :
    lix Wd K n G (.inr (.inl d)) = n * K + d := rfl









variable (Wd K n G : ℕ)



















end TW4

end TwinLX

end LinearQuerySynthesis
