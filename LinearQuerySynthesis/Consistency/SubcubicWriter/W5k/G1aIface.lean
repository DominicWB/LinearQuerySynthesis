import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cIface
import LinearQuerySynthesis.RandomSubcubic.WiredRowsInput
import LinearQuerySynthesis.RandomSubcubic.GateBank
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDefs

set_option autoImplicit false

/-!
# Counted twins of the row-application gates

**Scope.** One candidate `u` of a screening level contributes the gates
`WiredRowsCandidate.Layout.front = rowG ++ gaussG` of `WiredScreenCandidate.Public.layout`, the full
words `L.full` and the port `L.P` (`Public.feed`). `rowG` is the word circuit
`WiredRowsPort.portList` of the let-program `WiredRowsFinish.complete d b E rs` on the rows
`rs = (GateFields.decode m g u).map (GateRows.row (GateRows.layout m _))` of the code word `u`
(`GateBank.bank`); `gaussG` is `WiredRowsGaussian.gates` on the coarsened corner words.

**Cost model.** A twin is a list program with `IBC.LP.IsTwin`, lowered to the machine by
`GateTwin.twin_machine` at cost `work · Kc Z`.

**Constants.** `WiredRowsFinish.fExpr` contains the
constants `2^b` and `rho b` with `b = mixBits ≥ 4p`, which do not fit a machine word of
`Z ≤ c (n + log (n+p+r+2) + 1)` bits (`MemB Z`). The twins therefore never hold them: the program is
compiled with every constant zeroed (`zeroCst`, `compLets_twin`), and the constant gates of the
result are patched in order (`patch`, `finBit`; `portList_patch`) from the bits of `2^b` and of
`rho b`, the latter computed by a bit-level integer square root (`rhoBits_twin`, work `O(b^2)`).
`patch_twin` and `rhoBits_twin` state the work and fit of the patch step on their own.

**Encodings.** Code words `encBits` (one `0/1` per bit); gate words `encGs` (`encC` of the
gates numbered by `Fin.val`); word tables indexed by `ℕ` (`L.pins`, `Public.source`) `encWords`;
arrays of pin words `HornerTwin.encAP`; ports `HornerTwin.encPort`; straight-line gates
`TwinRC.encGtL`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP SLC TwinRC Elem OracleRecords WordNumerics HornerTwin


















/-! ## Twins -/





abbrev inputPins_twin_stmt : Prop :=
  ∃ (T : LProg) (C : ℕ), ∀ (d w W z₀ : ℕ) (R : ComplexFeedbackInput.ArrayPins d)
    (a : ℕ), (∀ i j c, (R i j c).length = w) →
    IsTwin T 5 (fun xs m => xs = [(d : ℤ), (w : ℤ), (W : ℤ), (z₀ : ℤ), (a : ℤ)] ∧ HeapAt m a (encAP R))
      (fun _ _ => encWords (WiredRows.cells d d) (WiredRowsInput.pins W z₀ R))
      (fun _ => C * (d * d + 1) * (W + 1)) (fun _ => (d + w + W + z₀ + 1).size + C)






end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
