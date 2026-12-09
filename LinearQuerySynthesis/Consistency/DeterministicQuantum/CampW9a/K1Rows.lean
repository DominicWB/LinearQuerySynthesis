import LinearQuerySynthesis.Consistency.DeterministicQuantum.Camp.D9.CoefA
import LinearQuerySynthesis.Refined.BinMain
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA

/-!
# Row records preserve package words under the amplitude oracle

Shows that the row records `Bin.PrmB.RR` carry residue `0`, so the amplitude-oracle row words
(`CoefA.cwA ρ 0`, read by `OracleA.stageWordRA`) coincide with `CoefW.cwW ρ` of `OW.oracleBitWire`:

* `RR_res_zero`: every record of `PrmB.RR` read by `recOfR` has residue `0` (`rowRecsB` stores
  zero phases);
* `cwA_RR`: at the Theorem A.2 parameters (`OWA.cwP`), `CoefA.cwA ρ 0` equals `CoefW.cwW ρ`
  (via `CoefA.cwA_zero_eq`).
-/


namespace LinearQuerySynthesis

namespace Refined

namespace Bin

namespace PrmB

/-- **The row records have residue `0`** (`Exec.rowRecsB`: the phases are `0`). -/
theorem RR_res_zero (n p s k : ℕ)
    (t : BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin k))
    (x : TgR (Prm.L n p) s (Fin k)) :
    ((recOfR (Prm.Q n p) (Prm.B n p) (RR n p s k t) x).2.2 : ℕ) = 0 := by
  simp [recOfR, RR, rowRecsB]

/-- **Row-record word compatibility (`cwA_RR`)**: at the parameters
of Theorem A.2, a row record with the amplitude `0` gives `CoefW.cwW` of the same record. -/
theorem cwA_RR (n p r s k : ℕ)
    (t : BGrid (Prm.L n p) (fieldDeg n) × (Fin (Prm.L n p + 1) × Fin k))
    (x : TgR (Prm.L n p) s (Fin k)) :
    CoefA.cwA (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)
        (recOfR (Prm.Q n p) (Prm.B n p) (RR n p s k t) x) 0 =
      CoefW.cwW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3)
        (recOfR (Prm.Q n p) (Prm.B n p) (RR n p s k t) x) :=
  CoefA.cwA_zero_eq _ (RR_res_zero n p s k t x)

end PrmB

end Bin

end Refined

end LinearQuerySynthesis
