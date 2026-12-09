import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageYQ
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Blocks
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.StageB

set_option autoImplicit false

/-! Supporting definitions and lemmas (`stagePS`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W11q

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Refined.YC W1k D11G

/--  **the program with the step program `Pq`** (`stagePY Pf T j q = stagePS (Pf (gB T (kT j)) T q 64 (aL T)) j`). -/
def stagePS (Pq : Prog) (j : ℕ) : Prog :=
  .seq clrP (.seq (arrP (Lay.aX j) (Lay.rW j) (Lay.rN j)) (.seq (regPV (Lay.rW j) (Lay.rN j) Lay.rB)
    (.seq constP (.seq Pq (outP (Lay.rU j) (Lay.rO j) Lay.rB)))))


end W11q

end IBC

end LinearQuerySynthesis
