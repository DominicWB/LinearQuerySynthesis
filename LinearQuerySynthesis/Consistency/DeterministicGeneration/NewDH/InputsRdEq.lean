import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowLevels
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.IfcD
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.InputsGenD
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1b.EnvR
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Comp
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Steps
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1m.EnvRBb
import LinearQuerySynthesis.Refined.GenParH

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11p

open Exec Gen SLC Refined W1jB W1gd

export _root_.LinearQuerySynthesis.IBC.AFINRow (pdR_W)

/-- **The round tables of `envWRD` are those of `envWRb`.** -/
theorem tnD_rd_eq (n p : ℕ) {t : ℕ} (h2 : 2 ≤ t) (h4 : t ≤ 4) (y : ℕ) : (EWD n p).tn t y = (EWR n p).tn t y := by
  show YGen.RowDY.tnRDb n p (RS.rCh n p) t y = WRowT.tnRb n p (RS.rCh n p) t y
  rw [YGen.RowDY.tnRDb_of n p _ (by omega) (by omega)]
  unfold WRowBT.tnRb WRowT.tnRb
  rw [WRowBT.tnRng_rd n p _ h2 h4, WRowT.tnRng_rd n p _ h2 h4]
  split_ifs with hy
  · rcases (show t = 2 ∨ t = 3 ∨ t = 4 by omega) with rfl | rfl | rfl
    · show (WRowBT.Dl n p _ (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2)) =
        (WRowT.Dl n p _ (y / (Prm.L n p + 2))).oRd (y % (Prm.L n p + 2))
      exact Gen.PrmC.oRd_W n p _ _ _ _
    · rfl
    · show (WRowBT.Dl n p _ (y / (Prm.L n p + 2))).pdR (WireR.oDe n p _ (y / (Prm.L n p + 2)))
          (y % (Prm.L n p + 2)) =
        (WRowT.Dl n p _ (y / (Prm.L n p + 2))).pdR (WireR.oDe n p _ (y / (Prm.L n p + 2)))
          (y % (Prm.L n p + 2))
      exact pdR_W n p _ _ _ _ _
  · rfl

/-- **`W1ge.wRbRoundTabs` (`WRbRoundTabs` for `envWRb`) transfers to the round tables of `envWRD`.** -/
theorem roundTabs_of (h : ∀ t, 2 ≤ t → t ≤ 4 → TabW (fun n p i => ((EWR n p).tn t i : ℤ))) :
    ∀ t, 2 ≤ t → t ≤ 4 → TabW (fun n p i => ((EWD n p).tn t i : ℤ)) := by
  intro t h2 h4
  have e : (fun n p i => ((EWD n p).tn t i : ℤ)) = (fun n p i => ((EWR n p).tn t i : ℤ)) := by
    funext n p i; rw [tnD_rd_eq n p h2 h4 i]
  rw [e]; exact h t h2 h4

end W11p

end D11G

end IBC

end LinearQuerySynthesis
