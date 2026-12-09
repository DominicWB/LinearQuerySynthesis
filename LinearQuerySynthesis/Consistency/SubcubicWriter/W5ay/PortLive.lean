import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PBound
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.CapGates

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE
theorem live_le_concrete : ∃ c : ℕ, ∀ (base w e d : ℕ) (P : ArrayPins d),
    WiredScreenGuard.live base w e P ≤ base + c * ((d * d + 1) * (w + e + 6) ^ 3) := by
  obtain ⟨To, Co, ho⟩ := ovfGates_twin_pf
  refine ⟨2 * Co + 3, fun base w e d P => ?_⟩
  have lg := twin_out_len (ho (w + e + 5) e (d * (d * 2))) (xs := [((w + e + 5 : ℕ) : ℤ), (e : ℤ),
    ((d * (d * 2) : ℕ) : ℤ)]) (m := ⟨[], []⟩) rfl rfl
  rw [encGtL_len] at lg
  have e1 : WiredScreenGuard.live base w e P = base + (d * (d * 2) * (w + e + 5) +
      (WiredOverflow.gates (w + e + 5) (2 ^ (e + 1)) (d * (d * 2))).length + 1) := by
    simp only [WiredScreenGuard.live, WiredScreenGuard.check, WiredArrayCap.gates, WiredProduct.length]
    rw [List.length_ofFn]
    rfl
  obtain ⟨s1, s2, s3, s4, s5⟩ := cap_sizes d w e
  have t3 : Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2 ≤ 2 * (Co * ((d * d + 1) * (w + e + 6) ^ 3)) := by
    calc Co * (d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2 = Co * ((d * (d * 2) + 1) * ((w + e + 5) + 1) ^ 2) := by
          ring
      _ ≤ Co * (2 * ((d * d + 1) * (w + e + 6) ^ 3)) := Nat.mul_le_mul_left _ s3
      _ = 2 * (Co * ((d * d + 1) * (w + e + 6) ^ 3)) := by ring
  have e2 : (2 * Co + 3) * ((d * d + 1) * (w + e + 6) ^ 3) =
      2 * (Co * ((d * d + 1) * (w + e + 6) ^ 3)) + 3 * ((d * d + 1) * (w + e + 6) ^ 3) := by ring
  rw [e1, e2]
  omega
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
