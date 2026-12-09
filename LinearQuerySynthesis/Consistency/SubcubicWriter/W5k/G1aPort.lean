import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aGauss
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPort

set_option autoImplicit false

/-!
`gport_twin_concrete`: the twin of `encPort V (WiredRowsGaussian.port s V base z₀ z₁ ptr)` from the pin words
`ptr` on the heap (`encAP`, all words of width `W`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin





section Port

variable {s W V base z₀ z₁ a : ℕ} {ptr : ComplexFeedbackInput.ArrayPins s}






/-! ## The program -/








/-- **The realification port** (`gport_twin_concrete` of the interface). -/
theorem gport_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (s W V base z₀ z₁ : ℕ)
    (ptr : ComplexFeedbackInput.ArrayPins s) (a : ℕ), (∀ x y c, (ptr x y c).length = W) →
    IsTwin T 7 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP ptr))
      (fun _ _ => encPort V (WiredRowsGaussian.port s V base z₀ z₁ ptr))
      (fun _ => C * (s * s + 1) * (V + 1))
      (fun _ => (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + C) := by
  refine ⟨gportP, 150, fun s W V base z₀ z₁ ptr a hP => of_pt (gport_pt hP) ?_ ?_ (by simp [gB])⟩
  · unfold encPort
    rw [encL_flatMap]
    refine (finRange_flatMap _ _ _ (fun i hi => ?_)).symm
    rw [encL_flatMap]
    refine finRange_flatMap _ _ _ (fun j hj => ?_)
    rw [flatMap_single]
    simp only [encL, List.map_map]
    refine List.map_congr_left (fun t _ => ?_)
    simp [pv, hi, hj]
  · have e1 : 1 + (2 + (s + s) * (2 + (s + s) * (2 + V * 29 + 2) + 2)) =
        3 + 8 * s + 16 * (s * s) + 116 * (s * s * V) := by ring
    have e2 : 150 * (s * s + 1) * (V + 1) = 150 * (s * s * V) + 150 * (s * s) + 150 * V + 150 := by ring
    have : s ≤ s * s + 1 := by nlinarith
    rw [e1, e2]; omega

end Port

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
