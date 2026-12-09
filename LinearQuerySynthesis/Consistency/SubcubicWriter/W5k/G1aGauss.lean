import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aRead
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aGauss

set_option autoImplicit false

/-!
`gauss_twin_concrete`: the twin of `WiredRowsGaussian.gates s V base z₀ z₁ ptr` (one ripple subtraction per
entry) from the pin words `ptr` on the heap (`encAP`, all words of width `W`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin









/-! ## The twin -/





section Gauss

variable {s W V base z₀ z₁ a : ℕ} {ptr : ComplexFeedbackInput.ArrayPins s}






/-- **The realification gates** (`gauss_twin_concrete` of the interface). -/
theorem gauss_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (s W V base z₀ z₁ : ℕ)
    (ptr : ComplexFeedbackInput.ArrayPins s) (a : ℕ), (∀ x y c, (ptr x y c).length = W) →
    IsTwin T 7 (fun xs m => xs = [(s : ℤ), (W : ℤ), (V : ℤ), (base : ℤ), (z₀ : ℤ), (z₁ : ℤ), (a : ℤ)] ∧
        HeapAt m a (encAP ptr))
      (fun _ _ => encGtL (WiredRowsGaussian.gates s V base z₀ z₁ ptr))
      (fun _ => C * (s * s + 1) * (V + 1))
      (fun _ => (s + W + V + base + z₀ + z₁ + 6 * (s * s + 1) * (V + 1)).size + C) := by
  refine ⟨gaussP, 68, fun s W V base z₀ z₁ ptr a hP => of_pt (gauss_pt hP) ?_ ?_ (by simp [gB])⟩
  · rw [WiredRowsGaussian.gates, negs_eq, encGtL, List.flatMap_assoc]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [← encGtL, encGtL_subG _ _ _ _ _ (imag_length V ptr j (List.mem_range.mp hj))]
  · nlinarith

end Gauss

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
