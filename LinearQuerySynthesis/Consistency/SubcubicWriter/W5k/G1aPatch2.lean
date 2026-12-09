import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPatch
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPatch2

set_option autoImplicit false

/-! The heap effect of one gate (one cell per constant gate), the loop over the gates and `patch_twin_concrete`. -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

section Patch

variable {W b aG aR h0 : ℕ} {gs : List Gt}


end Patch



/-- **The patch step** (`patch_twin_concrete` of the interface). -/
theorem patch_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (W b : ℕ) (gs : List Gt) (aG aR : ℕ),
    IsTwin T 5 (fun xs m => xs = [(W : ℤ), (b : ℤ), (aG : ℤ), (gs.length : ℤ), (aR : ℤ)] ∧
        HeapAt m aG (encGtL gs) ∧ HeapAt m aR (encL (rhoBits b W)))
      (fun _ _ => encGtL (patch (finBit W b) 0 gs))
      (fun _ => C * (gs.length + 1)) (fun _ => (W + b + 1).size + C) := by
  refine ⟨patchP, 33, fun W b gs aG aR => of_pt patch_pt ?_ ?_ (Nat.zero_le _)⟩
  · rw [patch_eq, encGtL, List.flatMap_map]
  · omega

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
