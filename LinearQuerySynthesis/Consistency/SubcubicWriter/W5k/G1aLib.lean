import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aDefs
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aLib

set_option autoImplicit false

/-! Supporting definitions and lemmas (`resizeTab_twin_concrete`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin



















/-! ## Resized words -/





/-- **Resized words** (`resizeTab_twin_concrete` of the interface). -/
theorem resizeTab_twin_concrete : ∃ (T : LProg) (C : ℕ), ∀ (n w V : ℕ) (f : ℕ → List ℕ) (a : ℕ),
    (∀ j < n, (f j).length = w) →
    IsTwin T 4 (fun xs m => xs = [(n : ℤ), (w : ℤ), (V : ℤ), (a : ℤ)] ∧ HeapAt m a (encWords n f))
      (fun _ _ => encWords n fun j => WiredScreen.resize (f j) V)
      (fun _ => C * (n + 1) * (V + 1)) (fun _ => (n + w + V + 1).size + C) := by
  refine ⟨rzP, 17, fun n w V f a hf => of_pt (rz_pt n w V a f hf) ?_ ?_ (Nat.zero_le _)⟩
  · simp only [encWords, encL_flatMap]
    refine List.flatMap_congr (fun j hj => ?_)
    rw [resize_eq, hf j (List.mem_range.mp hj), flatMap_single]
    simp only [encL, List.map_map]
    refine List.map_congr_left (fun t _ => ?_)
    split_ifs <;> simp
  · nlinarith

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
