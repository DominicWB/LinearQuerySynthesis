import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Defs

set_option autoImplicit false

/-! Supporting definitions and lemmas (`take_three`, `read_twin`, `read_out`, `bodyC_val`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin

theorem take_three {tag : List ℕ} (ht : 3 ≤ tag.length) : (tag.take 3).length = 3 := by
  rw [List.length_take]; omega

/-- **G2, the eight-way read** (`RecordDispatchKinds.mux`, the read tree of
`RecordDispatchKinds.install`): its gates, from the eight pin lists of a common width `K` and the
tag pins on the heap. -/
theorem read_twin : ∃ (T : LProg) (c : ℕ), ∀ (b K : ℕ) (tag : List ℕ) (ps : Fin 8 → List ℕ) (aR aZ : ℕ),
    3 ≤ tag.length → (∀ j, (ps j).length = K) →
    IsTwin T 5 (fun xs m => xs = [(b : ℤ), (K : ℤ), (aR : ℤ), (aZ : ℤ), 3] ∧ HeapAt m aR (encPay8 ps) ∧
        HeapAt m aZ (encL (tag.take 3)))
      (fun _ _ => encGtL (RecordDispatchKinds.mux b tag ps).code)
      (fun _ => c * (K + 1)) (fun _ => (b + 24 * K + 11).size + c) := by
  obtain ⟨T, C, h⟩ := table_twin
  refine ⟨T, 33 * C, fun b K tag ps aR aZ ht hp => ?_⟩
  have hl := take_three ht
  have H := h b K (RecordDispatchKinds.row ps) (tag.take 3) aR aZ (fun _ _ => hp _)
  refine IsTwin.mono H ?_ (fun _ _ _ _ => rfl) ?_ ?_
  · rintro xs m - ⟨rfl, h1, h2⟩
    refine ⟨by rw [hl]; rfl, ?_, h2⟩
    rw [hl]; exact h1
  · intro _
    rw [hl]
    have e : C * 2 ^ 3 * (3 + K + 1) = 8 * (C * K) + 32 * C := by ring
    have f : 33 * C * (K + 1) = 33 * (C * K) + 33 * C := by ring
    rw [e, f]; omega
  · intro _
    rw [hl]
    have e : b + 3 * K * 2 ^ 3 + 2 ^ 3 + 3 = b + 24 * K + 11 := by ring
    rw [e]; omega

/-- The output wires of the eight-way read. -/
theorem read_out (b K : ℕ) (tag : List ℕ) (ps : Fin 8 → List ℕ) (ht : 3 ≤ tag.length)
    (hp : ∀ j, (ps j).length = K) :
    (RecordDispatchKinds.mux b tag ps).out = (List.range K).map fun t => b + 18 * K + 2 + 3 * t := by
  have hl := take_three ht
  have h := table_out b K (RecordDispatchKinds.row ps) (tag.take 3) (fun _ _ => hp _)
  have hne : tag.take 3 ≠ [] := by
    intro e; rw [e] at hl; simp at hl
  change (RecordTerminalTable.emit b (RecordDispatchKinds.row ps) (tag.take 3)).out = _
  rw [h]; simp only [hne, ↓reduceIte]; rw [hl]
  refine List.map_congr_left fun t _ => ?_
  have e : 3 * K * (2 ^ 3 - 2) = 18 * K := by norm_num; ring
  rw [e]

end BodyTwin

namespace SubcubicFile

open RecordRoot RecursiveSchedule

/--  **the value clause** of `bodyC`. -/
theorem bodyC_val {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i c j Z : ℕ) :
    (bodyC R i c j Z).val = bodies R i := by
  rfl

end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis

