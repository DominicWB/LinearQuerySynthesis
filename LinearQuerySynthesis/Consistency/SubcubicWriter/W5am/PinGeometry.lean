import LinearQuerySynthesis.Consistency.SubcubicWriter.W5am.KeptLengths
import LinearQuerySynthesis.Consistency.SubcubicCounts.ColKept

set_option autoImplicit false

namespace LinearQuerySynthesis.RandomSubcubic.KeptTwin
open IBC IBC.LP SLC TwinRC OracleRecords RecordTerminalRead RecordColumnKept
attribute [-instance] Refined.instEnumPiFin

theorem kept_specs (C : Config) (i : ℕ) : C.K₂ ≤ wa (aa C i) ∧ Idx.h (dd C i) ≤ iw (aa C i) := by
  have h : dd C i ≤ bigA C i := by
    unfold bigA
    have := Nat.two_pow_pos C.K₁
    have := Nat.two_pow_pos C.Bbits
    omega
  have l := Nat.size_le_size h
  rw [show Idx.h (dd C i) = (dd C i).size from clog_eq_size _]
  unfold aa wa iw
  omega

abbrev keptWidth (C : Config) := C.K₁ + C.K₂
abbrev writerLength (C : Config) (i : ℕ) := pubLen (dd C i) (aa C i) C.Q (2 ^ C.Bbits) (keptWidth C)
abbrev progression (start width : ℕ) := (List.range width).map (fun t => start + 3 * t)

theorem both_lengths (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    (pub1 C es i q).code.length = writerLength C i ∧ (pub2 C es i q).code.length = writerLength C i := by
  have ⟨a, b⟩ := kept_specs C i
  exact ⟨published_length _ _ _ _ _ _ _ _ _ _ _ _ _ a b, published_length _ _ _ _ _ _ _ _ _ _ _ _ _ a b⟩

theorem width_in_writer (C : Config) (i : ℕ) : 3 * keptWidth C ≤ writerLength C i := by
  unfold writerLength pubLen
  omega

theorem kept_pin_geometry (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    let stop := q + (block C es i q).length
    let step := writerLength C i
    pins0 C es i q = progression (stop - step - 3 * keptWidth C + 2) (keptWidth C) ∧
      pins1 C es i q = progression (stop - 3 * keptWidth C + 2) (keptWidth C) ∧ 3 * keptWidth C ≤ stop := by
  dsimp only
  obtain ⟨p0, p1⟩ := both_lengths C es i q
  have h0 := pub_out (dd C i) (aa C i) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (b2 C es i q)
    (zPin C es i) (oPin C es i) (oPin C es i) (zPin C es i) (numPins C es i q) (fldPins C es i q) (kept_specs C i).1
  have h1 := pub_out (dd C i) (aa C i) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (b3 C es i q)
    (zPin C es i) (oPin C es i) (zPin C es i) (oPin C es i) (numPins C es i q) (fldPins C es i q) (kept_specs C i).1
  change pins0 C es i q = progression (b2 C es i q + (pub1 C es i q).code.length - 3 * keptWidth C + 2) (keptWidth C) at h0
  change pins1 C es i q = progression (b3 C es i q + (pub2 C es i q).code.length - 3 * keptWidth C + 2) (keptWidth C) at h1
  have stop : q + (block C es i q).length = b2 C es i q + writerLength C i + writerLength C i := by
    simp only [block, List.length_append, b2, b1, p0, p1]
    omega
  have win := width_in_writer C i
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, stop, p0, Nat.add_sub_cancel]
  · rw [h1, stop, b3, p0, p1]
  · rw [stop]
    omega

theorem pins0_at_b3 (C : Config) (es : ℕ → ℕ) (i q : ℕ) :
    pins0 C es i q = progression (b3 C es i q - 3 * keptWidth C + 2) (keptWidth C) ∧
      3 * keptWidth C ≤ b3 C es i q := by
  obtain ⟨p0, _⟩ := both_lengths C es i q
  have h0 := pub_out (dd C i) (aa C i) C.Q (2 ^ C.Bbits) C.K₁ C.K₂ (b2 C es i q)
    (zPin C es i) (oPin C es i) (oPin C es i) (zPin C es i) (numPins C es i q) (fldPins C es i q) (kept_specs C i).1
  change pins0 C es i q = progression (b2 C es i q + (pub1 C es i q).code.length - 3 * keptWidth C + 2) (keptWidth C) at h0
  have win := width_in_writer C i
  refine ⟨?_, ?_⟩
  · rw [h0, b3]
  · unfold b3; rw [p0]; omega

end LinearQuerySynthesis.RandomSubcubic.KeptTwin
