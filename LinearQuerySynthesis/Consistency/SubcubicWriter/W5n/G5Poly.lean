import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5
import LinearQuerySynthesis.Consistency.SubcubicSchedule

set_option autoImplicit false

/-! Supporting definitions and lemmas (`final_J`, `steps_le`, `wires_le`, `seedBits_le`, `maxSteps_polyN`, `codesC_poly`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SubcubicFile

open IBC IBC.LP SampleTwin RecursiveSchedule

theorem final_J (C₀ n p : ℕ) : (final C₀ n p).J = PublicDepth.levels n := rfl

theorem steps_le (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) :
    ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤ ScheduledBank.maxSteps C₀ n :=
  (ScheduledBank.stage_bounds (config n p) C₀ n i (by rw [← final_J C₀ n p]; exact hi)).2.1

theorem wires_le (C₀ n p i : ℕ) (hi : i < (final C₀ n p).J) : GateBank.wires (final C₀ n p) i ≤ n := by
  have h := dim_le (C₀ := C₀) (p := p) (show i + 1 ≤ (final C₀ n p).J by omega)
  unfold GateBank.wires
  by_cases h0 : OracleRecords.dim (final C₀ n p) (i + 1) = 0
  · rw [h0]; simp
  · have := (Nat.log2_lt h0).2 (show OracleRecords.dim (final C₀ n p) (i + 1) < 2 ^ (n + 1) by
      rw [pow_succ]; omega)
    omega

theorem seedBits_le (C₀ n : ℕ) :
    ScheduledBank.seedBits C₀ n ≤ 11 * (n + 1) * ScheduledBank.maxSteps C₀ n + 2 := by
  unfold ScheduledBank.seedBits ScheduledBank.wordBits ScheduledBank.symbolBits
  have : Nat.clog 2 (11 * (n + 1)) ≤ 11 * (n + 1) :=
    Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_two_pow_self))
  have := Nat.mul_le_mul_right (ScheduledBank.maxSteps C₀ n) this
  omega

theorem maxSteps_polyN (C₀ : ℕ) : PolyN (fun n _ _ => ScheduledBank.maxSteps C₀ n) :=
  ⟨C₀ * (4 ^ 12 * 27), 15, fun n p r => by
    unfold ScheduledBank.maxSteps
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)⟩

/-- **The sampling budget** (Appendix J.3, “Full cost and coherent execution”, the cost of generating the
sampled lists): on legal tapes the decoder's work is polynomial in `n, p, r` and its width polynomial
in `n`, with constants depending on the walk constant `C₀` only. -/
theorem codesC_poly (C₀ : ℕ) : ∃ K c : ℕ, ∀ (n p r : ℕ) (tape : Pipeline.SeedPrefix),
    RecursiveSchedule.Legal (List.range (2 ^ ScheduledBank.seedBits C₀ n))
      (RecursiveTape.candidates C₀ n p r) tape →
    codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ K * (1 + n + p + r) ^ c ∧
      codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
        (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤ K * (1 + n) ^ c := by
  have hS := maxSteps_polyN C₀
  have hsb : PolyN (fun n _ _ => 11 * (n + 1) * ScheduledBank.maxSteps C₀ n + 2) :=
    (((PolyN.const 11).mul (PolyN.var_n.add (PolyN.const 1))).mul hS).add (PolyN.const 2)
  have hK : PolyN (fun n p _ => (final C₀ n p).K₁ + (final C₀ n p).K₂) :=
    (fields_polyN C₀).2.2.1.add (words_polyN C₀).2.1
  have hW : PolyN (fun n p r => 64 * ((11 * (n + 1) * ScheduledBank.maxSteps C₀ n + 2) + 1 +
      (final C₀ n p).J * ((RecursiveTape.candidates C₀ n p r + 1) *
        (ScheduledBank.maxSteps C₀ n + ((final C₀ n p).K₁ + (final C₀ n p).K₂) + 2)))) :=
    (PolyN.const 64).mul ((hsb.add (PolyN.const 1)).add ((levels_polyN C₀).mul
      (((candidates_polyN C₀).add (PolyN.const 1)).mul ((hS.add hK).add (PolyN.const 2)))))
  have hBp : PolyN (fun n _ _ => (11 * (n + 1) * ScheduledBank.maxSteps C₀ n + 2) + 8 +
      (ScheduledBank.maxSteps C₀ n + 1) * (16 * n + 16)) :=
    (hsb.add (PolyN.const 8)).add ((hS.add (PolyN.const 1)).mul
      ((PolyN.const 16).mul PolyN.var_n |>.add (PolyN.const 16)))
  obtain ⟨K1, c1, h1⟩ := hW
  obtain ⟨K2, c2, h2⟩ := hBp
  refine ⟨K1 + K2, c1 + c2, fun n p r tape hL => ⟨?_, ?_⟩⟩
  · have hR : tapeR tape ≤ RecursiveTape.candidates C₀ n p r := by
      cases tape with
      | nil => simp [tapeR]
      | cons x xs => rw [tapeR, List.headD_cons, (hL x (by simp)).1]
    have hcw : codesW (final C₀ n p).J ((final C₀ n p).K₁ + (final C₀ n p).K₂) (ScheduledBank.seedBits C₀ n)
        (tapeR tape) (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤
        64 * ((11 * (n + 1) * ScheduledBank.maxSteps C₀ n + 2) + 1 +
          (final C₀ n p).J * ((RecursiveTape.candidates C₀ n p r + 1) *
            (ScheduledBank.maxSteps C₀ n + ((final C₀ n p).K₁ + (final C₀ n p).K₂) + 2))) := by
      unfold codesW
      have hs := seedBits_le C₀ n
      have hsum : ∑ i ∈ Finset.range (final C₀ n p).J, (tapeR tape + 1) *
            (ScheduledBank.steps (scheduled C₀ n p) C₀ i + ((final C₀ n p).K₁ + (final C₀ n p).K₂) + 2) ≤
          ∑ i ∈ Finset.range (final C₀ n p).J, (RecursiveTape.candidates C₀ n p r + 1) *
            (ScheduledBank.maxSteps C₀ n + ((final C₀ n p).K₁ + (final C₀ n p).K₂) + 2) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        exact Nat.mul_le_mul (by omega) (by have := steps_le C₀ n p i hi; omega)
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
      omega
    have := h1 n p r
    have hp : (1 + n + p + r) ^ c1 ≤ (1 + n + p + r) ^ (c1 + c2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc _ ≤ _ := hcw
      _ ≤ K1 * (1 + n + p + r) ^ c1 := this
      _ ≤ (K1 + K2) * (1 + n + p + r) ^ (c1 + c2) := Nat.mul_le_mul (by omega) hp
  · have hcb : codesB (final C₀ n p).J (ScheduledBank.seedBits C₀ n) (GateBank.wires (final C₀ n p))
        (ScheduledBank.steps (scheduled C₀ n p) C₀) ≤
        (11 * (n + 1) * ScheduledBank.maxSteps C₀ n + 2) + 8 +
          (ScheduledBank.maxSteps C₀ n + 1) * (16 * n + 16) := by
      unfold codesB
      have hs := seedBits_le C₀ n
      have hsup : ((Finset.range (final C₀ n p).J).sup fun i =>
          (ScheduledBank.steps (scheduled C₀ n p) C₀ i + 1) * (16 * GateBank.wires (final C₀ n p) i + 16).size) ≤
          (ScheduledBank.maxSteps C₀ n + 1) * (16 * n + 16) := by
        apply Finset.sup_le
        intro i hi
        rw [Finset.mem_range] at hi
        have hw := wires_le C₀ n p i hi
        have hz : (16 * GateBank.wires (final C₀ n p) i + 16).size ≤ 16 * n + 16 := by
          rw [Nat.size_le]
          calc 16 * GateBank.wires (final C₀ n p) i + 16 ≤ 16 * n + 16 := by omega
            _ < 2 ^ (16 * n + 16) := Nat.lt_two_pow_self
        exact Nat.mul_le_mul (by have := steps_le C₀ n p i hi; omega) hz
      omega
    have := h2 n 0 0
    simp only [Nat.add_zero] at this
    have hp : (1 + n) ^ c2 ≤ (1 + n) ^ (c1 + c2) := Nat.pow_le_pow_right (by omega) (by omega)
    calc _ ≤ _ := hcb
      _ ≤ K2 * (1 + n) ^ c2 := this
      _ ≤ (K1 + K2) * (1 + n) ^ (c1 + c2) := Nat.mul_le_mul (by omega) hp

end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis

