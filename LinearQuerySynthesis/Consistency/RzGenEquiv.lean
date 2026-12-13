import LinearQuerySynthesis.Elem.RzGen

/-!
# Appendix E.5: the costed rotation-synthesis interface `RzGen` follows from `RzSynth`

* `Elem.rzGen_of_rzSynth`: `RzSynth → Nonempty RzGen` (with zero cost annotation). The bare
  `Elem.RzGen.cost_le` field therefore carries no machine-time executability constraint.
  For a machine-level polynomial-time rotation-synthesis hypothesis in the `IBC` model on supplied
  fixed-point matrix approximations, see `Cited.VMW_Theorem_4_3_IBC` and `Cited.VMW_PolyTimeGen`
  in `Consistency/VMWPolyTimeGen.lean` (where converting a dyadic angle `(m, k)` to `round2(R_z(m/2^k))`
  occurs outside the charged `IBC` run).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.Elem

open Matrix Exec Gen

/-- Auxiliary specification `rzGen_of_rzSynth`. -/
theorem rzGen_of_rzSynth (h : RzSynth) : Nonempty RzGen := by
  obtain ⟨c, e, hc⟩ := h
  have hη : ∀ t : ℕ, (0 : ℝ) < (1 / 2 : ℝ) ^ t ∧ (1 / 2 : ℝ) ^ t ≤ 1 := fun t =>
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  choose V γ hV1 hV2 using fun (m : ℤ) (k t : ℕ) =>
    hc ((m : ℝ) / 2 ^ k) ((1 / 2 : ℝ) ^ t) (hη t).1 (hη t).2
  refine ⟨⟨fun m k t => ⟨V m k t, 0⟩, ⌈c⌉₊, e, fun m k t => ⟨γ m k t, hV2 m k t⟩,
    fun m k t => ?_, fun m k t => Nat.zero_le _⟩⟩
  have h1 := hV1 m k t
  have hlog : Real.logb 2 (1 / (1 / 2 : ℝ) ^ t) = t := by
    rw [one_div, ← inv_pow, one_div, inv_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one]
  rw [hlog] at h1
  have h2 : (c : ℝ) * ((t : ℝ) + 1) ^ e ≤ (⌈c⌉₊ : ℝ) * ((t : ℝ) + 1) ^ e :=
    mul_le_mul_of_nonneg_right (Nat.le_ceil c) (by positivity)
  have h3 : ((V m k t).length : ℝ) ≤ ((⌈c⌉₊ * (t + 1) ^ e : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast h3

end LinearQuerySynthesis.Elem
