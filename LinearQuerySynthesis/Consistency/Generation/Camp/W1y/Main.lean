import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Fit

set_option autoImplicit false

/-!
**`decTabW_r`** (stronger): for every `r` (the tables `bn, ca, cm` of `envWRb n p r` do not depend on `r`),
one program family `decTabP g b` (independent of `a`) writes them with the explicit constant
`K = 8 · 117² · 10^13`. **`decTabW`**: the target `DecTabW`, the case `r = RS.rCh n p`.

The program: the numbers (`prmP`: `fieldDeg n`, the modulus `findIrr` by trial division, `J n` by
`schedP`, `sB n`, `L n p`, `S6, S7, S8`, the lengths and exponent bounds), then the table writer `wrLoop` three
times; each entry is one power in `𝔽_{2^m}` (right-to-left squaring with carry-less products and schoolbook
reduction on bit loops, `gpowP`), for `cm` one more product (`mulGP`), and one bit. The time is
`Tot n p · uC Z` at the width `Z = Zi + 8 v + 50`, which bounds every name and value (`VB_lt`), and
`Tot · uC Z ≤ K · BdG · cB Zi` (`time_fit`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined

theorem width_facts (b a Zi n p : ℕ) (hb : b + a < 2 ^ Zi) :
    b + 128 < 2 ^ (Zi + 8 * vA2 n p + 50) ∧ a < 2 ^ (Zi + 8 * vA2 n p + 50) ∧
      4 * n + 20 ≤ Zi + 8 * vA2 n p + 50 ∧ VB n p < 2 ^ (Zi + 8 * vA2 n p + 50) := by
  have h1 : 2 ^ Zi * 2 ^ 50 ≤ 2 ^ (Zi + 8 * vA2 n p + 50) := by
    rw [← pow_add]; exact two_pow_le (by omega)
  have h2 : 1 ≤ 2 ^ Zi := Nat.one_le_two_pow
  have h3 := n_le_vA2 n p
  have h4 := VB_lt n p
  have h5 : 2 ^ (8 * vA2 n p + 41) ≤ 2 ^ (Zi + 8 * vA2 n p + 50) := two_pow_le (by omega)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega⟩

/-- **`DecTabW` for every `r`, with an explicit constant** (stronger than the target form). -/
theorem decTabW_r : ∀ g, 4 ≤ g → ∃ (P : ℕ → ℕ → Prog), ∀ b a Zi, 8 ≤ b → g + 2 + 2 * 98 ≤ a → b + a < 2 ^ Zi →
    ∀ n p r : ℕ,
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ t, 6 ≤ t → t ≤ 8 → ∀ i, s.arr (g + 2 + 2 * t) i = 0)
        (P b a)
        (fun s s' => (∀ t, 6 ≤ t → t ≤ 8 → ∀ i,
            s'.arr (g + 2 + 2 * t) i = (WRowT.envWRb n p r).tz t i) ∧
          (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, A ≠ g + 14 → A ≠ g + 16 → A ≠ g + 18 → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (8 * 117 ^ 2 * 10 ^ 13 * BdG n p * cB Zi) := by
  intro g hg
  refine ⟨fun b _ => decTabP g b, fun b a Zi hb ha hZi n p r s ⟨h0, h1, hz⟩ => ?_⟩
  obtain ⟨w1, w2, w3, w4⟩ := width_facts b a Zi n p hZi
  obtain ⟨t1, t2, t3, t4, tc⟩ := decTab_main r s hg hb ha w1 w2 w3 w4 h0 h1 hz
  exact ⟨⟨t1, t2, t3, t4⟩, tc.trans (time_fit n p Zi)⟩

/--  **`DecTabW`**. -/
theorem decTabW : DecTabW := by
  intro g hg
  obtain ⟨P, hP⟩ := decTabW_r g hg
  exact ⟨P, 8 * 117 ^ 2 * 10 ^ 13, fun b a Zi hb ha hZi n p => hP b a Zi hb ha hZi n p (RS.rCh n p)⟩

end W1y

end IBC

end LinearQuerySynthesis

