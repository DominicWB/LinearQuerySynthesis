import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.MatW

set_option autoImplicit false

/-!
**`matLoop_spec`**: the `2N²` words, word `k` from cell `srcW N² k` of array `0`, into array `g + 4`
(`wrLoop_spec`), keeping the tape, every other array and every register outside the five scratch
registers; time `(3 Zw + 4) + 2N² (3 cB Zw + cE + 10 Zw + 2 Dm + 8)` with the per-word time `cE` of
`matBody_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gb

open Exec Gen W1jB

/-- The time of one word. -/
def cMw (Zr Dq Dm : ℕ) : ℕ := 4 * (3 * (Zr + Dq + 1) + cB Dq) + 2 * Zr + 2 * Dq + 2 * Dm + 3

theorem matLoop_spec (g b Zr Zw Dq Dm NN : ℕ) (hg : 4 ≤ g) (hb : b + 64 ≤ 2 ^ Zr) (hZw : Zr ≤ Zw)
    (hgZ : g + 4 < 2 ^ Zw) (hNZ : 2 * NN < 2 ^ Zw) (hNN : 4 * NN < 2 ^ Dq) (hNN1 : 1 ≤ NN)
    (s0 : St) (h6 : s0.reg (b + 6) = NN) (h35 : s0.reg (b + 35) = (2 * NN - 1 : ℕ))
    (h36 : s0.reg (b + 36) = (2 * NN : ℕ)) (hm : ∀ c, (s0.arr 0 c).natAbs < 2 ^ Dm)
    (h0 : ∀ i, s0.arr (g + 4) i = 0) :
    matJ g b s0 ((matLoop g b).run s0).val ∧
    (∀ i, ((matLoop g b).run s0).val.arr (g + 4) i = if i < 2 * NN then s0.arr 0 (srcW NN i) else 0) ∧
    ((matLoop g b).run s0).cost ≤ (3 * Zw + 4) + 2 * NN * (3 * cB Zw + cMw Zr Dq Dm + 10 * Zw + 2 * Dm + 8) := by
  have hZ : 2 ^ Zr ≤ 2 ^ Zw := Nat.pow_le_pow_right (by norm_num) hZw
  have hZ1 : 1 ≤ Zw := by
    rcases Nat.eq_zero_or_pos Zw with h | h
    · subst h; simp at hgZ
    · exact h
  have hJa : ∀ s i x, matJ g b s0 s → matJ g b s0 (s.setArr (g + 4) i x) := by
    intro s i x ⟨hr, ha, ho⟩
    exact ⟨hr, fun A hA => by
      show Function.update s.arr (g + 4) _ A = _; rw [Function.update_of_ne hA]; exact ha A hA, ho⟩
  have hJr : ∀ s x, matJ g b s0 s → matJ g b s0 (s.setReg (b + 30) x) := by
    intro s x ⟨hr, ha, ho⟩
    exact ⟨fun r h1 h2 h3 h4 h5 => by
      show Function.update s.reg (b + 30) x r = _; rw [Function.update_of_ne h1]; exact hr r h1 h2 h3 h4 h5, ha, ho⟩
  have h := wrLoop_spec (g + 4) (b + 30) (b + 31) (b + 36) (matBody b) (2 * NN) Zw Dm (cMw Zr Dq Dm)
    (fun k => s0.arr 0 (srcW NN k)) (matJ g b s0) (by omega) hgZ (by omega) (by omega) (by omega) hNZ hZ1
    (fun k _ => hm _) hJa hJr (fun k hk => matBody_spec g b Zr Dq Dm NN hg hb hNN s0 h6 h35 hNN1 hm k hk) s0
    ⟨⟨fun _ _ _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩, h36, h0⟩
  exact ⟨h.1.1, h.1.2, h.2⟩

end W1gb

end IBC

end LinearQuerySynthesis

