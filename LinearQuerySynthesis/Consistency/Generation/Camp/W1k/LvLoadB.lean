import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.LvLoad

set_option autoImplicit false

/-! Statement only; no proof in this file. -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- **The level loader.** From `n, p` in registers `0, 1`, level `i < J` in register `b`, and the
seven blocks from `g` (each `2 + 2T` arrays) zero or holding level `i + 1`, it writes level `i`'s seven
environments into the blocks and its eight offsets into registers `b + 1, …, b + 8`; it keeps the registers
below `b`, the arrays below `a` outside the blocks, and the tape; time `K · Bd n p · cB Zi` per level when
`b + a < 2^Zi`. -/
def EnvGenLvB (Bd : ℕ → ℕ → ℕ) (g T : ℕ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K : ℕ), ∀ b a Zi, 16 ≤ b → g + 7 * (2 + 2 * T) ≤ a → 4 ≤ g → 1 ≤ T →
    b + a < 2 ^ Zi →
    ∀ (n p i : ℕ), i < Prm.J n →
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ s.reg b = i ∧
          ((∀ A, g ≤ A → A < g + 7 * (2 + 2 * T) → ∀ j, s.arr A j = 0) ∨
            (i + 1 < Prm.J n ∧ ∀ κ < 7, EnvAt s (g + κ * (2 + 2 * T)) T (lvEnv n p (i + 1) κ))))
        (P b a)
        (fun s s' => (∀ κ < 7, EnvAt s' (g + κ * (2 + 2 * T)) T (lvEnv n p i κ)) ∧
          (∀ j < 8, s'.reg (b + 1 + j) = (lvNum n p i j : ℤ)) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, (A < g ∨ g + 7 * (2 + 2 * T) ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (K * Bd n p * cB Zi)

end W1k

end IBC

end LinearQuerySynthesis
