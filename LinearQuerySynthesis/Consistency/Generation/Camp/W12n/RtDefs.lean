-- Root-table specification definitions (`nwStep`, `nwStart`, `NewtonCount`, `NewtonStart`,
-- `IsqrtSub`, `RootTabW`) consumed by the Newton square-root and root-table writer proofs
-- in namespace `W12nR`.
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB
import LinearQuerySynthesis.Gen.Asm

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace W12nR

open Exec Gen SLC

/-! ### The Newton integer square root -/

/-- One Newton step for `⌊√N⌋`, kept monotone: `x ↦ min x ⌊(x + ⌊N/x⌋)/2⌋`. -/
def nwStep (N x : ℕ) : ℕ := min x ((x + N / x) / 2)

/-- The start `2^⌈size N / 2⌉`. -/
def nwStart (N : ℕ) : ℕ := 2 ^ ((Nat.size N + 1) / 2)

/-- **Newton's iteration count**: from any `x` with `⌊√N⌋ ≤ x` (`N < (x+1)²`) and `x ≤ 2√N` (`x² ≤ 4N`),
`⌊log₂ (size N)⌋ + 3` steps or more reach `⌊√N⌋`. -/
def NewtonCount : Prop :=
  ∀ N x k : ℕ, N < (x + 1) * (x + 1) → x * x ≤ 4 * N → Nat.log 2 (Nat.size N) + 3 ≤ k →
    (nwStep N)^[k] x = Nat.sqrt N

/-- **Newton from `2^⌈size N / 2⌉`**: `⌊log₂ (size N)⌋ + 3` steps or more reach `⌊√N⌋`. -/
def NewtonStart : Prop :=
  ∀ N k : ℕ, Nat.log 2 (Nat.size N) + 3 ≤ k → (nwStep N)^[k] (nwStart N) = Nat.sqrt N

/-- **The integer square root subroutine**: `N`, a start `x` and a step count `k` in registers `c, c+1, c+2`;
`⌊√N⌋` into register `c + 3`; registers outside `c … c + 7`, the arrays and the tape kept. -/
def IsqrtSub : Prop :=
  ∃ (P : ℕ → Prog) (K : ℕ), ∀ c Zi : ℕ, c + 8 < 2 ^ Zi →
    ∀ N x k : ℕ, N < (x + 1) * (x + 1) → x * x ≤ 4 * N → Nat.log 2 (Nat.size N) + 3 ≤ k →
      Triple (fun s => s.reg c = N ∧ s.reg (c + 1) = x ∧ s.reg (c + 2) = k) (P c)
        (fun s s' => s'.reg (c + 3) = (Nat.sqrt N : ℤ) ∧ (∀ j, (j < c ∨ c + 8 ≤ j) → s'.reg j = s.reg j) ∧
          s'.arr = s.arr ∧ s'.out = s.out)
        (K * ((k + 1) * (Nat.size N + Nat.size k + 1) ^ 2) * cB Zi)

/-! ### The shared root tables -/

/-- **The root-table writer**: from the precision `pr` and the angle count `bb` in registers `c, c+1` and the
arrays `A₁ ≠ A₂` zero, it writes `AsmT.rreL pr bb` into `A₁` and `AsmT.rimL pr bb` into `A₂` (one half-angle
step per entry, Newton square root); registers outside `c … c + 15`, the other arrays and the tape kept. -/
def RootTabW : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → Prog) (K : ℕ), ∀ c A₁ A₂ Zi : ℕ, A₁ ≠ A₂ → c + 16 + A₁ + A₂ < 2 ^ Zi →
    ∀ pr bb : ℕ,
      Triple (fun s => s.reg c = pr ∧ s.reg (c + 1) = bb ∧ (∀ i, s.arr A₁ i = 0) ∧ ∀ i, s.arr A₂ i = 0)
        (P c A₁ A₂)
        (fun s s' => (∀ i, s'.arr A₁ i = (AsmT.rreL pr bb).getD i 0) ∧
          (∀ i, s'.arr A₂ i = (AsmT.rimL pr bb).getD i 0) ∧
          (∀ j, (j < c ∨ c + 16 ≤ j) → s'.reg j = s.reg j) ∧ (∀ A, A ≠ A₁ → A ≠ A₂ → s'.arr A = s.arr A) ∧
          s'.out = s.out)
        (K * ((bb + pr + 1) ^ 3 * (Nat.log 2 (bb + pr + 1) + 1)) * cB Zi)


end W12nR

end IBC

end LinearQuerySynthesis
