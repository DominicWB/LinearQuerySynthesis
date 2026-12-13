import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.LvLoadB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvRb
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.ColB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.WT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.PermQ
import LinearQuerySynthesis.Consistency.Generation.Camp.W1d.FirstW

set_option autoImplicit false

/-!
Every generator is stated as an instance of `EnvGenZAB` (`EnvStmtB.lean`, using Newton square-root tables)
at the explicit budget `BdG`, which fits Theorem A.1: `(J + 1) · BdG ≤ C · SA2 · vA2²` (`BdG_fit`, stated).
`BdG` is a generous closed term, with `b = n + p + 1`, `N = 2^n`, `v = vA2 n p`:

 `BdG = N² (n+1)^12 b² v² + N (n+1)^12 b² v^6 + (n+1)³ b³ v²`.

The first term covers the `N²`-length work (the top-matrix words of `envAdW`, the decoder tables `ca`, `cm`
of `envWRb`, the modulus search), the second the `N b`-length work (the decoder table `bn`, the coefficient
tables of the levels), the third the numbers and the `b`-length tables (the root tables at precision `≈ 2p`,
by the Newton square root). A generator proved at a smaller budget gives these by `EnvGenZAB.monoC`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1jB

open Exec Gen SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin

/-! ### The budget and its fit -/

/-- **The generator budget**: `N² (n+1)^12 b² v² + N (n+1)^12 b² v^6 + (n+1)³ b³ v²`. -/
def BdG (n p : ℕ) : ℕ :=
  (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 +
    2 ^ n * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 6 +
    (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2

/-- **The fit of D12** (stated): `J + 1` loads at `BdG` fit the `A2` time `C · SA2 · vA2²`. -/
def BdG_fit : Prop := ∃ C : ℕ, ∀ n p : ℕ, (Prm.J n + 1) * BdG n p ≤ C * (SA2 n p * vA2 n p ^ 2)

/-- A generator within a budget is one within every budget above a constant multiple of it. -/
theorem EnvGenZAB.monoC {Bd Bd' : ℕ → ℕ → ℕ} {E : (n p : ℕ) → UM n p → Env} {g T : ℕ} (C : ℕ)
    (hB : ∀ n p, Bd n p ≤ C * Bd' n p) (h : EnvGenZAB Bd E g T) : EnvGenZAB Bd' E g T := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨P, K * C, fun b a Zi hb ha hg hZ n p Uin hA s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hP b a Zi hb ha hg hZ n p Uin hA s hs
  refine ⟨h1, h2.trans ?_⟩
  calc K * Bd n p * cB Zi ≤ K * (C * Bd' n p) * cB Zi :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB n p))
    _ = K * C * Bd' n p * cB Zi := by ring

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

/-! ### The decoder tables of the row stage -/

/-- **The decoder tables of `envWRb`** (integer tables `6, 7, 8`: `bn`, `ca`, `cm`, cut): from `n, p` in
registers `0, 1` and their arrays `g + 14, g + 16, g + 18` zero, it writes them; registers below `b`, the
arrays below `a` other than those three, and the tape kept; time `K · BdG · cB Zi`. -/
def DecTabW : Prop :=
  ∀ g, 4 ≤ g → ∃ (P : ℕ → ℕ → Prog) (K : ℕ), ∀ b a Zi, 8 ≤ b → g + 2 + 2 * 98 ≤ a → b + a < 2 ^ Zi →
    ∀ n p : ℕ,
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ t, 6 ≤ t → t ≤ 8 → ∀ i, s.arr (g + 2 + 2 * t) i = 0)
        (P b a)
        (fun s s' => (∀ t, 6 ≤ t → t ≤ 8 → ∀ i,
            s'.arr (g + 2 + 2 * t) i = (WRowT.envWRb n p (RS.rCh n p)).tz t i) ∧
          (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, A ≠ g + 14 → A ≠ g + 16 → A ≠ g + 18 → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (K * BdG n p * cB Zi)

/-! ### The stage environments -/

/-- **`envDecW`** (first stage, decoder). -/
def GenDecW : Prop :=
  ∀ T, 1 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => FirstWT.envDecW n p (RS.rCh n p)) g T

/-- **`envAdW`** (first stage, inputs of the chain, with the top-matrix words). -/
def GenAdW : Prop :=
  ∀ T, 2 ≤ T → ∀ g, 4 ≤ g →
    EnvGenZAB BdG (fun n p Uin => FirstWT.envAdW n p (RS.rCh n p) (FirstWT.mwW n p Uin)) g T

/-- **`envQ`**. -/
def GenQ : Prop := ∀ T, 2 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => PermQT.envQ n p) g T

/-- **`envSrcQ`**. -/
def GenSrcQ : Prop :=
  ∀ T, 3 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => PermQT.envSrcQ n p (RS.rCh n p)) g T

/-- **`envCb`** (column stage, cut). -/
def GenCb : Prop :=
  ∀ T, 290 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => WCT.envCb n p (RS.rCh n p)) g T

/-- **`envWTb`** (terminal stage, cut). -/
def GenWTb : Prop :=
  ∀ T, 6 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => WTermT.envWTb n p (RS.rCh n p)) g T

/-- **`envWRb`** (row stage, cut). -/
def GenWRb : Prop :=
  ∀ T, 98 ≤ T → ∀ g, 4 ≤ g → EnvGenZAB BdG (fun n p _ => WRowT.envWRb n p (RS.rCh n p)) g T

/--  **The level loader** (`EnvGenLvB`) at `BdG` per level, at every `T ≥ 1`. -/
def GenLv : Prop := ∀ T, 1 ≤ T → ∀ g, 4 ≤ g → W1k.EnvGenLvB BdG g T

/--  **The first-stage numbers** of `CoreInB.nums` at `BdG`, at every `T`. -/
def NumsFirst : Prop :=
  ∀ T, NumsInB BdG 5 (fun n p _ j => [PrmB.Wh n p, WireP.nIn n p (RS.rCh n p), Prm.J n,
    WireP.oA n p (RS.rCh n p), Aw n p].getD j 0) T

end W1jB

end IBC

end LinearQuerySynthesis

