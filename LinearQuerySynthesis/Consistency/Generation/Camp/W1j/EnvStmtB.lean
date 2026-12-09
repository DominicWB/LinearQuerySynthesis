import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces

set_option autoImplicit false

/-!
* `EnvOKA E T`: `EnvB` with `2^{c(n+p+1)}`, `TabOK`, tables from `T` zero, under the operator-norm promise `AddrP.AdmW n p Uin`;
* **`EnvGenZB Bd E g T`**: one program family `P b a` writes `E n p Uin` into the arrays `g … g + 1 + 2T`
 from `n, p` in registers `0, 1`, the input cells in array `0` and those arrays zero; it keeps the registers
 below `b`, the arrays below `a` outside the block and the output tape (`s'.out = s.out`: generators run
 inside the program that writes the tape); time `K · Bd n p · cB Zi` when `b + a < 2^Zi`;
* **`EnvGenZAB Bd E g T`**: the same under the operator-norm promise `AddrP.AdmW n p Uin` (`PromiseAddrLeafW.lean:693-699`); `EnvGenZB.toA`;
* **`NumsInB Bd m f T`**, **`SrcInGB Bd src nIn₂ T`**: template-evaluated numbers and source maps backed by `EnvGenZAB Bd`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1jB

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- Environment bounds predicate `EnvOKA` under the operator-norm promise `AddrP.AdmW`. -/
def EnvOKA (E : (n p : ℕ) → UM n p → Env) (T : ℕ) : Prop :=
  ∃ c : ℕ, ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
    EnvB (E n p Uin) (2 ^ (c * (n + p + 1))) ∧ (E n p Uin).TabOK ∧
    ∀ t, T ≤ t → ∀ i, (E n p Uin).tz t i = 0 ∧ (E n p Uin).tn t i = 0

/-- **The environment generator**: index width `Zi` with `b + a < 2^Zi`, time `K · Bd n p · cB Zi`. -/
def EnvGenZB (Bd : ℕ → ℕ → ℕ) (E : (n p : ℕ) → UM n p → Env) (g T : ℕ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K : ℕ), ∀ b a Zi, 8 ≤ b → g + 2 + 2 * T ≤ a → 4 ≤ g → b + a < 2 ^ Zi →
    ∀ (n p : ℕ) (Uin : UM n p),
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr 0 i = (matCells Uin).getD i 0) ∧
          ∀ A, g ≤ A → A < g + 2 + 2 * T → ∀ i, s.arr A i = 0) (P b a)
        (fun s s' => EnvAt s' g T (E n p Uin) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, (A < g ∨ g + 2 + 2 * T ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (K * Bd n p * cB Zi)

/-- **The environment generator under the operator-norm input promise `AddrP.AdmW`.** -/
def EnvGenZAB (Bd : ℕ → ℕ → ℕ) (E : (n p : ℕ) → UM n p → Env) (g T : ℕ) : Prop :=
  ∃ (P : ℕ → ℕ → Prog) (K : ℕ), ∀ b a Zi, 8 ≤ b → g + 2 + 2 * T ≤ a → 4 ≤ g → b + a < 2 ^ Zi →
    ∀ (n p : ℕ) (Uin : UM n p), AddrP.AdmW n p Uin →
      Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ (∀ i, s.arr 0 i = (matCells Uin).getD i 0) ∧
          ∀ A, g ≤ A → A < g + 2 + 2 * T → ∀ i, s.arr A i = 0) (P b a)
        (fun s s' => EnvAt s' g T (E n p Uin) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
          (∀ A < a, (A < g ∨ g + 2 + 2 * T ≤ A) → s'.arr A = s.arr A) ∧ s'.out = s.out)
        (K * Bd n p * cB Zi)

/-- An unconditional generator is one at the input promise. -/
theorem EnvGenZB.toA {Bd : ℕ → ℕ → ℕ} {E : (n p : ℕ) → UM n p → Env} {g T : ℕ} (h : EnvGenZB Bd E g T) :
    EnvGenZAB Bd E g T := by
  obtain ⟨P, K, hP⟩ := h
  exact ⟨P, K, fun b a Zi hb ha hg hZ n p Uin _ => hP b a Zi hb ha hg hZ n p Uin⟩

/-- A generator within a budget is one within every larger budget. -/
theorem EnvGenZAB.mono {Bd Bd' : ℕ → ℕ → ℕ} {E : (n p : ℕ) → UM n p → Env} {g T : ℕ}
    (hB : ∀ n p, Bd n p ≤ Bd' n p) (h : EnvGenZAB Bd E g T) : EnvGenZAB Bd' E g T := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨P, K, fun b a Zi hb ha hg hZ n p Uin hA s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hP b a Zi hb ha hg hZ n p Uin hA s hs
  exact ⟨h1, h2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hB n p)))⟩

/-- **Numbers from templates** (`NumsInB`, backed by `EnvGenZAB Bd` and `EnvOKA E T`). -/
def NumsInB (Bd : ℕ → ℕ → ℕ) (m : ℕ) (f : (n p : ℕ) → UM n p → ℕ → ℕ) (T : ℕ) : Prop :=
  ∃ (t : ℕ → NE) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → ∀ j < m, (t j).eval (E n p Uin) [] = f n p Uin j) ∧
    (∀ g, 4 ≤ g → EnvGenZAB Bd E g T) ∧ EnvOKA E T

/-- **A source map from a template** (`SrcInGB`, backed by `EnvGenZAB Bd` and `EnvOKA E T`). -/
def SrcInGB (Bd : ℕ → ℕ → ℕ) (src : (n p : ℕ) → UM n p → ℕ → ℕ) (nIn₂ : (n p : ℕ) → UM n p → ℕ)
    (T : ℕ) : Prop :=
  ∃ (t : NE) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → ∀ q < nIn₂ n p Uin, t.eval (E n p Uin) [q] = src n p Uin q) ∧
    (∀ g, 4 ≤ g → EnvGenZAB Bd E g T) ∧ EnvOKA E T

end W1jB

end IBC

end LinearQuerySynthesis

