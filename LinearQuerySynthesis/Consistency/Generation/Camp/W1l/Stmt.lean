import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

set_option autoImplicit false

/-! # The interface statements of the template compiler -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

/-! ## The statement proved (strong form) -/

/--
 **F1b, the form proved here**: one uniform constant; against `F1bStmtSz`: the frame hypothesis
`b + a < 2^Z` strengthened to `b + a + 8 (szXP q + 1) < 2^Z` (room for the scratch registers and the
dependency frames, all fixed by the template), the added hypothesis `t + |q.eval E []| < 2^Z` (the variable
indices written into array `2`), the traffic without the `size (szXP q)` term, and the postcondition
extended by the registers `b + 1, …, b + 4, b + 7` (kept).
-/
def F1bStmtZ : Prop :=
  ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T : ℕ) (q : RT.XP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Z v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → W < Z → b + a + 8 * (szXP q + 1) < 2 ^ Z → sh < 2 ^ Z → RT.XP.Lt E Z [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Z →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
        (nv + (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Z →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Z s v kr B tab e ∧ EnvAt s g T E ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 4) = 2 ^ W ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 4) = 2 ^ W ∧
            s'.reg (b + 7) = sh)
          (fun _ => K * (szXP q * (RT.XP.ob E [] q + 1) +
            (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
            ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Z))

/--
**F1b in the target shape**: `F1bStmtT` with
its frame hypothesis `b + a < 2^Z` unchanged, the one added hypothesis `t + |q.eval E []| < 2^Z`, and the postcondition extended by the registers
`b + 1, …, b + 4, b + 7` (kept). Derived from `F1bStmtZ` by widening `Z` by a constant of the template.
-/
def F1bStmtT' : Prop :=
  ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog), ∀ q : RT.XP, ∃ K : ℕ,
    ∀ (g T : ℕ) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Z v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → W < Z → b + a < 2 ^ Z → sh < 2 ^ Z → RT.XP.Lt E Z [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Z →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
        (nv + (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Z →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Z s v kr B tab e ∧ EnvAt s g T E ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 4) = 2 ^ W ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 4) = 2 ^ W ∧
            s'.reg (b + 7) = sh)
          (fun _ => K * (RT.XP.ob E [] q + (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
            ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Z))

end F1bW1l

end IBC

end LinearQuerySynthesis
