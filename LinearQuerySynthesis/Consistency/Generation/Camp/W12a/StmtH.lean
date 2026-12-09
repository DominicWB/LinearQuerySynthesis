import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements

set_option autoImplicit false

/-!
# The size-hint forms of the constant twin, the instruction layer and the template compiler

* register `4` holds `Zl`, the narrow scale (in `F1bVH`: the index width `Zs` itself);
* register `5` holds `Zh` with `|c| < 2^Zh` (in `F1bVH`: the wide width `Zb` itself).

Why two: with one hint `Zh = Zb`, a narrow constant (`|c| < 2^Zs`) would also be charged `(Zb + 1)²`, which
`F1bV`'s narrow budget `(instrs + 1)(W + 1)(v + cB Zs)` does not cover (`Zb² ≫ W vA2²` for large `p`). With
`Zl = Zs`, a narrow constant costs `(Zs + 1)² ≤ cB Zs` and a wide one `(Zs + 1)² + (Zb + 1)² ≤ cB Zs + cB Zb`:
exactly the target `F1bV` charges. The constant program never compares `|c|` with its ladder except once, at
`2^T₁ ≥ min (Zl, W)`; it stops at `2^T ≥ min (Zl, W)` when `|c| < 2^(2^T₁)` or `W ≤ 2^T₁`, and otherwise at
`2^T ≥ min (Zh, W)`.

* `CstVH`: `D12.CstV` with the two hint registers and `|c| < 2^Zh`; cost
  `K ((W + 1)(v + cB Zs) + (Zl + 1)² + [|c| ≥ 2^Zl] (Zh + 1)²)`.
* `B2VH`: `D12.B2V` with the two hint registers, `κ = cst → |c| < 2^Zh`, and `cstWH` in place of `cstW`.
* `F1bVH`: `D12.F1bV` with `s.reg 4 = Zs ∧ s.reg 5 = Zb` in the precondition; everything else.

Statements only.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i

/-- **The hinted constant twin.** -/
def CstVH (P : ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ b a, 2 ≤ a → ∀ (Zs v W z0 z1 k m Zl Zh : ℕ) (c : ℤ) (R : ℕ → List ℕ),
    b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs → k + W < 2 ^ Zs → c.natAbs < 2 ^ Zh →
    Twin Zs b a v (fun s => s.reg 4 = Zl ∧ s.reg 5 = Zh ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
        s.reg (b + 5) = m ∧ s.reg (b + 8) = c)
      (P b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (XK.ins .cst 0 0 c)).val) Prod.fst (m * W) Prod.snd
      (K * ((W + 1) * (v + cB Zs) + (Zl + 1) ^ 2 + (if c.natAbs < 2 ^ Zl then 0 else (Zh + 1) ^ 2)))

/-- The extra charge of a constant instruction with the hints `Zl`, `Zh`. -/
def cstWH : XK → ℤ → ℕ → ℕ → ℕ
  | .cst, c, Zl, Zh => (Zl + 1) ^ 2 + (if c.natAbs < 2 ^ Zl then 0 else (Zh + 1) ^ 2)
  | _, _, _, _ => 0

/-- **The hinted instruction layer.** -/
def B2VH (P : XK → ℕ → ℕ → Prog) (K : ℕ) : Prop :=
  ∀ κ b a, 2 ≤ a →
    ∀ (Zs v W z0 z1 k m i j Zl Zh : ℕ) (c : ℤ) (R : ℕ → List ℕ), Reads Zs κ i j m →
      b + a < 2 ^ Zs → (m + 2) * (W + 1) < 2 ^ Zs →
      z0 < 2 ^ Zs → z1 < 2 ^ Zs → (∀ l < m, ∀ x ∈ R l, x < 2 ^ Zs) →
      k + (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length < 2 ^ Zs →
      (κ = .cst → c.natAbs < 2 ^ Zh) →
      (RowsW W R κ i j → (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.2.length = W) ∧
      Twin Zs b a v (fun s => s.reg 4 = Zl ∧ s.reg 5 = Zh ∧ s.reg b = k ∧ s.reg (b + 1) = W ∧
          s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 5) = m ∧ s.reg (b + 6) = i ∧
          s.reg (b + 7) = j ∧ s.reg (b + 8) = c ∧ Rows s W m R)
        (P κ b a) (pure (GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val) Prod.fst (m * W) Prod.snd
        (K * ((GenX.xcompInsC W z0 z1 (2 ^ W) k R (κ.ins i j c)).val.1.length + W + 1) * (v + cB Zs) +
          K * cstWH κ c Zl Zh)

/-- **The hinted template compiler**: `D12.F1bV` with the two widths in registers `4`, `5`. -/
def F1bVH : Prop :=
  ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T : ℕ) (q : RT.XP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Zs Zb v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → Zs ≤ Zb → b + a + 8 * (szXP q + 1) < 2 ^ Zs → sh < 2 ^ Zs → xpLtV E Zs Zb [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
      t + (q.eval E []).length < 2 ^ Zs →
      z0 < k → z1 < k → (∀ l < nv, ∀ x ∈ R l, x < k) →
      k + ((stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
        (nv + (stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 2) * (W + 1)) < 2 ^ Zs →
      ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ),
        Sim (fun s => ECtx Zs s v kr B tab e ∧ s.reg 4 = Zs ∧ s.reg 5 = Zb ∧ EnvAt s g T E ∧
            s.reg b = k ∧ s.reg (b + 1) = W ∧
            s.reg (b + 2) = z0 ∧ s.reg (b + 3) = z1 ∧ s.reg (b + 5) = t ∧
            s.reg (b + 6) = nv ∧ s.reg (b + 7) = sh ∧ Rows s W nv R ∧
            ∀ i, s.arr 2 i = (vm i : ℤ) - i)
          (P g T q b a) (stepV E sh q W z0 z1 k R vm t nv)
          (fun r s s' => s'.out = s.out ++ tapeOf e v kr B tab r.1.1 ∧
            s'.reg b = k + r.1.1.length ∧ s'.reg (b + 5) = t + (q.eval E []).length ∧
            s'.reg (b + 6) = nv + r.2.1.length ∧ Rows s' W (nv + r.2.1.length) r.1.2 ∧
            (∀ i, s'.arr 2 i = (r.2.2 i : ℤ) - i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
            (∀ A < a, A ≠ 1 → A ≠ 2 → s'.arr A = s.arr A) ∧
            (∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x) ∧
            s'.reg (b + 1) = W ∧ s'.reg (b + 2) = z0 ∧ s'.reg (b + 3) = z1 ∧ s'.reg (b + 7) = sh)
          (fun _ => K * (szXP q * (RT.XP.ob E [] q + 1) +
            (stepV E sh q W z0 z1 k R vm t nv).val.1.1.length +
            ((stepV E sh q W z0 z1 k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Zs) +
            K * szXP q * xpBg E Zs [] q * cB Zb)

/-- `F1bV` gives `F1bVH` (more hypotheses): the hinted form is the weaker obligation. -/
theorem f1bVH_of_f1bV (h : F1bV) : F1bVH := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨P, K, fun g T q b a h1 h2 h3 Zs Zb v sh W z0 z1 k t nv E R vm h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    h15 h16 e kr B tab => ?_⟩
  refine fun s hs => hP g T q b a h1 h2 h3 Zs Zb v sh W z0 z1 k t nv E R vm h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 h16 e kr B tab s ?_
  obtain ⟨a1, -, -, a2⟩ := hs
  exact ⟨a1, a2⟩

end D12

end IBC

end LinearQuerySynthesis

