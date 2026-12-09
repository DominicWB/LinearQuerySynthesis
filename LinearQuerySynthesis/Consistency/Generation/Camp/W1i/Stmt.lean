import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces

/-!
# The corrected statements of the template-compiler step

Defines the corrected template-compiler step propositions `F1bStmtSz` and `F1bStmtT`, addressing two
obstructions in the unconstrained step form:
1. without `∀ u < t, vm u < nv`, a variable can be mapped to a row `≥ nv` outside the word table;
2. `ob` vanishes on parameter reads (`ZE.prm i`, `NE.prm i`) and table chains whose machine cost grows
   with index bit length and nesting, requiring template-size accounting `szXP q` (in `F1bStmtSz`) or
   template-dependent `K` (in `F1bStmtT`).

Corrected step propositions (`F1bStmtSz`, `F1bStmtT`):

`E.TabOK` is not refuted in Lean as a necessity; it is the hypothesis under which `ob` (which counts loop
iterations by the bounds `vb`) pays for the iterations, and the consumers supply `TabOK`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1i

/-- The size of a number template: nodes plus the bit lengths of the literals, parameter indices, loop
variable indices and table names. -/
def szNE : NE → ℕ
  | .lit k => k.size + 1
  | .prm i => i.size + 1
  | .lv i => i.size + 1
  | .tab t i => t.size + szNE i + 1
  | .add a b => szNE a + szNE b + 1
  | .sub a b => szNE a + szNE b + 1
  | .mul a b => szNE a + szNE b + 1
  | .div a b => szNE a + szNE b + 1
  | .mod a b => szNE a + szNE b + 1
  | .min a b => szNE a + szNE b + 1
  | .ite _ x y a b => szNE x + szNE y + szNE a + szNE b + 1

/-- The size of an integer template. -/
def szZE : ZE → ℕ
  | .ofN a => szNE a + 1
  | .prm i => i.size + 1
  | .tab t i => t.size + szNE i + 1
  | .add a b => szZE a + szZE b + 1
  | .sub a b => szZE a + szZE b + 1
  | .mul a b => szZE a + szZE b + 1
  | .ite _ x y a b => szNE x + szNE y + szZE a + szZE b + 1

/-- The size of an expression template. -/
def szRE : RT.RE → ℕ
  | .var a => szNE a + 1
  | .cst z => szZE z + 1
  | .add x y => szRE x + szRE y + 1
  | .sub x y => szRE x + szRE y + 1
  | .mul x y => szRE x + szRE y + 1
  | .sar x c => szRE x + szNE c + 1
  | .sumE m t => szNE m + szRE t + 1
  | .sumF m t => szNE m + szRE t + 1
  | .ite _ x y a b => szNE x + szNE y + szRE a + szRE b + 1
  | .letN a t => szNE a + szRE t + 1

/-- The size of an entry template. -/
def szXT : RT.XT → ℕ
  | .e t => szRE t + 1
  | .div a c => szNE a + szNE c + 1
  | .sqrt a => szNE a + 1
  | .ite _ x y a b => szNE x + szNE y + szXT a + szXT b + 1

/-- **The size of a program template.** -/
def szXP : RT.XP → ℕ
  | .nil => 1
  | .one t => szXT t + 1
  | .app p q => szXP p + szXP q + 1
  | .ofFn m t => szNE m + szXT t + 1
  | .loop m q => szNE m + szXP q + 1
  | .letN a q => szNE a + szXP q + 1

/--
 **F1b, corrected (preferred form)**: one uniform constant, an explicit traffic in the template size,
and three added hypotheses (`E.TabOK`, `XLetsOK`, `∀ u < t, vm u < nv`); everything else is the interface statement.
-/
def F1bStmtSz : Prop :=
  ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog) (K : ℕ),
    ∀ (g T : ℕ) (q : RT.XP) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Z v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → W < Z → b + a < 2 ^ Z → sh < 2 ^ Z → RT.XP.Lt E Z [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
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
            ∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x)
          (fun _ => K * (szXP q * (RT.XP.ob E [] q + 1) +
            (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
            ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 1) * (W + 1)) *
            (v + cB Z + (szXP q).size))

/-- **F1b, corrected (target shape)**: the target traffic, the constant chosen after the template, and the
same three added hypotheses. -/
def F1bStmtT : Prop :=
  ∃ (P : ℕ → ℕ → RT.XP → ℕ → ℕ → Prog), ∀ q : RT.XP, ∃ K : ℕ,
    ∀ (g T : ℕ) (b a : ℕ), 64 ≤ b → g + 2 + 2 * T ≤ a → 3 ≤ g →
    ∀ (Z v sh W z0 z1 k t nv : ℕ) (E : Env) (R : ℕ → List ℕ) (vm : ℕ → ℕ),
      1 ≤ W → W < Z → b + a < 2 ^ Z → sh < 2 ^ Z → RT.XP.Lt E Z [] q →
      E.TabOK → XLetsOK ((q.eval E []).map (XE.shift sh)) t → (∀ u < t, vm u < nv) →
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
            ∀ x, (x < nv * W ∨ (nv + r.2.1.length) * W ≤ x) → s'.arr 1 x = s.arr 1 x)
          (fun _ => K * (RT.XP.ob E [] q + (stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.1.1.length +
            ((stepC E sh q W z0 z1 (2 ^ W) k R vm t nv).val.2.1.length + 1) * (W + 1)) * (v + cB Z))

/-- The traffic of `F1bStmtSz` is at most the target traffic with the constant `K (S + 1)(size S + 1)`. -/
theorem traffic_le (K S o G I W v c : ℕ) (hc : 1 ≤ c) :
    K * (S * (o + 1) + G + (I + 1) * (W + 1)) * (v + c + S.size) ≤
      K * (S + 1) * (S.size + 1) * (o + G + (I + 1) * (W + 1)) * (v + c) := by
  have h1 : 1 ≤ (I + 1) * (W + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA : S * (o + 1) + G + (I + 1) * (W + 1) ≤ (S + 1) * (o + G + (I + 1) * (W + 1)) := by
    have : S * (o + 1) ≤ S * (o + G + (I + 1) * (W + 1)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hB : v + c + S.size ≤ (S.size + 1) * (v + c) := by nlinarith
  calc K * (S * (o + 1) + G + (I + 1) * (W + 1)) * (v + c + S.size)
      ≤ K * ((S + 1) * (o + G + (I + 1) * (W + 1))) * ((S.size + 1) * (v + c)) := by gcongr
    _ = K * (S + 1) * (S.size + 1) * (o + G + (I + 1) * (W + 1)) * (v + c) := by ring

theorem one_le_cB (Z : ℕ) : 1 ≤ cB Z := by
  unfold cB
  have : 1 ≤ (2 * Z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

/-- **The target shape follows from the explicit traffic**: `K_q = K (szXP q + 1)(size (szXP q) + 1)`. -/
theorem F1bStmtT_of_sz (h : F1bStmtSz) : F1bStmtT := by
  obtain ⟨P, K, hP⟩ := h
  refine ⟨P, fun q => ⟨K * (szXP q + 1) * ((szXP q).size + 1), ?_⟩⟩
  intro g T b a hb ha hg Z v sh W z0 z1 k t nv E R vm h1 h2 h3 h4 h5 hT hL hV h6 h7 h8 h9 e kr B tab
  exact Sim.mono (hP g T q b a hb ha hg Z v sh W z0 z1 k t nv E R vm h1 h2 h3 h4 h5 hT hL hV h6 h7 h8 h9
    e kr B tab) (fun _ _ => traffic_le _ _ _ _ _ _ _ _ (one_le_cB Z))

end F1bW1i

end IBC

end LinearQuerySynthesis

