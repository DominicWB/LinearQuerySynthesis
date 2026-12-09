import LinearQuerySynthesis.Consistency.Generation.Camp.W10d.EnvRB

set_option autoImplicit false

/-!
# The interface of the templates of `LevB` and `WireRB.progRB`

The template statements: **`F2RB_tmplS`** (stronger: one template, its `cdA` and size, the value under every
environment that fits, and an environment that fits), **`F2RB_tmpl`** (existential template specification for `WireRB.progRB`, projected from `F2RB_tmplS`), **`LevB_tmpl`** (the decoder alone, under `DecOK`).
-/

namespace LinearQuerySynthesis

namespace Refined

namespace WRowBT

open SLC Gen RT XC

/-!  ## The size of a template (verbatim copy of `IBC.F1bW1i.szNE`, …, `szXP`) -/

namespace SzW1i

/--  the size of a number template (verbatim copy of `IBC.F1bW1i.szNE`). -/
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

/--  the size of an integer template (verbatim copy of `IBC.F1bW1i.szZE`). -/
def szZE : ZE → ℕ
  | .ofN a => szNE a + 1
  | .prm i => i.size + 1
  | .tab t i => t.size + szNE i + 1
  | .add a b => szZE a + szZE b + 1
  | .sub a b => szZE a + szZE b + 1
  | .mul a b => szZE a + szZE b + 1
  | .ite _ x y a b => szNE x + szNE y + szZE a + szZE b + 1

/--  the size of an expression template (verbatim copy of `IBC.F1bW1i.szRE`). -/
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

/--  the size of an entry template (verbatim copy of `IBC.F1bW1i.szXT`). -/
def szXT : RT.XT → ℕ
  | .e t => szRE t + 1
  | .div a c => szNE a + szNE c + 1
  | .sqrt a => szNE a + 1
  | .ite _ x y a b => szNE x + szNE y + szXT a + szXT b + 1

/--  the size of a program template (verbatim copy of `IBC.F1bW1i.szXP`). -/
def szXP : RT.XP → ℕ
  | .nil => 1
  | .one t => szXT t + 1
  | .app p q => szXP p + szXP q + 1
  | .ofFn m t => szNE m + szXT t + 1
  | .loop m q => szNE m + szXP q + 1
  | .letN a q => szNE a + szXP q + 1

end SzW1i

/-! ## The template side of the hypotheses of F1b -/

theorem levBX_szXP : SzW1i.szXP GenS.DecT.levBX = 7327 := by decide +kernel

theorem progRBX_szXP : SzW1i.szXP progRBX = 28218 := by decide +kernel

theorem progRBX_cdA : progRBX.cdA [] = (77, 6) := by decide

/-- The bounds of the template of the row stage (F1b's `RT.XP.Lt E Z [] q`). -/
theorem progRBX_Lt {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (h : 77 * M ^ 6 < 2 ^ Z) :
    progRBX.Lt E Z [] :=
  XP.lt_of_cdA hM hE progRBX [] [] (BndCD.nil M) (by rw [progRBX_cdA]; exact h)

/-- The bounds of the template of the decoder. -/
theorem levBX_Lt {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (h : 77 * M ^ 6 < 2 ^ Z) :
    GenS.DecT.levBX.Lt E Z [] :=
  XP.lt_of_cdA hM hE GenS.DecT.levBX [] [] (BndCD.nil M) (by rw [GenS.DecT.levBX_cdA]; exact h)

/-- The number of words emitted (F1b's `t + |q.eval E []| < 2^Z`). -/
theorem progRBX_eval_length {n p r : ℕ} {E : Env} (hE : ROKB n p r E) :
    (progRBX.eval E []).length = (WireRB.progRB n p r).length := by
  rw [progRBX_eval hE]

/-- The cost of the counted evaluation of the template of the row stage. -/
theorem progRBX_cost_le {E : Env} {M Z b : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK) (hZ : 1 ≤ Z)
    (hb : b < 2 ^ Z) (h : 77 * M ^ 6 < 2 ^ Z) :
    (progRBX.evalC E b []).cost ≤ progRBX.ob E [] * cB Z :=
  XP.cost_le_of_cdA progRBX hM hE hT hZ hb (by rw [progRBX_cdA]; exact h)

/-! ## The template statements -/

/-- **The template of the row stage with the bit-level decoder (stronger form)**: one constant template,
its bound pair and its size, its value `WireRB.progRB n p r` in every environment that fits, and an
environment that fits for every `(n, p, r)`. -/
theorem F2RB_tmplS : ∃ q : RT.XP, q.cdA [] = (77, 6) ∧ SzW1i.szXP q = 28218 ∧
    (∀ (n p r : ℕ) (E : Env), ROKB n p r E → q.eval E [] = WireRB.progRB n p r) ∧
    ∀ n p r : ℕ, ROKB n p r (envWRB n p r) :=
  ⟨progRBX, progRBX_cdA, progRBX_szXP, fun _ _ _ _ hE => progRBX_eval hE, rOK_envWRB⟩

/-- **The template of `WireRB.progRB`**. -/
theorem F2RB_tmpl : ∃ (q : RT.XP) (E : ℕ → ℕ → ℕ → Env), ∀ n p r : ℕ,
    RT.XP.eval (E n p r) [] q = WireRB.progRB n p r := by
  obtain ⟨q, -, -, hq, hE⟩ := F2RB_tmplS
  exact ⟨q, envWRB, fun n p r => hq n p r _ (hE n p r)⟩

/-- **The template of the bit-level decoder `DecC.DPar.LevB`**: one constant template, its value under
every environment that fits the decoder (`DecOK`, the package's condition for `Lev`). -/
theorem LevB_tmpl : ∃ q : RT.XP, q.cdA [] = (77, 6) ∧ SzW1i.szXP q = 7327 ∧
    ∀ (D : DecC.DPar) (pg o : ℕ) (E : Env), GenS.DecT.DecOK D pg o E → q.eval E [] = (D.LevB pg o).map XE.e :=
  ⟨GenS.DecT.levBX, GenS.DecT.levBX_cdA, levBX_szXP, fun _ _ _ _ hE => GenS.DecT.levBX_eval hE⟩

end WRowBT

end Refined

end LinearQuerySynthesis

