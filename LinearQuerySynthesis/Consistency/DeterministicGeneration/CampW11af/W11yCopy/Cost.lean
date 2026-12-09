import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Bridge
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt

/-! # The pure-cost transfer of the template evaluation and the let-compile -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11y

open Exec Gen SLC Refined Refined.XC Refined.YC Refined.YGen F1bW1i F1bW1l D12

/-! ## The counted evaluation of a template with Boolean blocks -/

/-- **The counted entry** (shift `0`): a word entry by the package's `RT.XT.evalC`, a conditional by its counted
comparison, a block uncounted. -/
def ytEvalC (E : Env) (ctx : List ℕ) : YT → Cnt YE
  | .wd t => do
    let x ← t.evalC E 0 ctx
    pure (.x x)
  | .bc1 a g => pure ((YT.bc1 a g).eval E ctx)
  | .bcE a g => pure ((YT.bcE a g).eval E ctx)
  | .bcH a g h => pure ((YT.bcH a g h).eval E ctx)
  | .raw a k => pure ((YT.raw a k).eval E ctx)
  | .ite c x y a₁ a₂ => do
    let u ← x.evalC E ctx
    let v ← y.evalC E ctx
    let s ← c.testC u v
    if s then ytEvalC E ctx a₁ else ytEvalC E ctx a₂


/-! ## EVC2 for YP -/

/--  **The cost of an entry template at two widths**, any `S ≥ szYT t` (`xt_cost`; a block costs `0`). -/
theorem yt_cost (E : Env) (hT : E.TabOK) {Zs Zb : ℕ} :
    ∀ (t : YT) (ctx bctx : List ℕ) (S : ℕ), Bnd ctx bctx → ytLtV E Zs Zb ctx t → szYT t ≤ S →
    (ytEvalC E ctx t).cost ≤ t.ob E bctx * cB Zs + S * ytBg E Zs ctx t * cB Zb
  | .wd t, ctx, bctx, S, hB, h, hS => by
    simp only [szYT] at hS
    simp only [ytEvalC, cost_bind, cost_pure, add_zero, YT.ob, ytBg]
    exact W12b.xt_cost E hT (Nat.two_pow_pos Zs) t ctx bctx S hB h (by omega)
  | .bc1 _ _, _, _, _, _, _, _ => by simp [ytEvalC]
  | .bcE _ _, _, _, _, _, _, _ => by simp [ytEvalC]
  | .bcH _ _ _, _, _, _, _, _, _ => by simp [ytEvalC]
  | .raw _ _, _, _, _, _, _, _ => by simp [ytEvalC]
  | .ite c x y a₁ a₂, ctx, bctx, S, hB, h, hS => by
    simp only [szYT] at hS
    have h1 := NE.cost_le E ctx x h.1
    have h2 := NE.cost_le E ctx y h.2.1
    have h3 := yt_cost E hT a₁ ctx bctx S hB h.2.2.1 (by omega)
    have h4 := yt_cost E hT a₂ ctx bctx S hB h.2.2.2 (by omega)
    have h5 := cN_le_cB (NE.lt_root h.1) (NE.lt_root h.2.1)
    simp only [ytEvalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, NE.evalC_val, YT.ob, ytBg]
    have e : (x.ob + y.ob + 1 + a₁.ob E bctx + a₂.ob E bctx) * cB Zs =
        x.ob * cB Zs + y.ob * cB Zs + cB Zs + a₁.ob E bctx * cB Zs + a₂.ob E bctx * cB Zs := by ring
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; omega


/-! ## The number of entries -/

theorem szYT_pos : ∀ t : YT, 1 ≤ szYT t
  | .wd _ => by simp only [szYT]; omega
  | .bc1 _ _ => by simp only [szYT]; omega
  | .bcE _ _ => by simp only [szYT]; omega
  | .bcH _ _ _ => by simp only [szYT]; omega
  | .raw _ _ => by simp only [szYT]; omega
  | .ite _ _ _ _ _ => by simp only [szYT]; omega


/-! ## The counted let-compile -/

/-- The number of instructions of an entry (a word entry's, one for a block). -/
def yeSize : YE → ℕ
  | .x e => e.size
  | .bc _ _ _ => 1

/-- The number of instructions of a let-program. -/
def ylSize (ys : List YE) : ℕ := (ys.map yeSize).sum

theorem yletsComp_length : ∀ (ys : List YE) (env : ℕ → ℕ) (t n : ℕ), (yletsComp ys env t n).1.length = ylSize ys
  | [], _, _, _ => rfl
  | .x e :: ys, env, t, n => by
    simp only [yletsComp, YE.comp, List.length_append, List.length_map, XE.comp_length, yletsComp_length ys,
      ylSize, List.map_cons, List.sum_cons, yeSize]
  | .bc _ _ _ :: ys, env, t, n => by
    simp only [yletsComp, YE.comp, List.length_append, List.length_singleton, yletsComp_length ys, ylSize,
      List.map_cons, List.sum_cons, yeSize]

/-- **The counted let-compile of a let-program with Boolean blocks**: a word entry by the package's
`xcompEC`, a block by two counter increments. -/
def yletsCompC : List YE → (ℕ → ℕ) → ℕ → ℕ → Cnt (List YIns × (ℕ → ℕ))
  | [], env, _, _ => pure ([], env)
  | .x e :: ys, env, t, n => do
    let r ← GenX.xcompEC env e n
    let t1 ← addN t 1
    let rest ← yletsCompC ys (Function.update env t r.2.1) t1 r.2.2
    pure (r.1.map YIns.x ++ rest.1, rest.2)
  | .bc args gs os :: ys, env, t, n => do
    let t1 ← addN t 1
    let n1 ← addN n 1
    let rest ← yletsCompC ys (Function.update env t n) t1 n1
    pure (YIns.bc (args.map fun a => (env a.1, a.2)) gs os :: rest.1, rest.2)


/-- **The let-compile bound**: at most `(instructions + entries) · cB Z`. -/
theorem yletsCompC_cost_le {Z : ℕ} : ∀ (ys : List YE) (env : ℕ → ℕ) (t n : ℕ),
    n + ylSize ys < 2 ^ Z → t + ys.length < 2 ^ Z → (yletsCompC ys env t n).cost ≤ (ylSize ys + ys.length) * cB Z
  | [], _, _, _, _, _ => by simp [yletsCompC]
  | .x e :: ys, env, t, n, hn, ht => by
    simp only [ylSize, List.map_cons, List.sum_cons, yeSize] at hn
    simp only [List.length_cons] at ht
    have h1 := GenX.xcompEC_cost_le (Z := Z) env e n (by omega)
    have hv := (GenX.xcompEC_val env e n).2.2
    rw [XE.comp_length] at hv
    have h2 := cN_le_cB (a := t) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := yletsCompC_cost_le (Z := Z) ys (Function.update env t (GenX.xcompEC env e n).val.2.1) (t + 1)
      (GenX.xcompEC env e n).val.2.2 (by rw [hv]; simp only [ylSize] at hn ⊢; omega) (by omega)
    simp only [yletsCompC, cost_bind, addN_cost, addN_val, cost_pure]
    simp only [ylSize, List.map_cons, List.sum_cons, List.length_cons, yeSize]
    simp only [ylSize] at ih
    have e1 : ((e.size + (ys.map yeSize).sum) + (ys.length + 1)) * cB Z =
        e.size * cB Z + cB Z + ((ys.map yeSize).sum + ys.length) * cB Z := by ring
    omega
  | .bc args gs os :: ys, env, t, n, hn, ht => by
    simp only [ylSize, List.map_cons, List.sum_cons, yeSize] at hn
    simp only [List.length_cons] at ht
    have h2 := cN_le_cB (a := t) (b := 1) (Z := Z) (by omega) (by omega)
    have h3 := cN_le_cB (a := n) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := yletsCompC_cost_le (Z := Z) ys (Function.update env t n) (t + 1) (n + 1)
      (by simp only [ylSize] at hn ⊢; omega) (by omega)
    simp only [yletsCompC, cost_bind, addN_cost, addN_val, cost_pure]
    simp only [ylSize, List.map_cons, List.sum_cons, List.length_cons, yeSize]
    simp only [ylSize] at ih
    have e1 : ((1 + (ys.map yeSize).sum) + (ys.length + 1)) * cB Z =
        cB Z + cB Z + ((ys.map yeSize).sum + ys.length) * cB Z := by ring
    omega


/-- **On word entries the counted let-compile is the package's `xletsCompC`** (same cost). -/
theorem yletsCompC_map_x : ∀ (xs : List XE) (env : ℕ → ℕ) (t n : ℕ),
    (yletsCompC (xs.map YE.x) env t n).cost = (GenX.xletsCompC xs env t n).cost
  | [], _, _, _ => rfl
  | x :: xs, env, t, n => by
    simp only [List.map_cons, yletsCompC, GenX.xletsCompC, cost_bind, addN_cost, addN_val, cost_pure,
      yletsCompC_map_x xs]

end W11y

end D11G

end IBC

end LinearQuerySynthesis
