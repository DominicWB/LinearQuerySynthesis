/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Basic
import LinearQuerySynthesis.FbCirc.Basic

/-!
# Counted generation: templates

A **template** is a fixed program-building program: a closed term of a small first-order language
whose interpretation, in an environment of parameters, is a let-program. Templates are constants:
they contain no data of the input. The parameters (natural numbers, integers and integer tables)
come in the environment `E`, and the loop variables are bound by the loops and `let`s of the
template, numbered by their depth (the context `ctx` lists their values, outermost first). The
counted interpreter `evalC` charges every arithmetic operation it performs (on indices and on
constants, the comparisons of the conditionals, the loop counters, and the shift of every variable
by the offset `b` of the block), so the cost of generating a block from a template is honest by
construction.

* `NE`, `ZE`: natural-number and integer expressions over the parameters and loop variables;
  `TE`: expression templates (the `WExp` constructors, `sumE` over a range, conditionals, `let`);
  `PE`: program templates (`List.ofFn` over a range, concatenation, `let`).
* `*.evalC_val`: the counted interpreter computes the interpretation, shifted by `b`.
* `*.cost_le`: its cost is at most `ob · cB Z` when every intermediate number is below `2^Z`
  (`Lt`); `ob` counts the operations, the loop counts bounded by `vb`.
* `*.lt_of_cdA`: a crude syntactic bound — every intermediate number is at most `C · M^D` when the
  parameters are at most `M`, with `(C, D) = cdA` computed from the template alone.
* **`PE.cost_le_of_cdA`**, **`TE.cost_le_of_cdA`**: the cost of a template is at most `ob · cB Z`
  as soon as `C · M^D < 2^Z`.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp

universe u

/-! ### Counted loops -/

/-- `f u, f (u + 1), …, f (u + k - 1)`, one increment per step. -/
def mapRC {α : Type} (f : ℕ → Cnt α) : ℕ → ℕ → Cnt (List α)
  | _, 0 => pure []
  | u, k + 1 => do
    let x ← f u
    let u' ← addN u 1
    let r ← mapRC f u' k
    pure (x :: r)

theorem mapRC_val {α : Type} (f : ℕ → Cnt α) : ∀ u k,
    (mapRC f u k).val = (List.range' u k).map fun r => (f r).val
  | _, 0 => rfl
  | u, k + 1 => by
    simp only [mapRC, val_bind, addN_val, val_pure, mapRC_val f (u + 1) k, List.range'_succ,
      List.map_cons]

theorem one_lt_two_pow {Z : ℕ} (hZ : 1 ≤ Z) : 1 < 2 ^ Z :=
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ

theorem mapRC_cost_le {α : Type} {f : ℕ → Cnt α} {c Z : ℕ} (hZ : 1 ≤ Z) : ∀ u k,
    u + k < 2 ^ Z → (∀ r, u ≤ r → r < u + k → (f r).cost ≤ c) →
    (mapRC f u k).cost ≤ k * (c + cB Z)
  | _, 0, _, _ => by simp [mapRC]
  | u, k + 1, h, hf => by
    have h1 := hf u le_rfl (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ)
    have ih := mapRC_cost_le hZ (u + 1) k (by omega) (fun r hr hr' => hf r (by omega) (by omega))
    simp only [mapRC, cost_bind, addN_cost, addN_val, cost_pure]
    rw [add_one_mul]
    omega

/-- The minimum of two natural numbers (one comparison). -/
def minN (a b : ℕ) : Cnt ℕ := ⟨min a b, cN a b⟩

@[simp] theorem minN_val (a b : ℕ) : (minN a b).val = min a b := rfl
@[simp] theorem minN_cost (a b : ℕ) : (minN a b).cost = cN a b := rfl

/-! ### Shifts -/

@[simp] theorem shift_zero : ∀ e : WExp, e.shift 0 = e
  | .var _ => rfl
  | .cst _ => rfl
  | .add x y => by simp only [shift, shift_zero x, shift_zero y]
  | .sub x y => by simp only [shift, shift_zero x, shift_zero y]
  | .mul x y => by simp only [shift, shift_zero x, shift_zero y]
  | .sar x _ => by simp only [shift, shift_zero x]

theorem shift_sumE (b : ℕ) : ∀ l : List WExp, (sumE l).shift b = sumE (l.map (shift b))
  | [] => rfl
  | e :: es => by simp only [sumE, shift, shift_sumE b es, List.map_cons]

@[simp] theorem map_shift_zero : ∀ l : List WExp, l.map (shift 0) = l
  | [] => rfl
  | e :: es => by rw [List.map_cons, shift_zero, map_shift_zero es]

theorem ofFn_eq_range {α : Type u} (m : ℕ) (f : ℕ → α) :
    List.ofFn (fun u : Fin m => f u) = (List.range m).map f := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

/-! ### Comparisons -/

/-- A comparison of two natural numbers. -/
inductive Cmp where
  | lt
  | le
  | eq

namespace Cmp

/-- The outcome of a comparison. -/
def test : Cmp → ℕ → ℕ → Bool
  | lt, x, y => decide (x < y)
  | le, x, y => decide (x ≤ y)
  | eq, x, y => decide (x = y)

/-- The conditional on a comparison. -/
def sel {α : Type u} (c : Cmp) (x y : ℕ) (a b : α) : α := if c.test x y then a else b

/-- A counted comparison. -/
def testC (c : Cmp) (x y : ℕ) : Cnt Bool := ⟨c.test x y, cN x y⟩

@[simp] theorem testC_val (c : Cmp) (x y : ℕ) : (c.testC x y).val = c.test x y := rfl
@[simp] theorem testC_cost (c : Cmp) (x y : ℕ) : (c.testC x y).cost = cN x y := rfl

@[simp] theorem sel_lt {α : Type u} (x y : ℕ) (a b : α) :
    Cmp.lt.sel x y a b = if x < y then a else b := by simp [sel, test]
@[simp] theorem sel_le {α : Type u} (x y : ℕ) (a b : α) :
    Cmp.le.sel x y a b = if x ≤ y then a else b := by simp [sel, test]
@[simp] theorem sel_eq {α : Type u} (x y : ℕ) (a b : α) :
    Cmp.eq.sel x y a b = if x = y then a else b := by simp [sel, test]

theorem sel_le_max {c : Cmp} {x y a b : ℕ} : c.sel x y a b ≤ max a b := by
  unfold sel; split <;> omega

end Cmp

/-! ### Environments and bounds -/

/-- The parameters of a template: natural numbers, integers, integer tables and natural-number
tables (with a bound `tnB t` on the entries of table `t`, used for the loop counts). -/
structure Env where
  en : ℕ → ℕ
  ez : ℕ → ℤ := fun _ => 0
  tz : ℕ → ℕ → ℤ := fun _ _ => 0
  tn : ℕ → ℕ → ℕ := fun _ _ => 0
  tnB : ℕ → ℕ := fun _ => 0

/-- The entries of every natural-number table are below its bound. -/
def Env.TabOK (E : Env) : Prop := ∀ t i, E.tn t i ≤ E.tnB t

/-- Every parameter is at most `M` in absolute value. -/
def EnvB (E : Env) (M : ℕ) : Prop :=
  ((∀ i, E.en i ≤ M) ∧ ∀ t i, E.tn t i ≤ M) ∧ (∀ i, (E.ez i).natAbs ≤ M) ∧
    ∀ t i, (E.tz t i).natAbs ≤ M

/-- The bound `C · M^D` of a pair `(C, D)`. -/
def bd (M : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * M ^ x.2

/-- The componentwise maximum. -/
def pmax (x y : ℕ × ℕ) : ℕ × ℕ := (max x.1 y.1, max x.2 y.2)

theorem bd_mono {M : ℕ} (hM : 1 ≤ M) {x y : ℕ × ℕ} (h1 : x.1 ≤ y.1) (h2 : x.2 ≤ y.2) :
    bd M x ≤ bd M y :=
  Nat.mul_le_mul h1 (Nat.pow_le_pow_right hM h2)

theorem bd_le_pmax_left {M : ℕ} (hM : 1 ≤ M) (x y : ℕ × ℕ) : bd M x ≤ bd M (pmax x y) :=
  bd_mono hM (le_max_left _ _) (le_max_left _ _)

theorem bd_le_pmax_right {M : ℕ} (hM : 1 ≤ M) (x y : ℕ × ℕ) : bd M y ≤ bd M (pmax x y) :=
  bd_mono hM (le_max_right _ _) (le_max_right _ _)

theorem bd_add_le {M : ℕ} (hM : 1 ≤ M) (x y : ℕ × ℕ) :
    bd M x + bd M y ≤ bd M (x.1 + y.1, max x.2 y.2) := by
  unfold bd
  have h1 : M ^ x.2 ≤ M ^ max x.2 y.2 := Nat.pow_le_pow_right hM (le_max_left _ _)
  have h2 : M ^ y.2 ≤ M ^ max x.2 y.2 := Nat.pow_le_pow_right hM (le_max_right _ _)
  calc x.1 * M ^ x.2 + y.1 * M ^ y.2 ≤ x.1 * M ^ max x.2 y.2 + y.1 * M ^ max x.2 y.2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)
    _ = _ := by rw [← Nat.add_mul]

theorem bd_mul_eq (M : ℕ) (x y : ℕ × ℕ) : bd M x * bd M y = bd M (x.1 * y.1, x.2 + y.2) := by
  unfold bd; rw [pow_add]; ring

theorem bd_max_le {M : ℕ} (hM : 1 ≤ M) (x y : ℕ × ℕ) : max (bd M x) (bd M y) ≤ bd M (pmax x y) :=
  max_le (bd_le_pmax_left hM x y) (bd_le_pmax_right hM x y)

/-- The loop variables are bounded by `bctx`. -/
def Bnd (ctx bctx : List ℕ) : Prop := ctx.length = bctx.length ∧ ∀ i, ctx.getD i 0 ≤ bctx.getD i 0

/-- The loop variables are bounded by `C · M^D`. -/
def BndCD (M : ℕ) (ctx : List ℕ) (bcd : List (ℕ × ℕ)) : Prop :=
  ctx.length = bcd.length ∧ ∀ i, ctx.getD i 0 ≤ bd M (bcd.getD i (0, 0))

theorem getD_snoc {α : Type u} (l : List α) (x d : α) (i : ℕ) :
    (l ++ [x]).getD i d = if i < l.length then l.getD i d else if i = l.length then x else d := by
  split_ifs with h1 h2
  · exact List.getD_append _ _ _ _ h1
  · subst h2; rw [List.getD_append_right _ _ _ _ le_rfl]; simp
  · rw [List.getD_append_right _ _ _ _ (by omega)]
    rw [List.getD_eq_default _ _ (by simp; omega)]

theorem Bnd.snoc {ctx bctx : List ℕ} (h : Bnd ctx bctx) {r B : ℕ} (hr : r ≤ B) :
    Bnd (ctx ++ [r]) (bctx ++ [B]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  rw [getD_snoc, getD_snoc, ← h.1]
  split_ifs
  · exact h.2 i
  · exact hr
  · exact le_rfl

theorem BndCD.snoc {M : ℕ} {ctx : List ℕ} {bcd : List (ℕ × ℕ)} (h : BndCD M ctx bcd) {r : ℕ}
    {x : ℕ × ℕ} (hr : r ≤ bd M x) : BndCD M (ctx ++ [r]) (bcd ++ [x]) := by
  refine ⟨by simp [h.1], fun i => ?_⟩
  rw [getD_snoc, getD_snoc, ← h.1]
  split_ifs
  · exact h.2 i
  · exact hr
  · simp [bd]

theorem Bnd.nil : Bnd [] [] := ⟨rfl, fun _ => by simp⟩

theorem BndCD.nil (M : ℕ) : BndCD M [] [] := ⟨rfl, fun _ => by simp⟩

/-! ### Natural-number expressions -/

/-- **Natural-number expressions** over the parameters and the loop variables. -/
inductive NE where
  | lit : ℕ → NE
  | prm : ℕ → NE
  | lv : ℕ → NE
  | tab : ℕ → NE → NE
  | add : NE → NE → NE
  | sub : NE → NE → NE
  | mul : NE → NE → NE
  | div : NE → NE → NE
  | mod : NE → NE → NE
  | min : NE → NE → NE
  | ite : Cmp → NE → NE → NE → NE → NE

namespace NE

/-- The value. -/
def eval (E : Env) (ctx : List ℕ) : NE → ℕ
  | lit k => k
  | prm i => E.en i
  | lv i => ctx.getD i 0
  | tab t i => E.tn t (i.eval E ctx)
  | add a b => a.eval E ctx + b.eval E ctx
  | sub a b => a.eval E ctx - b.eval E ctx
  | mul a b => a.eval E ctx * b.eval E ctx
  | div a b => a.eval E ctx / b.eval E ctx
  | mod a b => a.eval E ctx % b.eval E ctx
  | min a b => Min.min (a.eval E ctx) (b.eval E ctx)
  | ite c x y a b => c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx)

/-- The counted value. -/
def evalC (E : Env) (ctx : List ℕ) : NE → Cnt ℕ
  | lit k => pure k
  | prm i => pure (E.en i)
  | lv i => pure (ctx.getD i 0)
  | tab t i => do
    let k ← i.evalC E ctx
    pure (E.tn t k)
  | add a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    addN x y
  | sub a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    subN x y
  | mul a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    mulN x y
  | div a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    divN x y
  | mod a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    modN x y
  | min a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    minN x y
  | ite c x y a b => do
    let u ← x.evalC E ctx
    let v ← y.evalC E ctx
    let t ← c.testC u v
    if t then a.evalC E ctx else b.evalC E ctx

theorem evalC_val (E : Env) (ctx : List ℕ) : ∀ e : NE, (e.evalC E ctx).val = e.eval E ctx
  | lit _ => rfl
  | prm _ => rfl
  | lv _ => rfl
  | tab t i => by simp only [evalC, val_bind, val_pure, evalC_val E ctx i, eval]
  | add a b => by simp only [evalC, val_bind, addN_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | sub a b => by simp only [evalC, val_bind, subN_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | mul a b => by simp only [evalC, val_bind, mulN_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | div a b => by simp only [evalC, val_bind, divN_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | mod a b => by simp only [evalC, val_bind, modN_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | min a b => by simp only [evalC, val_bind, minN_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | ite c x y a b => by
    simp only [evalC, val_bind, Cmp.testC_val, evalC_val E ctx x, evalC_val E ctx y, eval, Cmp.sel]
    by_cases hc : c.test (eval E ctx x) (eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact evalC_val E ctx a
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact evalC_val E ctx b

/-- The number of operations. -/
def ob : NE → ℕ
  | lit _ => 0
  | prm _ => 0
  | lv _ => 0
  | tab _ i => i.ob
  | add a b => a.ob + b.ob + 1
  | sub a b => a.ob + b.ob + 1
  | mul a b => a.ob + b.ob + 1
  | div a b => a.ob + b.ob + 1
  | mod a b => a.ob + b.ob + 1
  | min a b => a.ob + b.ob + 1
  | ite _ x y a b => x.ob + y.ob + 1 + a.ob + b.ob

/-- Every intermediate number is below `2^Z`. -/
def Lt (E : Env) (ctx : List ℕ) (Z : ℕ) : NE → Prop
  | lit k => k < 2 ^ Z
  | prm i => E.en i < 2 ^ Z
  | lv i => ctx.getD i 0 < 2 ^ Z
  | tab t i => i.Lt E ctx Z ∧ E.tn t (i.eval E ctx) < 2 ^ Z
  | add a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ a.eval E ctx + b.eval E ctx < 2 ^ Z
  | sub a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ a.eval E ctx - b.eval E ctx < 2 ^ Z
  | mul a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ a.eval E ctx * b.eval E ctx < 2 ^ Z
  | div a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ a.eval E ctx / b.eval E ctx < 2 ^ Z
  | mod a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ a.eval E ctx % b.eval E ctx < 2 ^ Z
  | min a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ Min.min (a.eval E ctx) (b.eval E ctx) < 2 ^ Z
  | ite _ x y a b => x.Lt E ctx Z ∧ y.Lt E ctx Z ∧ a.Lt E ctx Z ∧ b.Lt E ctx Z

theorem lt_root {E : Env} {ctx : List ℕ} {Z : ℕ} : ∀ {e : NE}, e.Lt E ctx Z → e.eval E ctx < 2 ^ Z
  | lit _, h => h
  | prm _, h => h
  | lv _, h => h
  | tab _ _, h => h.2
  | add _ _, h => h.2.2
  | sub _ _, h => h.2.2
  | mul _ _, h => h.2.2
  | div _ _, h => h.2.2
  | mod _ _, h => h.2.2
  | min _ _, h => h.2.2
  | ite c x y a b, h => by
    have ha := lt_root h.2.2.1
    have hb := lt_root h.2.2.2
    simp only [eval, Cmp.sel]
    split
    · exact ha
    · exact hb

theorem cost_bin {x y o c Z : ℕ} (hx : x ≤ o * cB Z) (hy : y ≤ c * cB Z) {k : ℕ} (hk : k ≤ cB Z) :
    x + (y + k) ≤ (o + c + 1) * cB Z := by
  rw [add_mul, add_mul, one_mul]; omega

/-- **The cost of a natural-number expression.** -/
theorem cost_le (E : Env) (ctx : List ℕ) {Z : ℕ} : ∀ e : NE, e.Lt E ctx Z →
    (e.evalC E ctx).cost ≤ e.ob * cB Z
  | lit _, _ => by simp [evalC]
  | prm _, _ => by simp [evalC]
  | lv _, _ => by simp [evalC]
  | tab t i, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact cost_le E ctx i h.1
  | add a b, h => by
    simp only [evalC, cost_bind, addN_cost, evalC_val, ob]
    exact cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cN_le_cB (lt_root h.1) (lt_root h.2.1))
  | sub a b, h => by
    simp only [evalC, cost_bind, subN_cost, evalC_val, ob]
    exact cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cN_le_cB (lt_root h.1) (lt_root h.2.1))
  | mul a b, h => by
    simp only [evalC, cost_bind, mulN_cost, evalC_val, ob]
    exact cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cN_le_cB (lt_root h.1) (lt_root h.2.1))
  | div a b, h => by
    simp only [evalC, cost_bind, divN_cost, evalC_val, ob]
    exact cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cN_le_cB (lt_root h.1) (lt_root h.2.1))
  | mod a b, h => by
    simp only [evalC, cost_bind, modN_cost, evalC_val, ob]
    exact cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cN_le_cB (lt_root h.1) (lt_root h.2.1))
  | min a b, h => by
    simp only [evalC, cost_bind, minN_cost, evalC_val, ob]
    exact cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cN_le_cB (lt_root h.1) (lt_root h.2.1))
  | ite c x y a b, h => by
    have h1 := cost_le E ctx x h.1
    have h2 := cost_le E ctx y h.2.1
    have h3 := cost_le E ctx a h.2.2.1
    have h4 := cost_le E ctx b h.2.2.2
    have h5 := cN_le_cB (lt_root h.1) (lt_root h.2.1)
    simp only [evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, evalC_val, ob]
    have e : (x.ob + y.ob + 1 + a.ob + b.ob) * cB Z =
        x.ob * cB Z + y.ob * cB Z + cB Z + a.ob * cB Z + b.ob * cB Z := by ring
    by_cases hc : c.test (eval E ctx x) (eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; omega

/-- A bound on the value, the loop variables bounded by `bctx`. -/
def vb (E : Env) (bctx : List ℕ) : NE → ℕ
  | lit k => k
  | prm i => E.en i
  | lv i => bctx.getD i 0
  | tab t _ => E.tnB t
  | add a b => a.vb E bctx + b.vb E bctx
  | sub a _ => a.vb E bctx
  | mul a b => a.vb E bctx * b.vb E bctx
  | div a _ => a.vb E bctx
  | mod a _ => a.vb E bctx
  | min a b => Min.min (a.vb E bctx) (b.vb E bctx)
  | ite _ _ _ a b => max (a.vb E bctx) (b.vb E bctx)

theorem eval_le_vb {E : Env} (hT : E.TabOK) {ctx bctx : List ℕ} (h : Bnd ctx bctx) :
    ∀ e : NE, e.eval E ctx ≤ e.vb E bctx
  | lit _ => le_rfl
  | prm _ => le_rfl
  | lv i => h.2 i
  | tab t _ => hT t _
  | add a b => Nat.add_le_add (eval_le_vb hT h a) (eval_le_vb hT h b)
  | sub a _ => (Nat.sub_le _ _).trans (eval_le_vb hT h a)
  | mul a b => Nat.mul_le_mul (eval_le_vb hT h a) (eval_le_vb hT h b)
  | div a _ => (Nat.div_le_self _ _).trans (eval_le_vb hT h a)
  | mod a _ => (Nat.mod_le _ _).trans (eval_le_vb hT h a)
  | min a b => min_le_min (eval_le_vb hT h a) (eval_le_vb hT h b)
  | ite c x y a b => by
    simp only [eval, vb]
    exact Cmp.sel_le_max.trans (max_le_max (eval_le_vb hT h a) (eval_le_vb hT h b))

/-- The crude bound `(C, D)` of the value: at most `C · M^D` when the parameters are at most `M`. -/
def cd (bcd : List (ℕ × ℕ)) : NE → ℕ × ℕ
  | lit k => (k, 0)
  | prm _ => (1, 1)
  | lv i => bcd.getD i (0, 0)
  | tab _ _ => (1, 1)
  | add a b => ((a.cd bcd).1 + (b.cd bcd).1, max (a.cd bcd).2 (b.cd bcd).2)
  | sub a _ => a.cd bcd
  | mul a b => ((a.cd bcd).1 * (b.cd bcd).1, (a.cd bcd).2 + (b.cd bcd).2)
  | div a _ => a.cd bcd
  | mod a _ => a.cd bcd
  | min a _ => a.cd bcd
  | ite _ _ _ a b => pmax (a.cd bcd) (b.cd bcd)

/-- The crude bound of every intermediate number. -/
def cdA (bcd : List (ℕ × ℕ)) : NE → ℕ × ℕ
  | lit k => (k, 0)
  | prm _ => (1, 1)
  | lv i => bcd.getD i (0, 0)
  | tab _ i => pmax (1, 1) (i.cdA bcd)
  | add a b => pmax (cd bcd (add a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | sub a b => pmax (cd bcd (sub a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | mul a b => pmax (cd bcd (mul a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | div a b => pmax (cd bcd (div a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | mod a b => pmax (cd bcd (mod a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | min a b => pmax (cd bcd (min a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | ite c x y a b => pmax (cd bcd (ite c x y a b))
      (pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))))

theorem eval_le_cd {E : Env} {M : ℕ} (hM : 1 ≤ M) (hE : (∀ i, E.en i ≤ M) ∧ ∀ t i, E.tn t i ≤ M)
    {ctx : List ℕ} {bcd : List (ℕ × ℕ)} (h : BndCD M ctx bcd) :
    ∀ e : NE, e.eval E ctx ≤ bd M (e.cd bcd)
  | lit k => by simp [eval, cd, bd]
  | prm i => by simpa [eval, cd, bd] using hE.1 i
  | lv i => h.2 i
  | tab t i => by simpa [eval, cd, bd] using hE.2 t _
  | add a b => (Nat.add_le_add (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans
      (bd_add_le hM _ _)
  | sub a _ => (Nat.sub_le _ _).trans (eval_le_cd hM hE h a)
  | mul a b => (Nat.mul_le_mul (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans
      (bd_mul_eq M _ _).le
  | div a _ => (Nat.div_le_self _ _).trans (eval_le_cd hM hE h a)
  | mod a _ => (Nat.mod_le _ _).trans (eval_le_cd hM hE h a)
  | min a _ => (min_le_left _ _).trans (eval_le_cd hM hE h a)
  | ite c x y a b => by
    simp only [eval, cd]
    exact Cmp.sel_le_max.trans ((max_le_max (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans
      (bd_max_le hM _ _))

theorem lt_of_bd {M Z : ℕ} {v : ℕ} {x y : ℕ × ℕ} (hM : 1 ≤ M) (hv : v ≤ bd M x)
    (hx : bd M x ≤ bd M y) (hy : bd M y < 2 ^ Z) : v < 2 ^ Z := by
  have _ := hM  -- not needed by this proof; kept in the statement
  omega

/-- **The crude bound gives the bound below `2^Z`.** -/
theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : (∀ i, E.en i ≤ M) ∧ ∀ t i, E.tn t i ≤ M)
    {ctx : List ℕ} {bcd : List (ℕ × ℕ)} (h : BndCD M ctx bcd) :
    ∀ e : NE, bd M (e.cdA bcd) < 2 ^ Z → e.Lt E ctx Z
  | lit k, hb => by simpa [Lt, cdA, bd] using hb
  | prm i, hb => by
    simp only [Lt]; simp only [cdA, bd, pow_one, one_mul] at hb; have := hE.1 i; omega
  | lv i, hb => lt_of_le_of_lt (h.2 i) hb
  | tab t i, hb => by
    simp only [cdA] at hb
    have h1 : M ≤ bd M (pmax (1, 1) (i.cdA bcd)) := by
      have := bd_le_pmax_left hM (1, 1) (i.cdA bcd)
      simpa [bd] using this
    have h2 := bd_le_pmax_right hM (1, 1) (i.cdA bcd)
    have h3 := hE.2 t (i.eval E ctx)
    exact ⟨lt_of_cdA hM hE h i (by omega), by omega⟩
  | add a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (add a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (add a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      lt_of_bd hM (eval_le_cd hM hE h (add a b)) h1 hb⟩
  | sub a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (sub a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (sub a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      lt_of_bd hM (eval_le_cd hM hE h (sub a b)) h1 hb⟩
  | mul a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (mul a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (mul a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      lt_of_bd hM (eval_le_cd hM hE h (mul a b)) h1 hb⟩
  | div a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (div a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (div a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      lt_of_bd hM (eval_le_cd hM hE h (div a b)) h1 hb⟩
  | mod a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (mod a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (mod a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      lt_of_bd hM (eval_le_cd hM hE h (mod a b)) h1 hb⟩
  | min a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (min a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (min a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      lt_of_bd hM (eval_le_cd hM hE h (min a b)) h1 hb⟩
  | ite c x y a b, hb => by
    simp only [cdA] at hb
    set S := cd bcd (ite c x y a b)
    have h1 := bd_le_pmax_right hM S
      (pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))))
    have h2 := bd_le_pmax_left hM (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
    have h3 := bd_le_pmax_right hM (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
    have h4 := bd_le_pmax_left hM (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))
    have h5 := bd_le_pmax_right hM (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))
    have h6 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h7 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h x (by omega), lt_of_cdA hM hE h y (by omega),
      lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega)⟩

/-- The loop variables used are below `k`. -/
def LvLt (k : ℕ) : NE → Prop
  | lit _ => True
  | prm _ => True
  | lv i => i < k
  | tab _ i => i.LvLt k
  | add a b => a.LvLt k ∧ b.LvLt k
  | sub a b => a.LvLt k ∧ b.LvLt k
  | mul a b => a.LvLt k ∧ b.LvLt k
  | div a b => a.LvLt k ∧ b.LvLt k
  | mod a b => a.LvLt k ∧ b.LvLt k
  | min a b => a.LvLt k ∧ b.LvLt k
  | ite _ x y a b => x.LvLt k ∧ y.LvLt k ∧ a.LvLt k ∧ b.LvLt k

/-- **Weakening**: more loop variables do not change the value. -/
theorem eval_append {E : Env} {ctx : List ℕ} (l : List ℕ) :
    ∀ {e : NE}, e.LvLt ctx.length → e.eval E (ctx ++ l) = e.eval E ctx
  | lit _, _ => rfl
  | prm _, _ => rfl
  | lv i, h => List.getD_append _ _ _ _ h
  | tab _ i, h => by simp only [eval]; rw [eval_append l (e := i) h]
  | add a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | sub a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | mul a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | div a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | mod a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | min a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | ite c x y a b, h => by
    simp only [eval, eval_append l h.1, eval_append l h.2.1, eval_append l h.2.2.1,
      eval_append l h.2.2.2]

theorem LvLt.mono {k k' : ℕ} (hk : k ≤ k') : ∀ {e : NE}, e.LvLt k → e.LvLt k'
  | lit _, _ => trivial
  | prm _, _ => trivial
  | lv _, h => lt_of_lt_of_le h hk
  | tab _ i, h => LvLt.mono hk (e := i) h
  | add _ _, h => ⟨h.1.mono hk, h.2.mono hk⟩
  | sub _ _, h => ⟨h.1.mono hk, h.2.mono hk⟩
  | mul _ _, h => ⟨h.1.mono hk, h.2.mono hk⟩
  | div _ _, h => ⟨h.1.mono hk, h.2.mono hk⟩
  | mod _ _, h => ⟨h.1.mono hk, h.2.mono hk⟩
  | min _ _, h => ⟨h.1.mono hk, h.2.mono hk⟩
  | ite _ _ _ _ _, h => ⟨h.1.mono hk, h.2.1.mono hk, h.2.2.1.mono hk, h.2.2.2.mono hk⟩

/-- The value after one more loop variable. -/
theorem eval_snoc {E : Env} {ctx : List ℕ} (r : ℕ) {e : NE} (h : e.LvLt ctx.length) :
    e.eval E (ctx ++ [r]) = e.eval E ctx := eval_append [r] h

end NE

/-! ### Integer expressions -/

/-- **Integer expressions**: natural-number expressions, integer parameters and table entries. -/
inductive ZE where
  | ofN : NE → ZE
  | prm : ℕ → ZE
  | tab : ℕ → NE → ZE
  | add : ZE → ZE → ZE
  | sub : ZE → ZE → ZE
  | mul : ZE → ZE → ZE
  | ite : Cmp → NE → NE → ZE → ZE → ZE

namespace ZE

/-- The value. -/
def eval (E : Env) (ctx : List ℕ) : ZE → ℤ
  | ofN a => (a.eval E ctx : ℤ)
  | prm i => E.ez i
  | tab t i => E.tz t (i.eval E ctx)
  | add a b => a.eval E ctx + b.eval E ctx
  | sub a b => a.eval E ctx - b.eval E ctx
  | mul a b => a.eval E ctx * b.eval E ctx
  | ite c x y a b => c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx)

/-- The counted value. -/
def evalC (E : Env) (ctx : List ℕ) : ZE → Cnt ℤ
  | ofN a => do
    let x ← a.evalC E ctx
    pure (x : ℤ)
  | prm i => pure (E.ez i)
  | tab t i => do
    let k ← i.evalC E ctx
    pure (E.tz t k)
  | add a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    addI x y
  | sub a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    subI x y
  | mul a b => do
    let x ← a.evalC E ctx
    let y ← b.evalC E ctx
    mulI x y
  | ite c x y a b => do
    let u ← x.evalC E ctx
    let v ← y.evalC E ctx
    let t ← c.testC u v
    if t then a.evalC E ctx else b.evalC E ctx

theorem evalC_val (E : Env) (ctx : List ℕ) : ∀ z : ZE, (z.evalC E ctx).val = z.eval E ctx
  | ofN a => by simp only [evalC, val_bind, val_pure, NE.evalC_val, eval]
  | prm _ => rfl
  | tab t i => by simp only [evalC, val_bind, val_pure, NE.evalC_val, eval]
  | add a b => by simp only [evalC, val_bind, addI_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | sub a b => by simp only [evalC, val_bind, subI_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | mul a b => by simp only [evalC, val_bind, mulI_val, evalC_val E ctx a, evalC_val E ctx b, eval]
  | ite c x y a b => by
    simp only [evalC, val_bind, Cmp.testC_val, NE.evalC_val, eval, Cmp.sel]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact evalC_val E ctx a
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact evalC_val E ctx b

/-- The number of operations. -/
def ob : ZE → ℕ
  | ofN a => a.ob
  | prm _ => 0
  | tab _ i => i.ob
  | add a b => a.ob + b.ob + 1
  | sub a b => a.ob + b.ob + 1
  | mul a b => a.ob + b.ob + 1
  | ite _ x y a b => x.ob + y.ob + 1 + a.ob + b.ob

/-- Every intermediate number is below `2^Z` in absolute value. -/
def Lt (E : Env) (ctx : List ℕ) (Z : ℕ) : ZE → Prop
  | ofN a => a.Lt E ctx Z
  | prm i => (E.ez i).natAbs < 2 ^ Z
  | tab t i => i.Lt E ctx Z ∧ (E.tz t (i.eval E ctx)).natAbs < 2 ^ Z
  | add a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ (a.eval E ctx + b.eval E ctx).natAbs < 2 ^ Z
  | sub a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ (a.eval E ctx - b.eval E ctx).natAbs < 2 ^ Z
  | mul a b => a.Lt E ctx Z ∧ b.Lt E ctx Z ∧ (a.eval E ctx * b.eval E ctx).natAbs < 2 ^ Z
  | ite _ x y a b => x.Lt E ctx Z ∧ y.Lt E ctx Z ∧ a.Lt E ctx Z ∧ b.Lt E ctx Z

theorem lt_root {E : Env} {ctx : List ℕ} {Z : ℕ} :
    ∀ {z : ZE}, z.Lt E ctx Z → (z.eval E ctx).natAbs < 2 ^ Z
  | ofN _, h => by simpa [eval] using NE.lt_root h
  | prm _, h => h
  | tab _ _, h => h.2
  | add _ _, h => h.2.2
  | sub _ _, h => h.2.2
  | mul _ _, h => h.2.2
  | ite c x y a b, h => by
    have ha := lt_root h.2.2.1
    have hb := lt_root h.2.2.2
    simp only [eval, Cmp.sel]
    split
    · exact ha
    · exact hb

/-- **The cost of an integer expression.** -/
theorem cost_le (E : Env) (ctx : List ℕ) {Z : ℕ} : ∀ z : ZE, z.Lt E ctx Z →
    (z.evalC E ctx).cost ≤ z.ob * cB Z
  | ofN a, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact NE.cost_le E ctx a h
  | prm _, _ => by simp [evalC]
  | tab t i, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact NE.cost_le E ctx i h.1
  | add a b, h => by
    simp only [evalC, cost_bind, addI_cost, evalC_val, ob]
    exact NE.cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cI_le_cB (lt_root h.1) (lt_root h.2.1))
  | sub a b, h => by
    simp only [evalC, cost_bind, subI_cost, evalC_val, ob]
    exact NE.cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cI_le_cB (lt_root h.1) (lt_root h.2.1))
  | mul a b, h => by
    simp only [evalC, cost_bind, mulI_cost, evalC_val, ob]
    exact NE.cost_bin (cost_le E ctx a h.1) (cost_le E ctx b h.2.1)
      (cI_le_cB (lt_root h.1) (lt_root h.2.1))
  | ite c x y a b, h => by
    have h1 := NE.cost_le E ctx x h.1
    have h2 := NE.cost_le E ctx y h.2.1
    have h3 := cost_le E ctx a h.2.2.1
    have h4 := cost_le E ctx b h.2.2.2
    have h5 := cN_le_cB (NE.lt_root h.1) (NE.lt_root h.2.1)
    simp only [evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, NE.evalC_val, ob]
    have e : (x.ob + y.ob + 1 + a.ob + b.ob) * cB Z =
        x.ob * cB Z + y.ob * cB Z + cB Z + a.ob * cB Z + b.ob * cB Z := by ring
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; omega

/-- The crude bound of the absolute value. -/
def cd (bcd : List (ℕ × ℕ)) : ZE → ℕ × ℕ
  | ofN a => a.cd bcd
  | prm _ => (1, 1)
  | tab _ _ => (1, 1)
  | add a b => ((a.cd bcd).1 + (b.cd bcd).1, max (a.cd bcd).2 (b.cd bcd).2)
  | sub a b => ((a.cd bcd).1 + (b.cd bcd).1, max (a.cd bcd).2 (b.cd bcd).2)
  | mul a b => ((a.cd bcd).1 * (b.cd bcd).1, (a.cd bcd).2 + (b.cd bcd).2)
  | ite _ _ _ a b => pmax (a.cd bcd) (b.cd bcd)

/-- The crude bound of every intermediate number. -/
def cdA (bcd : List (ℕ × ℕ)) : ZE → ℕ × ℕ
  | ofN a => a.cdA bcd
  | prm _ => (1, 1)
  | tab _ i => pmax (1, 1) (i.cdA bcd)
  | add a b => pmax (cd bcd (add a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | sub a b => pmax (cd bcd (sub a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | mul a b => pmax (cd bcd (mul a b)) (pmax (a.cdA bcd) (b.cdA bcd))
  | ite c x y a b => pmax (cd bcd (ite c x y a b))
      (pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))))

theorem cd_ofN_le (bcd : List (ℕ × ℕ)) (a : NE) : (cd bcd (ofN a)) = a.cd bcd := rfl

theorem eval_le_cd {E : Env} {M : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) {ctx : List ℕ}
    {bcd : List (ℕ × ℕ)} (h : BndCD M ctx bcd) : ∀ z : ZE, (z.eval E ctx).natAbs ≤ bd M (z.cd bcd)
  | ofN a => by simpa [eval, cd] using NE.eval_le_cd hM hE.1 h a
  | prm i => by simpa [eval, cd, bd] using hE.2.1 i
  | tab t i => by simpa [eval, cd, bd] using hE.2.2 t (i.eval E ctx)
  | add a b => (Int.natAbs_add_le _ _).trans
      ((Nat.add_le_add (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans (bd_add_le hM _ _))
  | sub a b => (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans (bd_add_le hM _ _))
  | mul a b => by
    simp only [eval, Int.natAbs_mul]
    exact (Nat.mul_le_mul (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans (bd_mul_eq M _ _).le
  | ite c x y a b => by
    simp only [eval, cd, Cmp.sel]
    have := (max_le_max (eval_le_cd hM hE h a) (eval_le_cd hM hE h b)).trans (bd_max_le hM _ _)
    split
    · exact (le_max_left _ _).trans this
    · exact (le_max_right _ _).trans this

/-- **The crude bound gives the bound below `2^Z`.** -/
theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) {ctx : List ℕ}
    {bcd : List (ℕ × ℕ)} (h : BndCD M ctx bcd) :
    ∀ z : ZE, bd M (z.cdA bcd) < 2 ^ Z → z.Lt E ctx Z
  | ofN a, hb => NE.lt_of_cdA hM hE.1 h a hb
  | prm i, hb => by
    simp only [Lt]; simp only [cdA, bd, pow_one, one_mul] at hb; have := hE.2.1 i; omega
  | tab t i, hb => by
    simp only [cdA] at hb
    have h1 : M ≤ bd M (pmax (1, 1) (i.cdA bcd)) := by
      have := bd_le_pmax_left hM (1, 1) (i.cdA bcd)
      simpa [bd] using this
    have h2 := bd_le_pmax_right hM (1, 1) (i.cdA bcd)
    have h3 := hE.2.2 t (i.eval E ctx)
    exact ⟨NE.lt_of_cdA hM hE.1 h i (by omega), by omega⟩
  | add a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (add a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (add a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      NE.lt_of_bd hM (eval_le_cd hM hE h (add a b)) h1 hb⟩
  | sub a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (sub a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (sub a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      NE.lt_of_bd hM (eval_le_cd hM hE h (sub a b)) h1 hb⟩
  | mul a b, hb => by
    simp only [cdA] at hb
    have h1 := bd_le_pmax_left hM (cd bcd (mul a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h2 := bd_le_pmax_right hM (cd bcd (mul a b)) (pmax (a.cdA bcd) (b.cdA bcd))
    have h3 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h4 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega),
      NE.lt_of_bd hM (eval_le_cd hM hE h (mul a b)) h1 hb⟩
  | ite c x y a b, hb => by
    simp only [cdA] at hb
    set S := cd bcd (ite c x y a b)
    have h1 := bd_le_pmax_right hM S
      (pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))))
    have h2 := bd_le_pmax_left hM (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
    have h3 := bd_le_pmax_right hM (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
    have h4 := bd_le_pmax_left hM (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))
    have h5 := bd_le_pmax_right hM (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))
    have h6 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h7 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨NE.lt_of_cdA hM hE.1 h x (by omega), NE.lt_of_cdA hM hE.1 h y (by omega),
      lt_of_cdA hM hE h a (by omega), lt_of_cdA hM hE h b (by omega)⟩

/-- The loop variables used are below `k`. -/
def LvLt (k : ℕ) : ZE → Prop
  | ofN a => a.LvLt k
  | prm _ => True
  | tab _ i => i.LvLt k
  | add a b => a.LvLt k ∧ b.LvLt k
  | sub a b => a.LvLt k ∧ b.LvLt k
  | mul a b => a.LvLt k ∧ b.LvLt k
  | ite _ x y a b => x.LvLt k ∧ y.LvLt k ∧ a.LvLt k ∧ b.LvLt k

theorem eval_append {E : Env} {ctx : List ℕ} (l : List ℕ) :
    ∀ {z : ZE}, z.LvLt ctx.length → z.eval E (ctx ++ l) = z.eval E ctx
  | ofN _, h => by simp only [eval, NE.eval_append l h]
  | prm _, _ => rfl
  | tab _ _, h => by simp only [eval, NE.eval_append l h]
  | add a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | sub a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | mul a b, h => by simp only [eval, eval_append l h.1, eval_append l h.2]
  | ite c x y a b, h => by
    simp only [eval, NE.eval_append l h.1, NE.eval_append l h.2.1, eval_append l h.2.2.1,
      eval_append l h.2.2.2]

end ZE

/-! ### Expression templates -/

/-- **Expression templates**: the constructors of `WExp`, `sumE` over a range (binding a loop
variable), conditionals and `let` (binding a loop variable to a value). -/
inductive TE where
  | var : NE → TE
  | cst : ZE → TE
  | add : TE → TE → TE
  | sub : TE → TE → TE
  | mul : TE → TE → TE
  | sar : TE → NE → TE
  | sum : NE → TE → TE
  | ite : Cmp → NE → NE → TE → TE → TE
  | letN : NE → TE → TE

namespace TE

/-- The expression. -/
def eval (E : Env) (ctx : List ℕ) : TE → WExp
  | var a => .var (a.eval E ctx)
  | cst z => .cst (z.eval E ctx)
  | add x y => .add (x.eval E ctx) (y.eval E ctx)
  | sub x y => .sub (x.eval E ctx) (y.eval E ctx)
  | mul x y => .mul (x.eval E ctx) (y.eval E ctx)
  | sar x c => .sar (x.eval E ctx) (c.eval E ctx)
  | sum m t => sumE ((List.range (m.eval E ctx)).map fun r => t.eval E (ctx ++ [r]))
  | ite c x y a b => c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx)
  | letN a t => t.eval E (ctx ++ [a.eval E ctx])

/-- **The counted expression**, every variable shifted by `b`. -/
def evalC (E : Env) (b : ℕ) (ctx : List ℕ) : TE → Cnt WExp
  | var a => do
    let u ← a.evalC E ctx
    let v ← addN u b
    pure (.var v)
  | cst z => do
    let c ← z.evalC E ctx
    pure (.cst c)
  | add x y => do
    let p ← x.evalC E b ctx
    let q ← y.evalC E b ctx
    pure (.add p q)
  | sub x y => do
    let p ← x.evalC E b ctx
    let q ← y.evalC E b ctx
    pure (.sub p q)
  | mul x y => do
    let p ← x.evalC E b ctx
    let q ← y.evalC E b ctx
    pure (.mul p q)
  | sar x c => do
    let p ← x.evalC E b ctx
    let k ← c.evalC E ctx
    pure (.sar p k)
  | sum m t => do
    let k ← m.evalC E ctx
    let l ← mapRC (fun r => t.evalC E b (ctx ++ [r])) 0 k
    pure (sumE l)
  | ite c x y a₁ a₂ => do
    let u ← x.evalC E ctx
    let v ← y.evalC E ctx
    let s ← c.testC u v
    if s then a₁.evalC E b ctx else a₂.evalC E b ctx
  | letN a t => do
    let v ← a.evalC E ctx
    t.evalC E b (ctx ++ [v])

theorem evalC_val (E : Env) (b : ℕ) : ∀ (t : TE) (ctx : List ℕ),
    (t.evalC E b ctx).val = (t.eval E ctx).shift b
  | var a, ctx => by simp only [evalC, val_bind, addN_val, val_pure, NE.evalC_val, eval, shift]
  | cst z, ctx => by simp only [evalC, val_bind, val_pure, ZE.evalC_val, eval, shift]
  | add x y, ctx => by
    simp only [evalC, val_bind, val_pure, evalC_val E b x, evalC_val E b y, eval, shift]
  | sub x y, ctx => by
    simp only [evalC, val_bind, val_pure, evalC_val E b x, evalC_val E b y, eval, shift]
  | mul x y, ctx => by
    simp only [evalC, val_bind, val_pure, evalC_val E b x, evalC_val E b y, eval, shift]
  | sar x c, ctx => by
    simp only [evalC, val_bind, val_pure, evalC_val E b x, NE.evalC_val, eval, shift]
  | sum m t, ctx => by
    simp only [evalC, val_bind, val_pure, NE.evalC_val, mapRC_val, evalC_val E b t, eval,
      shift_sumE, List.map_map, ← List.range_eq_range']
    rfl
  | ite c x y a₁ a₂, ctx => by
    simp only [evalC, val_bind, Cmp.testC_val, NE.evalC_val, eval, Cmp.sel]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact evalC_val E b a₁ ctx
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact evalC_val E b a₂ ctx
  | letN a t, ctx => by simp only [evalC, val_bind, NE.evalC_val, evalC_val E b t, eval]

/-- The number of operations, the loop counts bounded through `vb`. -/
def ob (E : Env) : List ℕ → TE → ℕ
  | _, var a => a.ob + 1
  | _, cst z => z.ob
  | bctx, add x y => x.ob E bctx + y.ob E bctx
  | bctx, sub x y => x.ob E bctx + y.ob E bctx
  | bctx, mul x y => x.ob E bctx + y.ob E bctx
  | bctx, sar x c => x.ob E bctx + c.ob
  | bctx, sum m t => m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)
  | bctx, ite _ x y a b => x.ob + y.ob + 1 + a.ob E bctx + b.ob E bctx
  | bctx, letN a t => a.ob + t.ob E (bctx ++ [a.vb E bctx])

/-- Every intermediate number is below `2^Z`. -/
def Lt (E : Env) (Z : ℕ) : List ℕ → TE → Prop
  | ctx, var a => a.Lt E ctx Z
  | ctx, cst z => z.Lt E ctx Z
  | ctx, add x y => x.Lt E Z ctx ∧ y.Lt E Z ctx
  | ctx, sub x y => x.Lt E Z ctx ∧ y.Lt E Z ctx
  | ctx, mul x y => x.Lt E Z ctx ∧ y.Lt E Z ctx
  | ctx, sar x c => x.Lt E Z ctx ∧ c.Lt E ctx Z
  | ctx, sum m t => m.Lt E ctx Z ∧ ∀ r < m.eval E ctx, t.Lt E Z (ctx ++ [r])
  | ctx, ite _ x y a b => x.Lt E ctx Z ∧ y.Lt E ctx Z ∧ a.Lt E Z ctx ∧ b.Lt E Z ctx
  | ctx, letN a t => a.Lt E ctx Z ∧ t.Lt E Z (ctx ++ [a.eval E ctx])

/-- **The cost of an expression template.** -/
theorem cost_le (E : Env) (hT : E.TabOK) {b Z : ℕ} (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) :
    ∀ (t : TE) (ctx bctx : List ℕ),
    Bnd ctx bctx → t.Lt E Z ctx → (t.evalC E b ctx).cost ≤ t.ob E bctx * cB Z
  | var a, ctx, bctx, _, h => by
    have h1 := NE.cost_le E ctx a h
    have h2 := cN_le_cB (NE.lt_root h) hb
    simp only [evalC, cost_bind, addN_cost, cost_pure, NE.evalC_val, ob]
    rw [add_mul, one_mul]
    omega
  | cst z, ctx, bctx, _, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact ZE.cost_le E ctx z h
  | add x y, ctx, bctx, hB, h => by
    have h1 := cost_le E hT hZ hb x ctx bctx hB h.1
    have h2 := cost_le E hT hZ hb y ctx bctx hB h.2
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    rw [add_mul]; omega
  | sub x y, ctx, bctx, hB, h => by
    have h1 := cost_le E hT hZ hb x ctx bctx hB h.1
    have h2 := cost_le E hT hZ hb y ctx bctx hB h.2
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    rw [add_mul]; omega
  | mul x y, ctx, bctx, hB, h => by
    have h1 := cost_le E hT hZ hb x ctx bctx hB h.1
    have h2 := cost_le E hT hZ hb y ctx bctx hB h.2
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    rw [add_mul]; omega
  | sar x c, ctx, bctx, hB, h => by
    have h1 := cost_le E hT hZ hb x ctx bctx hB h.1
    have h2 := NE.cost_le E ctx c h.2
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    rw [add_mul]; omega
  | sum m t, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := mapRC_cost_le (f := fun r => t.evalC E b (ctx ++ [r]))
      (c := t.ob E (bctx ++ [m.vb E bctx]) * cB Z) hZ 0 (m.eval E ctx) (by omega)
      (fun r _ hr => cost_le E hT hZ hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega))
        (h.2 r (by omega)))
    simp only [evalC, cost_bind, cost_pure, add_zero, NE.evalC_val, ob]
    have h3 : m.eval E ctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) ≤
        m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Z =
        m.ob * cB Z + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := by ring
    omega
  | ite c x y a₁ a₂, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx x h.1
    have h2 := NE.cost_le E ctx y h.2.1
    have h3 := cost_le E hT hZ hb a₁ ctx bctx hB h.2.2.1
    have h4 := cost_le E hT hZ hb a₂ ctx bctx hB h.2.2.2
    have h5 := cN_le_cB (NE.lt_root h.1) (NE.lt_root h.2.1)
    simp only [evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, NE.evalC_val, ob]
    have e : (x.ob + y.ob + 1 + a₁.ob E bctx + a₂.ob E bctx) * cB Z =
        x.ob * cB Z + y.ob * cB Z + cB Z + a₁.ob E bctx * cB Z + a₂.ob E bctx * cB Z := by ring
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; omega
  | letN a t, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx a h.1
    have h2 := cost_le E hT hZ hb t (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx])
      (hB.snoc (NE.eval_le_vb hT hB a)) h.2
    simp only [evalC, cost_bind, NE.evalC_val, ob]
    rw [add_mul]; omega

/-- The crude bound of every intermediate number. -/
def cdA : List (ℕ × ℕ) → TE → ℕ × ℕ
  | bcd, var a => a.cdA bcd
  | bcd, cst z => z.cdA bcd
  | bcd, add x y => pmax (x.cdA bcd) (y.cdA bcd)
  | bcd, sub x y => pmax (x.cdA bcd) (y.cdA bcd)
  | bcd, mul x y => pmax (x.cdA bcd) (y.cdA bcd)
  | bcd, sar x c => pmax (x.cdA bcd) (c.cdA bcd)
  | bcd, sum m t => pmax (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
  | bcd, ite _ x y a b => pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
  | bcd, letN a t => pmax (a.cdA bcd) (t.cdA (bcd ++ [a.cd bcd]))

/-- **The crude bound gives the bound below `2^Z`.** -/
theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) :
    ∀ (t : TE) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD M ctx bcd →
      bd M (t.cdA bcd) < 2 ^ Z → t.Lt E Z ctx
  | var a, ctx, bcd, h, hb => NE.lt_of_cdA hM hE.1 h a hb
  | cst z, ctx, bcd, h, hb => ZE.lt_of_cdA hM hE h z hb
  | add x y, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (x.cdA bcd) (y.cdA bcd)
    have h2 := bd_le_pmax_right hM (x.cdA bcd) (y.cdA bcd)
    simp only [cdA] at hb
    exact ⟨lt_of_cdA hM hE x ctx bcd h (by omega), lt_of_cdA hM hE y ctx bcd h (by omega)⟩
  | sub x y, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (x.cdA bcd) (y.cdA bcd)
    have h2 := bd_le_pmax_right hM (x.cdA bcd) (y.cdA bcd)
    simp only [cdA] at hb
    exact ⟨lt_of_cdA hM hE x ctx bcd h (by omega), lt_of_cdA hM hE y ctx bcd h (by omega)⟩
  | mul x y, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (x.cdA bcd) (y.cdA bcd)
    have h2 := bd_le_pmax_right hM (x.cdA bcd) (y.cdA bcd)
    simp only [cdA] at hb
    exact ⟨lt_of_cdA hM hE x ctx bcd h (by omega), lt_of_cdA hM hE y ctx bcd h (by omega)⟩
  | sar x c, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (x.cdA bcd) (c.cdA bcd)
    have h2 := bd_le_pmax_right hM (x.cdA bcd) (c.cdA bcd)
    simp only [cdA] at hb
    exact ⟨lt_of_cdA hM hE x ctx bcd h (by omega), NE.lt_of_cdA hM hE.1 h c (by omega)⟩
  | sum m t, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
    have h2 := bd_le_pmax_right hM (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
    simp only [cdA] at hb
    refine ⟨NE.lt_of_cdA hM hE.1 h m (by omega), fun r hr => ?_⟩
    exact lt_of_cdA hM hE t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hM hE.1 h m))) (by omega)
  | ite c x y a b, ctx, bcd, h, hb => by
    simp only [cdA] at hb
    have h2 := bd_le_pmax_left hM (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
    have h3 := bd_le_pmax_right hM (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
    have h4 := bd_le_pmax_left hM (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))
    have h5 := bd_le_pmax_right hM (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd))
    have h6 := bd_le_pmax_left hM (a.cdA bcd) (b.cdA bcd)
    have h7 := bd_le_pmax_right hM (a.cdA bcd) (b.cdA bcd)
    exact ⟨NE.lt_of_cdA hM hE.1 h x (by omega), NE.lt_of_cdA hM hE.1 h y (by omega),
      lt_of_cdA hM hE a ctx bcd h (by omega), lt_of_cdA hM hE b ctx bcd h (by omega)⟩
  | letN a t, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (a.cdA bcd) (t.cdA (bcd ++ [a.cd bcd]))
    have h2 := bd_le_pmax_right hM (a.cdA bcd) (t.cdA (bcd ++ [a.cd bcd]))
    simp only [cdA] at hb
    exact ⟨NE.lt_of_cdA hM hE.1 h a (by omega), lt_of_cdA hM hE t (ctx ++ [a.eval E ctx])
      (bcd ++ [a.cd bcd]) (h.snoc (NE.eval_le_cd hM hE.1 h a)) (by omega)⟩

/-- **The cost of an expression template from its crude bound.** -/
theorem cost_le_of_cdA {E : Env} {M Z b : ℕ} (t : TE) (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK)
    (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) (h : bd M (t.cdA []) < 2 ^ Z) :
    (t.evalC E b []).cost ≤ t.ob E [] * cB Z :=
  cost_le E hT hZ hb t [] [] Bnd.nil (lt_of_cdA hM hE t [] [] (BndCD.nil M) h)

end TE

/-! ### Program templates -/

/-- **Program templates**: `List.ofFn` over a range (binding a loop variable), concatenation and
`let`. -/
inductive PE where
  | nil : PE
  | one : TE → PE
  | app : PE → PE → PE
  | ofFn : NE → TE → PE
  | letN : NE → PE → PE

namespace PE

/-- The program. -/
def eval (E : Env) : List ℕ → PE → List WExp
  | _, nil => []
  | ctx, one t => [t.eval E ctx]
  | ctx, app p q => p.eval E ctx ++ q.eval E ctx
  | ctx, ofFn m t => (List.range (m.eval E ctx)).map fun u => t.eval E (ctx ++ [u])
  | ctx, letN a q => q.eval E (ctx ++ [a.eval E ctx])

/-- **The counted program**, every variable shifted by `b`. -/
def evalC (E : Env) (b : ℕ) : List ℕ → PE → Cnt (List WExp)
  | _, nil => pure []
  | ctx, one t => do
    let e ← t.evalC E b ctx
    pure [e]
  | ctx, app p q => do
    let x ← p.evalC E b ctx
    let y ← q.evalC E b ctx
    pure (x ++ y)
  | ctx, ofFn m t => do
    let k ← m.evalC E ctx
    mapRC (fun u => t.evalC E b (ctx ++ [u])) 0 k
  | ctx, letN a q => do
    let v ← a.evalC E ctx
    q.evalC E b (ctx ++ [v])

theorem evalC_val (E : Env) (b : ℕ) : ∀ (q : PE) (ctx : List ℕ),
    (q.evalC E b ctx).val = (q.eval E ctx).map (shift b)
  | nil, _ => rfl
  | one t, ctx => by simp only [evalC, val_bind, val_pure, TE.evalC_val, eval, List.map_cons,
      List.map_nil]
  | app p q, ctx => by
    simp only [evalC, val_bind, val_pure, evalC_val E b p, evalC_val E b q, eval, List.map_append]
  | ofFn m t, ctx => by
    simp only [evalC, val_bind, NE.evalC_val, mapRC_val, TE.evalC_val, eval, List.map_map,
      ← List.range_eq_range']
    rfl
  | letN a q, ctx => by simp only [evalC, val_bind, NE.evalC_val, evalC_val E b q, eval]

/-- The counted program without shift. -/
theorem evalC_val_zero (E : Env) (q : PE) (ctx : List ℕ) :
    (q.evalC E 0 ctx).val = q.eval E ctx := by
  rw [evalC_val, map_shift_zero]

/-- The number of operations. -/
def ob (E : Env) : List ℕ → PE → ℕ
  | _, nil => 0
  | bctx, one t => t.ob E bctx
  | bctx, app p q => p.ob E bctx + q.ob E bctx
  | bctx, ofFn m t => m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)
  | bctx, letN a q => a.ob + q.ob E (bctx ++ [a.vb E bctx])

/-- Every intermediate number is below `2^Z`. -/
def Lt (E : Env) (Z : ℕ) : List ℕ → PE → Prop
  | _, nil => True
  | ctx, one t => t.Lt E Z ctx
  | ctx, app p q => p.Lt E Z ctx ∧ q.Lt E Z ctx
  | ctx, ofFn m t => m.Lt E ctx Z ∧ ∀ u < m.eval E ctx, t.Lt E Z (ctx ++ [u])
  | ctx, letN a q => a.Lt E ctx Z ∧ q.Lt E Z (ctx ++ [a.eval E ctx])

/-- **The cost of a program template.** -/
theorem cost_le (E : Env) (hT : E.TabOK) {b Z : ℕ} (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) :
    ∀ (q : PE) (ctx bctx : List ℕ),
    Bnd ctx bctx → q.Lt E Z ctx → (q.evalC E b ctx).cost ≤ q.ob E bctx * cB Z
  | nil, _, _, _, _ => by simp [evalC]
  | one t, ctx, bctx, hB, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact TE.cost_le E hT hZ hb t ctx bctx hB h
  | app p q, ctx, bctx, hB, h => by
    have h1 := cost_le E hT hZ hb p ctx bctx hB h.1
    have h2 := cost_le E hT hZ hb q ctx bctx hB h.2
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    rw [add_mul]; omega
  | ofFn m t, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := mapRC_cost_le (f := fun u => t.evalC E b (ctx ++ [u]))
      (c := t.ob E (bctx ++ [m.vb E bctx]) * cB Z) hZ 0 (m.eval E ctx) (by omega)
      (fun r _ hr => TE.cost_le E hT hZ hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega))
        (h.2 r (by omega)))
    simp only [evalC, cost_bind, NE.evalC_val, ob]
    have h3 : m.eval E ctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) ≤
        m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Z =
        m.ob * cB Z + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := by ring
    omega
  | letN a q, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx a h.1
    have h2 := cost_le E hT hZ hb q (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx])
      (hB.snoc (NE.eval_le_vb hT hB a)) h.2
    simp only [evalC, cost_bind, NE.evalC_val, ob]
    rw [add_mul]; omega

/-- The crude bound of every intermediate number. -/
def cdA : List (ℕ × ℕ) → PE → ℕ × ℕ
  | _, nil => (0, 0)
  | bcd, one t => t.cdA bcd
  | bcd, app p q => pmax (p.cdA bcd) (q.cdA bcd)
  | bcd, ofFn m t => pmax (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
  | bcd, letN a q => pmax (a.cdA bcd) (q.cdA (bcd ++ [a.cd bcd]))

theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) :
    ∀ (q : PE) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD M ctx bcd →
      bd M (q.cdA bcd) < 2 ^ Z → q.Lt E Z ctx
  | nil, _, _, _, _ => trivial
  | one t, ctx, bcd, h, hb => TE.lt_of_cdA hM hE t ctx bcd h hb
  | app p q, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (p.cdA bcd) (q.cdA bcd)
    have h2 := bd_le_pmax_right hM (p.cdA bcd) (q.cdA bcd)
    simp only [cdA] at hb
    exact ⟨lt_of_cdA hM hE p ctx bcd h (by omega), lt_of_cdA hM hE q ctx bcd h (by omega)⟩
  | ofFn m t, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
    have h2 := bd_le_pmax_right hM (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
    simp only [cdA] at hb
    refine ⟨NE.lt_of_cdA hM hE.1 h m (by omega), fun r hr => ?_⟩
    exact TE.lt_of_cdA hM hE t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hM hE.1 h m))) (by omega)
  | letN a q, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (a.cdA bcd) (q.cdA (bcd ++ [a.cd bcd]))
    have h2 := bd_le_pmax_right hM (a.cdA bcd) (q.cdA (bcd ++ [a.cd bcd]))
    simp only [cdA] at hb
    exact ⟨NE.lt_of_cdA hM hE.1 h a (by omega), lt_of_cdA hM hE q (ctx ++ [a.eval E ctx])
      (bcd ++ [a.cd bcd]) (h.snoc (NE.eval_le_cd hM hE.1 h a)) (by omega)⟩

/-- **The cost of a program template from its crude bound**: at most `ob · cB Z` as soon as the
crude bound `(C, D) = cdA` of the template satisfies `C · M^D < 2^Z`, the parameters being at most
`M`. -/
theorem cost_le_of_cdA {E : Env} {M Z b : ℕ} (q : PE) (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK)
    (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) (h : bd M (q.cdA []) < 2 ^ Z) :
    (q.evalC E b []).cost ≤ q.ob E [] * cB Z :=
  cost_le E hT hZ hb q [] [] Bnd.nil (lt_of_cdA hM hE q [] [] (BndCD.nil M) h)

end PE

/-! ### Tables from lists -/

/-- The maximum of a list of natural numbers. -/
def lmax : List ℕ → ℕ
  | [] => 0
  | x :: l => max x (lmax l)

theorem getD_le_lmax : ∀ (l : List ℕ) (i : ℕ), l.getD i 0 ≤ lmax l
  | [], _ => by simp
  | x :: l, 0 => by simp [lmax]
  | x :: l, i + 1 => by
    simp only [List.getD_cons_succ, lmax]
    exact (getD_le_lmax l i).trans (le_max_right _ _)

theorem lmax_le {B : ℕ} : ∀ {l : List ℕ}, (∀ x ∈ l, x ≤ B) → lmax l ≤ B
  | [], _ => Nat.zero_le _
  | x :: l, h => max_le (h x (by simp)) (lmax_le fun y hy => h y (by simp [hy]))

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) {m i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp

theorem getD_map_range_le {f : ℕ → ℕ} {m B : ℕ} (h : ∀ i < m, f i ≤ B) (i : ℕ) :
    ((List.range m).map f).getD i 0 ≤ B := by
  by_cases hi : i < m
  · rw [getD_map_range _ _ hi]; exact h i hi
  · rw [List.getD_eq_default _ _ (by simpa using hi)]; exact Nat.zero_le _

end Gen

end LinearQuerySynthesis
