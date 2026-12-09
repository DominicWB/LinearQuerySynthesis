/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.Tmpl
import LinearQuerySynthesis.Refined.LetTools
import LinearQuerySynthesis.Refined.XCompose

set_option autoImplicit false

/-!
# Counted generation for the refined oracle: templates of extended let-programs

The templates of `Gen.Tmpl` (`NE`, `ZE`, `TE`, `PE`) produce word programs whose sums are the
right-nested `sumE`. The programs of the refined oracle use the left-nested sums `sumF` and the
extended entries `XE` (division and square root). This module adds:

* `RT.RE`: expression templates with both kinds of sums;
* `RT.XT`: entry templates (`XE.e`, `XE.div`, `XE.sqrt`, conditionals);
* `RT.XP`: program templates (`List.ofFn` over a range, concatenation, `let`, and concatenation
  of a program over a range).

As for `Gen.Tmpl`, the counted interpreters (`evalC`) charge every arithmetic operation, including
the loop counters and the shift of every variable by the offset `b`; `*.evalC_val` gives their
values and `*.cost_le_of_cdA` bounds their costs by `ob · cB Z` when the crude bound `C · M^D`
computed from the template is below `2^Z`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RT

open Exec SLC SLC.WExp Gen XC

/-! ### Left-nested sums -/

/-- The left-nested sum continued from `acc` over the terms `g u, …, g (u + k - 1)`. -/
def sumFrom (g : ℕ → WExp) : ℕ → ℕ → WExp → WExp
  | _, 0, acc => acc
  | u, k + 1, acc => sumFrom g (u + 1) k (.add acc (g u))

theorem sumFrom_sumF (g : ℕ → WExp) : ∀ (k u : ℕ), sumFrom g u k (XC.sumF u g) = XC.sumF (u + k) g
  | 0, u => rfl
  | k + 1, u => by
    show sumFrom g (u + 1) k (XC.sumF (u + 1) g) = _
    rw [sumFrom_sumF g k (u + 1)]
    congr 1
    omega

theorem sumF_eq_sumFrom (g : ℕ → WExp) (k : ℕ) : XC.sumF k g = sumFrom g 0 k (.cst 0) := by
  have h := sumFrom_sumF g k 0
  rw [Nat.zero_add] at h
  exact h.symm

theorem shift_sumF (b : ℕ) (g : ℕ → WExp) :
    ∀ k : ℕ, (XC.sumF k g).shift b = XC.sumF k (fun r => (g r).shift b)
  | 0 => rfl
  | k + 1 => by simp only [XC.sumF, shift, shift_sumF b g k]

/-- The counted left-nested sum: `f u, …, f (u + k - 1)` added to `acc`, one increment per step. -/
def sumFC (f : ℕ → Cnt WExp) : ℕ → ℕ → WExp → Cnt WExp
  | _, 0, acc => pure acc
  | u, k + 1, acc => do
    let x ← f u
    let u' ← addN u 1
    sumFC f u' k (.add acc x)

theorem sumFC_val (f : ℕ → Cnt WExp) : ∀ (u k : ℕ) (acc : WExp),
    (sumFC f u k acc).val = sumFrom (fun r => (f r).val) u k acc
  | _, 0, _ => rfl
  | u, k + 1, acc => by
    simp only [sumFC, val_bind, addN_val]
    exact sumFC_val f (u + 1) k _

theorem sumFC_cost_le {f : ℕ → Cnt WExp} {c Z : ℕ} (hZ : 1 ≤ Z) : ∀ (u k : ℕ) (acc : WExp),
    u + k < 2 ^ Z → (∀ r, u ≤ r → r < u + k → (f r).cost ≤ c) →
    (sumFC f u k acc).cost ≤ k * (c + cB Z)
  | _, 0, _, _, _ => by simp [sumFC]
  | u, k + 1, acc, h, hf => by
    have h1 := hf u le_rfl (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ)
    have ih := sumFC_cost_le hZ (u + 1) k (.add acc (f u).val) (by omega)
      (fun r hr hr' => hf r (by omega) (by omega))
    simp only [sumFC, cost_bind, addN_cost, addN_val]
    rw [add_one_mul]
    omega

/-! ### Expression templates -/

/-- **Expression templates** of the refined programs: the `WExp` constructors, the right-nested
sum `sumE` and the left-nested sum `sumF` over a range (binding a loop variable), conditionals and
`let`. -/
inductive RE where
  | var : NE → RE
  | cst : ZE → RE
  | add : RE → RE → RE
  | sub : RE → RE → RE
  | mul : RE → RE → RE
  | sar : RE → NE → RE
  | sumE : NE → RE → RE
  | sumF : NE → RE → RE
  | ite : Cmp → NE → NE → RE → RE → RE
  | letN : NE → RE → RE

namespace RE

/-- The expression. -/
def eval (E : Env) (ctx : List ℕ) : RE → WExp
  | var a => .var (a.eval E ctx)
  | cst z => .cst (z.eval E ctx)
  | add x y => .add (x.eval E ctx) (y.eval E ctx)
  | sub x y => .sub (x.eval E ctx) (y.eval E ctx)
  | mul x y => .mul (x.eval E ctx) (y.eval E ctx)
  | sar x c => .sar (x.eval E ctx) (c.eval E ctx)
  | sumE m t => SLC.WExp.sumE ((List.range (m.eval E ctx)).map fun r => t.eval E (ctx ++ [r]))
  | sumF m t => XC.sumF (m.eval E ctx) fun r => t.eval E (ctx ++ [r])
  | ite c x y a b => c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx)
  | letN a t => t.eval E (ctx ++ [a.eval E ctx])

/-- **The counted expression**, every variable shifted by `b`. -/
def evalC (E : Env) (b : ℕ) (ctx : List ℕ) : RE → Cnt WExp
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
  | sumE m t => do
    let k ← m.evalC E ctx
    let l ← mapRC (fun r => t.evalC E b (ctx ++ [r])) 0 k
    pure (SLC.WExp.sumE l)
  | sumF m t => do
    let k ← m.evalC E ctx
    sumFC (fun r => t.evalC E b (ctx ++ [r])) 0 k (.cst 0)
  | ite c x y a₁ a₂ => do
    let u ← x.evalC E ctx
    let v ← y.evalC E ctx
    let s ← c.testC u v
    if s then a₁.evalC E b ctx else a₂.evalC E b ctx
  | letN a t => do
    let v ← a.evalC E ctx
    t.evalC E b (ctx ++ [v])

theorem evalC_val (E : Env) (b : ℕ) : ∀ (t : RE) (ctx : List ℕ),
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
  | sumE m t, ctx => by
    simp only [evalC, val_bind, val_pure, NE.evalC_val, mapRC_val, evalC_val E b t, eval,
      shift_sumE, List.map_map, ← List.range_eq_range']
    rfl
  | sumF m t, ctx => by
    simp only [evalC, val_bind, NE.evalC_val, sumFC_val, evalC_val E b t, eval]
    rw [shift_sumF, sumF_eq_sumFrom]
  | ite c x y a₁ a₂, ctx => by
    simp only [evalC, val_bind, Cmp.testC_val, NE.evalC_val, eval, Cmp.sel]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact evalC_val E b a₁ ctx
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact evalC_val E b a₂ ctx
  | letN a t, ctx => by simp only [evalC, val_bind, NE.evalC_val, evalC_val E b t, eval]

/-- The number of operations, the loop counts bounded through `vb`. -/
def ob (E : Env) : List ℕ → RE → ℕ
  | _, var a => a.ob + 1
  | _, cst z => z.ob
  | bctx, add x y => x.ob E bctx + y.ob E bctx
  | bctx, sub x y => x.ob E bctx + y.ob E bctx
  | bctx, mul x y => x.ob E bctx + y.ob E bctx
  | bctx, sar x c => x.ob E bctx + c.ob
  | bctx, sumE m t => m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)
  | bctx, sumF m t => m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)
  | bctx, ite _ x y a b => x.ob + y.ob + 1 + a.ob E bctx + b.ob E bctx
  | bctx, letN a t => a.ob + t.ob E (bctx ++ [a.vb E bctx])

/-- Every intermediate number is below `2^Z`. -/
def Lt (E : Env) (Z : ℕ) : List ℕ → RE → Prop
  | ctx, var a => a.Lt E ctx Z
  | ctx, cst z => z.Lt E ctx Z
  | ctx, add x y => x.Lt E Z ctx ∧ y.Lt E Z ctx
  | ctx, sub x y => x.Lt E Z ctx ∧ y.Lt E Z ctx
  | ctx, mul x y => x.Lt E Z ctx ∧ y.Lt E Z ctx
  | ctx, sar x c => x.Lt E Z ctx ∧ c.Lt E ctx Z
  | ctx, sumE m t => m.Lt E ctx Z ∧ ∀ r < m.eval E ctx, t.Lt E Z (ctx ++ [r])
  | ctx, sumF m t => m.Lt E ctx Z ∧ ∀ r < m.eval E ctx, t.Lt E Z (ctx ++ [r])
  | ctx, ite _ x y a b => x.Lt E ctx Z ∧ y.Lt E ctx Z ∧ a.Lt E Z ctx ∧ b.Lt E Z ctx
  | ctx, letN a t => a.Lt E ctx Z ∧ t.Lt E Z (ctx ++ [a.eval E ctx])

/-- **The cost of an expression template.** -/
theorem cost_le (E : Env) (hT : E.TabOK) {b Z : ℕ} (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) :
    ∀ (t : RE) (ctx bctx : List ℕ),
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
  | sumE m t, ctx, bctx, hB, h => by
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
  | sumF m t, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := sumFC_cost_le (f := fun r => t.evalC E b (ctx ++ [r]))
      (c := t.ob E (bctx ++ [m.vb E bctx]) * cB Z) hZ 0 (m.eval E ctx) (.cst 0) (by omega)
      (fun r _ hr => cost_le E hT hZ hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega))
        (h.2 r (by omega)))
    simp only [evalC, cost_bind, NE.evalC_val, ob]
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
def cdA : List (ℕ × ℕ) → RE → ℕ × ℕ
  | bcd, var a => a.cdA bcd
  | bcd, cst z => z.cdA bcd
  | bcd, add x y => pmax (x.cdA bcd) (y.cdA bcd)
  | bcd, sub x y => pmax (x.cdA bcd) (y.cdA bcd)
  | bcd, mul x y => pmax (x.cdA bcd) (y.cdA bcd)
  | bcd, sar x c => pmax (x.cdA bcd) (c.cdA bcd)
  | bcd, sumE m t => pmax (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
  | bcd, sumF m t => pmax (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
  | bcd, ite _ x y a b => pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))
  | bcd, letN a t => pmax (a.cdA bcd) (t.cdA (bcd ++ [a.cd bcd]))

/-- **The crude bound gives the bound below `2^Z`.** -/
theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) :
    ∀ (t : RE) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD M ctx bcd →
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
  | sumE m t, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
    have h2 := bd_le_pmax_right hM (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
    simp only [cdA] at hb
    refine ⟨NE.lt_of_cdA hM hE.1 h m (by omega), fun r hr => ?_⟩
    exact lt_of_cdA hM hE t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hM hE.1 h m))) (by omega)
  | sumF m t, ctx, bcd, h, hb => by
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

end RE

/-! ### Entry templates -/

/-- **Entry templates**: a word expression, a division or a square root of variables, and
conditionals. -/
inductive XT where
  | e : RE → XT
  | div : NE → NE → XT
  | sqrt : NE → XT
  | ite : Cmp → NE → NE → XT → XT → XT

namespace XT

/-- The entry. -/
def eval (E : Env) (ctx : List ℕ) : XT → XE
  | e t => .e (t.eval E ctx)
  | div a c => .div (a.eval E ctx) (c.eval E ctx)
  | sqrt a => .sqrt (a.eval E ctx)
  | ite c x y a b => c.sel (x.eval E ctx) (y.eval E ctx) (a.eval E ctx) (b.eval E ctx)

/-- **The counted entry**, every variable shifted by `b`. -/
def evalC (E : Env) (b : ℕ) (ctx : List ℕ) : XT → Cnt XE
  | e t => do
    let x ← t.evalC E b ctx
    pure (.e x)
  | div a c => do
    let u ← a.evalC E ctx
    let v ← c.evalC E ctx
    let u' ← addN u b
    let v' ← addN v b
    pure (.div u' v')
  | sqrt a => do
    let u ← a.evalC E ctx
    let u' ← addN u b
    pure (.sqrt u')
  | ite c x y a₁ a₂ => do
    let u ← x.evalC E ctx
    let v ← y.evalC E ctx
    let s ← c.testC u v
    if s then a₁.evalC E b ctx else a₂.evalC E b ctx

theorem evalC_val (E : Env) (b : ℕ) : ∀ (t : XT) (ctx : List ℕ),
    (t.evalC E b ctx).val = (t.eval E ctx).shift b
  | e t, ctx => by simp only [evalC, val_bind, val_pure, RE.evalC_val, eval, XE.shift]
  | div a c, ctx => by simp only [evalC, val_bind, val_pure, addN_val, NE.evalC_val, eval, XE.shift]
  | sqrt a, ctx => by simp only [evalC, val_bind, val_pure, addN_val, NE.evalC_val, eval, XE.shift]
  | ite c x y a₁ a₂, ctx => by
    simp only [evalC, val_bind, Cmp.testC_val, NE.evalC_val, eval, Cmp.sel]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact evalC_val E b a₁ ctx
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact evalC_val E b a₂ ctx

/-- The number of operations. -/
def ob (E : Env) : List ℕ → XT → ℕ
  | bctx, e t => t.ob E bctx
  | _, div a c => a.ob + c.ob + 2
  | _, sqrt a => a.ob + 1
  | bctx, ite _ x y a b => x.ob + y.ob + 1 + a.ob E bctx + b.ob E bctx

/-- Every intermediate number is below `2^Z`. -/
def Lt (E : Env) (Z : ℕ) : List ℕ → XT → Prop
  | ctx, e t => t.Lt E Z ctx
  | ctx, div a c => a.Lt E ctx Z ∧ c.Lt E ctx Z
  | ctx, sqrt a => a.Lt E ctx Z
  | ctx, ite _ x y a b => x.Lt E ctx Z ∧ y.Lt E ctx Z ∧ a.Lt E Z ctx ∧ b.Lt E Z ctx

theorem cost_le (E : Env) (hT : E.TabOK) {b Z : ℕ} (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) :
    ∀ (t : XT) (ctx bctx : List ℕ),
    Bnd ctx bctx → t.Lt E Z ctx → (t.evalC E b ctx).cost ≤ t.ob E bctx * cB Z
  | e t, ctx, bctx, hB, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact RE.cost_le E hT hZ hb t ctx bctx hB h
  | div a c, ctx, bctx, _, h => by
    have h1 := NE.cost_le E ctx a h.1
    have h2 := NE.cost_le E ctx c h.2
    have h3 := cN_le_cB (NE.lt_root h.1) hb
    have h4 := cN_le_cB (NE.lt_root h.2) hb
    simp only [evalC, cost_bind, addN_cost, cost_pure, NE.evalC_val, ob]
    have e : (a.ob + c.ob + 2) * cB Z = a.ob * cB Z + c.ob * cB Z + cB Z + cB Z := by ring
    omega
  | sqrt a, ctx, bctx, _, h => by
    have h1 := NE.cost_le E ctx a h
    have h3 := cN_le_cB (NE.lt_root h) hb
    simp only [evalC, cost_bind, addN_cost, cost_pure, NE.evalC_val, ob]
    rw [add_mul, one_mul]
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

/-- The crude bound of every intermediate number. -/
def cdA : List (ℕ × ℕ) → XT → ℕ × ℕ
  | bcd, e t => t.cdA bcd
  | bcd, div a c => pmax (a.cdA bcd) (c.cdA bcd)
  | bcd, sqrt a => a.cdA bcd
  | bcd, ite _ x y a b => pmax (x.cdA bcd) (pmax (y.cdA bcd) (pmax (a.cdA bcd) (b.cdA bcd)))

theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) :
    ∀ (t : XT) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD M ctx bcd →
      bd M (t.cdA bcd) < 2 ^ Z → t.Lt E Z ctx
  | e t, ctx, bcd, h, hb => RE.lt_of_cdA hM hE t ctx bcd h hb
  | div a c, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (a.cdA bcd) (c.cdA bcd)
    have h2 := bd_le_pmax_right hM (a.cdA bcd) (c.cdA bcd)
    simp only [cdA] at hb
    exact ⟨NE.lt_of_cdA hM hE.1 h a (by omega), NE.lt_of_cdA hM hE.1 h c (by omega)⟩
  | sqrt a, ctx, bcd, h, hb => NE.lt_of_cdA hM hE.1 h a hb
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

end XT

/-! ### Program templates -/

/-- **Program templates**: `List.ofFn` over a range, concatenation, `let`, and the concatenation
of a program template over a range (both binding a loop variable). -/
inductive XP where
  | nil : XP
  | one : XT → XP
  | app : XP → XP → XP
  | ofFn : NE → XT → XP
  | loop : NE → XP → XP
  | letN : NE → XP → XP

namespace XP

/-- The program. -/
def eval (E : Env) : List ℕ → XP → List XE
  | _, nil => []
  | ctx, one t => [t.eval E ctx]
  | ctx, app p q => p.eval E ctx ++ q.eval E ctx
  | ctx, ofFn m t => (List.range (m.eval E ctx)).map fun u => t.eval E (ctx ++ [u])
  | ctx, loop m q => ((List.range (m.eval E ctx)).map fun u => q.eval E (ctx ++ [u])).flatten
  | ctx, letN a q => q.eval E (ctx ++ [a.eval E ctx])

/-- The counted concatenation `f u ++ ⋯ ++ f (u + k - 1)`, one increment per step. -/
def flatRC (f : ℕ → Cnt (List XE)) : ℕ → ℕ → Cnt (List XE)
  | _, 0 => pure []
  | u, k + 1 => do
    let x ← f u
    let u' ← addN u 1
    let r ← flatRC f u' k
    pure (x ++ r)

theorem flatRC_val (f : ℕ → Cnt (List XE)) : ∀ u k,
    (flatRC f u k).val = ((List.range' u k).map fun r => (f r).val).flatten
  | _, 0 => rfl
  | u, k + 1 => by
    simp only [flatRC, val_bind, addN_val, val_pure, flatRC_val f (u + 1) k, List.range'_succ,
      List.map_cons, List.flatten_cons]

/-- The counted program, every variable shifted by `b`. -/
def evalC (E : Env) (b : ℕ) : List ℕ → XP → Cnt (List XE)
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
  | ctx, loop m q => do
    let k ← m.evalC E ctx
    flatRC (fun u => q.evalC E b (ctx ++ [u])) 0 k
  | ctx, letN a q => do
    let v ← a.evalC E ctx
    q.evalC E b (ctx ++ [v])

theorem evalC_val (E : Env) (b : ℕ) : ∀ (q : XP) (ctx : List ℕ),
    (q.evalC E b ctx).val = (q.eval E ctx).map (XE.shift b)
  | nil, _ => rfl
  | one t, ctx => by simp only [evalC, val_bind, val_pure, XT.evalC_val, eval, List.map_cons,
      List.map_nil]
  | app p q, ctx => by
    simp only [evalC, val_bind, val_pure, evalC_val E b p, evalC_val E b q, eval, List.map_append]
  | ofFn m t, ctx => by
    simp only [evalC, val_bind, NE.evalC_val, mapRC_val, XT.evalC_val, eval, List.map_map,
      ← List.range_eq_range']
    rfl
  | loop m q, ctx => by
    simp only [evalC, val_bind, NE.evalC_val, flatRC_val, evalC_val E b q, eval, List.map_flatten,
      List.map_map, ← List.range_eq_range']
    rfl
  | letN a q, ctx => by simp only [evalC, val_bind, NE.evalC_val, evalC_val E b q, eval]

/-- The number of operations. -/
def ob (E : Env) : List ℕ → XP → ℕ
  | _, nil => 0
  | bctx, one t => t.ob E bctx
  | bctx, app p q => p.ob E bctx + q.ob E bctx
  | bctx, ofFn m t => m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)
  | bctx, loop m q => m.ob + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1)
  | bctx, letN a q => a.ob + q.ob E (bctx ++ [a.vb E bctx])

/-- Every intermediate number is below `2^Z`. -/
def Lt (E : Env) (Z : ℕ) : List ℕ → XP → Prop
  | _, nil => True
  | ctx, one t => t.Lt E Z ctx
  | ctx, app p q => p.Lt E Z ctx ∧ q.Lt E Z ctx
  | ctx, ofFn m t => m.Lt E ctx Z ∧ ∀ u < m.eval E ctx, t.Lt E Z (ctx ++ [u])
  | ctx, loop m q => m.Lt E ctx Z ∧ ∀ u < m.eval E ctx, q.Lt E Z (ctx ++ [u])
  | ctx, letN a q => a.Lt E ctx Z ∧ q.Lt E Z (ctx ++ [a.eval E ctx])

theorem flatRC_cost_le {f : ℕ → Cnt (List XE)} {c Z : ℕ} (hZ : 1 ≤ Z) : ∀ u k,
    u + k < 2 ^ Z → (∀ r, u ≤ r → r < u + k → (f r).cost ≤ c) →
    (flatRC f u k).cost ≤ k * (c + cB Z)
  | _, 0, _, _ => by simp [flatRC]
  | u, k + 1, h, hf => by
    have h1 := hf u le_rfl (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (one_lt_two_pow hZ)
    have ih := flatRC_cost_le hZ (u + 1) k (by omega) (fun r hr hr' => hf r (by omega) (by omega))
    simp only [flatRC, cost_bind, addN_cost, addN_val, cost_pure]
    rw [add_one_mul]
    omega

/-- **The cost of a program template.** -/
theorem cost_le (E : Env) (hT : E.TabOK) {b Z : ℕ} (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) :
    ∀ (q : XP) (ctx bctx : List ℕ),
    Bnd ctx bctx → q.Lt E Z ctx → (q.evalC E b ctx).cost ≤ q.ob E bctx * cB Z
  | nil, _, _, _, _ => by simp [evalC]
  | one t, ctx, bctx, hB, h => by
    simp only [evalC, cost_bind, cost_pure, add_zero, ob]
    exact XT.cost_le E hT hZ hb t ctx bctx hB h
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
      (fun r _ hr => XT.cost_le E hT hZ hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx])
        (hB.snoc (by omega)) (h.2 r (by omega)))
    simp only [evalC, cost_bind, NE.evalC_val, ob]
    have h3 : m.eval E ctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) ≤
        m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Z =
        m.ob * cB Z + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := by ring
    omega
  | loop m q, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := flatRC_cost_le (f := fun u => q.evalC E b (ctx ++ [u]))
      (c := q.ob E (bctx ++ [m.vb E bctx]) * cB Z) hZ 0 (m.eval E ctx) (by omega)
      (fun r _ hr => cost_le E hT hZ hb q (ctx ++ [r]) (bctx ++ [m.vb E bctx])
        (hB.snoc (by omega)) (h.2 r (by omega)))
    simp only [evalC, cost_bind, NE.evalC_val, ob]
    have h3 : m.eval E ctx * (q.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) ≤
        m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Z =
        m.ob * cB Z + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) * cB Z + cB Z) := by ring
    omega
  | letN a q, ctx, bctx, hB, h => by
    have h1 := NE.cost_le E ctx a h.1
    have h2 := cost_le E hT hZ hb q (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx])
      (hB.snoc (NE.eval_le_vb hT hB a)) h.2
    simp only [evalC, cost_bind, NE.evalC_val, ob]
    rw [add_mul]; omega

/-- The crude bound of every intermediate number. -/
def cdA : List (ℕ × ℕ) → XP → ℕ × ℕ
  | _, nil => (0, 0)
  | bcd, one t => t.cdA bcd
  | bcd, app p q => pmax (p.cdA bcd) (q.cdA bcd)
  | bcd, ofFn m t => pmax (m.cdA bcd) (t.cdA (bcd ++ [m.cd bcd]))
  | bcd, loop m q => pmax (m.cdA bcd) (q.cdA (bcd ++ [m.cd bcd]))
  | bcd, letN a q => pmax (a.cdA bcd) (q.cdA (bcd ++ [a.cd bcd]))

theorem lt_of_cdA {E : Env} {M Z : ℕ} (hM : 1 ≤ M) (hE : EnvB E M) :
    ∀ (q : XP) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD M ctx bcd →
      bd M (q.cdA bcd) < 2 ^ Z → q.Lt E Z ctx
  | nil, _, _, _, _ => trivial
  | one t, ctx, bcd, h, hb => XT.lt_of_cdA hM hE t ctx bcd h hb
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
    exact XT.lt_of_cdA hM hE t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hM hE.1 h m))) (by omega)
  | loop m q, ctx, bcd, h, hb => by
    have h1 := bd_le_pmax_left hM (m.cdA bcd) (q.cdA (bcd ++ [m.cd bcd]))
    have h2 := bd_le_pmax_right hM (m.cdA bcd) (q.cdA (bcd ++ [m.cd bcd]))
    simp only [cdA] at hb
    refine ⟨NE.lt_of_cdA hM hE.1 h m (by omega), fun r hr => ?_⟩
    exact lt_of_cdA hM hE q (ctx ++ [r]) (bcd ++ [m.cd bcd])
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
theorem cost_le_of_cdA {E : Env} {M Z b : ℕ} (q : XP) (hM : 1 ≤ M) (hE : EnvB E M) (hT : E.TabOK)
    (hZ : 1 ≤ Z) (hb : b < 2 ^ Z) (h : bd M (q.cdA []) < 2 ^ Z) :
    (q.evalC E b []).cost ≤ q.ob E [] * cB Z :=
  cost_le E hT hZ hb q [] [] Bnd.nil (lt_of_cdA hM hE q [] [] (BndCD.nil M) h)

end XP

/-! ### Monotonicity of the operation counts -/

/-- The numbers and the table bounds of `E` are at most those of `E'`. -/
def EnvLe (E E' : Env) : Prop := (∀ i, E.en i ≤ E'.en i) ∧ ∀ t, E.tnB t ≤ E'.tnB t

theorem vb_mono {E E' : Env} (h : EnvLe E E') : ∀ {b b' : List ℕ}, Bnd b b' → ∀ e : NE,
    e.vb E b ≤ e.vb E' b'
  | _, _, _, .lit _ => le_rfl
  | _, _, _, .prm i => h.1 i
  | _, _, hb, .lv i => hb.2 i
  | _, _, _, .tab t _ => h.2 t
  | _, _, hb, .add x y => Nat.add_le_add (vb_mono h hb x) (vb_mono h hb y)
  | _, _, hb, .sub x _ => vb_mono h hb x
  | _, _, hb, .mul x y => Nat.mul_le_mul (vb_mono h hb x) (vb_mono h hb y)
  | _, _, hb, .div x _ => vb_mono h hb x
  | _, _, hb, .mod x _ => vb_mono h hb x
  | _, _, hb, .min x y => min_le_min (vb_mono h hb x) (vb_mono h hb y)
  | _, _, hb, .ite _ _ _ x y => max_le_max (vb_mono h hb x) (vb_mono h hb y)

theorem RE.ob_mono {E E' : Env} (h : EnvLe E E') : ∀ {b b' : List ℕ}, Bnd b b' → ∀ t : RE,
    t.ob E b ≤ t.ob E' b'
  | _, _, _, .var _ => le_rfl
  | _, _, _, .cst _ => le_rfl
  | _, _, hb, .add x y => Nat.add_le_add (RE.ob_mono h hb x) (RE.ob_mono h hb y)
  | _, _, hb, .sub x y => Nat.add_le_add (RE.ob_mono h hb x) (RE.ob_mono h hb y)
  | _, _, hb, .mul x y => Nat.add_le_add (RE.ob_mono h hb x) (RE.ob_mono h hb y)
  | _, _, hb, .sar x _ => Nat.add_le_add (RE.ob_mono h hb x) le_rfl
  | _, _, hb, .sumE m t => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb m)
      (Nat.add_le_add (RE.ob_mono h (hb.snoc (vb_mono h hb m)) t) le_rfl))
  | _, _, hb, .sumF m t => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb m)
      (Nat.add_le_add (RE.ob_mono h (hb.snoc (vb_mono h hb m)) t) le_rfl))
  | _, _, hb, .ite _ _ _ x y => Nat.add_le_add (Nat.add_le_add le_rfl (RE.ob_mono h hb x))
      (RE.ob_mono h hb y)
  | _, _, hb, .letN a t => Nat.add_le_add le_rfl (RE.ob_mono h (hb.snoc (vb_mono h hb a)) t)

theorem XT.ob_mono {E E' : Env} (h : EnvLe E E') {b b' : List ℕ} (hb : Bnd b b') : ∀ t : XT,
    t.ob E b ≤ t.ob E' b'
  | .e t => RE.ob_mono h hb t
  | .div _ _ => le_rfl
  | .sqrt _ => le_rfl
  | .ite _ _ _ x y => Nat.add_le_add (Nat.add_le_add le_rfl (XT.ob_mono h hb x)) (XT.ob_mono h hb y)

theorem XP.ob_mono {E E' : Env} (h : EnvLe E E') : ∀ {b b' : List ℕ}, Bnd b b' → ∀ q : XP,
    q.ob E b ≤ q.ob E' b'
  | _, _, _, .nil => le_rfl
  | _, _, hb, .one t => XT.ob_mono h hb t
  | _, _, hb, .app p q => Nat.add_le_add (XP.ob_mono h hb p) (XP.ob_mono h hb q)
  | _, _, hb, .ofFn m t => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb m)
      (Nat.add_le_add (XT.ob_mono h (hb.snoc (vb_mono h hb m)) t) le_rfl))
  | _, _, hb, .loop m q => Nat.add_le_add le_rfl (Nat.mul_le_mul (vb_mono h hb m)
      (Nat.add_le_add (XP.ob_mono h (hb.snoc (vb_mono h hb m)) q) le_rfl))
  | _, _, hb, .letN a q => Nat.add_le_add le_rfl (XP.ob_mono h (hb.snoc (vb_mono h hb a)) q)


end RT

end Refined

end LinearQuerySynthesis
