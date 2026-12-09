import LinearQuerySynthesis.Consistency.Generation.Camp.D12.Statements

set_option autoImplicit false

/-!
Split-width template cost bounds corresponding to `RT.RE.cost_le`, `RT.XT.cost_le`, `RT.XP.cost_le`
(`LinearQuerySynthesis/Refined/GenTmpl.lean`), `mapRC_cost_le` (`Gen/Tmpl.lean`),
`RT.sumFC_cost_le`, and `RT.XP.flatRC_cost_le`, with:

* the index width `Zs` in place of `Z` for every number template, loop counter and shift;
* the constant arm split on `z.Lt E ctx Zs`: below `2^Zs` it costs `z.ob · cB Zs` (counted in `ob`),
 otherwise `z.ob · cB Zb ≤ S · cB Zb` with `z.ob ≤ szZE z < szRE (.cst z) ≤ S` (`ze_ob_le_sz`);
* non-uniform loop bounds (`*_cost_le_sum`): the wide-constant count `reBg` depends on the loop
 variable, so a loop body costs `c + d r` and the loop `k (c + cB Z) + Σ_r d r`.

**Stronger form** (`evc2_strong`): the bound holds without `1 ≤ Zs` and without `Zs ≤ Zb`. Neither is
used: a loop step `u ↦ u + 1` happens only when `u + 1 ≤ u + k < 2^Zs`, which already gives `1 < 2^Zs`,
and the wide width enters only through `ZE.cost_le` at `Zb`, which needs no relation to `Zs`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12b

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i

/-! ### Sizes bound the operation counts of number and integer templates -/

theorem ne_ob_le_sz : ∀ a : NE, a.ob ≤ szNE a
  | .lit _ => by simp only [NE.ob, szNE]; omega
  | .prm _ => by simp only [NE.ob, szNE]; omega
  | .lv _ => by simp only [NE.ob, szNE]; omega
  | .tab _ i => by have := ne_ob_le_sz i; simp only [NE.ob, szNE]; omega
  | .add a b => by have := ne_ob_le_sz a; have := ne_ob_le_sz b; simp only [NE.ob, szNE]; omega
  | .sub a b => by have := ne_ob_le_sz a; have := ne_ob_le_sz b; simp only [NE.ob, szNE]; omega
  | .mul a b => by have := ne_ob_le_sz a; have := ne_ob_le_sz b; simp only [NE.ob, szNE]; omega
  | .div a b => by have := ne_ob_le_sz a; have := ne_ob_le_sz b; simp only [NE.ob, szNE]; omega
  | .mod a b => by have := ne_ob_le_sz a; have := ne_ob_le_sz b; simp only [NE.ob, szNE]; omega
  | .min a b => by have := ne_ob_le_sz a; have := ne_ob_le_sz b; simp only [NE.ob, szNE]; omega
  | .ite _ x y a b => by
    have := ne_ob_le_sz x; have := ne_ob_le_sz y; have := ne_ob_le_sz a; have := ne_ob_le_sz b
    simp only [NE.ob, szNE]; omega

theorem ze_ob_le_sz : ∀ z : ZE, z.ob ≤ szZE z
  | .ofN a => by have := ne_ob_le_sz a; simp only [ZE.ob, szZE]; omega
  | .prm _ => by simp only [ZE.ob, szZE]; omega
  | .tab _ i => by have := ne_ob_le_sz i; simp only [ZE.ob, szZE]; omega
  | .add a b => by have := ze_ob_le_sz a; have := ze_ob_le_sz b; simp only [ZE.ob, szZE]; omega
  | .sub a b => by have := ze_ob_le_sz a; have := ze_ob_le_sz b; simp only [ZE.ob, szZE]; omega
  | .mul a b => by have := ze_ob_le_sz a; have := ze_ob_le_sz b; simp only [ZE.ob, szZE]; omega
  | .ite _ x y a b => by
    have := ne_ob_le_sz x; have := ne_ob_le_sz y; have := ze_ob_le_sz a; have := ze_ob_le_sz b
    simp only [ZE.ob, szZE]; omega

/-! ### Non-uniform counted loops -/

theorem sum_map_mul (S B : ℕ) (g : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map fun r => S * g r * B).sum = S * (l.map g).sum * B
  | [] => by simp
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_mul S B g l]
    ring

/-- `mapRC` with a body cost `c + d r` depending on the loop variable (no width hypothesis). -/
theorem mapRC_cost_le_sum {α : Type} {f : ℕ → Cnt α} {c Z : ℕ} (d : ℕ → ℕ) : ∀ u k,
    u + k < 2 ^ Z → (∀ r, u ≤ r → r < u + k → (f r).cost ≤ c + d r) →
    (mapRC f u k).cost ≤ k * (c + cB Z) + ((List.range' u k).map d).sum
  | _, 0, _, _ => by simp [mapRC]
  | u, k + 1, h, hf => by
    have h1 := hf u le_rfl (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := mapRC_cost_le_sum (c := c) (Z := Z) d (u + 1) k (by omega) (fun r hr hr' => hf r (by omega) (by omega))
    simp only [mapRC, cost_bind, addN_cost, addN_val, cost_pure, List.range'_succ, List.map_cons,
      List.sum_cons]
    rw [add_one_mul]
    omega

/-- `RT.sumFC` with a body cost `c + d r` depending on the loop variable (no width hypothesis). -/
theorem sumFC_cost_le_sum {f : ℕ → Cnt WExp} {c Z : ℕ} (d : ℕ → ℕ) : ∀ (u k : ℕ) (acc : WExp),
    u + k < 2 ^ Z → (∀ r, u ≤ r → r < u + k → (f r).cost ≤ c + d r) →
    (RT.sumFC f u k acc).cost ≤ k * (c + cB Z) + ((List.range' u k).map d).sum
  | _, 0, _, _, _ => by simp [RT.sumFC]
  | u, k + 1, acc, h, hf => by
    have h1 := hf u le_rfl (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := sumFC_cost_le_sum (c := c) (Z := Z) d (u + 1) k (.add acc (f u).val) (by omega)
      (fun r hr hr' => hf r (by omega) (by omega))
    simp only [RT.sumFC, cost_bind, addN_cost, addN_val, List.range'_succ, List.map_cons, List.sum_cons]
    rw [add_one_mul]
    omega

/-- `RT.XP.flatRC` with a body cost `c + d r` depending on the loop variable (no width hypothesis). -/
theorem flatRC_cost_le_sum {f : ℕ → Cnt (List XE)} {c Z : ℕ} (d : ℕ → ℕ) : ∀ u k,
    u + k < 2 ^ Z → (∀ r, u ≤ r → r < u + k → (f r).cost ≤ c + d r) →
    (RT.XP.flatRC f u k).cost ≤ k * (c + cB Z) + ((List.range' u k).map d).sum
  | _, 0, _, _ => by simp [RT.XP.flatRC]
  | u, k + 1, h, hf => by
    have h1 := hf u le_rfl (by omega)
    have h2 := cN_le_cB (a := u) (b := 1) (Z := Z) (by omega) (by omega)
    have ih := flatRC_cost_le_sum (c := c) (Z := Z) d (u + 1) k (by omega) (fun r hr hr' => hf r (by omega) (by omega))
    simp only [RT.XP.flatRC, cost_bind, addN_cost, addN_val, cost_pure, List.range'_succ, List.map_cons,
      List.sum_cons]
    rw [add_one_mul]
    omega

/-! ### Expression templates -/

/-- **The cost of an expression template at two widths**, any `S ≥ szRE t`. -/
theorem re_cost (E : Env) (hT : E.TabOK) {b Zs Zb : ℕ} (hb : b < 2 ^ Zs) :
    ∀ (t : RT.RE) (ctx bctx : List ℕ) (S : ℕ), Bnd ctx bctx → reLtV E Zs Zb ctx t → szRE t ≤ S →
    (t.evalC E b ctx).cost ≤ t.ob E bctx * cB Zs + S * reBg E Zs ctx t * cB Zb
  | .var a, ctx, bctx, S, _, h, _ => by
    have h1 := NE.cost_le E ctx a h
    have h2 := cN_le_cB (NE.lt_root h) hb
    simp only [RT.RE.evalC, cost_bind, addN_cost, cost_pure, NE.evalC_val, RT.RE.ob, reBg, mul_zero,
      zero_mul, add_zero]
    rw [add_mul, one_mul]
    omega
  | .cst z, ctx, bctx, S, _, h, hS => by
    simp only [szRE] at hS
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero, RT.RE.ob, reBg]
    by_cases hz : z.Lt E ctx Zs
    · simp only [hz, ↓reduceIte, mul_zero, zero_mul, add_zero]
      exact ZE.cost_le E ctx (Z := Zs) z hz
    · simp only [hz, ↓reduceIte, mul_one]
      have h1 := ZE.cost_le E ctx (Z := Zb) z h
      have h2 := ze_ob_le_sz z
      have h3 : z.ob * cB Zb ≤ S * cB Zb := Nat.mul_le_mul_right _ (by omega)
      omega
  | .add x y, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := re_cost E hT hb x ctx bctx S hB h.1 (by omega)
    have h2 := re_cost E hT hb y ctx bctx S hB h.2 (by omega)
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero, RT.RE.ob, reBg]
    have e : (x.ob E bctx + y.ob E bctx) * cB Zs + S * (reBg E Zs ctx x + reBg E Zs ctx y) * cB Zb =
        (x.ob E bctx * cB Zs + S * reBg E Zs ctx x * cB Zb) +
          (y.ob E bctx * cB Zs + S * reBg E Zs ctx y * cB Zb) := by ring
    omega
  | .sub x y, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := re_cost E hT hb x ctx bctx S hB h.1 (by omega)
    have h2 := re_cost E hT hb y ctx bctx S hB h.2 (by omega)
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero, RT.RE.ob, reBg]
    have e : (x.ob E bctx + y.ob E bctx) * cB Zs + S * (reBg E Zs ctx x + reBg E Zs ctx y) * cB Zb =
        (x.ob E bctx * cB Zs + S * reBg E Zs ctx x * cB Zb) +
          (y.ob E bctx * cB Zs + S * reBg E Zs ctx y * cB Zb) := by ring
    omega
  | .mul x y, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := re_cost E hT hb x ctx bctx S hB h.1 (by omega)
    have h2 := re_cost E hT hb y ctx bctx S hB h.2 (by omega)
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero, RT.RE.ob, reBg]
    have e : (x.ob E bctx + y.ob E bctx) * cB Zs + S * (reBg E Zs ctx x + reBg E Zs ctx y) * cB Zb =
        (x.ob E bctx * cB Zs + S * reBg E Zs ctx x * cB Zb) +
          (y.ob E bctx * cB Zs + S * reBg E Zs ctx y * cB Zb) := by ring
    omega
  | .sar x c, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := re_cost E hT hb x ctx bctx S hB h.1 (by omega)
    have h2 := NE.cost_le E ctx c h.2
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero, RT.RE.ob, reBg]
    rw [add_mul]; omega
  | .sumE m t, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := mapRC_cost_le_sum (Z := Zs) (f := fun r => t.evalC E b (ctx ++ [r]))
      (c := t.ob E (bctx ++ [m.vb E bctx]) * cB Zs) (fun r => S * reBg E Zs (ctx ++ [r]) t * cB Zb)
      0 (m.eval E ctx) (by omega)
      (fun r _ hr => re_cost E hT hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) S (hB.snoc (by omega))
        (h.2 r (by omega)) (by omega))
    rw [sum_map_mul, ← List.range_eq_range'] at h2
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero, NE.evalC_val, RT.RE.ob, reBg]
    have h3 : m.eval E ctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) ≤
        m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Zs =
        m.ob * cB Zs + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := by ring
    omega
  | .sumF m t, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := sumFC_cost_le_sum (Z := Zs) (f := fun r => t.evalC E b (ctx ++ [r]))
      (c := t.ob E (bctx ++ [m.vb E bctx]) * cB Zs) (fun r => S * reBg E Zs (ctx ++ [r]) t * cB Zb)
      0 (m.eval E ctx) (.cst 0) (by omega)
      (fun r _ hr => re_cost E hT hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) S (hB.snoc (by omega))
        (h.2 r (by omega)) (by omega))
    rw [sum_map_mul, ← List.range_eq_range'] at h2
    simp only [RT.RE.evalC, cost_bind, NE.evalC_val, RT.RE.ob, reBg]
    have h3 : m.eval E ctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) ≤
        m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Zs =
        m.ob * cB Zs + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := by ring
    omega
  | .ite c x y a₁ a₂, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := NE.cost_le E ctx x h.1
    have h2 := NE.cost_le E ctx y h.2.1
    have h3 := re_cost E hT hb a₁ ctx bctx S hB h.2.2.1 (by omega)
    have h4 := re_cost E hT hb a₂ ctx bctx S hB h.2.2.2 (by omega)
    have h5 := cN_le_cB (NE.lt_root h.1) (NE.lt_root h.2.1)
    simp only [RT.RE.evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, NE.evalC_val, RT.RE.ob, reBg]
    have e : (x.ob + y.ob + 1 + a₁.ob E bctx + a₂.ob E bctx) * cB Zs =
        x.ob * cB Zs + y.ob * cB Zs + cB Zs + a₁.ob E bctx * cB Zs + a₂.ob E bctx * cB Zs := by ring
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; omega
  | .letN a t, ctx, bctx, S, hB, h, hS => by
    simp only [szRE] at hS
    have h1 := NE.cost_le E ctx a h.1
    have h2 := re_cost E hT hb t (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx]) S
      (hB.snoc (NE.eval_le_vb hT hB a)) h.2 (by omega)
    simp only [RT.RE.evalC, cost_bind, NE.evalC_val, RT.RE.ob, reBg]
    rw [add_mul]; omega

/-! ### Entry templates -/

/-- **The cost of an entry template at two widths**, any `S ≥ szXT t`. -/
theorem xt_cost (E : Env) (hT : E.TabOK) {b Zs Zb : ℕ} (hb : b < 2 ^ Zs) :
    ∀ (t : RT.XT) (ctx bctx : List ℕ) (S : ℕ), Bnd ctx bctx → xtLtV E Zs Zb ctx t → szXT t ≤ S →
    (t.evalC E b ctx).cost ≤ t.ob E bctx * cB Zs + S * xtBg E Zs ctx t * cB Zb
  | .e t, ctx, bctx, S, hB, h, hS => by
    simp only [szXT] at hS
    simp only [RT.XT.evalC, cost_bind, cost_pure, add_zero, RT.XT.ob, xtBg]
    exact re_cost E hT hb t ctx bctx S hB h (by omega)
  | .div a c, ctx, bctx, S, _, h, _ => by
    have h1 := NE.cost_le E ctx a h.1
    have h2 := NE.cost_le E ctx c h.2
    have h3 := cN_le_cB (NE.lt_root h.1) hb
    have h4 := cN_le_cB (NE.lt_root h.2) hb
    simp only [RT.XT.evalC, cost_bind, addN_cost, cost_pure, NE.evalC_val, RT.XT.ob, xtBg, mul_zero,
      zero_mul, add_zero]
    have e : (a.ob + c.ob + 2) * cB Zs = a.ob * cB Zs + c.ob * cB Zs + cB Zs + cB Zs := by ring
    omega
  | .sqrt a, ctx, bctx, S, _, h, _ => by
    have h1 := NE.cost_le E ctx a h
    have h3 := cN_le_cB (NE.lt_root h) hb
    simp only [RT.XT.evalC, cost_bind, addN_cost, cost_pure, NE.evalC_val, RT.XT.ob, xtBg, mul_zero,
      zero_mul, add_zero]
    rw [add_mul, one_mul]
    omega
  | .ite c x y a₁ a₂, ctx, bctx, S, hB, h, hS => by
    simp only [szXT] at hS
    have h1 := NE.cost_le E ctx x h.1
    have h2 := NE.cost_le E ctx y h.2.1
    have h3 := xt_cost E hT hb a₁ ctx bctx S hB h.2.2.1 (by omega)
    have h4 := xt_cost E hT hb a₂ ctx bctx S hB h.2.2.2 (by omega)
    have h5 := cN_le_cB (NE.lt_root h.1) (NE.lt_root h.2.1)
    simp only [RT.XT.evalC, cost_bind, Cmp.testC_cost, Cmp.testC_val, NE.evalC_val, RT.XT.ob, xtBg]
    have e : (x.ob + y.ob + 1 + a₁.ob E bctx + a₂.ob E bctx) * cB Zs =
        x.ob * cB Zs + y.ob * cB Zs + cB Zs + a₁.ob E bctx * cB Zs + a₂.ob E bctx * cB Zs := by ring
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; omega
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; omega

/-! ### Program templates -/

/-- **The cost of a program template at two widths**, any `S ≥ szXP q`. -/
theorem xp_cost (E : Env) (hT : E.TabOK) {b Zs Zb : ℕ} (hb : b < 2 ^ Zs) :
    ∀ (q : RT.XP) (ctx bctx : List ℕ) (S : ℕ), Bnd ctx bctx → xpLtV E Zs Zb ctx q → szXP q ≤ S →
    (q.evalC E b ctx).cost ≤ q.ob E bctx * cB Zs + S * xpBg E Zs ctx q * cB Zb
  | .nil, _, _, _, _, _, _ => by simp [RT.XP.evalC]
  | .one t, ctx, bctx, S, hB, h, hS => by
    simp only [szXP] at hS
    simp only [RT.XP.evalC, cost_bind, cost_pure, add_zero, RT.XP.ob, xpBg]
    exact xt_cost E hT hb t ctx bctx S hB h (by omega)
  | .app p q, ctx, bctx, S, hB, h, hS => by
    simp only [szXP] at hS
    have h1 := xp_cost E hT hb p ctx bctx S hB h.1 (by omega)
    have h2 := xp_cost E hT hb q ctx bctx S hB h.2 (by omega)
    simp only [RT.XP.evalC, cost_bind, cost_pure, add_zero, RT.XP.ob, xpBg]
    have e : (p.ob E bctx + q.ob E bctx) * cB Zs + S * (xpBg E Zs ctx p + xpBg E Zs ctx q) * cB Zb =
        (p.ob E bctx * cB Zs + S * xpBg E Zs ctx p * cB Zb) +
          (q.ob E bctx * cB Zs + S * xpBg E Zs ctx q * cB Zb) := by ring
    omega
  | .ofFn m t, ctx, bctx, S, hB, h, hS => by
    simp only [szXP] at hS
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := mapRC_cost_le_sum (Z := Zs) (f := fun u => t.evalC E b (ctx ++ [u]))
      (c := t.ob E (bctx ++ [m.vb E bctx]) * cB Zs) (fun r => S * xtBg E Zs (ctx ++ [r]) t * cB Zb)
      0 (m.eval E ctx) (by omega)
      (fun r _ hr => xt_cost E hT hb t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) S (hB.snoc (by omega))
        (h.2 r (by omega)) (by omega))
    rw [sum_map_mul, ← List.range_eq_range'] at h2
    simp only [RT.XP.evalC, cost_bind, NE.evalC_val, RT.XP.ob, xpBg]
    have h3 : m.eval E ctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) ≤
        m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Zs =
        m.ob * cB Zs + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := by ring
    omega
  | .loop m q, ctx, bctx, S, hB, h, hS => by
    simp only [szXP] at hS
    have h1 := NE.cost_le E ctx m h.1
    have hk := NE.lt_root h.1
    have hv := NE.eval_le_vb hT hB m
    have h2 := flatRC_cost_le_sum (Z := Zs) (f := fun u => q.evalC E b (ctx ++ [u]))
      (c := q.ob E (bctx ++ [m.vb E bctx]) * cB Zs) (fun r => S * xpBg E Zs (ctx ++ [r]) q * cB Zb)
      0 (m.eval E ctx) (by omega)
      (fun r _ hr => xp_cost E hT hb q (ctx ++ [r]) (bctx ++ [m.vb E bctx]) S (hB.snoc (by omega))
        (h.2 r (by omega)) (by omega))
    rw [sum_map_mul, ← List.range_eq_range'] at h2
    simp only [RT.XP.evalC, cost_bind, NE.evalC_val, RT.XP.ob, xpBg]
    have h3 : m.eval E ctx * (q.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) ≤
        m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := Nat.mul_le_mul_right _ hv
    have e : (m.ob + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) * cB Zs =
        m.ob * cB Zs + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) * cB Zs + cB Zs) := by ring
    omega
  | .letN a q, ctx, bctx, S, hB, h, hS => by
    simp only [szXP] at hS
    have h1 := NE.cost_le E ctx a h.1
    have h2 := xp_cost E hT hb q (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx]) S
      (hB.snoc (NE.eval_le_vb hT hB a)) h.2 (by omega)
    simp only [RT.XP.evalC, cost_bind, NE.evalC_val, RT.XP.ob, xpBg]
    rw [add_mul]; omega

/-! ### The targets -/

/-- **`EVC2`, stronger form**: without `1 ≤ Zs` and without `Zs ≤ Zb`. -/
theorem evc2_strong (E : Env) (Zs Zb sh : ℕ) (q : RT.XP) (ctx bctx : List ℕ)
    (hT : E.TabOK) (hsh : sh < 2 ^ Zs) (hB : Bnd ctx bctx) (h : xpLtV E Zs Zb ctx q) :
    (q.evalC E sh ctx).cost ≤ RT.XP.ob E bctx q * cB Zs + szXP q * xpBg E Zs ctx q * cB Zb :=
  xp_cost E hT hsh q ctx bctx (szXP q) hB h le_rfl

/-- **`evc2_holds`**: proves the two-width counted template evaluation bound `EVC2`. -/
theorem evc2_holds : EVC2 :=
  fun E Zs Zb sh q ctx bctx hT _ _ hsh hB h => evc2_strong E Zs Zb sh q ctx bctx hT hsh hB h

/-! ### Monotonicity of the wide-constant count -/

theorem ne_lt_mono {E : Env} {ctx : List ℕ} {Z Z' : ℕ} (hp : 2 ^ Z ≤ 2 ^ Z') :
    ∀ {a : NE}, a.Lt E ctx Z → a.Lt E ctx Z'
  | .lit _, ha => lt_of_lt_of_le ha hp
  | .prm _, ha => lt_of_lt_of_le ha hp
  | .lv _, ha => lt_of_lt_of_le ha hp
  | .tab _ _, ha => ⟨ne_lt_mono hp ha.1, lt_of_lt_of_le ha.2 hp⟩
  | .add _ _, ha => ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, lt_of_lt_of_le ha.2.2 hp⟩
  | .sub _ _, ha => ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, lt_of_lt_of_le ha.2.2 hp⟩
  | .mul _ _, ha => ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, lt_of_lt_of_le ha.2.2 hp⟩
  | .div _ _, ha => ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, lt_of_lt_of_le ha.2.2 hp⟩
  | .mod _ _, ha => ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, lt_of_lt_of_le ha.2.2 hp⟩
  | .min _ _, ha => ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, lt_of_lt_of_le ha.2.2 hp⟩
  | .ite _ _ _ _ _, ha =>
    ⟨ne_lt_mono hp ha.1, ne_lt_mono hp ha.2.1, ne_lt_mono hp ha.2.2.1, ne_lt_mono hp ha.2.2.2⟩

theorem ze_lt_mono {E : Env} {ctx : List ℕ} {Z Z' : ℕ} (hp : 2 ^ Z ≤ 2 ^ Z') :
    ∀ {z : ZE}, z.Lt E ctx Z → z.Lt E ctx Z'
  | .ofN _, hz => ne_lt_mono hp hz
  | .prm _, hz => lt_of_lt_of_le hz hp
  | .tab _ _, hz => ⟨ne_lt_mono hp hz.1, lt_of_lt_of_le hz.2 hp⟩
  | .add _ _, hz => ⟨ze_lt_mono hp hz.1, ze_lt_mono hp hz.2.1, lt_of_lt_of_le hz.2.2 hp⟩
  | .sub _ _, hz => ⟨ze_lt_mono hp hz.1, ze_lt_mono hp hz.2.1, lt_of_lt_of_le hz.2.2 hp⟩
  | .mul _ _, hz => ⟨ze_lt_mono hp hz.1, ze_lt_mono hp hz.2.1, lt_of_lt_of_le hz.2.2 hp⟩
  | .ite _ _ _ _ _, hz =>
    ⟨ne_lt_mono hp hz.1, ne_lt_mono hp hz.2.1, ze_lt_mono hp hz.2.2.1, ze_lt_mono hp hz.2.2.2⟩

theorem reBg_anti (E : Env) {Zs Zs' : ℕ} (h : Zs ≤ Zs') :
    ∀ (ctx : List ℕ) (t : RT.RE), reBg E Zs' ctx t ≤ reBg E Zs ctx t
  | _, .var _ => by simp only [reBg]; omega
  | ctx, .cst z => by
    simp only [reBg]
    by_cases hz : z.Lt E ctx Zs
    · have hz' := ze_lt_mono (Z' := Zs') (Nat.pow_le_pow_right (by norm_num) h) hz
      simp only [hz, hz', ↓reduceIte, le_refl]
    · simp only [hz, ↓reduceIte]; split <;> omega
  | ctx, .add x y => by
    have := reBg_anti E h ctx x; have := reBg_anti E h ctx y; simp only [reBg]; omega
  | ctx, .sub x y => by
    have := reBg_anti E h ctx x; have := reBg_anti E h ctx y; simp only [reBg]; omega
  | ctx, .mul x y => by
    have := reBg_anti E h ctx x; have := reBg_anti E h ctx y; simp only [reBg]; omega
  | ctx, .sar x _ => by simp only [reBg]; exact reBg_anti E h ctx x
  | ctx, .sumE m t => by
    simp only [reBg]
    exact List.sum_le_sum (fun r _ => reBg_anti E h (ctx ++ [r]) t)
  | ctx, .sumF m t => by
    simp only [reBg]
    exact List.sum_le_sum (fun r _ => reBg_anti E h (ctx ++ [r]) t)
  | ctx, .ite c x y a b => by
    simp only [reBg]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact reBg_anti E h ctx a
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact reBg_anti E h ctx b
  | ctx, .letN a t => by simp only [reBg]; exact reBg_anti E h _ t

theorem xtBg_anti (E : Env) {Zs Zs' : ℕ} (h : Zs ≤ Zs') :
    ∀ (ctx : List ℕ) (t : RT.XT), xtBg E Zs' ctx t ≤ xtBg E Zs ctx t
  | ctx, .e t => by simp only [xtBg]; exact reBg_anti E h ctx t
  | _, .div _ _ => by simp only [xtBg]; omega
  | _, .sqrt _ => by simp only [xtBg]; omega
  | ctx, .ite c x y a b => by
    simp only [xtBg]
    by_cases hc : c.test (NE.eval E ctx x) (NE.eval E ctx y) = true
    · simp only [hc, ↓reduceIte]; exact xtBg_anti E h ctx a
    · simp only [hc, ↓reduceIte, Bool.false_eq_true]; exact xtBg_anti E h ctx b

theorem xpBg_anti' (E : Env) {Zs Zs' : ℕ} (h : Zs ≤ Zs') :
    ∀ (ctx : List ℕ) (q : RT.XP), xpBg E Zs' ctx q ≤ xpBg E Zs ctx q
  | _, .nil => by simp only [xpBg]; omega
  | ctx, .one t => by simp only [xpBg]; exact xtBg_anti E h ctx t
  | ctx, .app p q => by
    have := xpBg_anti' E h ctx p; have := xpBg_anti' E h ctx q; simp only [xpBg]; omega
  | ctx, .ofFn m t => by
    simp only [xpBg]
    exact List.sum_le_sum (fun u _ => xtBg_anti E h (ctx ++ [u]) t)
  | ctx, .loop m q => by
    simp only [xpBg]
    exact List.sum_le_sum (fun u _ => xpBg_anti' E h (ctx ++ [u]) q)
  | ctx, .letN a q => by simp only [xpBg]; exact xpBg_anti' E h _ q


end W12b

end D12

end IBC

end LinearQuerySynthesis

