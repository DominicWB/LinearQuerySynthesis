import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Tools
import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV

set_option autoImplicit false

/-!
# Generic tools for the two-width stage facts

For a template `q` and an environment `E`, the stage facts of `TStageInV` need

* the two-width bound `xpLtV E Zs Zb [] q` (every natural-number template outside the integer constants
  below `2^Zs`, the constants below `2^Zb`);
* a bound of the wide-constant count `xpBg E Zs [] q`;
* the counted cost of the compile step `stepsCostV` of the single step `(q, E, 0)`.

This file proves, for every template:

* **`xpLtV_of_cdA`**: if `q` reads, outside its constants, no parameter `i` with `bp i` and no natural
  table `t` with `bt t` (`xpOK bp bt q`, a Boolean decided on the concrete template), then the package's
  crude bound pair `q.cdA []` gives `xpLtV E Zs Zb [] q` from **two separate bounds**: the parameters and
  tables read outside the constants are at most `Ms` (`bd Ms (q.cdA []) < 2^Zs`), and the whole
  environment is at most `Mb` (`EnvB E Mb`, `bd Mb (q.cdA []) < 2^Zb`). Proof: the environment `zEnv` that
  zeroes every other parameter, table and integer has the same natural-number values outside the
  constants (`ne_eval_eq`, `ne_lt_iff`), so the package's single-width `XP.lt_of_cdA` at `Ms` in `zEnv`
  and at `Mb` in `E` combine (`xp_split`);
* **`xpBg_le`**: `xpBg E Zs ctx q ≤ szXP q · (ob + 1)` at every width `Zs` (every counted constant
  evaluation is one node of one iteration, and `ob` counts every iteration);
* **`stepsCostV_one_le`**: the cost of the single compile step from `EVC2` at the
  widths `(c Zs, c Zb)`, the package's `xletsCompC_cost_le` at a width `Zx`, and the traffic terms.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12e

open Exec Gen SLC Refined Refined.XC Refined.RT F1bW1i W1k

/-! ### Reads outside the constants -/

/-- A natural-number template reads no parameter `i` with `bp i` and no natural table `t` with `bt t`. -/
def neOK (bp bt : ℕ → Bool) : NE → Bool
  | .lit _ => true
  | .prm i => !bp i
  | .lv _ => true
  | .tab t i => !bt t && neOK bp bt i
  | .add a b => neOK bp bt a && neOK bp bt b
  | .sub a b => neOK bp bt a && neOK bp bt b
  | .mul a b => neOK bp bt a && neOK bp bt b
  | .div a b => neOK bp bt a && neOK bp bt b
  | .mod a b => neOK bp bt a && neOK bp bt b
  | .min a b => neOK bp bt a && neOK bp bt b
  | .ite _ x y a b => neOK bp bt x && neOK bp bt y && neOK bp bt a && neOK bp bt b

/-- An expression template reads, outside its integer constants, only allowed parameters and tables. -/
def reOK (bp bt : ℕ → Bool) : RE → Bool
  | .var a => neOK bp bt a
  | .cst _ => true
  | .add x y => reOK bp bt x && reOK bp bt y
  | .sub x y => reOK bp bt x && reOK bp bt y
  | .mul x y => reOK bp bt x && reOK bp bt y
  | .sar x c => reOK bp bt x && neOK bp bt c
  | .sumE m t => neOK bp bt m && reOK bp bt t
  | .sumF m t => neOK bp bt m && reOK bp bt t
  | .ite _ x y a b => neOK bp bt x && neOK bp bt y && reOK bp bt a && reOK bp bt b
  | .letN a t => neOK bp bt a && reOK bp bt t

/-- The same for an entry template. -/
def xtOK (bp bt : ℕ → Bool) : XT → Bool
  | .e t => reOK bp bt t
  | .div a c => neOK bp bt a && neOK bp bt c
  | .sqrt a => neOK bp bt a
  | .ite _ x y a b => neOK bp bt x && neOK bp bt y && xtOK bp bt a && xtOK bp bt b

/-- **The same for a program template.** -/
def xpOK (bp bt : ℕ → Bool) : XP → Bool
  | .nil => true
  | .one t => xtOK bp bt t
  | .app p q => xpOK bp bt p && xpOK bp bt q
  | .ofFn m t => neOK bp bt m && xtOK bp bt t
  | .loop m q => neOK bp bt m && xpOK bp bt q
  | .letN a q => neOK bp bt a && xpOK bp bt q

/-- Two environments agree on the allowed parameters and natural tables. -/
def Agree (bp bt : ℕ → Bool) (E' E : Env) : Prop :=
  (∀ i, bp i = false → E'.en i = E.en i) ∧ ∀ t, bt t = false → E'.tn t = E.tn t

section Agree

variable {bp bt : ℕ → Bool} {E' E : Env} (h : Agree bp bt E' E)
include h

theorem ne_eval_eq : ∀ (a : NE), neOK bp bt a = true → ∀ ctx, a.eval E' ctx = a.eval E ctx
  | .lit _, _, _ => rfl
  | .prm i, hx, _ => h.1 i (by simpa [neOK] using hx)
  | .lv _, _, _ => rfl
  | .tab t i, hx, ctx => by
    simp only [neOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
    simp only [NE.eval, h.2 t hx.1, ne_eval_eq i hx.2 ctx]
  | .add a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq a hx.1 ctx, ne_eval_eq b hx.2 ctx]
  | .sub a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq a hx.1 ctx, ne_eval_eq b hx.2 ctx]
  | .mul a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq a hx.1 ctx, ne_eval_eq b hx.2 ctx]
  | .div a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq a hx.1 ctx, ne_eval_eq b hx.2 ctx]
  | .mod a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq a hx.1 ctx, ne_eval_eq b hx.2 ctx]
  | .min a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq a hx.1 ctx, ne_eval_eq b hx.2 ctx]
  | .ite c x y a b, hx, ctx => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.eval, ne_eval_eq x hx.1.1.1 ctx, ne_eval_eq y hx.1.1.2 ctx, ne_eval_eq a hx.1.2 ctx,
      ne_eval_eq b hx.2 ctx]

theorem ne_lt_iff : ∀ (a : NE), neOK bp bt a = true → ∀ ctx Z, a.Lt E' ctx Z ↔ a.Lt E ctx Z
  | .lit _, _, _, _ => Iff.rfl
  | .prm i, hx, _, _ => by simp only [NE.Lt, h.1 i (by simpa [neOK] using hx)]
  | .lv _, _, _, _ => Iff.rfl
  | .tab t i, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hx
    simp only [NE.Lt, h.2 t hx.1, ne_eval_eq h i hx.2 ctx, ne_lt_iff i hx.2 ctx Z]
  | .add a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_eval_eq h a hx.1 ctx, ne_eval_eq h b hx.2 ctx, ne_lt_iff a hx.1 ctx Z,
      ne_lt_iff b hx.2 ctx Z]
  | .sub a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_eval_eq h a hx.1 ctx, ne_eval_eq h b hx.2 ctx, ne_lt_iff a hx.1 ctx Z,
      ne_lt_iff b hx.2 ctx Z]
  | .mul a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_eval_eq h a hx.1 ctx, ne_eval_eq h b hx.2 ctx, ne_lt_iff a hx.1 ctx Z,
      ne_lt_iff b hx.2 ctx Z]
  | .div a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_eval_eq h a hx.1 ctx, ne_eval_eq h b hx.2 ctx, ne_lt_iff a hx.1 ctx Z,
      ne_lt_iff b hx.2 ctx Z]
  | .mod a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_eval_eq h a hx.1 ctx, ne_eval_eq h b hx.2 ctx, ne_lt_iff a hx.1 ctx Z,
      ne_lt_iff b hx.2 ctx Z]
  | .min a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_eval_eq h a hx.1 ctx, ne_eval_eq h b hx.2 ctx, ne_lt_iff a hx.1 ctx Z,
      ne_lt_iff b hx.2 ctx Z]
  | .ite c x y a b, hx, ctx, Z => by
    simp only [neOK, Bool.and_eq_true] at hx
    simp only [NE.Lt, ne_lt_iff x hx.1.1.1 ctx Z, ne_lt_iff y hx.1.1.2 ctx Z, ne_lt_iff a hx.1.2 ctx Z,
      ne_lt_iff b hx.2 ctx Z]

/-- **The split for expression templates**: the bound at `Zs` in an agreeing environment and the bound at
`Zb` in `E` give the two-width bound in `E`. -/
theorem re_split {Zs Zb : ℕ} : ∀ (t : RE) (ctx : List ℕ), reOK bp bt t = true →
    t.Lt E' Zs ctx → t.Lt E Zb ctx → reLtV E Zs Zb ctx t
  | .var a, ctx, hx, h1, _ => (ne_lt_iff h a hx ctx Zs).1 h1
  | .cst _, _, _, _, h2 => h2
  | .add x y, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    exact ⟨re_split x ctx hx.1 h1.1 h2.1, re_split y ctx hx.2 h1.2 h2.2⟩
  | .sub x y, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    exact ⟨re_split x ctx hx.1 h1.1 h2.1, re_split y ctx hx.2 h1.2 h2.2⟩
  | .mul x y, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    exact ⟨re_split x ctx hx.1 h1.1 h2.1, re_split y ctx hx.2 h1.2 h2.2⟩
  | .sar x c, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    exact ⟨re_split x ctx hx.1 h1.1 h2.1, (ne_lt_iff h c hx.2 ctx Zs).1 h1.2⟩
  | .sumE m t, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    refine ⟨(ne_lt_iff h m hx.1 ctx Zs).1 h1.1, fun r hr => ?_⟩
    exact re_split t (ctx ++ [r]) hx.2 (h1.2 r (by rwa [ne_eval_eq h m hx.1 ctx])) (h2.2 r hr)
  | .sumF m t, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    refine ⟨(ne_lt_iff h m hx.1 ctx Zs).1 h1.1, fun r hr => ?_⟩
    exact re_split t (ctx ++ [r]) hx.2 (h1.2 r (by rwa [ne_eval_eq h m hx.1 ctx])) (h2.2 r hr)
  | .ite c x y a b, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    exact ⟨(ne_lt_iff h x hx.1.1.1 ctx Zs).1 h1.1, (ne_lt_iff h y hx.1.1.2 ctx Zs).1 h1.2.1,
      re_split a ctx hx.1.2 h1.2.2.1 h2.2.2.1, re_split b ctx hx.2 h1.2.2.2 h2.2.2.2⟩
  | .letN a t, ctx, hx, h1, h2 => by
    simp only [reOK, Bool.and_eq_true] at hx
    refine ⟨(ne_lt_iff h a hx.1 ctx Zs).1 h1.1, ?_⟩
    have h1' := h1.2
    rw [ne_eval_eq h a hx.1 ctx] at h1'
    exact re_split t (ctx ++ [a.eval E ctx]) hx.2 h1' h2.2

theorem xt_split {Zs Zb : ℕ} : ∀ (t : XT) (ctx : List ℕ), xtOK bp bt t = true →
    t.Lt E' Zs ctx → t.Lt E Zb ctx → xtLtV E Zs Zb ctx t
  | .e t, ctx, hx, h1, h2 => re_split h t ctx hx h1 h2
  | .div a c, ctx, hx, h1, _ => by
    simp only [xtOK, Bool.and_eq_true] at hx
    exact ⟨(ne_lt_iff h a hx.1 ctx Zs).1 h1.1, (ne_lt_iff h c hx.2 ctx Zs).1 h1.2⟩
  | .sqrt a, ctx, hx, h1, _ => (ne_lt_iff h a hx ctx Zs).1 h1
  | .ite c x y a b, ctx, hx, h1, h2 => by
    simp only [xtOK, Bool.and_eq_true] at hx
    exact ⟨(ne_lt_iff h x hx.1.1.1 ctx Zs).1 h1.1, (ne_lt_iff h y hx.1.1.2 ctx Zs).1 h1.2.1,
      xt_split a ctx hx.1.2 h1.2.2.1 h2.2.2.1, xt_split b ctx hx.2 h1.2.2.2 h2.2.2.2⟩

/-- **The split for program templates.** -/
theorem xp_split {Zs Zb : ℕ} : ∀ (q : XP) (ctx : List ℕ), xpOK bp bt q = true →
    q.Lt E' Zs ctx → q.Lt E Zb ctx → xpLtV E Zs Zb ctx q
  | .nil, _, _, _, _ => trivial
  | .one t, ctx, hx, h1, h2 => xt_split h t ctx hx h1 h2
  | .app p q, ctx, hx, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hx
    exact ⟨xp_split p ctx hx.1 h1.1 h2.1, xp_split q ctx hx.2 h1.2 h2.2⟩
  | .ofFn m t, ctx, hx, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hx
    refine ⟨(ne_lt_iff h m hx.1 ctx Zs).1 h1.1, fun u hu => ?_⟩
    exact xt_split h t (ctx ++ [u]) hx.2 (h1.2 u (by rwa [ne_eval_eq h m hx.1 ctx])) (h2.2 u hu)
  | .loop m q, ctx, hx, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hx
    refine ⟨(ne_lt_iff h m hx.1 ctx Zs).1 h1.1, fun u hu => ?_⟩
    exact xp_split q (ctx ++ [u]) hx.2 (h1.2 u (by rwa [ne_eval_eq h m hx.1 ctx])) (h2.2 u hu)
  | .letN a q, ctx, hx, h1, h2 => by
    simp only [xpOK, Bool.and_eq_true] at hx
    refine ⟨(ne_lt_iff h a hx.1 ctx Zs).1 h1.1, ?_⟩
    have h1' := h1.2
    rw [ne_eval_eq h a hx.1 ctx] at h1'
    exact xp_split q (ctx ++ [a.eval E ctx]) hx.2 h1' h2.2

end Agree

/-- The environment keeping only the allowed parameters and natural tables (every integer zero). -/
def zEnv (bp bt : ℕ → Bool) (E : Env) : Env :=
  { en := fun i => if bp i then 0 else E.en i, tn := fun t x => if bt t then 0 else E.tn t x, tnB := E.tnB }

theorem agree_zEnv (bp bt : ℕ → Bool) (E : Env) : Agree bp bt (zEnv bp bt E) E :=
  ⟨fun i hi => by simp [zEnv, hi], fun t ht => by funext x; simp [zEnv, ht]⟩

theorem envB_zEnv {bp bt : ℕ → Bool} {E : Env} {M : ℕ} (hen : ∀ i, bp i = false → E.en i ≤ M)
    (htn : ∀ t x, bt t = false → E.tn t x ≤ M) : EnvB (zEnv bp bt E) M := by
  refine ⟨⟨fun i => ?_, fun t x => ?_⟩, fun _ => by simp [zEnv], fun _ _ => by simp [zEnv]⟩
  · simp only [zEnv]
    cases hb : bp i
    · simpa using hen i hb
    · simp
  · simp only [zEnv]
    cases hb : bt t
    · simpa using htn t x hb
    · simp

/-- **The two-width bound from the crude bound pair at two separate parameter bounds**: `Ms` bounds the
parameters and natural tables read outside the constants, `Mb` the whole environment. -/
theorem xpLtV_of_cdA {bp bt : ℕ → Bool} {q : XP} (hq : xpOK bp bt q = true) {E : Env} {Ms Mb Zs Zb : ℕ}
    (hMs : 1 ≤ Ms) (hen : ∀ i, bp i = false → E.en i ≤ Ms) (htn : ∀ t x, bt t = false → E.tn t x ≤ Ms)
    (hs : bd Ms (q.cdA []) < 2 ^ Zs) (hMb : 1 ≤ Mb) (hEb : EnvB E Mb) (hb : bd Mb (q.cdA []) < 2 ^ Zb) :
    xpLtV E Zs Zb [] q :=
  xp_split (agree_zEnv bp bt E) q [] hq
    (XP.lt_of_cdA hMs (envB_zEnv hen htn) q [] [] (BndCD.nil Ms) hs)
    (XP.lt_of_cdA hMb hEb q [] [] (BndCD.nil Mb) hb)

/-! ### The wide-constant count is at most `szXP · (ob + 1)` -/

theorem sum_range_le {f : ℕ → ℕ} {B : ℕ} : ∀ m, (∀ r < m, f r ≤ B) → ((List.range m).map f).sum ≤ m * B
  | 0, _ => by simp
  | m + 1, h => by
    rw [List.range_succ, List.map_append, List.sum_append]
    have h1 := sum_range_le m (fun r hr => h r (by omega))
    have h2 := h m (by omega)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.succ_mul]
    omega

theorem szNE_pos (a : NE) : 1 ≤ szNE a := by cases a <;> simp [szNE]

theorem szRE_pos (t : RE) : 1 ≤ szRE t := by cases t <;> simp [szRE]

theorem szXT_pos (t : XT) : 1 ≤ szXT t := by cases t <;> simp [szXT]

theorem szXP_pos (q : XP) : 1 ≤ szXP q := by cases q <;> simp [szXP]

theorem mono_shape {X s o s' o' : ℕ} (h : X ≤ s * (o + 1)) (hs : s ≤ s') (ho : o ≤ o') :
    X ≤ s' * (o' + 1) :=
  h.trans (Nat.mul_le_mul hs (by omega))

theorem bin_shape {X Y sx sy ox oy : ℕ} (hx : X ≤ sx * (ox + 1)) (hy : Y ≤ sy * (oy + 1)) :
    X + Y ≤ (sx + sy + 1) * (ox + oy + 1) := by
  have h1 : sx * (ox + 1) ≤ sx * (ox + oy + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : sy * (oy + 1) ≤ sy * (ox + oy + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (sx + sy + 1) * (ox + oy + 1) = sx * (ox + oy + 1) + sy * (ox + oy + 1) + (ox + oy + 1) := by
    ring
  omega

theorem loop_shape {X A S B V O : ℕ} (h : X ≤ V * (S * (O + 1))) : X ≤ (A + S + 1) * (B + V * (O + 1) + 1) :=
  h.trans (by
    rw [show V * (S * (O + 1)) = S * (V * (O + 1)) by ring]
    exact Nat.mul_le_mul (by omega) (by omega))

section Bg

variable (E : Env) (hT : E.TabOK) (Zs : ℕ)
include hT

/-- The loop sum of a body bounded at the loop variable's bound. -/
theorem loop_le {m : NE} {ctx bctx : List ℕ} (hB : Bnd ctx bctx) {g : ℕ → ℕ} {B : ℕ}
    (hg : ∀ r < m.eval E ctx, g r ≤ B) :
    ((List.range (m.eval E ctx)).map g).sum ≤ m.vb E bctx * B :=
  (sum_range_le _ hg).trans (Nat.mul_le_mul_right _ (NE.eval_le_vb hT hB m))

theorem reBg_le : ∀ (t : RE) (ctx bctx : List ℕ), Bnd ctx bctx →
    reBg E Zs ctx t ≤ szRE t * (t.ob E bctx + 1)
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W12f.reBg_le, *]

theorem xtBg_le : ∀ (t : XT) (ctx bctx : List ℕ), Bnd ctx bctx →
    xtBg E Zs ctx t ≤ szXT t * (t.ob E bctx + 1)
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W12f.xtBg_le, *]

/-- **The wide-constant count is at most the size times the operation count plus one**, at every
width. -/
theorem xpBg_le : ∀ (q : XP) (ctx bctx : List ℕ), Bnd ctx bctx →
    xpBg E Zs ctx q ≤ szXP q * (q.ob E bctx + 1)
  := by
    solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W12f.xpBg_le, *]

end Bg

/-! ### The cost of one compile step -/

/-- **The counted cost and the traffic of the single compile step `(q, E, 0)` of a stage**, from `EVC2`
at the widths `(c Zs, c Zb)` (the two-width bound there), the package's let-compile bound at a width `Zx`
(the program's size and length below `2^Zx`), and the traffic terms of `stepsCostV` unchanged. -/
theorem stepsCostV_one_le (hEV : EVC2) {q : XP} {E : Env} {W nIn Zs Zb c Zx : ℕ} {prog : List XE}
    (hT : E.TabOK) (hc : 1 ≤ c) (hZs : 1 ≤ Zs) (hZ : Zs ≤ Zb) (hL : xpLtV E (c * Zs) (c * Zb) [] q)
    (hev : q.eval E [] = prog) (hx1 : nIn + xletsSize prog < 2 ^ Zx) (hx2 : nIn + prog.length < 2 ^ Zx) :
    stepsCostV W (nIn * W) (nIn * W + 1) Zs Zb [(q, E, 0)] (initS W nIn) ≤
      q.ob E [] * cB (c * Zs) + szXP q * xpBg E (c * Zs) [] q * cB (c * Zb) +
        (xletsSize prog + prog.length) * cB Zx +
        ((szXP q * (q.ob E [] + 1) + W + 1) * cB Zs + szXP q * xpBg E Zs [] q * cB Zb) := by
  have h1 : 1 ≤ c * Zs := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h2 : c * Zs ≤ c * Zb := Nat.mul_le_mul_left c hZ
  have h3 : 0 < 2 ^ (c * Zs) := Nat.two_pow_pos _
  have hE := hEV E (c * Zs) (c * Zb) 0 q [] [] hT h1 h2 h3 Bnd.nil hL
  have hv : (q.evalC E 0 []).val = prog := by rw [XP.evalC_val, hev, GenS.map_xshift_zero]
  have hX := GenX.xletsCompC_cost_le (Z := Zx) prog id nIn nIn hx1 hx2
  simp only [stepsCostV, initS, stepV_cost, add_zero]
  rw [hv]
  omega

end W12e

end D12

end IBC

end LinearQuerySynthesis

