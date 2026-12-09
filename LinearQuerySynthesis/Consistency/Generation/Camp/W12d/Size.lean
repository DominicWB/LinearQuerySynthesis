import LinearQuerySynthesis.Consistency.Generation.Camp.W12d.Cnt
import LinearQuerySynthesis.FbCirc.FreqRange

set_option autoImplicit false

/-!
# The size of an evaluated template

The let-compile of a stage (`GenX.xletsCompC`, counted cost `(xletsSize xs + |xs|) cB Z`) runs over the evaluated
template. Its size is bounded by the template size times the operation count:

* **`xp_size_le`**: `xletsSize (q.eval E ctx) + |q.eval E ctx| ≤ szXP q · (ob E bctx q + 1)` for `Bnd ctx bctx`,
  `E.TabOK`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D12

namespace W12d

open Gen Refined Refined.XC SLC SLC.WExp F1bW1i

theorem sumF_size_le (c : ℕ) (f : ℕ → WExp) : ∀ k, (∀ r < k, (f r).size ≤ c) →
    (XC.sumF k f).size ≤ k * (c + 1) + 1
  | 0, _ => by simp [XC.sumF, WExp.size]
  | k + 1, h => by
    have ih := sumF_size_le c f k fun r hr => h r (by omega)
    have := h k (by omega)
    simp only [XC.sumF, WExp.size]
    rw [Nat.succ_mul]; omega

theorem sumE_size_le (c k : ℕ) (f : ℕ → WExp) (h : ∀ r < k, (f r).size ≤ c) :
    (WExp.sumE ((List.range k).map f)).size ≤ k * (c + 1) + 1 := by
  rw [FqC.size_sumE, List.map_map]
  have := sum_range_le k (c + 1) ((fun e => e.size + 1) ∘ f) fun r hr => by
    simp only [Function.comp_apply]; have := h r hr; omega
  omega

theorem le_mul_succ_of (s o : ℕ) (k v c : ℕ) (hk : k ≤ v) (hc : c ≤ s * (o + 1)) :
    k * (c + 1) + 1 ≤ (s + 1) * (v * (o + 1) + 1) := by
  have h1 : k * (c + 1) ≤ v * (s * (o + 1) + 1) := Nat.mul_le_mul hk (by omega)
  have h2 : v * (s * (o + 1) + 1) + 1 ≤ (s + 1) * (v * (o + 1) + 1) := by
    have : v * (s * (o + 1) + 1) + 1 = s * (v * (o + 1)) + v + 1 := by ring
    have h3 : v ≤ v * (o + 1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [this]; nlinarith
  omega

variable {E : Env} (hT : E.TabOK)
include hT

theorem re_size_le : ∀ (t : RT.RE) (ctx bctx : List ℕ), Bnd ctx bctx →
    (t.eval E ctx).size ≤ szRE t * (t.ob E bctx + 1)
  | .var _, _, _, _ => by simp [RT.RE.eval, WExp.size]
  | .cst z, _, _, _ => by
    simp only [RT.RE.eval, WExp.size, szRE, RT.RE.ob]
    nlinarith
  | .add x y, ctx, bctx, hB => by
    have h1 := re_size_le x ctx bctx hB
    have h2 := re_size_le y ctx bctx hB
    simp only [RT.RE.eval, WExp.size, szRE, RT.RE.ob]
    nlinarith
  | .sub x y, ctx, bctx, hB => by
    have h1 := re_size_le x ctx bctx hB
    have h2 := re_size_le y ctx bctx hB
    simp only [RT.RE.eval, WExp.size, szRE, RT.RE.ob]
    nlinarith
  | .mul x y, ctx, bctx, hB => by
    have h1 := re_size_le x ctx bctx hB
    have h2 := re_size_le y ctx bctx hB
    simp only [RT.RE.eval, WExp.size, szRE, RT.RE.ob]
    nlinarith
  | .sar x c, ctx, bctx, hB => by
    have h1 := re_size_le x ctx bctx hB
    simp only [RT.RE.eval, WExp.size, szRE, RT.RE.ob]
    nlinarith
  | .sumE m t, ctx, bctx, hB => by
    have hk := NE.eval_le_vb hT hB m
    have h := sumE_size_le (szRE t * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) (m.eval E ctx)
      (fun r => t.eval E (ctx ++ [r])) fun r hr =>
        re_size_le t _ _ (hB.snoc (show r ≤ m.vb E bctx by omega))
    simp only [RT.RE.eval, szRE, RT.RE.ob]
    refine h.trans ((le_mul_succ_of _ _ _ _ _ hk le_rfl).trans ?_)
    exact Nat.mul_le_mul (by omega) (by omega)
  | .sumF m t, ctx, bctx, hB => by
    have hk := NE.eval_le_vb hT hB m
    have h := sumF_size_le (szRE t * (t.ob E (bctx ++ [m.vb E bctx]) + 1))
      (fun r => t.eval E (ctx ++ [r])) (m.eval E ctx) fun r hr =>
        re_size_le t _ _ (hB.snoc (show r ≤ m.vb E bctx by omega))
    simp only [RT.RE.eval, szRE, RT.RE.ob]
    refine h.trans ((le_mul_succ_of _ _ _ _ _ hk le_rfl).trans ?_)
    exact Nat.mul_le_mul (by omega) (by omega)
  | .ite c x y a b, ctx, bctx, hB => by
    have h1 := re_size_le a ctx bctx hB
    have h2 := re_size_le b ctx bctx hB
    simp only [RT.RE.eval, szRE, RT.RE.ob, Cmp.sel]
    split_ifs <;> nlinarith
  | .letN a t, ctx, bctx, hB => by
    have h1 := re_size_le t _ _ (hB.snoc (NE.eval_le_vb hT hB a))
    simp only [RT.RE.eval, szRE, RT.RE.ob]
    nlinarith

theorem xt_size_le : ∀ (t : RT.XT) (ctx bctx : List ℕ), Bnd ctx bctx →
    (t.eval E ctx).size ≤ szXT t * (t.ob E bctx + 1)
  | .e t, ctx, bctx, hB => by
    have := re_size_le hT t ctx bctx hB
    simp only [RT.XT.eval, XE.size, szXT, RT.XT.ob]
    nlinarith
  | .div _ _, _, _, _ => by simp only [RT.XT.eval, XE.size, szXT, RT.XT.ob]; nlinarith
  | .sqrt _, _, _, _ => by simp only [RT.XT.eval, XE.size, szXT, RT.XT.ob]; nlinarith
  | .ite c x y a b, ctx, bctx, hB => by
    have h1 := xt_size_le a ctx bctx hB
    have h2 := xt_size_le b ctx bctx hB
    simp only [RT.XT.eval, szXT, RT.XT.ob, Cmp.sel]
    split_ifs <;> nlinarith

/-- **The size of an evaluated program template.** -/
theorem xp_size_le : ∀ (q : RT.XP) (ctx bctx : List ℕ), Bnd ctx bctx →
    xletsSize (q.eval E ctx) + (q.eval E ctx).length ≤ szXP q * (q.ob E bctx + 1)
  | .nil, _, _, _ => by simp [RT.XP.eval, xletsSize]
  | .one t, ctx, bctx, hB => by
    have := xt_size_le hT t ctx bctx hB
    simp only [RT.XP.eval, xletsSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      List.length_singleton, szXP, RT.XP.ob]
    nlinarith
  | .app p q, ctx, bctx, hB => by
    have h1 := xp_size_le p ctx bctx hB
    have h2 := xp_size_le q ctx bctx hB
    simp only [RT.XP.eval, xletsSize, List.map_append, List.sum_append, List.length_append, szXP,
      RT.XP.ob] at *
    nlinarith
  | .ofFn m t, ctx, bctx, hB => by
    have hk := NE.eval_le_vb hT hB m
    have h := sum_range_le (m.eval E ctx) (szXT t * (t.ob E (bctx ++ [m.vb E bctx]) + 1) + 1)
      (fun u => (t.eval E (ctx ++ [u])).size + 1) fun u hu => by
        have := xt_size_le hT t _ _ (hB.snoc (show u ≤ m.vb E bctx by omega)); omega
    have e : xletsSize ((List.range (m.eval E ctx)).map fun u => t.eval E (ctx ++ [u])) +
        ((List.range (m.eval E ctx)).map fun u => t.eval E (ctx ++ [u])).length =
        ((List.range (m.eval E ctx)).map fun u => (t.eval E (ctx ++ [u])).size + 1).sum := by
      simp only [xletsSize, List.map_map, List.length_map, List.length_range]
      rw [List.sum_map_add]
      simp [Function.comp_def]
    simp only [RT.XP.eval, szXP, RT.XP.ob]
    rw [e]
    have h2 := Nat.mul_le_mul_right (szXT t * (t.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) hk
    have h3 : m.vb E bctx * (szXT t * (t.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) ≤
        (szXT t + 1) * (m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) := by
      have := le_mul_succ_of (szXT t) (t.ob E (bctx ++ [m.vb E bctx])) _ _ _ (le_refl (m.vb E bctx)) le_rfl
      omega
    have h4 : (szXT t + 1) * (m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) ≤
        (szNE m + szXT t + 1) * (m.ob + m.vb E bctx * (t.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  | .loop m q, ctx, bctx, hB => by
    have hk := NE.eval_le_vb hT hB m
    have h := sum_range_le (m.eval E ctx) (szXP q * (q.ob E (bctx ++ [m.vb E bctx]) + 1))
      (fun u => xletsSize (q.eval E (ctx ++ [u])) + (q.eval E (ctx ++ [u])).length) fun u hu =>
        xp_size_le q _ _ (hB.snoc (show u ≤ m.vb E bctx by omega))
    have e : xletsSize ((List.map (fun u => q.eval E (ctx ++ [u])) (List.range (m.eval E ctx))).flatten) +
        ((List.map (fun u => q.eval E (ctx ++ [u])) (List.range (m.eval E ctx))).flatten).length =
        ((List.range (m.eval E ctx)).map fun u =>
          xletsSize (q.eval E (ctx ++ [u])) + (q.eval E (ctx ++ [u])).length).sum := by
      simp only [xletsSize, List.map_flatten, List.sum_flatten, List.length_flatten, List.map_map]
      rw [List.sum_map_add]
      rfl
    simp only [RT.XP.eval, szXP, RT.XP.ob]
    rw [e]
    have h2 := Nat.mul_le_mul_right (szXP q * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) hk
    have h3 : m.vb E bctx * (szXP q * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) ≤
        (szXP q + 1) * (m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) := by
      have e2 : (szXP q + 1) * (m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) =
          m.vb E bctx * (szXP q * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) +
            (m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1) + szXP q + 1) := by ring
      omega
    have h4 : (szXP q + 1) * (m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) ≤
        (szNE m + szXP q + 1) * (m.ob + m.vb E bctx * (q.ob E (bctx ++ [m.vb E bctx]) + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  | .letN a q, ctx, bctx, hB => by
    have h1 := xp_size_le q _ _ (hB.snoc (NE.eval_le_vb hT hB a))
    simp only [RT.XP.eval, szXP, RT.XP.ob]
    nlinarith

end W12d

end D12

end IBC

end LinearQuerySynthesis

