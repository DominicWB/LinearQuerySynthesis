import LinearQuerySynthesis.Consistency.Generation.Camp.D12.GenV

set_option autoImplicit false

/-!
# Generic tools for the two-width stage inputs

* **`xpLtV_of_cdA`**: the two-width bound `xpLtV E Zs Zb ctx q` from the package's crude bound `cdA`: the natural
 numbers of the environment at most `Ms` with `bd Ms (q.cdA bcd) < 2^Zs`, all of it at most `Mb ≥ Ms` with
 `bd Mb (q.cdA bcd) < 2^Zb` (the package's `RT.XP.lt_of_cdA`, split by width);
* **`xpBg_le`**: the wide constants of a template are at most `szXP q · (ob + 1)`;
* **`stepsCostV_le`**: `stepsCostV` of a list of steps is at most the sum of the per-step template terms plus
 `(xletsSize + length) · cB Z` of all their entries, for any `Z` above the final counters;
* **`stT_le`**: the per-step template terms at most `(szXP q + 1)² (ob + W + 1) cB Z₁`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12f

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-! ### Two-width bounds from the crude bound -/

theorem bd_le_bd {M M' : ℕ} (h : M ≤ M') (x : ℕ × ℕ) : bd M x ≤ bd M' x :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

theorem BndCD.mono' {M M' : ℕ} (h : M ≤ M') {ctx : List ℕ} {bcd : List (ℕ × ℕ)} (hc : BndCD M ctx bcd) :
    BndCD M' ctx bcd :=
  ⟨hc.1, fun i => (hc.2 i).trans (bd_le_bd h _)⟩

theorem bd_pmax_lt {M Z : ℕ} (hM : 1 ≤ M) {x y : ℕ × ℕ} (h : bd M (pmax x y) < 2 ^ Z) :
    bd M x < 2 ^ Z ∧ bd M y < 2 ^ Z :=
  ⟨lt_of_le_of_lt (bd_le_pmax_left hM x y) h, lt_of_le_of_lt (bd_le_pmax_right hM x y) h⟩

section LtV

variable {E : Env} {Ms Mb Zs Zb : ℕ} (hMs : 1 ≤ Ms) (hMb : Ms ≤ Mb)
  (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) (hEb : EnvB E Mb)
include hMs hMb hEs hEb

theorem reLtV_of_cdA : ∀ (t : RT.RE) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd →
    bd Ms (t.cdA bcd) < 2 ^ Zs → bd Mb (t.cdA bcd) < 2 ^ Zb → reLtV E Zs Zb ctx t
  | .var a, ctx, bcd, h, hs, _ => NE.lt_of_cdA hMs hEs h a hs
  | .cst z, ctx, bcd, h, _, hb => ZE.lt_of_cdA (hMs.trans hMb) hEb (BndCD.mono' hMb h) z hb
  | .add x y, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨b1, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨reLtV_of_cdA x ctx bcd h s1 b1, reLtV_of_cdA y ctx bcd h s2 b2⟩
  | .sub x y, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨b1, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨reLtV_of_cdA x ctx bcd h s1 b1, reLtV_of_cdA y ctx bcd h s2 b2⟩
  | .mul x y, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨b1, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨reLtV_of_cdA x ctx bcd h s1 b1, reLtV_of_cdA y ctx bcd h s2 b2⟩
  | .sar x c, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨b1, -⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨reLtV_of_cdA x ctx bcd h s1 b1, NE.lt_of_cdA hMs hEs h c s2⟩
  | .sumE m t, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun r hr => ?_⟩
    exact reLtV_of_cdA t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hMs hEs h m))) s2 b2
  | .sumF m t, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun r hr => ?_⟩
    exact reLtV_of_cdA t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hMs hEs h m))) s2 b2
  | .ite c x y a b, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    obtain ⟨s5, s6⟩ := bd_pmax_lt hMs s4
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    obtain ⟨-, b4⟩ := bd_pmax_lt (hMs.trans hMb) b2
    obtain ⟨b5, b6⟩ := bd_pmax_lt (hMs.trans hMb) b4
    exact ⟨NE.lt_of_cdA hMs hEs h x s1, NE.lt_of_cdA hMs hEs h y s3, reLtV_of_cdA a ctx bcd h s5 b5,
      reLtV_of_cdA b ctx bcd h s6 b6⟩
  | .letN a t, ctx, bcd, h, hs, hb => by
    simp only [RT.RE.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨NE.lt_of_cdA hMs hEs h a s1, reLtV_of_cdA t (ctx ++ [a.eval E ctx]) (bcd ++ [a.cd bcd])
      (h.snoc (NE.eval_le_cd hMs hEs h a)) s2 b2⟩

theorem xtLtV_of_cdA : ∀ (t : RT.XT) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd →
    bd Ms (t.cdA bcd) < 2 ^ Zs → bd Mb (t.cdA bcd) < 2 ^ Zb → xtLtV E Zs Zb ctx t
  | .e t, ctx, bcd, h, hs, hb => reLtV_of_cdA hMs hMb hEs hEb t ctx bcd h hs hb
  | .div a c, ctx, bcd, h, hs, _ => by
    simp only [RT.XT.cdA] at hs
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    exact ⟨NE.lt_of_cdA hMs hEs h a s1, NE.lt_of_cdA hMs hEs h c s2⟩
  | .sqrt a, ctx, bcd, h, hs, _ => NE.lt_of_cdA hMs hEs h a hs
  | .ite c x y a b, ctx, bcd, h, hs, hb => by
    simp only [RT.XT.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨s3, s4⟩ := bd_pmax_lt hMs s2
    obtain ⟨s5, s6⟩ := bd_pmax_lt hMs s4
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    obtain ⟨-, b4⟩ := bd_pmax_lt (hMs.trans hMb) b2
    obtain ⟨b5, b6⟩ := bd_pmax_lt (hMs.trans hMb) b4
    exact ⟨NE.lt_of_cdA hMs hEs h x s1, NE.lt_of_cdA hMs hEs h y s3, xtLtV_of_cdA a ctx bcd h s5 b5,
      xtLtV_of_cdA b ctx bcd h s6 b6⟩

/-- **The two-width bound from the crude bound.** -/
theorem xpLtV_of_cdA : ∀ (q : RT.XP) (ctx : List ℕ) (bcd : List (ℕ × ℕ)), BndCD Ms ctx bcd →
    bd Ms (q.cdA bcd) < 2 ^ Zs → bd Mb (q.cdA bcd) < 2 ^ Zb → xpLtV E Zs Zb ctx q
  | .nil, _, _, _, _, _ => trivial
  | .one t, ctx, bcd, h, hs, hb => xtLtV_of_cdA hMs hMb hEs hEb t ctx bcd h hs hb
  | .app p q, ctx, bcd, h, hs, hb => by
    simp only [RT.XP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨b1, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨xpLtV_of_cdA p ctx bcd h s1 b1, xpLtV_of_cdA q ctx bcd h s2 b2⟩
  | .ofFn m t, ctx, bcd, h, hs, hb => by
    simp only [RT.XP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun r hr => ?_⟩
    exact xtLtV_of_cdA hMs hMb hEs hEb t (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hMs hEs h m))) s2 b2
  | .loop m q, ctx, bcd, h, hs, hb => by
    simp only [RT.XP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    refine ⟨NE.lt_of_cdA hMs hEs h m s1, fun r hr => ?_⟩
    exact xpLtV_of_cdA q (ctx ++ [r]) (bcd ++ [m.cd bcd])
      (h.snoc ((le_of_lt hr).trans (NE.eval_le_cd hMs hEs h m))) s2 b2
  | .letN a q, ctx, bcd, h, hs, hb => by
    simp only [RT.XP.cdA] at hs hb
    obtain ⟨s1, s2⟩ := bd_pmax_lt hMs hs
    obtain ⟨-, b2⟩ := bd_pmax_lt (hMs.trans hMb) hb
    exact ⟨NE.lt_of_cdA hMs hEs h a s1, xpLtV_of_cdA q (ctx ++ [a.eval E ctx]) (bcd ++ [a.cd bcd])
      (h.snoc (NE.eval_le_cd hMs hEs h a)) s2 b2⟩

end LtV

/-- **The two-width bound of a closed template from its crude bound** (`ctx = []`). -/
theorem xpLtV_of_cdA_nil {E : Env} {Ms Mb Zs Zb : ℕ} (hMs : 1 ≤ Ms) (hMb : Ms ≤ Mb)
    (hEs : (∀ i, E.en i ≤ Ms) ∧ ∀ t i, E.tn t i ≤ Ms) (hEb : EnvB E Mb) (q : RT.XP)
    (hs : bd Ms (q.cdA []) < 2 ^ Zs) (hb : bd Mb (q.cdA []) < 2 ^ Zb) : xpLtV E Zs Zb [] q :=
  xpLtV_of_cdA hMs hMb hEs hEb q [] [] (BndCD.nil Ms) hs hb

/-! ### The wide constants are at most `szXP q · (ob + 1)` -/

theorem sum_range_le (B : ℕ) (f : ℕ → ℕ) : ∀ k, (∀ r < k, f r ≤ B) → ((List.range k).map f).sum ≤ k * B
  | 0, _ => by simp
  | k + 1, h => by
    have ih := sum_range_le B f k (fun r hr => h r (by omega))
    have hk := h k (by omega)
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.succ_mul]
    omega

theorem two_le_mul (a b c d : ℕ) : a * (c + 1) + b * (d + 1) ≤ (a + b + 1) * (c + d + 1) := by nlinarith

theorem one_le_mul (a b c d : ℕ) : a * (c + 1) ≤ (a + b + 1) * (c + d + 1) := by nlinarith

theorem loop_le (sm st om k vb ot : ℕ) (hk : k ≤ vb) :
    k * (st * (ot + 1)) ≤ (sm + st + 1) * (om + vb * (ot + 1) + 1) := by
  have h1 : k * (st * (ot + 1)) ≤ vb * (st * (ot + 1)) := Nat.mul_le_mul_right _ hk
  have h2 : vb * (st * (ot + 1)) = st * (vb * (ot + 1)) := by ring
  calc k * (st * (ot + 1)) ≤ vb * (st * (ot + 1)) := h1
    _ = st * (vb * (ot + 1)) := h2
    _ ≤ st * (om + vb * (ot + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (sm + st + 1) * (om + vb * (ot + 1) + 1) := Nat.mul_le_mul_right _ (by omega)

section Bg

variable {E : Env} (hT : E.TabOK) (Zs : ℕ)
include hT

theorem reBg_le : ∀ (t : RT.RE) (ctx bctx : List ℕ), Bnd ctx bctx → reBg E Zs ctx t ≤ szRE t * (t.ob E bctx + 1)
  | .var _, _, _, _ => Nat.zero_le _
  | .cst z, ctx, _, _ => by
    have h1 : 1 ≤ (szZE z + 1) * (ZE.ob z + 1) := Nat.mul_pos (by omega) (by omega)
    simp only [reBg, szRE, RT.RE.ob]
    split_ifs <;> omega
  | .add x y, ctx, bctx, hB => by
    have := reBg_le x ctx bctx hB; have := reBg_le y ctx bctx hB
    have := two_le_mul (szRE x) (szRE y) (x.ob E bctx) (y.ob E bctx)
    simp only [reBg, szRE, RT.RE.ob]; omega
  | .sub x y, ctx, bctx, hB => by
    have := reBg_le x ctx bctx hB; have := reBg_le y ctx bctx hB
    have := two_le_mul (szRE x) (szRE y) (x.ob E bctx) (y.ob E bctx)
    simp only [reBg, szRE, RT.RE.ob]; omega
  | .mul x y, ctx, bctx, hB => by
    have := reBg_le x ctx bctx hB; have := reBg_le y ctx bctx hB
    have := two_le_mul (szRE x) (szRE y) (x.ob E bctx) (y.ob E bctx)
    simp only [reBg, szRE, RT.RE.ob]; omega
  | .sar x c, ctx, bctx, hB => by
    have := reBg_le x ctx bctx hB
    have := one_le_mul (szRE x) (szNE c) (x.ob E bctx) c.ob
    simp only [reBg, szRE, RT.RE.ob]; omega
  | .sumE m t, ctx, bctx, hB => by
    have hv := NE.eval_le_vb hT hB m
    have hs := sum_range_le (szRE t * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) (fun r => reBg E Zs (ctx ++ [r]) t)
      (m.eval E ctx) (fun r hr => reBg_le t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega)))
    have := loop_le (szNE m) (szRE t) m.ob (m.eval E ctx) (m.vb E bctx) (t.ob E (bctx ++ [m.vb E bctx])) hv
    simp only [reBg, szRE, RT.RE.ob]; omega
  | .sumF m t, ctx, bctx, hB => by
    have hv := NE.eval_le_vb hT hB m
    have hs := sum_range_le (szRE t * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) (fun r => reBg E Zs (ctx ++ [r]) t)
      (m.eval E ctx) (fun r hr => reBg_le t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega)))
    have := loop_le (szNE m) (szRE t) m.ob (m.eval E ctx) (m.vb E bctx) (t.ob E (bctx ++ [m.vb E bctx])) hv
    simp only [reBg, szRE, RT.RE.ob]; omega
  | .ite c x y a b, ctx, bctx, hB => by
    have ha := reBg_le a ctx bctx hB; have hb := reBg_le b ctx bctx hB
    have h1 := two_le_mul (szRE a) (szRE b) (a.ob E bctx) (b.ob E bctx)
    have h2 : (szRE a + szRE b + 1) * (a.ob E bctx + b.ob E bctx + 1) ≤
        (szNE x + szNE y + szRE a + szRE b + 1) * (x.ob + y.ob + 1 + a.ob E bctx + b.ob E bctx + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [reBg, szRE, RT.RE.ob]
    split_ifs <;> omega
  | .letN a t, ctx, bctx, hB => by
    have h := reBg_le t (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx]) (hB.snoc (NE.eval_le_vb hT hB a))
    have := one_le_mul (szRE t) (szNE a) (t.ob E (bctx ++ [a.vb E bctx])) a.ob
    have e : (szRE t + szNE a + 1) * (t.ob E (bctx ++ [a.vb E bctx]) + a.ob + 1) =
        (szNE a + szRE t + 1) * (a.ob + t.ob E (bctx ++ [a.vb E bctx]) + 1) := by ring
    simp only [reBg, szRE, RT.RE.ob]; omega

theorem xtBg_le : ∀ (t : RT.XT) (ctx bctx : List ℕ), Bnd ctx bctx → xtBg E Zs ctx t ≤ szXT t * (t.ob E bctx + 1)
  | .e t, ctx, bctx, hB => by
    have := reBg_le hT Zs t ctx bctx hB
    have : szRE t * (t.ob E bctx + 1) ≤ (szRE t + 1) * (t.ob E bctx + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [xtBg, szXT, RT.XT.ob]; omega
  | .div _ _, _, _, _ => Nat.zero_le _
  | .sqrt _, _, _, _ => Nat.zero_le _
  | .ite c x y a b, ctx, bctx, hB => by
    have ha := xtBg_le a ctx bctx hB; have hb := xtBg_le b ctx bctx hB
    have h1 := two_le_mul (szXT a) (szXT b) (a.ob E bctx) (b.ob E bctx)
    have h2 : (szXT a + szXT b + 1) * (a.ob E bctx + b.ob E bctx + 1) ≤
        (szNE x + szNE y + szXT a + szXT b + 1) * (x.ob + y.ob + 1 + a.ob E bctx + b.ob E bctx + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    simp only [xtBg, szXT, RT.XT.ob]
    split_ifs <;> omega

/-- **The wide constants of a template are at most `szXP q · (ob + 1)`.** -/
theorem xpBg_le : ∀ (q : RT.XP) (ctx bctx : List ℕ), Bnd ctx bctx → xpBg E Zs ctx q ≤ szXP q * (q.ob E bctx + 1)
  | .nil, _, _, _ => Nat.zero_le _
  | .one t, ctx, bctx, hB => by
    have := xtBg_le hT Zs t ctx bctx hB
    have : szXT t * (t.ob E bctx + 1) ≤ (szXT t + 1) * (t.ob E bctx + 1) := Nat.mul_le_mul_right _ (by omega)
    simp only [xpBg, szXP, RT.XP.ob]; omega
  | .app p q, ctx, bctx, hB => by
    have := xpBg_le p ctx bctx hB; have := xpBg_le q ctx bctx hB
    have := two_le_mul (szXP p) (szXP q) (p.ob E bctx) (q.ob E bctx)
    simp only [xpBg, szXP, RT.XP.ob]; omega
  | .ofFn m t, ctx, bctx, hB => by
    have hv := NE.eval_le_vb hT hB m
    have hs := sum_range_le (szXT t * (t.ob E (bctx ++ [m.vb E bctx]) + 1)) (fun r => xtBg E Zs (ctx ++ [r]) t)
      (m.eval E ctx) (fun r hr => xtBg_le hT Zs t (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega)))
    have := loop_le (szNE m) (szXT t) m.ob (m.eval E ctx) (m.vb E bctx) (t.ob E (bctx ++ [m.vb E bctx])) hv
    simp only [xpBg, szXP, RT.XP.ob]; omega
  | .loop m q, ctx, bctx, hB => by
    have hv := NE.eval_le_vb hT hB m
    have hs := sum_range_le (szXP q * (q.ob E (bctx ++ [m.vb E bctx]) + 1)) (fun r => xpBg E Zs (ctx ++ [r]) q)
      (m.eval E ctx) (fun r hr => xpBg_le q (ctx ++ [r]) (bctx ++ [m.vb E bctx]) (hB.snoc (by omega)))
    have := loop_le (szNE m) (szXP q) m.ob (m.eval E ctx) (m.vb E bctx) (q.ob E (bctx ++ [m.vb E bctx])) hv
    simp only [xpBg, szXP, RT.XP.ob]; omega
  | .letN a q, ctx, bctx, hB => by
    have h := xpBg_le q (ctx ++ [a.eval E ctx]) (bctx ++ [a.vb E bctx]) (hB.snoc (NE.eval_le_vb hT hB a))
    have := one_le_mul (szXP q) (szNE a) (q.ob E (bctx ++ [a.vb E bctx])) a.ob
    have e : (szXP q + szNE a + 1) * (q.ob E (bctx ++ [a.vb E bctx]) + a.ob + 1) =
        (szNE a + szXP q + 1) * (a.ob + q.ob E (bctx ++ [a.vb E bctx]) + 1) := by ring
    simp only [xpBg, szXP, RT.XP.ob]; omega

end Bg

/-! ### The cost of a list of steps -/

/-- The template terms of one step in `stepsCostV`: the counted evaluation, `F1bV`'s template traffic and the
wide constants. -/
noncomputable def stT (W Zs Zb : ℕ) (st : Step) : ℕ :=
  (st.1.evalC st.2.1 st.2.2 []).cost + (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * cB Zs +
    szXP st.1 * xpBg st.2.1 Zs [] st.1 * cB Zb

theorem xletsSize_append : type_of% @_root_.LinearQuerySynthesis.Refined.XC.xletsSize_append :=
  @_root_.LinearQuerySynthesis.Refined.XC.xletsSize_append

theorem foldS_one (W z0 z1 : ℕ) (st : Step) (k : ℕ) (R : ℕ → List ℕ) (vm : ℕ → ℕ) (t nv : ℕ) :
    (foldS W z0 z1 [st] (k, R, vm, t, nv)).2.2.2.2.1 = t + st.xs.length ∧
      (foldS W z0 z1 [st] (k, R, vm, t, nv)).2.2.2.2.2 = nv + xletsSize st.xs := by
  refine ⟨rfl, ?_⟩
  show nv + (xletsComp st.xs vm t nv).1.length = _
  rw [GenX.xletsComp_length]

/-- **`stepsCostV` of a list of steps**: the template terms of the steps plus the let-compile of all their
entries at any width `Z` above the final counters. -/
theorem stepsCostV_le (W z0 z1 Zs Zb Z : ℕ) : ∀ (l : List Step) (σ : CSt),
    σ.2.2.2.2 + xletsSize (runSteps l) < 2 ^ Z → σ.2.2.2.1 + (runSteps l).length < 2 ^ Z →
    stepsCostV W z0 z1 Zs Zb l σ ≤
      (l.map (stT W Zs Zb)).sum + (xletsSize (runSteps l) + (runSteps l).length) * cB Z
  | [], _, _, _ => by simp [stepsCostV]
  | st :: l, (k, R, vm, t, nv), hn, ht => by
    dsimp only at hn ht ⊢
    have hr : runSteps (st :: l) = st.xs ++ runSteps l := runSteps_cons st l
    rw [hr, _root_.LinearQuerySynthesis.Refined.XC.xletsSize_append] at hn
    rw [hr, List.length_append] at ht
    obtain ⟨f1, f2⟩ := foldS_one W z0 z1 st k R vm t nv
    have ih := stepsCostV_le W z0 z1 Zs Zb Z l (foldS W z0 z1 [st] (k, R, vm, t, nv)).2
      (by rw [f2]; omega) (by rw [f1]; omega)
    have hx : (st.1.evalC st.2.1 st.2.2 []).val = st.xs := by rw [RT.XP.evalC_val]; rfl
    have hc := GenX.xletsCompC_cost_le (Z := Z) st.xs vm t nv (by omega) (by omega)
    have e1 : stepsCostV W z0 z1 Zs Zb (st :: l) (k, R, vm, t, nv) =
        (stepV st.2.1 st.2.2 st.1 W z0 z1 k R vm t nv).cost +
          (szXP st.1 * (RT.XP.ob st.2.1 [] st.1 + 1) + W + 1) * cB Zs +
          szXP st.1 * xpBg st.2.1 Zs [] st.1 * cB Zb +
          stepsCostV W z0 z1 Zs Zb l (foldS W z0 z1 [st] (k, R, vm, t, nv)).2 := rfl
    rw [e1, stepV_cost, hx, hr, _root_.LinearQuerySynthesis.Refined.XC.xletsSize_append, List.length_append]
    simp only [List.map_cons, List.sum_cons, stT]
    have e2 : (xletsSize st.xs + xletsSize (runSteps l) + (st.xs.length + (runSteps l).length)) * cB Z =
        (xletsSize st.xs + st.xs.length) * cB Z + (xletsSize (runSteps l) + (runSteps l).length) * cB Z := by
      ring
    omega

/-- **One step's template terms** at most `(szXP q + 1)² (ob + W + 1) cB Z₁`, the template evaluated at one
width `Z₁ ≥ Zs, Zb` from its crude bound at `M`. -/
theorem stT_le {W Zs Zb Z₁ M : ℕ} {st : Step} (hM : 1 ≤ M) (hE : EnvB st.2.1 M) (hT : st.2.1.TabOK)
    (hZ : 1 ≤ Z₁) (hsh : st.2.2 < 2 ^ Z₁) (hb : bd M (st.1.cdA []) < 2 ^ Z₁) (hs : Zs ≤ Z₁) (hzb : Zb ≤ Z₁) :
    stT W Zs Zb st ≤ (szXP st.1 + 1) ^ 2 * (RT.XP.ob st.2.1 [] st.1 + W + 1) * cB Z₁ := by
  have h1 := RT.XP.cost_le_of_cdA st.1 hM hE hT hZ hsh hb
  have h2 := xpBg_le hT Zs st.1 [] [] Bnd.nil
  have c1 : cB Zs ≤ cB Z₁ := by unfold cB; gcongr
  have c2 : cB Zb ≤ cB Z₁ := by unfold cB; gcongr
  unfold stT
  set o := RT.XP.ob st.2.1 [] st.1
  set s := szXP st.1
  set x := xpBg st.2.1 Zs [] st.1
  set c := cB Z₁
  have t2 : (s * (o + 1) + W + 1) * cB Zs ≤ (s * (o + 1) + W + 1) * c := Nat.mul_le_mul_left _ c1
  have t3 : s * x * cB Zb ≤ s * (s * (o + 1)) * c := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) c2
  have t4 : o * c + (s * (o + 1) + W + 1) * c + s * (s * (o + 1)) * c ≤ (s + 1) ^ 2 * (o + W + 1) * c := by
    have e : (s + 1) ^ 2 * (o + W + 1) = o + (s * (o + 1) + W + 1) + s * (s * (o + 1)) +
        (s * s * W + s * o + 2 * s * W + s) := by ring
    have : o + (s * (o + 1) + W + 1) + s * (s * (o + 1)) ≤ (s + 1) ^ 2 * (o + W + 1) := by omega
    calc o * c + (s * (o + 1) + W + 1) * c + s * (s * (o + 1)) * c
        = (o + (s * (o + 1) + W + 1) + s * (s * (o + 1))) * c := by ring
      _ ≤ (s + 1) ^ 2 * (o + W + 1) * c := Nat.mul_le_mul_right _ this
  omega

end W12f

end IBC

end LinearQuerySynthesis

