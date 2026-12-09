import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.Fold
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.BgW

set_option autoImplicit false

/-!  # Two-width form of the case XPBase of the template compiler: the empty program, one entry, concatenation -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}



/-- The traffic of two consecutive nodes is within the traffic of their concatenation. -/
theorem traffic_app (K V Sp Sq op oq Gp Gq Ip Iq W : ℕ) :
    K * (Sp * (op + 1) + Gp + Ip * W) * V + K * (Sq * (oq + 1) + Gq + Iq * W) * V ≤
      K * ((Sp + Sq + 1) * (op + oq + 1) + (Gp + Gq) + (Ip + Iq) * W) * V := by
  have h1 : (Sp + Sq + 1) * (op + oq + 1) =
      Sp * (op + 1) + Sq * (oq + 1) + (Sp * oq + Sq * op + op + oq + 1) := by ring
  have h2 : K * ((Sp + Sq + 1) * (op + oq + 1) + (Gp + Gq) + (Ip + Iq) * W) * V =
      K * (Sp * (op + 1) + Gp + Ip * W) * V + K * (Sq * (oq + 1) + Gq + Iq * W) * V +
        K * (Sp * oq + Sq * op + op + oq + 1) * V := by
    rw [h1]; ring
  omega

theorem xp_nilV (H : HypV Y F Zb KN KZ KB)   (L d : ℕ) :
    XPSpecV Y F Zb (KX KN KZ KB) (.nil) L d (codeXP Y (.nil) L d) := by
  have _ := H
  intro _ ctx bctx cs s _ _ _ _ hg _ hrel _
  obtain ⟨c1, c2, c3, c4⟩ := cc_nil F cs
  have he : ent F .nil ctx = [] := rfl
  have hr : (codeXP Y .nil L d).run s = pure s := rfl
  rw [he, c4, hr, val_pure, cost_pure, c1]
  exact ⟨hrel, hg, by simp, Fr.refl L d s, Win.of_arr rfl, Nat.zero_le _⟩

theorem xp_oneV (H : HypV Y F Zb KN KZ KB) (t : RT.XT) (ht : ∀ L d, XTSpecV Y F Zb (KX KN KZ KB) t L d (codeXT Y t L d)) (L d : ℕ) :
    XPSpecV Y F Zb (KX KN KZ KB) (.one t) L d (codeXP Y (.one t) L d) := by
  have _ := H
  intro hD ctx bctx cs s hl hB hlt hok hg hfit hrel hctx
  have he : ent F (.one t) ctx = [xent F t ctx] := rfl
  have hc : codeXP Y (.one t) L d = codeXT Y t L d := rfl
  have hD' : L + d + szXT t ≤ Y.D := by simp only [szXP] at hD; omega
  rw [he] at hok hfit ⊢
  rw [hc]
  obtain ⟨r, g, o, f, w, k⟩ := ht L d hD' ctx bctx cs s hl hB hlt hok hg hfit hrel hctx
  refine ⟨r, g, o, f, w, le_trans k ?_⟩
  have ec : ((RT.XP.one t).evalC F.E F.sh ctx).cost = (t.evalC F.E F.sh ctx).cost := by
    simp [RT.XP.evalC]
  have eo : RT.XP.ob F.E bctx (.one t) = RT.XT.ob F.E bctx t := rfl
  have eb : D12.xpBg F.E F.Z ctx (.one t) = D12.xtBg F.E F.Z ctx t := rfl
  rw [ec, eo, eb]
  simp only [szXP]
  have : szXT t * (RT.XT.ob F.E bctx t + 1) ≤ (szXT t + 1) * (RT.XT.ob F.E bctx t + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have : szXT t ≤ szXT t + 1 := by omega
  gcongr

theorem xp_appV (H : HypV Y F Zb KN KZ KB) (p q : RT.XP) (hp : ∀ L d, XPSpecV Y F Zb (KX KN KZ KB) p L d (codeXP Y p L d)) (hq : ∀ L d, XPSpecV Y F Zb (KX KN KZ KB) q L d (codeXP Y q L d)) (L d : ℕ) :
    XPSpecV Y F Zb (KX KN KZ KB) (.app p q) L d (codeXP Y (.app p q) L d) := by
  have _ := H
  intro hD ctx bctx cs s hl hB hlt hok hg hfit hrel hctx
  have he : ent F (.app p q) ctx = ent F p ctx ++ ent F q ctx := by
    simp only [ent, RT.XP.eval, List.map_append]
  have hc : codeXP Y (.app p q) L d = .seq (codeXP Y p L d) (codeXP Y q L d) := rfl
  have hDp : L + d + szXP p ≤ Y.D := by simp only [szXP] at hD; omega
  have hDq : L + d + szXP q ≤ Y.D := by simp only [szXP] at hD; omega
  obtain ⟨a1, a2, a3, a4⟩ := cc_append F cs (ent F p ctx) (ent F q ctx)
  rw [he] at hok hfit ⊢
  rw [hc, run_seq_val, run_seq_cost, a4]
  rw [a4] at hfit
  obtain ⟨ok1, ok2⟩ := _root_.LinearQuerySynthesis.IBC.W1k.XLetsOK_split hok
  obtain ⟨n1, n2, n3⟩ := _root_.LinearQuerySynthesis.IBC.F1bW1l.next_mono (F := F) (cs.next F (ent F p ctx)) (ent F q ctx)
  have fit1 : Fit F (cs.next F (ent F p ctx)) := Fit.mono F hfit n1 n2 n3
  obtain ⟨r1, g1, o1, f1, w1, k1⟩ := hp L d hDp ctx bctx cs s hl hB hlt.1 ok1 hg fit1 hrel hctx
  have hctx1 := CtxAt.of_fr hctx hl f1
  have ok2' : XLetsOK (ent F q ctx) (cs.next F (ent F p ctx)).t := by
    rw [next_t]; exact ok2
  obtain ⟨r2, g2, o2, f2, w2, k2⟩ := hq L d hDq ctx bctx (cs.next F (ent F p ctx)) _ hl hB hlt.2 ok2' g1
    hfit r1 hctx1
  refine ⟨r2, g2, ?_, Fr.trans f1 f2, Win.trans w1 w2 (_root_.LinearQuerySynthesis.IBC.F1bW1l.next_mono (F := F) cs (ent F p ctx)).2.1 n2, ?_⟩
  · rw [o2, o1, a1, tp_append, List.append_assoc]
  · have ec : ((RT.XP.app p q).evalC F.E F.sh ctx).cost =
        (p.evalC F.E F.sh ctx).cost + (q.evalC F.E F.sh ctx).cost := by
      simp [RT.XP.evalC]
    have eo : RT.XP.ob F.E bctx (.app p q) = RT.XP.ob F.E bctx p + RT.XP.ob F.E bctx q := rfl
    have eb : D12.xpBg F.E F.Z ctx (.app p q) = D12.xpBg F.E F.Z ctx p + D12.xpBg F.E F.Z ctx q := rfl
    rw [ec, eo, eb, lc_append F cs (ent F p ctx) (ent F q ctx), a1, a2, List.length_append,
      List.length_append]
    simp only [szXP]
    have hbg := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_two (K := KX KN KZ KB) (b1 := D12.xpBg F.E F.Z ctx p) (b2 := D12.xpBg F.E F.Z ctx q)
      (c := cB Zb) (show szXP p ≤ szXP p + szXP q + 1 by omega) (show szXP q ≤ szXP p + szXP q + 1 by omega)
    have := traffic_app (KX KN KZ KB) (F.v + cB F.Z) (szXP p) (szXP q) (RT.XP.ob F.E bctx p)
      (RT.XP.ob F.E bctx q) (cs.cc F (ent F p ctx)).val.1.1.length
      ((cs.next F (ent F p ctx)).cc F (ent F q ctx)).val.1.1.length
      (cs.cc F (ent F p ctx)).val.2.1.length ((cs.next F (ent F p ctx)).cc F (ent F q ctx)).val.2.1.length
      (F.W + 1)
    omega

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

