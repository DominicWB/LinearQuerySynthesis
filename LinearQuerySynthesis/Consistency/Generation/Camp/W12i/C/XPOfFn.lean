import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.BgW

set_option autoImplicit false

/-!  # Two-width form of the case XPOfFn of the template compiler -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

theorem xp_ofFnV (H : HypV Y F Zb KN KZ KB) (m : NE) (t : RT.XT) (ht : ∀ L d, XTSpecV Y F Zb (KX KN KZ KB) t L d (codeXT Y t L d)) (L d : ℕ) :
    XPSpecV Y F Zb (KX KN KZ KB) (.ofFn m t) L d (codeXP Y (.ofFn m t) L d) := by
  intro hD ctx bctx cs s hctx hB hLt hok hg hfit hrel hc
  have hsz : szXP (.ofFn m t) = szNE m + szXT t + 1 := rfl
  have h1m := one_le_szNE m
  have h1t := one_le_szXT t
  have hLt' : m.Lt F.E ctx F.Z ∧ ∀ u < m.eval F.E ctx, D12.xtLtV F.E F.Z Zb (ctx ++ [u]) t := hLt
  have hMV : (m.eval F.E ctx) ≤ (m.vb F.E bctx) := NE.eval_le_vb H.tabOK hB m
  set ch : ℕ → List XE := fun u => [xent F t (ctx ++ [u])] with hch
  have hent : ent F (.ofFn m t) ctx = pre ch (m.eval F.E ctx) := by
    simp only [ent, RT.XP.eval, pre, ch, List.map_map]
    rw [flatten_map_single]; rfl
  rw [hent] at hok hfit ⊢
  have hcode : codeXP Y (.ofFn m t) L d = Y.loopP L d m (codeXT Y t (L + 1) (d + 1)) := rfl
  rw [hcode]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := loopP_specV H (KX KN KZ KB) (L := L) (d := d) m (codeXT Y t (L + 1) (d + 1)) ch
    (fun u => (t.evalC F.E F.sh (ctx ++ [u])).cost +
      KX KN KZ KB * szXT t * D12.xtBg F.E F.Z (ctx ++ [u]) t * cB Zb) (fun _ => szXT t * (t.ob F.E (bctx ++ [(m.vb F.E bctx)]) + 1))
    (by omega) (by omega) hctx hLt'.1 (by omega)
    (fun u hu cs' s' h1 h2 h3 h4 h5 => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ht (L + 1) (d + 1) (by omega) (ctx ++ [u])
        (bctx ++ [(m.vb F.E bctx)]) cs' s' (by simp [hctx]) (hB.snoc (by omega)) (hLt'.2 u hu) h4 h2 h5 h1 h3
      exact ⟨b1, b2, b3, b4, b5, le_trans b6 _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.add_swW⟩)
    hok hg hfit hrel hc
  refine ⟨r1, r2, r3, r4, r5, ?_⟩
  have hev : ((RT.XP.ofFn m t).evalC F.E F.sh ctx).cost = (m.evalC F.E ctx).cost +
      ∑ r ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [r])).cost + cN r 1) := by
    simp only [RT.XP.evalC, cost_bind, NE.evalC_val, _root_.LinearQuerySynthesis.IBC.mapRC_cost_sum, zero_add]
  have hob : (RT.XP.ofFn m t).ob F.E bctx = m.ob + (m.vb F.E bctx) * (t.ob F.E (bctx ++ [(m.vb F.E bctx)]) + 1) := rfl
  have hCb : ∑ u ∈ Finset.range (m.eval F.E ctx), (t.evalC F.E F.sh (ctx ++ [u])).cost ≤
      ∑ r ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [r])).cost + cN r 1) :=
    Finset.sum_le_sum fun r _ => Nat.le_add_right _ _
  have hS : ∑ u ∈ Finset.range (m.eval F.E ctx), szXT t * (t.ob F.E (bctx ++ [(m.vb F.E bctx)]) + 1) =
      (m.eval F.E ctx) * (szXT t * (t.ob F.E (bctx ++ [(m.vb F.E bctx)]) + 1)) := by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hS] at r6
  have hsplit : ∑ u ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [u])).cost +
      KX KN KZ KB * szXT t * D12.xtBg F.E F.Z (ctx ++ [u]) t * cB Zb) =
      ∑ u ∈ Finset.range (m.eval F.E ctx), (t.evalC F.E F.sh (ctx ++ [u])).cost +
      KX KN KZ KB * szXT t * D12.xpBg F.E F.Z ctx (.ofFn m t) * cB Zb := by
    rw [Finset.sum_add_distrib, _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.sum_bgW (KX KN KZ KB) (szXT t) (cB Zb)
      (fun u => D12.xtBg F.E F.Z (ctx ++ [u]) t)]
    rfl
  rw [hsplit] at r6
  have hbgl := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (K := KX KN KZ KB) (b := D12.xpBg F.E F.Z ctx (.ofFn m t)) (c := cB Zb)
    (show szXT t ≤ szNE m + szXT t + 1 by omega)
  rw [hev, hob, hsz]
  have ha := loop_arith (K := KX KN KZ KB) (KN := KN) (A := szNE m) (Q := szXT t) (M := m.eval F.E ctx) (V := m.vb F.E bctx)
    (mob := m.ob) (o := t.ob F.E (bctx ++ [(m.vb F.E bctx)])) (G := (cs.cc F (pre ch (m.eval F.E ctx))).val.1.1.length)
    (I := (cs.cc F (pre ch (m.eval F.E ctx))).val.2.1.length) (W := F.W) (P := F.v + cB F.Z) (c := cB F.Z)
    (by simp only [KX]; omega) (by simp only [KX]; omega) hMV (Nat.le_add_left _ _)
  omega

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

