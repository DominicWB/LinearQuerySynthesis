import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.REIte
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.BgW

set_option autoImplicit false

/-!  # Two-width form of the case XTIte of the template compiler -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}




theorem xt_iteV (H : HypV Y F Zb KN KZ KB) (c : Cmp) (x y : NE) (a b : RT.XT) (ha : ∀ L d, XTSpecV Y F Zb (KX KN KZ KB) a L d (codeXT Y a L d)) (hb : ∀ L d, XTSpecV Y F Zb (KX KN KZ KB) b L d (codeXT Y b L d)) (L d : ℕ) :
    XTSpecV Y F Zb (KX KN KZ KB) (.ite c x y a b) L d (codeXT Y (.ite c x y a b) L d) := by
  intro hD ctx bctx cs s hl hB hlt hvars hg hfit hrel hctx
  have hc : codeXT Y (.ite c x y a b) L d = Y.iteP L d c x y (codeXT Y a L d) (codeXT Y b L d) := rfl
  simp only [szXT] at hD
  have hsa := one_le_szXT a
  have hsb := one_le_szXT b
  obtain ⟨s3, c0, rel3, ctx3, fr3, out3, arr3, cc0, ev, ecost⟩ :=
    _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.ite_pre H (L := L) (d := d) c x y (codeXT Y a L d) (codeXT Y b L d) (by omega) hl hlt.1 hlt.2.1 hrel hctx
  rw [hc, ev, ecost]
  have eo : RT.XT.ob F.E bctx (.ite c x y a b) =
      x.ob + y.ob + 1 + RT.XT.ob F.E bctx a + RT.XT.ob F.E bctx b := rfl
  rw [eo]
  simp only [szXT]
  have hK : 2 * KN + 26 ≤ KX KN KZ KB := by unfold KX; omega
  by_cases ht : c.test (x.eval F.E ctx) (y.eval F.E ctx) = true
  · have hw : xent F (.ite c x y a b) ctx = xent F a ctx := by
      simp only [xent, RT.XT.eval, Cmp.sel, ht, ↓reduceIte]
    have ec : ((RT.XT.ite c x y a b).evalC F.E F.sh ctx).cost = (x.evalC F.E ctx).cost +
        (y.evalC F.E ctx).cost + cN (x.eval F.E ctx) (y.eval F.E ctx) + (a.evalC F.E F.sh ctx).cost := by
      simp [RT.XT.evalC, NE.evalC_val, ht]; omega
    rw [hw] at hvars hfit ⊢
    rw [ec]
    simp only [Cmp.sel, ht, ↓reduceIte]
    obtain ⟨r, g, o, f, w, k⟩ := ha L d (by omega) ctx bctx cs s3 hl hB hlt.2.2.1 hvars hg hfit rel3 ctx3
    refine ⟨r, g, by rw [o, out3], Fr.trans fr3 f, fun z hz => by rw [w z hz, arr3], ?_⟩
    have := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_br (KX KN KZ KB) (F.v + cB F.Z) (cB F.Z) KN (szNE x + szNE y) (szXT a)
      (RT.XT.ob F.E bctx a) (szNE x + szNE y + szXT a + szXT b + 1)
      (x.ob + y.ob + 1 + RT.XT.ob F.E bctx a + RT.XT.ob F.E bctx b)
      (cs.cc F [xent F a ctx]).val.1.1.length (cs.cc F [xent F a ctx]).val.2.1.length (F.W + 1) hK (by omega)
      (by
        have e : (szNE x + szNE y + szXT a + szXT b + 1) *
            (x.ob + y.ob + 1 + RT.XT.ob F.E bctx a + RT.XT.ob F.E bctx b + 1) =
            szXT a * (RT.XT.ob F.E bctx a + 1) + (szNE x + szNE y + 1) +
              (szXT b + (szNE x + szNE y + szXT b + 1) * RT.XT.ob F.E bctx a +
                szXT a * (x.ob + y.ob + 1 + RT.XT.ob F.E bctx b) +
                (szNE x + szNE y + szXT b + 1) * (x.ob + y.ob + 1 + RT.XT.ob F.E bctx b)) := by ring
        omega)
    have hbgI : D12.xtBg F.E F.Z ctx (RT.XT.ite c x y a b) = D12.xtBg F.E F.Z ctx a := by
      simp only [D12.xtBg, ht, ↓reduceIte]
    have hbgA := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (K := KX KN KZ KB) (b := D12.xtBg F.E F.Z ctx a) (c := cB Zb)
      (show szXT a ≤ szNE x + szNE y + szXT a + szXT b + 1 by omega)
    rw [hbgI]
    omega
  · have hw : xent F (.ite c x y a b) ctx = xent F b ctx := by
      simp only [xent, RT.XT.eval, Cmp.sel, ht]; rfl
    have ec : ((RT.XT.ite c x y a b).evalC F.E F.sh ctx).cost = (x.evalC F.E ctx).cost +
        (y.evalC F.E ctx).cost + cN (x.eval F.E ctx) (y.eval F.E ctx) + (b.evalC F.E F.sh ctx).cost := by
      simp [RT.XT.evalC, NE.evalC_val, ht]; omega
    rw [hw] at hvars hfit ⊢
    rw [ec]
    simp only [Cmp.sel, ht, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, g, o, f, w, k⟩ := hb L d (by omega) ctx bctx cs s3 hl hB hlt.2.2.2 hvars hg hfit rel3 ctx3
    refine ⟨r, g, by rw [o, out3], Fr.trans fr3 f, fun z hz => by rw [w z hz, arr3], ?_⟩
    have := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_br (KX KN KZ KB) (F.v + cB F.Z) (cB F.Z) KN (szNE x + szNE y) (szXT b)
      (RT.XT.ob F.E bctx b) (szNE x + szNE y + szXT a + szXT b + 1)
      (x.ob + y.ob + 1 + RT.XT.ob F.E bctx a + RT.XT.ob F.E bctx b)
      (cs.cc F [xent F b ctx]).val.1.1.length (cs.cc F [xent F b ctx]).val.2.1.length (F.W + 1) hK (by omega)
      (by
        have e : (szNE x + szNE y + szXT a + szXT b + 1) *
            (x.ob + y.ob + 1 + RT.XT.ob F.E bctx a + RT.XT.ob F.E bctx b + 1) =
            szXT b * (RT.XT.ob F.E bctx b + 1) + (szNE x + szNE y + 1) +
              (szXT a + (szNE x + szNE y + szXT a + 1) * RT.XT.ob F.E bctx b +
                szXT b * (x.ob + y.ob + 1 + RT.XT.ob F.E bctx a) +
                (szNE x + szNE y + szXT a + 1) * (x.ob + y.ob + 1 + RT.XT.ob F.E bctx a)) := by ring
        omega)
    have hbgI : D12.xtBg F.E F.Z ctx (RT.XT.ite c x y a b) = D12.xtBg F.E F.Z ctx b := by
      simp only [D12.xtBg, ht, Bool.false_eq_true, ↓reduceIte]
    have hbgB := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (K := KX KN KZ KB) (b := D12.xtBg F.E F.Z ctx b) (c := cB Zb)
      (show szXT b ≤ szNE x + szNE y + szXT a + szXT b + 1 by omega)
    rw [hbgI]
    omega

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

