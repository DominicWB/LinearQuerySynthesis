import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.RELet
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.RELet
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW

set_option autoImplicit false

/-!  # Two-width form of the case XPLet of the template compiler -/

/-! ## Section definitions (`xp_letNV`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}



theorem xp_letNV (H : HypV Y F Zb KN KZ KB) (a : NE) (q : RT.XP) (hq : ∀ L d, XPSpecV Y F Zb (KX KN KZ KB) q L d (codeXP Y q L d)) (L d : ℕ) :
    XPSpecV Y F Zb (KX KN KZ KB) (.letN a q) L d (codeXP Y (.letN a q) L d) := by
  intro hD ctx bctx cs s hl hB hlt hok hg hfit hrel hctx
  have hw : ent F (.letN a q) ctx = ent F q (ctx ++ [a.eval F.E ctx]) := rfl
  have hc : codeXP Y (.letN a q) L d = .seq (Y.callN L a (Y.CB + L)) (codeXP Y q (L + 1) d) := rfl
  simp only [szXP] at hD
  have hsz := one_le_szXP q
  rw [hw] at hok hfit ⊢
  rw [hc, run_seq_val, run_seq_cost]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.let_pre H (d := d) a (by omega) (by omega) hl hlt.1 (by omega) hrel hctx
  obtain ⟨r, g, o, f, w, k⟩ := hq (L + 1) d (by omega) (ctx ++ [a.eval F.E ctx])
    (bctx ++ [a.vb F.E bctx]) cs _ (by simp [hl]) (hB.snoc (NE.eval_le_vb H.tabOK hB a)) hlt.2 hok hg
    hfit p1 p2
  refine ⟨r, g, by rw [o, p4], Fr.trans p3 (Fr.mono f (by omega) le_rfl),
    fun x hx => by rw [w x hx, p5], ?_⟩
  have ec : ((RT.XP.letN a q).evalC F.E F.sh ctx).cost =
      (a.evalC F.E ctx).cost + (q.evalC F.E F.sh (ctx ++ [a.eval F.E ctx])).cost := by
    simp [RT.XP.evalC, NE.evalC_val]
  have eo : RT.XP.ob F.E bctx (.letN a q) = a.ob + RT.XP.ob F.E (bctx ++ [a.vb F.E bctx]) q := rfl
  have eb : D12.xpBg F.E F.Z ctx (.letN a q) = D12.xpBg F.E F.Z (ctx ++ [a.eval F.E ctx]) q := rfl
  rw [ec, eo, eb]
  simp only [szXP]
  have hbg := bg_leW (K := KX KN KZ KB) (b := D12.xpBg F.E F.Z (ctx ++ [a.eval F.E ctx]) q) (c := cB Zb)
    (show szXP q ≤ szNE a + szXP q + 1 by omega)
  have := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_let (KX KN KZ KB) (F.v + cB F.Z) (cB F.Z) KN (szNE a) (szXP q) a.ob
    (RT.XP.ob F.E (bctx ++ [a.vb F.E bctx]) q)
    (cs.cc F (ent F q (ctx ++ [a.eval F.E ctx]))).val.1.1.length
    (cs.cc F (ent F q (ctx ++ [a.eval F.E ctx]))).val.2.1.length (F.W + 1) (by unfold KX; omega) (by omega)
  omega

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

