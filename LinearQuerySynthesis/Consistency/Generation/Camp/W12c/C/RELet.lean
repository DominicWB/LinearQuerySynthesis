import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.BgV

set_option autoImplicit false

/-!  # Case RELet of the template compiler -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- **The let step** `CB + L := a`: the compile state is kept, the context grows by the value of `a`. -/
theorem let_pre (H : HypV Y F Zb KN KZ KB) {L d : ℕ} (a : NE) {ctx : List ℕ} {cs : CS} {s : St}
    (hL : L < Y.D) (hd : d ≤ Y.D) (hl : ctx.length = L) (ha : a.Lt F.E ctx F.Z) (hsz : szNE a ≤ Y.D)
    (hrel : RelV Y F cs s) (hctx : CtxAt s Y.CB ctx) :
    RelV Y F cs ((Y.callN L a (Y.CB + L)).run s).val ∧
      CtxAt ((Y.callN L a (Y.CB + L)).run s).val Y.CB (ctx ++ [a.eval F.E ctx]) ∧
      Fr Y L d s ((Y.callN L a (Y.CB + L)).run s).val ∧
      ((Y.callN L a (Y.CB + L)).run s).val.out = s.out ∧
      ((Y.callN L a (Y.CB + L)).run s).val.arr = s.arr ∧
      ((Y.callN L a (Y.CB + L)).run s).cost ≤ (a.evalC F.E ctx).cost + (2 * KN * szNE a + 8) * cB F.Z := by
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCB : Y.CB = Y.b + 8 := rfl
  obtain ⟨hk, hv, hc⟩ := callN_specV H a (r := Y.CB + L) hL.le hl ha hsz hrel.env hctx (by omega)
  have fr : Fr Y L d s ((Y.callN L a (Y.CB + L)).run s).val :=
    fr_of_keepR hL.le hd hk (fun j (hj : j = Y.CB + L) => by rw [hj]; exact free_CB Y hL)
  refine ⟨RelV.of_frame hrel hk.1 (fun A _ => by rw [hk.2.1]) (fun j (hj : j = Y.CB + L) => by omega)
    (by omega) (by omega) hga, ctxAt_snoc (CtxAt.of_fr hctx hl fr) (by rw [hl]; exact hv), fr, hk.2.2,
    hk.2.1, hc⟩

/-- The traffic of the let node pays for its evaluation of `a`. -/
theorem traffic_let (K V B C sa S oa o G I W : ℕ) (hK : 2 * C + 8 ≤ K) (hB : B ≤ V) :
    (2 * C * sa + 8) * B + K * (S * (o + 1) + G + I * W) * V ≤
      K * ((sa + S + 1) * (oa + o + 1) + G + I * W) * V := by
  have h1 : (sa + S + 1) * (oa + o + 1) = S * (o + 1) + (sa + 1) + (S * oa + (sa + 1) * (oa + o)) := by ring
  have h2 : K * ((sa + S + 1) * (oa + o + 1) + G + I * W) * V =
      K * (S * (o + 1) + G + I * W) * V + K * (sa + 1) * V + K * (S * oa + (sa + 1) * (oa + o)) * V := by
    rw [h1]; ring
  have h3 : 2 * C * sa + 8 ≤ K * (sa + 1) := by nlinarith
  have h4 : (2 * C * sa + 8) * B ≤ K * (sa + 1) * V :=
    le_trans (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_left _ hB)
  omega

theorem re_letNV (H : HypV Y F Zb KN KZ KB) (a : NE) (t : RT.RE) (ht : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) t L d (codeRE Y t L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.letN a t) L d (codeRE Y (.letN a t) L d) := by
  intro hD ctx bctx cs s hl hB hlt hvars hg hfit hrel hctx
  have hw : wex F (.letN a t) ctx = wex F t (ctx ++ [a.eval F.E ctx]) := rfl
  have hc : codeRE Y (.letN a t) L d = .seq (Y.callN L a (Y.CB + L)) (codeRE Y t (L + 1) d) := rfl
  simp only [szRE] at hD
  have hsz := one_le_szRE t
  rw [hw] at hvars hfit ⊢
  rw [hc, run_seq_val, run_seq_cost]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := let_pre H (d := d) a (by omega) (by omega) hl hlt.1 (by omega) hrel hctx
  obtain ⟨r, g, v, o, f, w, k⟩ := ht (L + 1) d (by omega) (ctx ++ [a.eval F.E ctx])
    (bctx ++ [a.vb F.E bctx]) cs _ (by simp [hl]) (hB.snoc (NE.eval_le_vb H.tabOK hB a)) hlt.2 hvars hg
    hfit p1 p2
  refine ⟨r, g, v, by rw [o, p4], Fr.trans p3 (Fr.mono f (by omega) le_rfl),
    fun x hx => by rw [w x hx, p5], ?_⟩
  have ec : ((RT.RE.letN a t).evalC F.E F.sh ctx).cost =
      (a.evalC F.E ctx).cost + (t.evalC F.E F.sh (ctx ++ [a.eval F.E ctx])).cost := by
    simp [RT.RE.evalC, NE.evalC_val]
  have eo : RT.RE.ob F.E bctx (.letN a t) = a.ob + RT.RE.ob F.E (bctx ++ [a.vb F.E bctx]) t := rfl
  -- the wide constants of the body fit the node's charge
  have hbg : D12.reBg F.E F.Z ctx (.letN a t) = D12.reBg F.E F.Z (ctx ++ [a.eval F.E ctx]) t := rfl
  have hbm : KX KN KZ KB * szRE t * D12.reBg F.E F.Z (ctx ++ [a.eval F.E ctx]) t * cB Zb ≤
      KX KN KZ KB * szRE (.letN a t) * D12.reBg F.E F.Z (ctx ++ [a.eval F.E ctx]) t * cB Zb :=
    _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_mono (by simp only [szRE]; omega) le_rfl
  rw [ec, eo, hbg]
  simp only [szRE] at hbm ⊢
  have := traffic_let (KX KN KZ KB) (F.v + cB F.Z) (cB F.Z) KN (szNE a) (szRE t) a.ob
    (RT.RE.ob F.E (bctx ++ [a.vb F.E bctx]) t)
    (cs.wc F (cs.ins (wex F t (ctx ++ [a.eval F.E ctx])))).val.1.length
    (cs.ins (wex F t (ctx ++ [a.eval F.E ctx]))).length (F.W + 1) (by unfold KX; omega) (by omega)
  omega

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

