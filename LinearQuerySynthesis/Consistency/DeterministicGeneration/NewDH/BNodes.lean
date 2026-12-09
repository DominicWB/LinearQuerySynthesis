import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.LoopY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.NodesY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BLoop
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Loop
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Hinted

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

variable {Y : Lay} {F : Fx} {Zb KN KZ KB Kx : ℕ} {CR : CRep} {lc : LeafC}

theorem yp_nilY (L d : ℕ) : YPSpecY Y F Zb Kx CR .nil L d (codeYP lc Y .nil L d) := by
  intro _ ctx bctx y s _ _ _ _ _ hg _ hrel _
  have he : YP.eval F.E ctx .nil = [] := rfl
  have hr : (codeYP lc Y .nil L d).run s = pure s := rfl
  rw [he, CSY.next_nil, CSY.gs_nil, hr, val_pure, cost_pure]
  exact ⟨hrel, hg, by simp, FrY.refl Y L d s, Win.of_arr rfl, Nat.zero_le _⟩

theorem yp_oneY (t : YT) (ht : ∀ L d, YTSpecY Y F Zb Kx CR t L d (codeYT lc Y t L d)) (L d : ℕ) :
    YPSpecY Y F Zb Kx CR (.one t) L d (codeYP lc Y (.one t) L d) := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  have he : YP.eval F.E ctx (.one t) = [t.eval F.E ctx] := rfl
  have hc : codeYP lc Y (.one t) L d = codeYT lc Y t L d := rfl
  have hD' : L + d + szYT t ≤ Y.D := by simp only [szYP] at hD; omega
  rw [he] at hbc hok hfit ⊢
  rw [hc]
  obtain ⟨r, g, o, f, w, k⟩ := ht L d hD' ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  refine ⟨r, g, o, f, w, le_trans k ?_⟩
  have eo : YP.ob F.E bctx (.one t) = YT.ob F.E bctx t := rfl
  have eb : ypBg F.E F.Z ctx (.one t) = ytBg F.E F.Z ctx t := rfl
  rw [eo, eb]
  simp only [szYP]
  have : szYT t * (YT.ob F.E bctx t + 1) ≤ (szYT t + 1) * (YT.ob F.E bctx t + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have : szYT t ≤ szYT t + 1 := by omega
  gcongr

theorem yp_appY (p q : YP) (hp : ∀ L d, YPSpecY Y F Zb Kx CR p L d (codeYP lc Y p L d))
    (hq : ∀ L d, YPSpecY Y F Zb Kx CR q L d (codeYP lc Y q L d)) (L d : ℕ) :
    YPSpecY Y F Zb Kx CR (.app p q) L d (codeYP lc Y (.app p q) L d) := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  have he : YP.eval F.E ctx (.app p q) = p.eval F.E ctx ++ q.eval F.E ctx := rfl
  have hc : codeYP lc Y (.app p q) L d = .seq (codeYP lc Y p L d) (codeYP lc Y q L d) := rfl
  have hDp : L + d + szYP p ≤ Y.D := by simp only [szYP] at hD; omega
  have hDq : L + d + szYP q ≤ Y.D := by simp only [szYP] at hD; omega
  have a1 := CSY.gs_append F y (p.eval F.E ctx) (q.eval F.E ctx)
  have a2 := CSY.ins_append F y (p.eval F.E ctx) (q.eval F.E ctx)
  have a4 := CSY.next_append F y (p.eval F.E ctx) (q.eval F.E ctx)
  rw [he] at hbc hok hfit ⊢
  rw [hc, run_seq_val, run_seq_cost, a4]
  rw [a4] at hfit
  obtain ⟨ok1, ok2⟩ := yletsOK_append hok
  obtain ⟨bc1, bc2⟩ := bcW_append hbc
  obtain ⟨n1, n2, n3⟩ := CSY.next_mono F (y.next F (p.eval F.E ctx)) (q.eval F.E ctx)
  have fit1 : FitY F (y.next F (p.eval F.E ctx)) := FitY.mono hfit n1 n2 n3
  obtain ⟨r1, g1, o1, f1, w1, k1⟩ := hp L d hDp ctx bctx y s hl hB hlt.1 bc1 ok1 hg fit1 hrel hctx
  have hctx1 := CtxAt.of_frY hctx hl f1
  have ok2' : YC.YLetsOK (q.eval F.E ctx) (y.next F (p.eval F.E ctx)).t := by
    rw [CSY.next_t]; exact ok2
  obtain ⟨r2, g2, o2, f2, w2, k2⟩ := hq L d hDq ctx bctx (y.next F (p.eval F.E ctx)) _ hl hB hlt.2 bc2 ok2'
    g1 hfit r1 hctx1
  refine ⟨r2, g2, ?_, FrY.trans f1 f2, Win.trans w1 w2 (CSY.next_mono F y (p.eval F.E ctx)).2.1 n2, ?_⟩
  · rw [o2, o1, a1, tp_append, List.append_assoc]
  · have eo : YP.ob F.E bctx (.app p q) = YP.ob F.E bctx p + YP.ob F.E bctx q := rfl
    have eb : ypBg F.E F.Z ctx (.app p q) = ypBg F.E F.Z ctx p + ypBg F.E F.Z ctx q := rfl
    rw [eo, eb, a1, a2, List.length_append, List.length_append]
    simp only [szYP]
    have hbg := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_two (K := Kx) (b1 := ypBg F.E F.Z ctx p) (b2 := ypBg F.E F.Z ctx q)
      (c := cB Zb) (show szYP p ≤ szYP p + szYP q + 1 by omega) (show szYP q ≤ szYP p + szYP q + 1 by omega)
    have := trafficY_app Kx (F.v + cB F.Z) (szYP p) (szYP q) (YP.ob F.E bctx p)
      (YP.ob F.E bctx q) (y.gs F (p.eval F.E ctx)).length
      ((y.next F (p.eval F.E ctx)).gs F (q.eval F.E ctx)).length
      (y.ins (p.eval F.E ctx)).length ((y.next F (p.eval F.E ctx)).ins (q.eval F.E ctx)).length
      (F.W + 1)
    omega

theorem yp_ofFnY (H : HV.HypV Y F Zb KN KZ KB) (hK : KX KN KZ KB ≤ Kx) (m : NE) (t : YT)
    (ht : ∀ L d, YTSpecY Y F Zb Kx CR t L d (codeYT lc Y t L d)) (L d : ℕ) :
    YPSpecY Y F Zb Kx CR (.ofFn m t) L d (codeYP lc Y (.ofFn m t) L d) := by
  intro hD ctx bctx y s hctx hB hLt hbc hok hg hfit hrel hc
  have hsz : szYP (.ofFn m t) = szNE m + szYT t + 1 := rfl
  have h1m := one_le_szNE m
  have h1t := one_le_szYT t
  have hLt' : m.Lt F.E ctx F.Z ∧ ∀ u < m.eval F.E ctx, ytLtV F.E F.Z Zb (ctx ++ [u]) t := hLt
  have hMV : (m.eval F.E ctx) ≤ (m.vb F.E bctx) := NE.eval_le_vb H.tabOK hB m
  set ch : ℕ → List YC.YE := fun u => [t.eval F.E (ctx ++ [u])] with hch
  have hent : YP.eval F.E ctx (.ofFn m t) = preY ch (m.eval F.E ctx) := by
    simp only [YP.eval, preY, ch]
    rw [flatten_map_single]
  rw [hent] at hbc hok hfit ⊢
  have hcode : codeYP lc Y (.ofFn m t) L d = Y.loopP L d m (codeYT lc Y t (L + 1) (d + 1)) := rfl
  rw [hcode]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := loopPY_spec H Kx (L := L) (d := d) m (codeYT lc Y t (L + 1) (d + 1)) ch
    (fun u => Kx * szYT t * ytBg F.E F.Z (ctx ++ [u]) t * cB Zb)
    (fun _ => szYT t * (YT.ob F.E (bctx ++ [(m.vb F.E bctx)]) t + 1))
    (by simp only [szYP] at hD; omega) (by simp only [szYP] at hD; omega) hctx hLt'.1
    (by simp only [szYP] at hD; omega)
    (fun u hu y' s' h1 h2 h3 h4 h5 h6 => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ht (L + 1) (d + 1) (by simp only [szYP] at hD; omega) (ctx ++ [u])
        (bctx ++ [(m.vb F.E bctx)]) y' s' (by simp [hctx]) (hB.snoc (by omega)) (hLt'.2 u hu) h5 h4 h2 h6 h1 h3
      exact ⟨b1, b2, b3, b4, b5, b6⟩)
    hok hbc hg hfit hrel hc
  refine ⟨r1, r2, r3, r4, r5, ?_⟩
  have hob : YP.ob F.E bctx (.ofFn m t) =
      m.ob + (m.vb F.E bctx) * (YT.ob F.E (bctx ++ [(m.vb F.E bctx)]) t + 1) := rfl
  have hS : ∑ u ∈ Finset.range (m.eval F.E ctx), szYT t * (YT.ob F.E (bctx ++ [(m.vb F.E bctx)]) t + 1) =
      (m.eval F.E ctx) * (szYT t * (YT.ob F.E (bctx ++ [(m.vb F.E bctx)]) t + 1)) := by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hS] at r6
  have hbg : ∑ u ∈ Finset.range (m.eval F.E ctx), Kx * szYT t * ytBg F.E F.Z (ctx ++ [u]) t * cB Zb ≤
      Kx * szYP (.ofFn m t) * ypBg F.E F.Z ctx (.ofFn m t) * cB Zb := by
    rw [_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.sum_bgW Kx (szYT t) (cB Zb) (fun u => ytBg F.E F.Z (ctx ++ [u]) t)]
    exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (by rw [hsz]; omega)
  have hev := ne_costY m hLt'.1
  rw [hob, hsz]
  rw [hsz] at hbg
  have hK' := KX_ge KN KZ KB
  exact le_trans r6 (loop_costY Kx KN (szNE m) (szYT t) (m.eval F.E ctx) (m.vb F.E bctx) m.ob
    (YT.ob F.E (bctx ++ [(m.vb F.E bctx)]) t) _ _ F.W (F.v + cB F.Z) (cB F.Z) _ _ _ _ (by omega) (by omega)
    hMV (Nat.le_add_left _ _) hev hbg)

theorem yp_loopY (H : HV.HypV Y F Zb KN KZ KB) (hK : KX KN KZ KB ≤ Kx) (m : NE) (q : YP)
    (hq : ∀ L d, YPSpecY Y F Zb Kx CR q L d (codeYP lc Y q L d)) (L d : ℕ) :
    YPSpecY Y F Zb Kx CR (.loop m q) L d (codeYP lc Y (.loop m q) L d) := by
  intro hD ctx bctx y s hctx hB hLt hbc hok hg hfit hrel hc
  have hsz : szYP (.loop m q) = szNE m + szYP q + 1 := rfl
  have h1m := one_le_szNE m
  have h1q := one_le_szYP q
  have hLt' : m.Lt F.E ctx F.Z ∧ ∀ u < m.eval F.E ctx, ypLtV F.E F.Z Zb (ctx ++ [u]) q := hLt
  have hMV : (m.eval F.E ctx) ≤ (m.vb F.E bctx) := NE.eval_le_vb H.tabOK hB m
  set ch : ℕ → List YC.YE := fun u => q.eval F.E (ctx ++ [u]) with hch
  have hent : YP.eval F.E ctx (.loop m q) = preY ch (m.eval F.E ctx) := rfl
  rw [hent] at hbc hok hfit ⊢
  have hcode : codeYP lc Y (.loop m q) L d = Y.loopP L d m (codeYP lc Y q (L + 1) (d + 1)) := rfl
  rw [hcode]
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := loopPY_spec H Kx (L := L) (d := d) m (codeYP lc Y q (L + 1) (d + 1)) ch
    (fun u => Kx * szYP q * ypBg F.E F.Z (ctx ++ [u]) q * cB Zb)
    (fun _ => szYP q * (YP.ob F.E (bctx ++ [(m.vb F.E bctx)]) q + 1))
    (by simp only [szYP] at hD; omega) (by simp only [szYP] at hD; omega) hctx hLt'.1
    (by simp only [szYP] at hD; omega)
    (fun u hu y' s' h1 h2 h3 h4 h5 h6 => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hq (L + 1) (d + 1) (by simp only [szYP] at hD; omega) (ctx ++ [u])
        (bctx ++ [(m.vb F.E bctx)]) y' s' (by simp [hctx]) (hB.snoc (by omega)) (hLt'.2 u hu) h5 h4 h2 h6 h1 h3
      exact ⟨b1, b2, b3, b4, b5, b6⟩)
    hok hbc hg hfit hrel hc
  refine ⟨r1, r2, r3, r4, r5, ?_⟩
  have hob : YP.ob F.E bctx (.loop m q) =
      m.ob + (m.vb F.E bctx) * (YP.ob F.E (bctx ++ [(m.vb F.E bctx)]) q + 1) := rfl
  have hS : ∑ u ∈ Finset.range (m.eval F.E ctx), szYP q * (YP.ob F.E (bctx ++ [(m.vb F.E bctx)]) q + 1) =
      (m.eval F.E ctx) * (szYP q * (YP.ob F.E (bctx ++ [(m.vb F.E bctx)]) q + 1)) := by
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [hS] at r6
  have hbg : ∑ u ∈ Finset.range (m.eval F.E ctx), Kx * szYP q * ypBg F.E F.Z (ctx ++ [u]) q * cB Zb ≤
      Kx * szYP (.loop m q) * ypBg F.E F.Z ctx (.loop m q) * cB Zb := by
    rw [_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.sum_bgW Kx (szYP q) (cB Zb) (fun u => ypBg F.E F.Z (ctx ++ [u]) q)]
    exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (by rw [hsz]; omega)
  have hev := ne_costY m hLt'.1
  rw [hob, hsz]
  rw [hsz] at hbg
  have hK' := KX_ge KN KZ KB
  exact le_trans r6 (loop_costY Kx KN (szNE m) (szYP q) (m.eval F.E ctx) (m.vb F.E bctx) m.ob
    (YP.ob F.E (bctx ++ [(m.vb F.E bctx)]) q) _ _ F.W (F.v + cB F.Z) (cB F.Z) _ _ _ _ (by omega) (by omega)
    hMV (Nat.le_add_left _ _) hev hbg)

theorem yp_letNY (H : HV.HypV Y F Zb KN KZ KB) (hK : KX KN KZ KB ≤ Kx) (a : NE) (q : YP)
    (hq : ∀ L d, YPSpecY Y F Zb Kx CR q L d (codeYP lc Y q L d)) (L d : ℕ) :
    YPSpecY Y F Zb Kx CR (.letN a q) L d (codeYP lc Y (.letN a q) L d) := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  have hw : YP.eval F.E ctx (.letN a q) = q.eval F.E (ctx ++ [a.eval F.E ctx]) := rfl
  have hc : codeYP lc Y (.letN a q) L d = .seq (Y.callN L a (Y.CB + L)) (codeYP lc Y q (L + 1) d) := rfl
  simp only [szYP] at hD
  have hsz := one_le_szYP q
  rw [hw] at hbc hok hfit ⊢
  rw [hc, run_seq_val, run_seq_cost]
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := letY_pre H (d := d) a (by omega) (by omega) hl hlt.1 (by omega) hrel hctx
  obtain ⟨r, g, o, f, w, k⟩ := hq (L + 1) d (by omega) (ctx ++ [a.eval F.E ctx])
    (bctx ++ [a.vb F.E bctx]) y _ (by simp [hl]) (hB.snoc (NE.eval_le_vb H.tabOK hB a)) hlt.2 hbc hok hg
    hfit p1 p2
  refine ⟨r, g, by rw [o, p4], FrY.trans p3 (FrY.mono f (by omega) le_rfl),
    fun x hx => by rw [w x hx, p5], ?_⟩
  have eo : YP.ob F.E bctx (.letN a q) = a.ob + YP.ob F.E (bctx ++ [a.vb F.E bctx]) q := rfl
  have eb : ypBg F.E F.Z ctx (.letN a q) = ypBg F.E F.Z (ctx ++ [a.eval F.E ctx]) q := rfl
  rw [eo, eb]
  simp only [szYP]
  have hbg := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (K := Kx) (b := ypBg F.E F.Z (ctx ++ [a.eval F.E ctx]) q) (c := cB Zb)
    (show szYP q ≤ szNE a + szYP q + 1 by omega)
  have hev := ne_costY a hlt.1
  have hK' := KX_ge KN KZ KB
  have := trafficY_let Kx (F.v + cB F.Z) (cB F.Z) (KN + 1) (szNE a) (szYP q) a.ob
    (YP.ob F.E (bctx ++ [a.vb F.E bctx]) q)
    (y.gs F (q.eval F.E (ctx ++ [a.eval F.E ctx]))).length
    (y.ins (q.eval F.E (ctx ++ [a.eval F.E ctx]))).length (F.W + 1) (by omega) (by omega)
  have e : (2 * (KN + 1) * szNE a + 8) * cB F.Z = (2 * KN * szNE a + 8) * cB F.Z + szNE a * cB F.Z +
      szNE a * cB F.Z := by ring
  omega

theorem yt_iteY (H : HV.HypV Y F Zb KN KZ KB) (hK : KX KN KZ KB ≤ Kx) (c : Cmp) (x z : NE) (a b : YT)
    (ha : ∀ L d, YTSpecY Y F Zb Kx CR a L d (codeYT lc Y a L d))
    (hb : ∀ L d, YTSpecY Y F Zb Kx CR b L d (codeYT lc Y b L d)) (L d : ℕ) :
    YTSpecY Y F Zb Kx CR (.ite c x z a b) L d (codeYT lc Y (.ite c x z a b) L d) := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  have hc : codeYT lc Y (.ite c x z a b) L d = Y.iteP L d c x z (codeYT lc Y a L d) (codeYT lc Y b L d) := rfl
  simp only [szYT] at hD
  have hsa := one_le_szYT a
  have hsb := one_le_szYT b
  obtain ⟨s3, c0, rel3, ctx3, fr3, out3, arr3, cc0, ev, ecost⟩ :=
    iteY_pre H (L := L) (d := d) c x z (codeYT lc Y a L d) (codeYT lc Y b L d) (by omega) hl hlt.1 hlt.2.1 hrel
      hctx
  rw [hc, ev, ecost]
  have eo : YT.ob F.E bctx (.ite c x z a b) =
      x.ob + z.ob + 1 + YT.ob F.E bctx a + YT.ob F.E bctx b := rfl
  rw [eo]
  simp only [szYT]
  have hK' := KX_ge KN KZ KB
  have hcx := ne_costY x hlt.1
  have hcz := ne_costY z hlt.2.1
  have e : (2 * (KN + 1) * (szNE x + szNE z) + 26) * cB F.Z = (2 * KN * (szNE x + szNE z) + 26) * cB F.Z +
      szNE x * cB F.Z + szNE z * cB F.Z + (szNE x + szNE z) * cB F.Z := by ring
  by_cases ht : c.test (x.eval F.E ctx) (z.eval F.E ctx) = true
  · have hw : YT.eval F.E ctx (.ite c x z a b) = a.eval F.E ctx := by
      simp only [YT.eval, Cmp.sel, ht, ↓reduceIte]
    rw [hw] at hbc hok hfit ⊢
    simp only [Cmp.sel, ht, ↓reduceIte]
    obtain ⟨r, g, o, f, w, k⟩ := ha L d (by omega) ctx bctx y s3 hl hB hlt.2.2.1 hbc hok hg hfit rel3 ctx3
    refine ⟨r, g, by rw [o, out3], FrY.trans fr3 f, fun u hu => by rw [w u hu, arr3], ?_⟩
    have := trafficY_br Kx (F.v + cB F.Z) (cB F.Z) (KN + 1) (szNE x + szNE z) (szYT a)
      (YT.ob F.E bctx a) (szNE x + szNE z + szYT a + szYT b + 1)
      (x.ob + z.ob + 1 + YT.ob F.E bctx a + YT.ob F.E bctx b)
      (y.gs F [a.eval F.E ctx]).length (y.ins [a.eval F.E ctx]).length (F.W + 1) (by omega) (by omega)
      (by
        have e : (szNE x + szNE z + szYT a + szYT b + 1) *
            (x.ob + z.ob + 1 + YT.ob F.E bctx a + YT.ob F.E bctx b + 1) =
            szYT a * (YT.ob F.E bctx a + 1) + (szNE x + szNE z + 1) +
              (szYT b + (szNE x + szNE z + szYT b + 1) * YT.ob F.E bctx a +
                szYT a * (x.ob + z.ob + 1 + YT.ob F.E bctx b) +
                (szNE x + szNE z + szYT b + 1) * (x.ob + z.ob + 1 + YT.ob F.E bctx b)) := by ring
        omega)
    have hbgI : ytBg F.E F.Z ctx (YT.ite c x z a b) = ytBg F.E F.Z ctx a := by
      simp only [ytBg, ht, ↓reduceIte]
    have hbgA := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (K := Kx) (b := ytBg F.E F.Z ctx a) (c := cB Zb)
      (show szYT a ≤ szNE x + szNE z + szYT a + szYT b + 1 by omega)
    rw [hbgI]
    omega
  · have hw : YT.eval F.E ctx (.ite c x z a b) = b.eval F.E ctx := by
      simp only [YT.eval, Cmp.sel, ht]; rfl
    rw [hw] at hbc hok hfit ⊢
    simp only [Cmp.sel, ht, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, g, o, f, w, k⟩ := hb L d (by omega) ctx bctx y s3 hl hB hlt.2.2.2 hbc hok hg hfit rel3 ctx3
    refine ⟨r, g, by rw [o, out3], FrY.trans fr3 f, fun u hu => by rw [w u hu, arr3], ?_⟩
    have := trafficY_br Kx (F.v + cB F.Z) (cB F.Z) (KN + 1) (szNE x + szNE z) (szYT b)
      (YT.ob F.E bctx b) (szNE x + szNE z + szYT a + szYT b + 1)
      (x.ob + z.ob + 1 + YT.ob F.E bctx a + YT.ob F.E bctx b)
      (y.gs F [b.eval F.E ctx]).length (y.ins [b.eval F.E ctx]).length (F.W + 1) (by omega) (by omega)
      (by
        have e : (szNE x + szNE z + szYT a + szYT b + 1) *
            (x.ob + z.ob + 1 + YT.ob F.E bctx a + YT.ob F.E bctx b + 1) =
            szYT b * (YT.ob F.E bctx b + 1) + (szNE x + szNE z + 1) +
              (szYT a + (szNE x + szNE z + szYT a + 1) * YT.ob F.E bctx b +
                szYT b * (x.ob + z.ob + 1 + YT.ob F.E bctx a) +
                (szNE x + szNE z + szYT a + 1) * (x.ob + z.ob + 1 + YT.ob F.E bctx a)) := by ring
        omega)
    have hbgI : ytBg F.E F.Z ctx (YT.ite c x z a b) = ytBg F.E F.Z ctx b := by
      simp only [ytBg, ht, Bool.false_eq_true, ↓reduceIte]
    have hbgB := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (K := Kx) (b := ytBg F.E F.Z ctx b) (c := cB Zb)
      (show szYT b ≤ szNE x + szNE z + szYT a + szYT b + 1 by omega)
    rw [hbgI]
    omega

theorem yt_specY (H : HV.HypV Y F Zb KN KZ KB) (hK : KX KN KZ KB ≤ Kx) (hL : LeafAt lc CR Y F Zb Kx) :
    ∀ (x : YT) (L d : ℕ), YTSpecY Y F Zb Kx CR x L d (codeYT lc Y x L d)
  | .wd t, L, d => hL.1 t L d
  | .bc1 a g, L, d => hL.2.1 a g L d
  | .bcE a g, L, d => hL.2.2.1 a g L d
  | .bcH a g h, L, d => hL.2.2.2.1 a g h L d
  | .raw a k, L, d => hL.2.2.2.2 a k L d
  | .ite c x z a b, L, d => yt_iteY H hK c x z a b (yt_specY H hK hL a) (yt_specY H hK hL b) L d

theorem yp_specY (H : HV.HypV Y F Zb KN KZ KB) (hK : KX KN KZ KB ≤ Kx) (hL : LeafAt lc CR Y F Zb Kx) :
    ∀ (q : YP) (L d : ℕ), YPSpecY Y F Zb Kx CR q L d (codeYP lc Y q L d)
  | .nil, L, d => yp_nilY L d
  | .one t, L, d => yp_oneY t (yt_specY H hK hL t) L d
  | .app p q, L, d => yp_appY p q (yp_specY H hK hL p) (yp_specY H hK hL q) L d
  | .ofFn m t, L, d => yp_ofFnY H hK m t (yt_specY H hK hL t) L d
  | .loop m q, L, d => yp_loopY H hK m q (yp_specY H hK hL q) L d
  | .letN a q, L, d => yp_letNY H hK a q (yp_specY H hK hL q) L d

end LinearQuerySynthesis.IBC.D11G.GY.Hinted
