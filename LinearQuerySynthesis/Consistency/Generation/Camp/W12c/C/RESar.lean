import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.REBin
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.BgV

set_option autoImplicit false

/-!
 # Case RESar of the template compiler

The operand at depth `d + 1`, its result register saved in `SL d`; the shift amount (a number template) into
`SC d` through F1a (`callN_spec`); then one `sar` instruction through B2 (`callB_spec`) with the result register
index into `SR d`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}


/-- The traffic of a shift node. -/
theorem sar_arith {Kx KN KB V cBZ cBb cP cmv cN cC cx cc bx ci sx sc ox oc ga gi ia W : ℕ}
    (hK1 : 2 * KN ≤ Kx) (hK2 : KB + 112 ≤ Kx) (hV : cBZ ≤ V)
    (h1 : cP ≤ cx + Kx * sx * bx * cBb + Kx * (sx * (ox + 1) + ga + ia * (W + 1)) * V) (h2 : cmv ≤ 8 * cBZ)
    (h3 : cN ≤ cc + (2 * KN * sc + 8) * cBZ) (h4 : cC ≤ KB * ci + (KB + 96) * (gi + W + 1) * V)
    (hci : ci = 0) :
    cP + (cmv + (cN + cC)) ≤ cx + cc + Kx * (sx + sc + 1) * bx * cBb +
      Kx * ((sx + sc + 1) * (ox + oc + 1) + (ga + gi) + (ia + 1) * (W + 1)) * V := by
  rw [hci, Nat.mul_zero, Nat.zero_add] at h4
  have hb : Kx * sx * bx * cBb ≤ Kx * (sx + sc + 1) * bx * cBb := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_mono (by omega) le_rfl
  have hT : sx * (ox + 1) + ga + ia * (W + 1) + (sc + gi + W + 2) ≤
      (sx + sc + 1) * (ox + oc + 1) + (ga + gi) + (ia + 1) * (W + 1) := by
    have e1 : (sx + sc + 1) * (ox + oc + 1) =
        sx * (ox + 1) + sc + (sx * oc + sc * ox + sc * oc + ox + oc + 1) := by ring
    have e2 : (ia + 1) * (W + 1) = ia * (W + 1) + (W + 1) := by ring
    omega
  have hm := Nat.mul_le_mul_right V (Nat.mul_le_mul_left Kx hT)
  have e3 : Kx * (sx * (ox + 1) + ga + ia * (W + 1) + (sc + gi + W + 2)) * V =
      Kx * (sx * (ox + 1) + ga + ia * (W + 1)) * V + Kx * sc * V + Kx * (gi + W + 1) * V + Kx * V := by
    ring
  have e4 : (2 * KN * sc + 8) * cBZ = 2 * KN * sc * cBZ + 8 * cBZ := by ring
  have h5 : 2 * KN * sc * cBZ ≤ Kx * sc * V := Nat.mul_le_mul (Nat.mul_le_mul_right sc hK1) hV
  have h6 : (KB + 96) * (gi + W + 1) * V ≤ Kx * (gi + W + 1) * V :=
    Nat.mul_le_mul_right V (Nat.mul_le_mul_right _ (by omega))
  have h7 : 16 * V ≤ Kx * V := Nat.mul_le_mul_right V (by omega)
  omega

/-- **The shift node.** -/
theorem re_sarV (H : HypV Y F Zb KN KZ KB) (x : RT.RE) (c : NE) (hx : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.sar x c) L d (codeRE Y (.sar x c) L d) := by
  change RESpecV Y F Zb (KX KN KZ KB) (.sar x c) L d (.seq (codeRE Y x L (d + 1)) (.seq (mv (Y.SL d) (Y.SR (d + 1)))
    (.seq (Y.callN L c (Y.SC d)) (Y.callB .sar (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d)))))
  intro hD ctx bctx cs s hctx hB hLe hV hg hfit hrel hc
  -- the numbers of the layout
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hW1 := H.W1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hSRd : ∀ d', Y.SR d' = Y.SB + 4 * d' := fun _ => rfl
  have hSLd : Y.SL d = Y.SB + 4 * d + 1 := rfl
  have hSCd : Y.SC d = Y.SB + 4 * d + 2 := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hsx := one_le_szRE x
  have hsc := one_le_szNE c
  have hD' : L + d + (szRE x + szNE c + 1) ≤ Y.D := hD
  have hLD : L ≤ Y.D := by omega
  have hdD : d + 3 ≤ Y.D := by omega
  have rSL : Y.SL d < Y.BB := by rw [hSLd, hSBd, hBBd]; omega
  have rSC : Y.SC d < Y.BB := by rw [hSCd, hSBd, hBBd]; omega
  have rSR : Y.SR d < Y.BB := by rw [hSRd, hSBd, hBBd]; omega
  have rSR1 : Y.SR (d + 1) < Y.BB := by rw [hSRd, hSBd, hBBd]; omega
  have rSR8 : Y.b + 8 ≤ Y.SR d := by rw [hSRd, hSBd]; omega
  have rSL8 : Y.b + 8 ≤ Y.SL d := by rw [hSLd, hSBd]; omega
  have rSC8 : Y.b + 8 ≤ Y.SC d := by rw [hSCd, hSBd]; omega
  have rLC : Y.SL d ≠ Y.SC d := by rw [hSLd, hSCd]; omega
  have hBBZ : Y.BB < 2 ^ F.Z := by omega
  obtain ⟨hLx, hLc⟩ : D12.reLtV F.E F.Z Zb ctx x ∧ c.Lt F.E ctx F.Z := hLe
  have hcv : c.eval F.E ctx < 2 ^ F.Z := NE.lt_root hLc
  -- the word expression and the code of the operand
  have hw : wex F (.sar x c) ctx = .sar (wex F x ctx) (c.eval F.E ctx) := rfl
  have hcost : ((RT.RE.sar x c).evalC F.E F.sh ctx).cost =
      (x.evalC F.E F.sh ctx).cost + (c.evalC F.E ctx).cost := by
    simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero]
  have hszE : szRE (.sar x c) = szRE x + szNE c + 1 := rfl
  have hobE : (RT.RE.sar x c).ob F.E bctx = x.ob F.E bctx + c.ob := rfl
  have hbgE : D12.reBg F.E F.Z ctx (.sar x c) = D12.reBg F.E F.Z ctx x := rfl
  rw [hw] at hV hfit ⊢
  rw [hcost, hszE, hobE, hbgE]
  have hx' := hx L (d + 1) (by omega) ctx bctx
  generalize wex F x ctx = a at hx' hV hfit ⊢
  generalize codeRE Y x L (d + 1) = P at hx' ⊢
  have hVa : a.VarsLt cs.t := hV
  obtain ⟨hI, hres⟩ := ins_sar F cs a (c.eval F.E ctx)
  -- the compile state after the node
  have hnext : cs.nextE F (.sar a (c.eval F.E ctx)) =
      (cs.nextE F a).adv F [.w (.sar (cs.res a) (c.eval F.E ctx))] := by
    show cs.adv F (cs.ins _) = _
    rw [hI, adv_append]; rfl
  have hgl : (cs.wc F (cs.ins (.sar a (c.eval F.E ctx)))).val.1 = (cs.wc F (cs.ins a)).val.1 ++
        ((cs.nextE F a).wc F [.w (.sar (cs.res a) (c.eval F.E ctx))]).val.1 ∧
      (cs.wc F (cs.ins (.sar a (c.eval F.E ctx)))).cost = (cs.wc F (cs.ins a)).cost +
        ((cs.nextE F a).wc F [.w (.sar (cs.res a) (c.eval F.E ctx))]).cost := by
    obtain ⟨p1, -, p3⟩ := wc_append F cs (cs.ins a) [.w (.sar (cs.res a) (c.eval F.E ctx))]
    rw [hI, p1, p3]
    exact ⟨rfl, rfl⟩
  rw [hnext] at hfit
  have hN : (cs.nextE F a).nv + 3 < 2 ^ F.Z := by
    obtain ⟨f1, -⟩ := hfit
    simp only [adv_nv, adv_k, List.length_singleton] at f1
    have : (cs.nextE F a).nv + 1 + 2 ≤ ((cs.nextE F a).nv + 1 + 2) * (F.W + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hn1 : cs.nv ≤ (cs.nextE F a).nv := by rw [nextE_nv]; omega
  have hfa : Fit F (cs.nextE F a) := Fit.mono F hfit (by rw [adv_k]; omega) (by rw [adv_nv]; omega) le_rfl
  have hia : cs.res a < (cs.nextE F a).nv := res_lt _ _ hg.vm hVa
  -- the operand
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := hx' cs s hctx hB hLx hVa hg hfa hrel hc
  have hmv := mv_cost_le (Z := F.Z) (s := (P.run s).val) (d := Y.SL d) (x := Y.SR (d + 1)) (by omega)
    (by omega) (by rw [x3]; simp only [Int.natAbs_natCast]; omega)
  simp only [run_seq_val, run_seq_cost]
  generalize (P.run s).val = s1 at x1 x3 x4 x5 x6 hmv ⊢
  -- saving the operand's result in `SL d`
  have e2 : ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val = s1.setReg (Y.SL d) (s1.reg (Y.SR (d + 1))) := rfl
  have rel2 : RelV Y F (cs.nextE F a) ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val := by
    rw [e2]
    exact RelV.of_frame (Ch := (· = Y.SL d)) x1 (fun j _ hj => sR_ne _ _ hj) (fun A _ => rfl)
      (fun j (hj : j = Y.SL d) => by rw [hj]; exact rSL8) (by omega) (by omega) hga
  have fr12 : Fr Y L d s1 ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val := by
    rw [e2]
    exact fr_of_keepR hLD (by omega) (keepR_setReg (Y := Y) s1 (Y.SL d) _)
      (fun j (hj : j = Y.SL d) => by rw [hj]; exact free_SL Y hLD)
  have ctx2 : CtxAt ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val Y.CB ctx :=
    CtxAt.of_fr (CtxAt.of_fr hc hctx x5) hctx fr12
  have sl2 : ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val.reg (Y.SL d) = (cs.res a : ℤ) := by
    rw [e2, sR_self, x3]
  have o2 : ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val.out = s1.out := by rw [e2, sR_out]
  have a2 : ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val.arr = s1.arr := by rw [e2, sR_arr]
  generalize ((mv (Y.SL d) (Y.SR (d + 1))).run s1).val = s2 at rel2 fr12 ctx2 sl2 o2 a2 ⊢
  -- the shift amount into `SC d`
  obtain ⟨k3, v3, cN⟩ := callN_specV H c (r := Y.SC d) (ctx := ctx) (s := s2) hLD hctx hLc (by omega)
    rel2.env ctx2 rSC
  have rel3 : RelV Y F (cs.nextE F a) ((Y.callN L c (Y.SC d)).run s2).val :=
    RelV.of_frame rel2 k3.1 (fun A _ => by rw [k3.2.1]) (fun j (hj : j = Y.SC d) => by rw [hj]; exact rSC8)
      (by omega) (by omega) hga
  have fr23 : Fr Y L d s2 ((Y.callN L c (Y.SC d)).run s2).val :=
    fr_of_keepR hLD (by omega) k3 (fun j (hj : j = Y.SC d) => by rw [hj]; exact free_SC Y hLD)
  have sl3 : ((Y.callN L c (Y.SC d)).run s2).val.reg (Y.SL d) = (cs.res a : ℤ) := by
    rw [k3.1 _ rSL rLC]; exact sl2
  have o3 : ((Y.callN L c (Y.SC d)).run s2).val.out = s2.out := k3.2.2
  have a3 : ((Y.callN L c (Y.SC d)).run s2).val.arr = s2.arr := k3.2.1
  generalize ((Y.callN L c (Y.SC d)).run s2).val = s3 at rel3 fr23 sl3 o3 a3 v3 ⊢
  -- the instruction
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := callB_specV H .sar (ri := Y.SL d) (rj := Y.SC d)
    (rc := Y.SL d) (rd := Y.SR d) (i := cs.res a) (j := c.eval F.E ctx) (c := ((cs.res a : ℕ) : ℤ))
    rel3 x2 hfit sl3 v3 sl3 ⟨hia, hcv⟩ (by omega) hcv (by simp only [Int.natAbs_natCast]; omega)
    rSL rSC rSL rSR rSR8
  have hκ : XK.ins .sar (cs.res a) (c.eval F.E ctx) ((cs.res a : ℕ) : ℤ) =
      .w (.sar (cs.res a) (c.eval F.E ctx)) := rfl
  rw [hκ] at c1 c2 c7 c8
  generalize ((Y.callB .sar (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d)).run s3).val = s4 at c1 c3 c4 c5 c6 c7 ⊢
  have fr34 : Fr Y L d s3 s4 :=
    fr_of (Ch := fun j => j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SR d) hLD (by omega)
      (fun r hr hne => c4 r hr (fun h => hne (Or.inl h)) (fun h => hne (Or.inr (Or.inl h)))
        (fun h => hne (Or.inr (Or.inr h))))
      (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.bin_free_low Y le_rfl (by omega)
        · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.bin_free_low Y (by omega) (by omega)
        · exact free_SR Y hLD)
      (fun A hA h1 _ => c5 A (by rw [hAAd]; omega) h1)
  -- the post
  rw [hnext, hres]
  refine ⟨c1, c2, c3, ?_, ?_, ?_, ?_⟩
  · rw [hgl.1, c7, o3, o2, x4]
    simp only [tp_append, List.append_assoc]
  · exact Fr.trans (Fr.trans (Fr.trans (x5.mono le_rfl (Nat.le_succ d)) fr12) fr23) fr34
  · rw [adv_nv, List.length_singleton]
    have w2 := Win.trans x6 (Win.of_arr (W := F.W) (n := (cs.nextE F a).nv) (n' := (cs.nextE F a).nv)
      (by rw [a2])) hn1 le_rfl
    have w3 := Win.trans w2 (Win.of_arr (W := F.W) (n := (cs.nextE F a).nv) (n' := (cs.nextE F a).nv)
      (by rw [a3])) hn1 le_rfl
    exact Win.trans w3 c6 hn1 (by omega)
  · rw [hgl.1, hI]
    simp only [List.length_append, List.length_singleton]
    exact sar_arith (by simp only [KX]; omega) (by simp only [KX]; omega) (Nat.le_add_left _ _) x7 hmv cN c8 rfl


end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

