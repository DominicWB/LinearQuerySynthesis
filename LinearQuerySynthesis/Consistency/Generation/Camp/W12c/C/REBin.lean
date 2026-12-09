import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.RECst
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.BgV

set_option autoImplicit false

/-!
 # Case REBin of the template compiler

The three binary nodes `add`, `sub`, `mul` share one proof (`bin_case`): the left operand at depth `d + 1`,
its result register saved in `SL d`; the right operand at depth `d + 1` (it keeps `SL d`, a scratch register of
a lower depth); then one instruction through B2 (`callB_spec`) with the result register index into `SR d`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- A register in `[b, b + 8)` is free at every node. -/
theorem bin_free_low (Y : Lay) {L d r : ℕ} (h1 : Y.b ≤ r) (h2 : r < Y.b + 8) : Free Y L d r  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low, *]

/-- The traffic of a binary node. -/
theorem bin_arith {Kx KB V cBZ cBb cP cmv cQ cC cx cy bx by_ ci sx sy ox oy ga gb gi ia ib W : ℕ}
    (hK : KB + 104 ≤ Kx) (hV : cBZ ≤ V)
    (h1 : cP ≤ cx + Kx * sx * bx * cBb + Kx * (sx * (ox + 1) + ga + ia * (W + 1)) * V) (h2 : cmv ≤ 8 * cBZ)
    (h3 : cQ ≤ cy + Kx * sy * by_ * cBb + Kx * (sy * (oy + 1) + gb + ib * (W + 1)) * V)
    (h4 : cC ≤ KB * ci + (KB + 96) * (gi + W + 1) * V) (hci : ci = 0) :
    cP + (cmv + (cQ + cC)) ≤ cx + cy + Kx * (sx + sy + 1) * (bx + by_) * cBb +
      Kx * ((sx + sy + 1) * (ox + oy + 1) + (ga + gb + gi) + (ia + ib + 1) * (W + 1)) * V := by
  rw [hci, Nat.mul_zero, Nat.zero_add] at h4
  have hb := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_two (K := Kx) (c := cBb) (b1 := bx) (b2 := by_) (show sx ≤ sx + sy + 1 by omega)
    (show sy ≤ sx + sy + 1 by omega)
  have hT : sx * (ox + 1) + ga + ia * (W + 1) + (sy * (oy + 1) + gb + ib * (W + 1)) + (gi + W + 2) ≤
      (sx + sy + 1) * (ox + oy + 1) + (ga + gb + gi) + (ia + ib + 1) * (W + 1) := by
    have e1 : (sx + sy + 1) * (ox + oy + 1) =
        sx * (ox + 1) + sy * (oy + 1) + (sx * oy + sy * ox + ox + oy + 1) := by ring
    have e2 : (ia + ib + 1) * (W + 1) = ia * (W + 1) + ib * (W + 1) + (W + 1) := by ring
    omega
  have hm := Nat.mul_le_mul_right V (Nat.mul_le_mul_left Kx hT)
  have e3 : Kx * (sx * (ox + 1) + ga + ia * (W + 1) + (sy * (oy + 1) + gb + ib * (W + 1)) + (gi + W + 2)) * V =
      Kx * (sx * (ox + 1) + ga + ia * (W + 1)) * V + Kx * (sy * (oy + 1) + gb + ib * (W + 1)) * V +
        Kx * (gi + W + 1) * V + Kx * V := by ring
  have h5 : (KB + 96) * (gi + W + 1) * V ≤ Kx * (gi + W + 1) * V :=
    Nat.mul_le_mul_right V (Nat.mul_le_mul_right _ (by omega))
  have h6 : 8 * V ≤ Kx * V := Nat.mul_le_mul_right V (by omega)
  omega

/-- **A binary node**, for any instruction kind whose instruction reads two registers. -/
private theorem bin_case (H : HypV Y F Zb KN KZ KB) (κ : XK) (mk : WExp → WExp → WExp) (op : ℕ → ℕ → WIns)
    (hκ : ∀ (i j : ℕ) (c : ℤ), κ.ins i j c = .w (op i j))
    (hRd : ∀ i j m : ℕ, i < m → j < m → Reads F.Z κ i j m) (hcw : ∀ c, D12.cstW κ c = 0)
    (hins : ∀ (cs : CS) (a b : WExp), cs.ins (mk a b) = cs.ins a ++ (cs.nextE F a).ins b ++
      [.w (op (cs.res a) ((cs.nextE F a).res b))] ∧ cs.res (mk a b) = ((cs.nextE F a).nextE F b).nv)
    (hvars : ∀ (t : ℕ) (a b : WExp), (mk a b).VarsLt t → a.VarsLt t ∧ b.VarsLt t)
    (x y e : RT.RE) (hsz : szRE e = szRE x + szRE y + 1)
    (hob : ∀ bctx, e.ob F.E bctx = x.ob F.E bctx + y.ob F.E bctx)
    (hLt : ∀ ctx, D12.reLtV F.E F.Z Zb ctx e → D12.reLtV F.E F.Z Zb ctx x ∧ D12.reLtV F.E F.Z Zb ctx y)
    (hwex : ∀ ctx, wex F e ctx = mk (wex F x ctx) (wex F y ctx))
    (hcost : ∀ ctx, (e.evalC F.E F.sh ctx).cost =
      (x.evalC F.E F.sh ctx).cost + (y.evalC F.E F.sh ctx).cost)
    (hbg : ∀ ctx, D12.reBg F.E F.Z ctx e = D12.reBg F.E F.Z ctx x + D12.reBg F.E F.Z ctx y)
    (hx : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d))
    (hy : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) y L d (codeRE Y y L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) e L d (Y.binP κ d (codeRE Y x L (d + 1)) (codeRE Y y L (d + 1))) := by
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
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hsx := one_le_szRE x
  have hsy := one_le_szRE y
  rw [hsz] at hD
  have hLD : L ≤ Y.D := by omega
  have hdD : d + 3 ≤ Y.D := by omega
  have rSL : Y.SL d < Y.BB := by rw [hSLd, hSBd, hBBd]; omega
  have rSR : Y.SR d < Y.BB := by rw [hSRd, hSBd, hBBd]; omega
  have rSR1 : Y.SR (d + 1) < Y.BB := by rw [hSRd, hSBd, hBBd]; omega
  have rSR8 : Y.b + 8 ≤ Y.SR d := by rw [hSRd, hSBd]; omega
  have rSL8 : Y.b + 8 ≤ Y.SL d := by rw [hSLd, hSBd]; omega
  have hBBZ : Y.BB < 2 ^ F.Z := by omega
  obtain ⟨hLx, hLy⟩ := hLt ctx hLe
  -- the word expressions and the codes of the operands
  rw [hwex] at hV hfit ⊢
  rw [hcost, hsz, hob, hbg]
  have hx' := hx L (d + 1) (by omega) ctx bctx
  have hy' := hy L (d + 1) (by omega) ctx bctx
  generalize wex F x ctx = a at hx' hV hfit ⊢
  generalize wex F y ctx = b at hy' hV hfit ⊢
  generalize codeRE Y x L (d + 1) = P at hx' ⊢
  generalize codeRE Y y L (d + 1) = Q at hy' ⊢
  obtain ⟨hVa, hVb⟩ := hvars _ a b hV
  obtain ⟨hI, hres⟩ := hins cs a b
  -- the compile state after the node
  have hnext : cs.nextE F (mk a b) =
      ((cs.nextE F a).nextE F b).adv F [.w (op (cs.res a) ((cs.nextE F a).res b))] := by
    show cs.adv F (cs.ins (mk a b)) = _
    rw [hI, adv_append, adv_append]; rfl
  have hgl : (cs.wc F (cs.ins (mk a b))).val.1 = (cs.wc F (cs.ins a)).val.1 ++
        ((cs.nextE F a).wc F ((cs.nextE F a).ins b)).val.1 ++
        (((cs.nextE F a).nextE F b).wc F [.w (op (cs.res a) ((cs.nextE F a).res b))]).val.1 ∧
      (cs.wc F (cs.ins (mk a b))).cost = (cs.wc F (cs.ins a)).cost +
        ((cs.nextE F a).wc F ((cs.nextE F a).ins b)).cost +
        (((cs.nextE F a).nextE F b).wc F [.w (op (cs.res a) ((cs.nextE F a).res b))]).cost := by
    obtain ⟨p1, -, p3⟩ := wc_append F cs (cs.ins a ++ (cs.nextE F a).ins b)
      [.w (op (cs.res a) ((cs.nextE F a).res b))]
    obtain ⟨q1, -, q3⟩ := wc_append F cs (cs.ins a) ((cs.nextE F a).ins b)
    rw [adv_append] at p1 p3
    rw [hI, p1, q1, p3, q3]
    exact ⟨rfl, rfl⟩
  rw [hnext] at hfit
  have hN : ((cs.nextE F a).nextE F b).nv + 3 < 2 ^ F.Z := by
    obtain ⟨f1, -⟩ := hfit
    simp only [adv_nv, adv_k, List.length_singleton] at f1
    have : ((cs.nextE F a).nextE F b).nv + 1 + 2 ≤
        (((cs.nextE F a).nextE F b).nv + 1 + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hn1 : cs.nv ≤ (cs.nextE F a).nv := by rw [nextE_nv]; omega
  have hn2 : (cs.nextE F a).nv ≤ ((cs.nextE F a).nextE F b).nv := by
    rw [nextE_nv (cs := cs.nextE F a)]; omega
  have hk1 : cs.k ≤ (cs.nextE F a).k := by simp only [CS.nextE, adv_k]; omega
  have hk2 : (cs.nextE F a).k ≤ ((cs.nextE F a).nextE F b).k := by simp only [CS.nextE, adv_k]; omega
  have hk3 : ((cs.nextE F a).nextE F b).k ≤
      (((cs.nextE F a).nextE F b).adv F [.w (op (cs.res a) ((cs.nextE F a).res b))]).k := by
    rw [adv_k]; omega
  have hfa : Fit F (cs.nextE F a) :=
    Fit.mono F hfit (by omega) (by rw [adv_nv]; omega) le_rfl
  have hfb : Fit F ((cs.nextE F a).nextE F b) :=
    Fit.mono F hfit (by omega) (by rw [adv_nv]; omega) le_rfl
  have hia : cs.res a < (cs.nextE F a).nv := res_lt _ _ hg.vm hVa
  -- the left operand
  obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := hx' cs s hctx hB hLx hVa hg hfa hrel hc
  have hjb : (cs.nextE F a).res b < ((cs.nextE F a).nextE F b).nv := res_lt _ _ x2.vm hVb
  have hmv := mv_cost_le (Z := F.Z) (s := (P.run s).val) (d := Y.SL d) (x := Y.SR (d + 1)) (by omega)
    (by omega) (by rw [x3]; simp only [Int.natAbs_natCast]; omega)
  simp only [Lay.binP, run_seq_val, run_seq_cost]
  generalize (P.run s).val = s1 at x1 x3 x4 x5 x6 hmv ⊢
  -- saving the left result in `SL d`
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
  -- the right operand
  obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hy' (cs.nextE F a) s2 hctx hB hLy hVb x2 hfb rel2 ctx2
  have sl3 : (Q.run s2).val.reg (Y.SL d) = (cs.res a : ℤ) := by
    have h := y5.2.2.1 (4 * d + 1) (by omega)
    rw [← Nat.add_assoc] at h
    rw [hSLd] at sl2 ⊢
    rw [h]; exact sl2
  generalize (Q.run s2).val = s3 at y1 y3 y4 y5 y6 sl3 ⊢
  -- the instruction
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := callB_specV H κ (ri := Y.SL d) (rj := Y.SR (d + 1))
    (rc := Y.SL d) (rd := Y.SR d) (i := cs.res a) (j := (cs.nextE F a).res b) (c := ((cs.res a : ℕ) : ℤ))
    y1 y2 (by rw [hκ]; exact hfit) sl3 y3 sl3 (hRd _ _ _ (by omega) hjb) (by omega) (by omega)
    (by simp only [Int.natAbs_natCast]; omega) rSL rSR1 rSL rSR rSR8
  rw [hκ] at c1 c2 c7 c8
  generalize ((Y.callB κ (Y.SL d) (Y.SR (d + 1)) (Y.SL d) (Y.SR d)).run s3).val = s4 at c1 c3 c4 c5 c6 c7 ⊢
  have fr34 : Fr Y L d s3 s4 :=
    fr_of (Ch := fun j => j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SR d) hLD (by omega)
      (fun r hr hne => c4 r hr (fun h => hne (Or.inl h)) (fun h => hne (Or.inr (Or.inl h)))
        (fun h => hne (Or.inr (Or.inr h))))
      (fun j hj => by
        rcases hj with rfl | rfl | rfl
        · exact bin_free_low Y le_rfl (by omega)
        · exact bin_free_low Y (by omega) (by omega)
        · exact free_SR Y hLD)
      (fun A hA h1 _ => c5 A (by rw [hAAd]; omega) h1)
  -- the post
  rw [hnext, hres]
  refine ⟨c1, c2, c3, ?_, ?_, ?_, ?_⟩
  · rw [hgl.1, c7, y4, o2, x4]
    simp only [tp_append, List.append_assoc]
  · exact Fr.trans (Fr.trans (Fr.trans (x5.mono le_rfl (Nat.le_succ d)) fr12) (y5.mono le_rfl (Nat.le_succ d)))
      fr34
  · rw [adv_nv, List.length_singleton]
    have w2 := Win.trans x6 (Win.of_arr (W := F.W) (n := (cs.nextE F a).nv) (n' := (cs.nextE F a).nv)
      (by rw [a2])) hn1 le_rfl
    exact Win.trans (Win.trans w2 y6 hn1 hn2) c6 (by omega) (by omega)
  · rw [hgl.1, hI]
    simp only [List.length_append, List.length_singleton]
    exact bin_arith (by simp only [KX]; omega) (Nat.le_add_left _ _) x7 hmv y7 c8 (hcw _)

/-- **The addition node.** -/
theorem re_addV (H : HypV Y F Zb KN KZ KB) (x y : RT.RE) (hx : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d)) (hy : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) y L d (codeRE Y y L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.add x y) L d (codeRE Y (.add x y) L d) :=
  bin_case H .add WExp.add WIns.add (fun _ _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ => rfl) (ins_add F)
    (fun _ _ _ h => h) x y (.add x y) rfl (fun _ => rfl) (fun _ h => h) (fun _ => rfl)
    (fun _ => by simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero]) (fun _ => rfl) hx hy L d

/-- **The subtraction node.** -/
theorem re_subV (H : HypV Y F Zb KN KZ KB) (x y : RT.RE) (hx : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d)) (hy : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) y L d (codeRE Y y L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.sub x y) L d (codeRE Y (.sub x y) L d) :=
  bin_case H .sub WExp.sub WIns.sub (fun _ _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ => rfl) (ins_sub F)
    (fun _ _ _ h => h) x y (.sub x y) rfl (fun _ => rfl) (fun _ h => h) (fun _ => rfl)
    (fun _ => by simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero]) (fun _ => rfl) hx hy L d

/-- **The multiplication node.** -/
theorem re_mulV (H : HypV Y F Zb KN KZ KB) (x y : RT.RE) (hx : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d)) (hy : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) y L d (codeRE Y y L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.mul x y) L d (codeRE Y (.mul x y) L d) :=
  bin_case H .mul WExp.mul WIns.mul (fun _ _ _ => rfl) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) (fun _ => rfl) (ins_mul F)
    (fun _ _ _ h => h) x y (.mul x y) rfl (fun _ => rfl) (fun _ h => h) (fun _ => rfl)
    (fun _ => by simp only [RT.RE.evalC, cost_bind, cost_pure, add_zero]) (fun _ => rfl) hx hy L d


end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

