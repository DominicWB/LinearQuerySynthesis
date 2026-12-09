import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.BgV

set_option autoImplicit false

/-!  # Case REIte of the template compiler -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- The machine comparison of a template comparison on natural numbers. -/
theorem cmp_app (c : Cmp) (u v : ℕ) :
    (cmpOp c).app (u : ℤ) (v : ℤ) = if c.test u v then 1 else 0 := by
  cases c <;> simp [cmpOp, Op.app, Cmp.test]

/-- **The test of a two-way branch**: the two operands into `SL d`, `SC d`, the comparison into `ST d`;
then the branch picked by the comparison runs from a state holding the same compile state. -/
theorem ite_pre (H : HypV Y F Zb KN KZ KB) {L d : ℕ} (c : Cmp) (x y : NE) (P Q : Prog) {ctx : List ℕ}
    {cs : CS} {s : St} (hD : L + d + szNE x + szNE y + 1 ≤ Y.D) (hl : ctx.length = L)
    (hx : x.Lt F.E ctx F.Z) (hy : y.Lt F.E ctx F.Z) (hrel : RelV Y F cs s) (hctx : CtxAt s Y.CB ctx) :
    ∃ (s3 : St) (c0 : ℕ), RelV Y F cs s3 ∧ CtxAt s3 Y.CB ctx ∧ Fr Y L d s s3 ∧ s3.out = s.out ∧
      s3.arr = s.arr ∧
      c0 ≤ (x.evalC F.E ctx).cost + (y.evalC F.E ctx).cost + (2 * KN * (szNE x + szNE y) + 26) * cB F.Z ∧
      ((Y.iteP L d c x y P Q).run s).val = ((c.sel (x.eval F.E ctx) (y.eval F.E ctx) P Q).run s3).val ∧
      ((Y.iteP L d c x y P Q).run s).cost = c0 + ((c.sel (x.eval F.E ctx) (y.eval F.E ctx) P Q).run s3).cost := by
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hW1 := H.W1
  have hWZ : 1 ≤ F.Z := H.Z1
  have hfr := H.fr
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hSL : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hSC : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hST : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have hszx := one_le_szNE x
  have hszy := one_le_szNE y
  have hLD : L ≤ Y.D := by omega
  have hdD : d < Y.D := by omega
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hZ1 : 1 ≤ F.Z := by omega
  have hux := NE.lt_root hx
  have huy := NE.lt_root hy
  -- the first operand
  obtain ⟨k1, v1, c1⟩ := callN_specV H x (r := Y.SL d) hLD hl hx (by omega) hrel.env hctx (by omega)
  set s1 := ((Y.callN L x (Y.SL d)).run s).val with hs1
  have rel1 : RelV Y F cs s1 := RelV.of_frame hrel k1.1 (fun A _ => by rw [k1.2.1])
    (fun j (hj : j = Y.SL d) => by omega) (by omega) (by omega) hga
  have fr1 : Fr Y L d s s1 :=
    fr_of_keepR hLD hdD.le k1 (fun j (hj : j = Y.SL d) => by rw [hj]; exact free_SL Y hLD)
  have ctx1 := CtxAt.of_fr hctx hl fr1
  -- the second operand
  obtain ⟨k2, v2, c2⟩ := callN_specV H y (r := Y.SC d) hLD hl hy (by omega) rel1.env ctx1 (by omega)
  set s2 := ((Y.callN L y (Y.SC d)).run s1).val with hs2
  have rel2 : RelV Y F cs s2 := RelV.of_frame rel1 k2.1 (fun A _ => by rw [k2.2.1])
    (fun j (hj : j = Y.SC d) => by omega) (by omega) (by omega) hga
  have fr2 : Fr Y L d s1 s2 :=
    fr_of_keepR hLD hdD.le k2 (fun j (hj : j = Y.SC d) => by rw [hj]; exact free_SC Y hLD)
  have u2 : s2.reg (Y.SL d) = (x.eval F.E ctx : ℤ) := by
    rw [k2.1 _ (by omega) (by omega), v1]
  -- the comparison
  set s3 := ((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).val with hs3
  have e3 : s3 = s2.setReg (Y.ST d) ((cmpOp c).app (s2.reg (Y.SL d)) (s2.reg (Y.SC d))) := rfl
  have k3 : KeepR Y (· = Y.ST d) s2 s3 := by rw [e3]; exact keepR_setReg _ _ _
  have rel3 : RelV Y F cs s3 := RelV.of_frame rel2 k3.1 (fun A _ => by rw [k3.2.1])
    (fun j (hj : j = Y.ST d) => by omega) (by omega) (by omega) hga
  have fr3 : Fr Y L d s2 s3 :=
    fr_of_keepR hLD hdD.le k3 (fun j (hj : j = Y.ST d) => by rw [hj]; exact free_ST Y hLD)
  have frA : Fr Y L d s s3 := Fr.trans (Fr.trans fr1 fr2) fr3
  have t3 : s3.reg (Y.ST d) = if c.test (x.eval F.E ctx) (y.eval F.E ctx) then 1 else 0 := by
    rw [e3, sR_self, u2, v2, cmp_app]
  have t3a : (s3.reg (Y.ST d)).natAbs ≤ 1 := by rw [t3]; split <;> simp
  have c3 : ((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).cost ≤ 8 * cB F.Z :=
    opr_cost_le (Z := F.Z) hZ1 (by omega) (by omega) (by omega) (by rw [u2]; simp only [Int.natAbs_natCast]; omega)
      (by rw [v2]; simp only [Int.natAbs_natCast]; omega)
      (by rw [u2, v2, cmp_app]; split <;> simp)
  have c4 : acc (Y.ST d) (s3.reg (Y.ST d)) ≤ cB F.Z := acc_le (by omega) (by omega)
  have hcb := one_le_cB F.Z
  have arr3 : s3.arr = s.arr := by rw [k3.2.1, k2.2.1, k1.2.1]
  have out3 : s3.out = s.out := by rw [k3.2.2, k2.2.2, k1.2.2]
  have hsum : (2 * KN * szNE x + 8) * cB F.Z + (2 * KN * szNE y + 8) * cB F.Z + 8 * cB F.Z + cB F.Z +
      cB F.Z = (2 * KN * (szNE x + szNE y) + 26) * cB F.Z := by ring
  refine ⟨s3, ((Y.callN L x (Y.SL d)).run s).cost + (((Y.callN L y (Y.SC d)).run s1).cost +
      (((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).cost + (acc (Y.ST d) (s3.reg (Y.ST d)) + 1))),
    rel3, CtxAt.of_fr hctx hl frA, frA, out3, arr3, by omega, ?_, ?_⟩
  · show ((Prog.ite (.reg (Y.ST d)) P Q).run s3).val = _
    by_cases hc : c.test (x.eval F.E ctx) (y.eval F.E ctx) = true
    · rw [run_ite_pos _ _ _ _ (by simp [Arg.val, t3, hc])]
      simp only [Cmp.sel, hc, ↓reduceIte]
    · rw [run_ite_neg _ _ _ _ (by simp [Arg.val, t3, hc])]
      simp only [Cmp.sel, hc]; rfl
  · have ecs : ((Y.iteP L d c x y P Q).run s).cost = ((Y.callN L x (Y.SL d)).run s).cost +
        (((Y.callN L y (Y.SC d)).run s1).cost + (((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).cost +
          ((Prog.ite (.reg (Y.ST d)) P Q).run s3).cost)) := rfl
    rw [ecs]
    by_cases hc : c.test (x.eval F.E ctx) (y.eval F.E ctx) = true
    · rw [run_ite_pos _ _ _ _ (by simp [Arg.val, t3, hc])]
      simp only [Cmp.sel, hc, ↓reduceIte, Arg.cost]
      omega
    · rw [run_ite_neg _ _ _ _ (by simp [Arg.val, t3, hc])]
      simp only [Cmp.sel, hc, Arg.cost, Bool.false_eq_true, ↓reduceIte]
      omega

/-- The traffic of the branch node pays for its test. -/
theorem traffic_br (K V B C sxy S o St Ot G I W : ℕ) (hK : 2 * C + 26 ≤ K) (hB : B ≤ V)
    (hS : S * (o + 1) + (sxy + 1) ≤ St * (Ot + 1)) :
    (2 * C * sxy + 26) * B + K * (S * (o + 1) + G + I * W) * V ≤ K * (St * (Ot + 1) + G + I * W) * V := by
  have h1 : K * (S * (o + 1) + G + I * W) * V + K * (sxy + 1) * V ≤ K * (St * (Ot + 1) + G + I * W) * V := by
    have e : K * (S * (o + 1) + G + I * W) * V + K * (sxy + 1) * V =
        K * (S * (o + 1) + (sxy + 1) + G + I * W) * V := by ring
    rw [e]
    gcongr
  have h3 : 2 * C * sxy + 26 ≤ K * (sxy + 1) := by nlinarith
  have h4 : (2 * C * sxy + 26) * B ≤ K * (sxy + 1) * V :=
    le_trans (Nat.mul_le_mul_right _ h3) (Nat.mul_le_mul_left _ hB)
  omega

theorem re_iteV (H : HypV Y F Zb KN KZ KB) (c : Cmp) (x y : NE) (a b : RT.RE) (ha : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) a L d (codeRE Y a L d)) (hb : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) b L d (codeRE Y b L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.ite c x y a b) L d (codeRE Y (.ite c x y a b) L d) := by
  intro hD ctx bctx cs s hl hB hlt hvars hg hfit hrel hctx
  have hc : codeRE Y (.ite c x y a b) L d = Y.iteP L d c x y (codeRE Y a L d) (codeRE Y b L d) := rfl
  simp only [szRE] at hD
  have hsa := one_le_szRE a
  have hsb := one_le_szRE b
  obtain ⟨s3, c0, rel3, ctx3, fr3, out3, arr3, cc0, ev, ecost⟩ :=
    ite_pre H (L := L) (d := d) c x y (codeRE Y a L d) (codeRE Y b L d) (by omega) hl hlt.1 hlt.2.1 hrel hctx
  rw [hc, ev, ecost]
  have eo : RT.RE.ob F.E bctx (.ite c x y a b) =
      x.ob + y.ob + 1 + RT.RE.ob F.E bctx a + RT.RE.ob F.E bctx b := rfl
  -- the wide constants of the branch taken fit the node's charge
  have hbm : ∀ u, KX KN KZ KB * szRE a * u * cB Zb ≤ KX KN KZ KB * szRE (.ite c x y a b) * u * cB Zb ∧
      KX KN KZ KB * szRE b * u * cB Zb ≤ KX KN KZ KB * szRE (.ite c x y a b) * u * cB Zb := fun u =>
    ⟨_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_mono (by simp only [szRE]; omega) le_rfl, _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_mono (by simp only [szRE]; omega) le_rfl⟩
  rw [eo]
  simp only [szRE] at hbm ⊢
  have hK : 2 * KN + 26 ≤ KX KN KZ KB := by unfold KX; omega
  by_cases ht : c.test (x.eval F.E ctx) (y.eval F.E ctx) = true
  · have hw : wex F (.ite c x y a b) ctx = wex F a ctx := by
      simp only [wex, RT.RE.eval, Cmp.sel, ht, ↓reduceIte]
    have ec : ((RT.RE.ite c x y a b).evalC F.E F.sh ctx).cost = (x.evalC F.E ctx).cost +
        (y.evalC F.E ctx).cost + cN (x.eval F.E ctx) (y.eval F.E ctx) + (a.evalC F.E F.sh ctx).cost := by
      simp [RT.RE.evalC, NE.evalC_val, ht]; omega
    rw [hw] at hvars hfit ⊢
    rw [ec]
    simp only [Cmp.sel, ht, ↓reduceIte]
    have hbg : D12.reBg F.E F.Z ctx (.ite c x y a b) = D12.reBg F.E F.Z ctx a := by simp [D12.reBg, ht]
    rw [hbg]
    have hba := (hbm (D12.reBg F.E F.Z ctx a)).1
    obtain ⟨r, g, v, o, f, w, k⟩ := ha L d (by omega) ctx bctx cs s3 hl hB hlt.2.2.1 hvars hg hfit rel3 ctx3
    refine ⟨r, g, v, by rw [o, out3], Fr.trans fr3 f, fun z hz => by rw [w z hz, arr3], ?_⟩
    have := traffic_br (KX KN KZ KB) (F.v + cB F.Z) (cB F.Z) KN (szNE x + szNE y) (szRE a)
      (RT.RE.ob F.E bctx a) (szNE x + szNE y + szRE a + szRE b + 1)
      (x.ob + y.ob + 1 + RT.RE.ob F.E bctx a + RT.RE.ob F.E bctx b)
      (cs.wc F (cs.ins (wex F a ctx))).val.1.length (cs.ins (wex F a ctx)).length (F.W + 1) hK (by omega)
      (by
        have e : (szNE x + szNE y + szRE a + szRE b + 1) *
            (x.ob + y.ob + 1 + RT.RE.ob F.E bctx a + RT.RE.ob F.E bctx b + 1) =
            szRE a * (RT.RE.ob F.E bctx a + 1) + (szNE x + szNE y + 1) +
              (szRE b + (szNE x + szNE y + szRE b + 1) * RT.RE.ob F.E bctx a +
                szRE a * (x.ob + y.ob + 1 + RT.RE.ob F.E bctx b) +
                (szNE x + szNE y + szRE b + 1) * (x.ob + y.ob + 1 + RT.RE.ob F.E bctx b)) := by ring
        omega)
    have h2 : (2 * KN * (szNE x + szNE y) + 26) * cB F.Z = (2 * KN * (szNE x + szNE y) + 26) * cB F.Z := rfl
    omega
  · have hw : wex F (.ite c x y a b) ctx = wex F b ctx := by
      simp only [wex, RT.RE.eval, Cmp.sel, ht]; rfl
    have ec : ((RT.RE.ite c x y a b).evalC F.E F.sh ctx).cost = (x.evalC F.E ctx).cost +
        (y.evalC F.E ctx).cost + cN (x.eval F.E ctx) (y.eval F.E ctx) + (b.evalC F.E F.sh ctx).cost := by
      simp [RT.RE.evalC, NE.evalC_val, ht]; omega
    rw [hw] at hvars hfit ⊢
    rw [ec]
    simp only [Cmp.sel, ht, Bool.false_eq_true, ↓reduceIte]
    have hbg : D12.reBg F.E F.Z ctx (.ite c x y a b) = D12.reBg F.E F.Z ctx b := by simp [D12.reBg, ht]
    rw [hbg]
    have hbb := (hbm (D12.reBg F.E F.Z ctx b)).2
    obtain ⟨r, g, v, o, f, w, k⟩ := hb L d (by omega) ctx bctx cs s3 hl hB hlt.2.2.2 hvars hg hfit rel3 ctx3
    refine ⟨r, g, v, by rw [o, out3], Fr.trans fr3 f, fun z hz => by rw [w z hz, arr3], ?_⟩
    have := traffic_br (KX KN KZ KB) (F.v + cB F.Z) (cB F.Z) KN (szNE x + szNE y) (szRE b)
      (RT.RE.ob F.E bctx b) (szNE x + szNE y + szRE a + szRE b + 1)
      (x.ob + y.ob + 1 + RT.RE.ob F.E bctx a + RT.RE.ob F.E bctx b)
      (cs.wc F (cs.ins (wex F b ctx))).val.1.length (cs.ins (wex F b ctx)).length (F.W + 1) hK (by omega)
      (by
        have e : (szNE x + szNE y + szRE a + szRE b + 1) *
            (x.ob + y.ob + 1 + RT.RE.ob F.E bctx a + RT.RE.ob F.E bctx b + 1) =
            szRE b * (RT.RE.ob F.E bctx b + 1) + (szNE x + szNE y + 1) +
              (szRE a + (szNE x + szNE y + szRE a + 1) * RT.RE.ob F.E bctx b +
                szRE b * (x.ob + y.ob + 1 + RT.RE.ob F.E bctx a) +
                (szNE x + szNE y + szRE a + 1) * (x.ob + y.ob + 1 + RT.RE.ob F.E bctx a)) := by ring
        omega)
    omega

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

