import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YOb
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.LoopY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.NodesY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Bridge
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.WordY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BDefs
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BLoop
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BNodes
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BWord
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.ToolV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Hinted

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

variable {Y : Lay} {F : Fx} {Zb KN KZ KB Kx Ki : ℕ} {CR : CRep}

theorem wd_leafY (H : HV.HypV Y F Zb KN KZ KB) (hsh : F.sh = 0) (hroom : CacheRoom Y) {clr : Lay → Prog}
    (hclr : ClrAt (clr Y) CR Y F Ki) (hK : KX KN KZ KB + Ki + 20 ≤ Kx) (x : RT.XT) (L d : ℕ) :
    YTSpecY Y F Zb Kx CR (.wd x) L d (wdY clr Y x L d) := by
  intro hD ctx bctx y s hl hB hlt hbc hok hg hfit hrel hctx
  have hb8 := H.b8
  have hWZ : 1 ≤ F.Z := H.Z1
  have hfr := H.fr
  have hg3 := H.g3
  have hroom' : Y.g + 2 + 2 * Y.T + 6 ≤ Y.a := hroom
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hSL : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hST : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have hSLs : Y.SL d = Y.SB + (4 * d + 1) := rfl
  have hDx : L + (d + 1) + szXT x ≤ Y.D := by simp only [szYT] at hD; omega
  have hLD : L ≤ Y.D := by omega
  have hdD : d < Y.D := by omega
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  set e := (YT.wd x).eval F.E ctx with he
  have nx := CSY.next_mono F y [e]
  have hf1 := hfit.1
  have hnv : (y.next F [e]).nv < 2 ^ F.Z := by
    have : (y.next F [e]).nv + 2 ≤ ((y.next F [e]).nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    simp only [CSY.cs] at hf1; omega
  -- save the register counter
  set s1 := ((mv (Y.SL d) (Y.b + 6)).run s).val with hs1
  have e1 : s1 = s.setReg (Y.SL d) (s.reg (Y.b + 6)) := rfl
  have k1 : KeepR Y (· = Y.SL d) s s1 := by rw [e1]; exact keepR_setReg s _ _
  have rel1 : RelY Y F Zb CR y s1 := RelY.keepR H hrel k1 (fun j (hj : j = Y.SL d) => by omega)
  have fr1 : Fr Y L d s s1 := fr_of_keepR hLD hdD.le k1 (fun j (hj : j = Y.SL d) => by rw [hj]; exact free_SL Y hLD)
  have hctx1 := CtxAt.of_fr hctx hl fr1
  have rnv0 : s.reg (Y.b + 6) = (y.nv : ℤ) := hrel.rel.rnv
  have v1 : s1.reg (Y.SL d) = (y.nv : ℤ) := by rw [e1, sR_self, rnv0]
  have c1 : ((mv (Y.SL d) (Y.b + 6)).run s).cost ≤ 8 * cB F.Z :=
    mv_cost_le (Z := F.Z) (by omega) (by omega) (by rw [rnv0]; simp only [Int.natAbs_natCast]; omega)
  -- the entry code
  have hfit' : F1bW1l.Fit F (W11y.ynext F y.cs y.c [e]).1 := by rw [ynext_eq]; exact hfit
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := W11y.Hinted.wd_specY H hsh x L (d + 1) hDx ctx bctx y.cs y.c s1 hl hB hlt hok
    hg.good hfit' rel1.rel hctx1
  rw [ynext_eq] at o1 o2 o5
  rw [ycc_eq] at o3 o6
  set s2 := ((codeXT Y x L (d + 1)).run s1).val with hs2
  have rnv2 : s2.reg (Y.b + 6) = ((y.next F [e]).nv : ℤ) := o1.rnv
  have v2 : s2.reg (Y.SL d) = (y.nv : ℤ) := by rw [hSLs, o4.2.2.1 _ (by omega), ← hSLs, v1]
  have hca : ∀ A, A < Y.a → Y.a ≤ A + 6 → s2.arr A = s.arr A := fun A h1 h2 => by
    rw [o4.2.2.2 A (by omega) (by omega) (by omega), k1.2.1]
  -- the comparison
  set s3 := ((opr (cmpOp .eq) (Y.ST d) (Y.b + 6) (Y.SL d)).run s2).val with hs3
  have e3 : s3 = s2.setReg (Y.ST d) ((cmpOp .eq).app (s2.reg (Y.b + 6)) (s2.reg (Y.SL d))) := rfl
  have k3 : KeepR Y (· = Y.ST d) s2 s3 := by rw [e3]; exact keepR_setReg _ _ _
  have t3 : s3.reg (Y.ST d) = if (y.next F [e]).nv = y.nv then 1 else 0 := by
    rw [e3, sR_self, rnv2, v2, cmpY_app]; simp [Cmp.test]
  have c3 : ((opr (cmpOp .eq) (Y.ST d) (Y.b + 6) (Y.SL d)).run s2).cost ≤ 8 * cB F.Z :=
    opr_cost_le (Z := F.Z) hWZ (by omega) (by omega) (by omega)
      (by rw [rnv2]; simp only [Int.natAbs_natCast]; omega) (by rw [v2]; simp only [Int.natAbs_natCast]; omega)
      (by rw [rnv2, v2, cmpY_app]; split <;> simp)
  have c4 : acc (Y.ST d) (s3.reg (Y.ST d)) ≤ cB F.Z :=
    F1bW1l.acc_le (Z := F.Z) (a := Y.ST d) (x := s3.reg (Y.ST d)) (by omega)
      (by rw [t3]; split <;> simp)
  have rel3 : HV.RelV Y F Zb (y.next F [e]).cs s3 := HV.RelV.keep H o1 k3.1 (fun A _ => by rw [k3.2.1])
    (fun j (hj : j = Y.ST d) => by omega)
  have fr3 : Fr Y L d s2 s3 := fr_of_keepR hLD hdD.le k3 (fun j (hj : j = Y.ST d) => by rw [hj]; exact free_ST Y hLD)
  have fr13 : FrY Y L d s s3 := Fr.toY (Fr.trans (Fr.trans fr1 (Fr.mono o4 le_rfl (by omega))) fr3)
  have hcache := W11y.ynext_x_cache F y.cs y.c [x.eval F.E ctx]
  have hcache' : (y.next F [e]).c = if (y.next F [e]).nv = y.nv then y.c else none := by
    have h' : [x.eval F.E ctx].map YC.YE.x = [e] := rfl
    rw [h', ynext_eq] at hcache
    exact hcache
  have hgood : GoodY F (y.next F [e]) := by
    refine ⟨o2, fun aw gs b hc => ?_⟩
    rw [hcache'] at hc
    split at hc
    · exact le_trans (hg.cache aw gs b hc) nx.1
    · exact absurd hc (by simp)
  have ecs : ((wdY clr Y x L d).run s).cost = ((mv (Y.SL d) (Y.b + 6)).run s).cost +
      (((codeXT Y x L (d + 1)).run s1).cost + (((opr (cmpOp .eq) (Y.ST d) (Y.b + 6) (Y.SL d)).run s2).cost +
        ((Prog.ite (.reg (Y.ST d)) .skip (clr Y)).run s3).cost)) := rfl
  have ev : ((wdY clr Y x L d).run s).val = ((Prog.ite (.reg (Y.ST d)) .skip (clr Y)).run s3).val := rfl
  have hcb := one_le_cB F.Z
  have hs1T : 1 ≤ szYT (.wd x) * (YT.ob F.E bctx (.wd x) + 1) :=
    Nat.mul_pos (one_le_szYT _) (by omega)
  have hextra : (Ki + 18) * cB F.Z ≤ (Ki + 18) * (szYT (.wd x) * (YT.ob F.E bctx (.wd x) + 1) +
      (y.gs F [e]).length + (y.ins [e]).length * (F.W + 1)) * (F.v + cB F.Z) := by
    calc (Ki + 18) * cB F.Z ≤ (Ki + 18) * 1 * (F.v + cB F.Z) := by
          rw [Nat.mul_one]; exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      _ ≤ _ := by gcongr; omega
  have hmono : (KX KN KZ KB + 2) * (szYT (.wd x) * (YT.ob F.E bctx (.wd x) + 1) + (y.gs F [e]).length +
      (y.ins [e]).length * (F.W + 1)) * (F.v + cB F.Z) + (Ki + 18) * (szYT (.wd x) *
      (YT.ob F.E bctx (.wd x) + 1) + (y.gs F [e]).length + (y.ins [e]).length * (F.W + 1)) * (F.v + cB F.Z) ≤
      Kx * (szYT (.wd x) * (YT.ob F.E bctx (.wd x) + 1) + (y.gs F [e]).length +
      (y.ins [e]).length * (F.W + 1)) * (F.v + cB F.Z) := by
    rw [← Nat.add_mul, ← Nat.add_mul]; gcongr; omega
  have hbgm : (KX KN KZ KB + 2) * szYT (.wd x) * ytBg F.E F.Z ctx (.wd x) * cB Zb ≤
      Kx * szYT (.wd x) * ytBg F.E F.Z ctx (.wd x) * cB Zb := by gcongr; omega
  have o6' : ((codeXT Y x L (d + 1)).run s1).cost ≤ (KX KN KZ KB + 2) * (szYT (.wd x) *
      (YT.ob F.E bctx (.wd x) + 1) + (y.gs F [e]).length + (y.ins [e]).length * (F.W + 1)) * (F.v + cB F.Z) +
      (KX KN KZ KB + 2) * szYT (.wd x) * ytBg F.E F.Z ctx (.wd x) * cB Zb := o6
  by_cases hm : (y.next F [e]).nv = y.nv
  · -- no instruction: the cache is kept
    have hpos : (Arg.reg (Y.ST d)).val s3 ≠ 0 := by simp [Arg.val, t3, hm]
    have r4 := run_ite_pos (.reg (Y.ST d)) Prog.skip (clr Y) s3 hpos
    have hskip : (Prog.skip.run s3) = pure s3 := rfl
    rw [ev, r4]
    simp only [hskip, val_pure]
    refine ⟨⟨rel3, ?_⟩, hgood, ?_, fr13, ?_, ?_⟩
    · rw [hcache']; simp only [hm, ↓reduceIte]
      have hc3 : cArr Y s3 = cArr Y s := by
        funext i
        show s3.arr (Y.a - 6 + i) = s.arr (Y.a - 6 + i)
        rw [k3.2.1]; exact hca _ (by omega) (by omega)
      show CR y.c (cArr Y s3)
      rw [hc3]; exact hrel.cache
    · rw [k3.2.2, o3, k1.2.2]; rfl
    · exact Win.trans (Win.trans (Win.of_arr (by rw [k1.2.1])) o5 le_rfl nx.2.1)
        (Win.of_arr (by rw [k3.2.1])) nx.2.1 le_rfl
    · have hite : ((Prog.ite (.reg (Y.ST d)) .skip (clr Y)).run s3).cost ≤ cB F.Z + 1 := by
        rw [r4]
        show Arg.cost s3 (.reg (Y.ST d)) + 1 + (Prog.skip.run s3).cost ≤ _
        simp only [Arg.cost, hskip, cost_pure]
        omega
      have e18 : (Ki + 18) * cB F.Z = Ki * cB F.Z + 18 * cB F.Z := by ring
      rw [ecs]
      omega
  · -- an instruction: the cache is cleared
    have hneg : ¬ (Arg.reg (Y.ST d)).val s3 ≠ 0 := by simp [Arg.val, t3, hm]
    have r4 := run_ite_neg (.reg (Y.ST d)) Prog.skip (clr Y) s3 hneg
    obtain ⟨q1, q2, q3, q4, q5⟩ := hclr s3
    rw [ev, r4]
    simp only
    have hlow : ∀ A < Y.g + 2 + 2 * Y.T, ((clr Y).run s3).val.arr A = s3.arr A :=
      fun A hA => q3 A (Or.inl (by omega))
    refine ⟨⟨relV_of_low rel3 q2 hlow H.g3 H.b8, ?_⟩, hgood, ?_, ?_, ?_, ?_⟩
    · rw [hcache']; simp only [hm, ↓reduceIte]; exact q1
    · rw [q4, k3.2.2, o3, k1.2.2]; rfl
    · refine FrY.trans fr13 ⟨fun j hj => q2 j (by omega), fun j hj => q2 _ (by simp only [Lay.CB]; omega),
        fun j hj => q2 _ (by simp only [Lay.SB]; omega), fun A _ _ _ hA => q3 A hA⟩
    · exact Win.trans (Win.trans (Win.trans (Win.of_arr (by rw [k1.2.1])) o5 le_rfl nx.2.1)
        (Win.of_arr (by rw [k3.2.1])) nx.2.1 le_rfl) (Win.of_arr (q3 1 (Or.inl (by omega)))) nx.2.1 le_rfl
    · have hq5 : ((clr Y).run s3).cost ≤ Ki * cB F.Z := q5
      have hite : ((Prog.ite (.reg (Y.ST d)) .skip (clr Y)).run s3).cost ≤ cB F.Z + 1 + Ki * cB F.Z := by
        rw [r4]
        show Arg.cost s3 (.reg (Y.ST d)) + 1 + ((clr Y).run s3).cost ≤ _
        simp only [Arg.cost]
        omega
      have e18 : (Ki + 18) * cB F.Z = Ki * cB F.Z + 8 * cB F.Z + 8 * cB F.Z + cB F.Z + cB F.Z := by ring
      rw [ecs]
      omega

end LinearQuerySynthesis.IBC.D11G.GY.Hinted
