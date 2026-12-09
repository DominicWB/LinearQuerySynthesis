import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.LoopY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.NewDH.BDefs
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.DefsV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.ToolV
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Pure
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Tool
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.ToolB

set_option autoImplicit false

namespace LinearQuerySynthesis.IBC.D11G.GY.Hinted

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ} {CR : CRep}

theorem RelY.keepR (H : HV.HypV Y F Zb KN KZ KB) {y : CSY} {s s' : St} {Ch : ℕ → Prop} (h : RelY Y F Zb CR y s)
    (k : KeepR Y Ch s s') (hC : ∀ j, Ch j → Y.b + 8 ≤ j) : RelY Y F Zb CR y s' :=
  ⟨HV.RelV.keep H h.rel k.1 (fun A _ => by rw [k.2.1]) hC, by rw [cArr_eq k.2.1]; exact h.cache⟩

theorem loopPY_spec (H : HV.HypV Y F Zb KN KZ KB) (Kx : ℕ) {L d : ℕ} (m : NE) (body : Prog)
    (ch : ℕ → List YC.YE) (Cb Sb : ℕ → ℕ) {ctx : List ℕ} {y : CSY} {s : St}
    (hL : L < Y.D) (hd : d < Y.D) (hctx : ctx.length = L) (hm : m.Lt F.E ctx F.Z) (hsz : szNE m ≤ Y.D)
    (hbody : ∀ u < m.eval F.E ctx, ∀ (y' : CSY) (s' : St), RelY Y F Zb CR y' s' → GoodY F y' →
        CtxAt s' Y.CB (ctx ++ [u]) → YC.YLetsOK (ch u) y'.t → BcW F.W (ch u) → FitY F (y'.next F (ch u)) →
        RelY Y F Zb CR (y'.next F (ch u)) (body.run s').val ∧ GoodY F (y'.next F (ch u)) ∧
        (body.run s').val.out = s'.out ++ tp F (y'.gs F (ch u)) ∧
        FrY Y (L + 1) (d + 1) s' (body.run s').val ∧
        Win F.W y'.nv (y'.next F (ch u)).nv s' (body.run s').val ∧
        (body.run s').cost ≤ Cb u +
          Kx * (Sb u + (y'.gs F (ch u)).length + (y'.ins (ch u)).length * (F.W + 1)) * (F.v + cB F.Z))
    (hok : YC.YLetsOK (preY ch (m.eval F.E ctx)) y.t) (hbc : BcW F.W (preY ch (m.eval F.E ctx)))
    (hg : GoodY F y) (hfit : FitY F (y.next F (preY ch (m.eval F.E ctx)))) (hrel : RelY Y F Zb CR y s)
    (hc : CtxAt s Y.CB ctx) :
    RelY Y F Zb CR (y.next F (preY ch (m.eval F.E ctx))) ((Y.loopP L d m body).run s).val ∧
    GoodY F (y.next F (preY ch (m.eval F.E ctx))) ∧
    ((Y.loopP L d m body).run s).val.out = s.out ++ tp F (y.gs F (preY ch (m.eval F.E ctx))) ∧
    FrY Y L d s ((Y.loopP L d m body).run s).val ∧
    Win F.W y.nv (y.next F (preY ch (m.eval F.E ctx))).nv s ((Y.loopP L d m body).run s).val ∧
    ((Y.loopP L d m body).run s).cost ≤ (m.evalC F.E ctx).cost + ∑ u ∈ Finset.range (m.eval F.E ctx), Cb u +
      Kx * (∑ u ∈ Finset.range (m.eval F.E ctx), Sb u + (y.gs F (preY ch (m.eval F.E ctx))).length +
        (y.ins (preY ch (m.eval F.E ctx))).length * (F.W + 1)) * (F.v + cB F.Z) +
      (2 * KN * szNE m + 18 + 9 * m.eval F.E ctx) * cB F.Z := by
  set M := m.eval F.E ctx with hM
  have hfr := H.fr
  have hb8 := H.b8
  have hWZ : 1 ≤ F.Z := H.Z1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSC : Y.SC d < Y.BB := by omega
  have hCL : Y.CB + L < Y.BB := by omega
  have hne : Y.SC d ≠ Y.CB + L := by omega
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hMZ : M < 2 ^ F.Z := NE.lt_root hm
  have fSC : Free Y L d (Y.SC d) := free_SC Y (le_of_lt hL)
  have fCL : Free Y L d (Y.CB + L) := free_CB Y hL
  -- the count
  obtain ⟨k1, v1, c1⟩ := HV.callN_specV H m (r := Y.SC d) (le_of_lt hL) hctx hm hsz hrel.rel.env hc hSC
  set s1 := ((Y.callN L m (Y.SC d)).run s).val with hs1
  -- the loop variable
  set s2 := ((mvi (Y.CB + L) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.CB + L) 0 := rfl
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.CB + L) (k := 0) (by omega) (by simp)
  have k2 : KeepR Y (fun j => j = Y.SC d ∨ j = Y.CB + L) s s2 := by
    rw [e2]; exact KeepR.trans k1 (keepR_setReg s1 _ _)
  have fr2 : FrY Y L d s s2 := Fr.toY (fr_of_keepR (le_of_lt hL) (le_of_lt hd) k2
    (fun j hj => by rcases hj with h | h <;> (subst h; assumption)))
  have rel2 : RelY Y F Zb CR y s2 := RelY.keepR H hrel k2
    (fun j hj => by rcases hj with h | h <;> (subst h; omega))
  have r2L : s2.reg (Y.CB + L) = 0 := by rw [e2, sR_self]
  have r2C : s2.reg (Y.SC d) = M := by rw [e2, sR_ne _ _ hne, v1]
  -- the invariant
  let I : ℕ → St → Prop := fun u s' =>
    RelY Y F Zb CR (y.next F (preY ch u)) s' ∧ GoodY F (y.next F (preY ch u)) ∧
      s'.out = s.out ++ tp F (y.gs F (preY ch u)) ∧ FrY Y L d s s' ∧
      Win F.W y.nv (y.next F (preY ch u)).nv s s' ∧ s'.reg (Y.CB + L) = u ∧ s'.reg (Y.SC d) = M ∧
      CtxAt s' Y.CB ctx
  let C : ℕ → ℕ := fun u => Cb u +
    Kx * (Sb u + ((y.next F (preY ch u)).gs F (ch u)).length +
      ((y.next F (preY ch u)).ins (ch u)).length * (F.W + 1)) * (F.v + cB F.Z) + 8 * cB F.Z
  have h0 : I 0 s2 := by
    simp only [I, (show preY ch 0 = [] from rfl), CSY.next_nil, CSY.gs_nil, tp_nil, List.append_nil]
    exact ⟨rel2, hg, k2.2.2, fr2, Win.of_arr (by rw [k2.2.1]), r2L, r2C, CtxAt.of_frY hc hctx fr2⟩
  have hstep : ∀ u < M, ∀ s', I u s' →
      I (u + 1) ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').val ∧
        ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost ≤ C u := by
    intro u hu s' hI
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hI
    have a1 := CSY.gs_append F y (preY ch u) (ch u)
    have a4 := CSY.next_append F y (preY ch u) (ch u)
    have hfit' : FitY F ((y.next F (preY ch u)).next F (ch u)) := by
      rw [← a4, ← preY_succ]; exact fitY_pre (by omega) hfit
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbody u hu (y.next F (preY ch u)) s' i1 i2
      (ctxAt_snoc i8 (by rw [hctx]; exact i6)) (okY_chunk hu hok) (bcY_chunk hu hbc) hfit'
    set s'' := (body.run s').val with hs''
    have r''L : s''.reg (Y.CB + L) = u := by rw [b4.2.1 L (by omega)]; exact i6
    have r''C : s''.reg (Y.SC d) = M := by
      rw [show Y.SC d = Y.SB + (4 * d + 2) from rfl, b4.2.2.1 _ (by omega)]; exact i7
    set s3 := ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').val with hs3
    have e3 : s3 = s''.setReg (Y.CB + L) (s''.reg (Y.CB + L) + 1) := rfl
    have k3 : KeepR Y (· = Y.CB + L) s'' s3 := by rw [e3]; exact keepR_setReg s'' _ _
    have fr3 : FrY Y L d s'' s3 := Fr.toY (fr_of_keepR (le_of_lt hL) (le_of_lt hd) k3 (fun j hj => by subst hj; exact fCL))
    have fr' : FrY Y L d s s3 := FrY.trans (FrY.trans i4 (FrY.mono b4 (by omega) (by omega))) fr3
    have hfitu := fitY_pre (ch := ch) (y := y) (F := F) (u := u + 1) (by omega) hfit
    rw [preY_succ, a4] at hfitu
    have huZ : u + 1 < 2 ^ F.Z := by omega
    refine ⟨?_, ?_⟩
    swap
    · have c3 := opi_cost_le (Z := F.Z) (s := s'') (o := .add) (d := Y.CB + L) (x := Y.CB + L) (k := 1) hWZ
        (by omega) (by omega) (by norm_num) (by rw [r''L]; simp only [Int.natAbs_natCast]; omega)
        (by rw [r''L]; show ((u : ℤ) + 1).natAbs < _; omega)
      have ec : ((Prog.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)).run s').cost =
          (body.run s').cost + ((opi .add (Y.CB + L) (Y.CB + L) 1).run s'').cost := rfl
      simp only [C]
      omega
    show I (u + 1) s3
    refine ⟨?_, ?_, ?_, fr', ?_, ?_, ?_, CtxAt.of_frY hc hctx fr'⟩
    · rw [preY_succ, a4]
      exact RelY.keepR H b1 k3 (fun j hj => by subst hj; omega)
    · rw [preY_succ, a4]; exact b2
    · rw [k3.2.2, b3, i3, preY_succ, a1, tp_append, List.append_assoc]
    · rw [preY_succ, a4]
      have m1 := (CSY.next_mono F y (preY ch u)).2.1
      have m2 := (CSY.next_mono F (y.next F (preY ch u)) (ch u)).2.1
      exact Win.trans (Win.trans i5 b5 m1 m2) (Win.of_arr (by rw [k3.2.1])) (by omega) le_rfl
    · show s3.reg (Y.CB + L) = ((u + 1 : ℕ) : ℤ)
      rw [e3, sR_self, r''L]; push_cast; ring
    · show s3.reg (Y.SC d) = M
      rw [e3, sR_ne _ _ hne, r''C]
  obtain ⟨iM, ic⟩ := rep_spec (Y.SC d) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1)) I C s2 M r2C hstep h0
  obtain ⟨j1, j2, j3, j4, j5, -, -, -⟩ := iM
  have eval : ((Y.loopP L d m body).run s).val =
      ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).val := rfl
  rw [eval]
  refine ⟨j1, j2, j3, j4, j5, ?_⟩
  -- the cost
  have ecost : ((Y.loopP L d m body).run s).cost = ((Y.callN L m (Y.SC d)).run s).cost +
      (((mvi (Y.CB + L) 0).run s1).cost +
        ((Prog.rep (.reg (Y.SC d)) (.seq body (opi .add (Y.CB + L) (Y.CB + L) 1))).run s2).cost) := rfl
  rw [ecost]
  obtain ⟨p2, p3⟩ := gsY_pre (F := F) ch y M
  have hacc : acc (Y.SC d) M ≤ cB F.Z := F1bW1l.acc_le (Z := F.Z) (a := Y.SC d) (x := (M : ℤ)) (by omega) (by simp only [Int.natAbs_natCast]; omega)
  have hcN : cN M 1 ≤ cB F.Z := cN_le_cB hMZ (one_lt_two_pow hWZ)
  have hone := one_le_cB F.Z
  have hsum : ∑ u ∈ Finset.range M, (cN M 1 + C u) = M * cN M 1 + ∑ u ∈ Finset.range M, Cb u +
      Kx * (∑ u ∈ Finset.range M, Sb u +
        ∑ u ∈ Finset.range M, ((y.next F (preY ch u)).gs F (ch u)).length +
        (∑ u ∈ Finset.range M, ((y.next F (preY ch u)).ins (ch u)).length) * (F.W + 1)) *
        (F.v + cB F.Z) + M * (8 * cB F.Z) := by
    have hK : ∑ u ∈ Finset.range M, Kx * (Sb u + ((y.next F (preY ch u)).gs F (ch u)).length +
        ((y.next F (preY ch u)).ins (ch u)).length * (F.W + 1)) * (F.v + cB F.Z) =
        Kx * (∑ u ∈ Finset.range M, Sb u +
          ∑ u ∈ Finset.range M, ((y.next F (preY ch u)).gs F (ch u)).length +
          (∑ u ∈ Finset.range M, ((y.next F (preY ch u)).ins (ch u)).length) * (F.W + 1)) *
          (F.v + cB F.Z) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [C, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hK]
    ring
  rw [← p2, ← p3] at hsum
  have hM1 : M * cN M 1 ≤ M * cB F.Z := Nat.mul_le_mul_left _ hcN
  have e9 : (2 * KN * szNE m + 18 + 9 * M) * cB F.Z = (2 * KN * szNE m + 8) * cB F.Z + 8 * cB F.Z +
      2 * cB F.Z + M * cB F.Z + M * (8 * cB F.Z) := by ring
  rw [e9]
  omega

theorem letY_pre (H : HV.HypV Y F Zb KN KZ KB) {L d : ℕ} (a : NE) {ctx : List ℕ} {y : CSY} {s : St}
    (hL : L < Y.D) (hd : d ≤ Y.D) (hl : ctx.length = L) (ha : a.Lt F.E ctx F.Z) (hsz : szNE a ≤ Y.D)
    (hrel : RelY Y F Zb CR y s) (hctx : CtxAt s Y.CB ctx) :
    RelY Y F Zb CR y ((Y.callN L a (Y.CB + L)).run s).val ∧
      CtxAt ((Y.callN L a (Y.CB + L)).run s).val Y.CB (ctx ++ [a.eval F.E ctx]) ∧
      FrY Y L d s ((Y.callN L a (Y.CB + L)).run s).val ∧
      ((Y.callN L a (Y.CB + L)).run s).val.out = s.out ∧
      ((Y.callN L a (Y.CB + L)).run s).val.arr = s.arr ∧
      ((Y.callN L a (Y.CB + L)).run s).cost ≤ (a.evalC F.E ctx).cost + (2 * KN * szNE a + 8) * cB F.Z := by
  have hb8 := H.b8
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hCB : Y.CB = Y.b + 8 := rfl
  obtain ⟨hk, hv, hc⟩ := HV.callN_specV H a (r := Y.CB + L) hL.le hl ha hsz hrel.rel.env hctx (by omega)
  have fr : Fr Y L d s ((Y.callN L a (Y.CB + L)).run s).val :=
    fr_of_keepR hL.le hd hk (fun j (hj : j = Y.CB + L) => by rw [hj]; exact free_CB Y hL)
  refine ⟨RelY.keepR H hrel hk (fun j (hj : j = Y.CB + L) => by omega),
    ctxAt_snoc (CtxAt.of_fr hctx hl fr) (by rw [hl]; exact hv), Fr.toY fr, hk.2.2, hk.2.1, hc⟩

theorem iteY_pre (H : HV.HypV Y F Zb KN KZ KB) {L d : ℕ} (c : Cmp) (x y : NE) (P Q : Prog) {ctx : List ℕ}
    {cs : CSY} {s : St} (hD : L + d + szNE x + szNE y + 1 ≤ Y.D) (hl : ctx.length = L)
    (hx : x.Lt F.E ctx F.Z) (hy : y.Lt F.E ctx F.Z) (hrel : RelY Y F Zb CR cs s) (hctx : CtxAt s Y.CB ctx) :
    ∃ (s3 : St) (c0 : ℕ), RelY Y F Zb CR cs s3 ∧ CtxAt s3 Y.CB ctx ∧ FrY Y L d s s3 ∧ s3.out = s.out ∧
      s3.arr = s.arr ∧
      c0 ≤ (x.evalC F.E ctx).cost + (y.evalC F.E ctx).cost + (2 * KN * (szNE x + szNE y) + 26) * cB F.Z ∧
      ((Y.iteP L d c x y P Q).run s).val = ((c.sel (x.eval F.E ctx) (y.eval F.E ctx) P Q).run s3).val ∧
      ((Y.iteP L d c x y P Q).run s).cost = c0 + ((c.sel (x.eval F.E ctx) (y.eval F.E ctx) P Q).run s3).cost := by
  have hb8 := H.b8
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
  have hux := NE.lt_root hx
  have huy := NE.lt_root hy
  -- the first operand
  obtain ⟨k1, v1, c1⟩ := HV.callN_specV H x (r := Y.SL d) hLD hl hx (by omega) hrel.rel.env hctx (by omega)
  set s1 := ((Y.callN L x (Y.SL d)).run s).val with hs1
  have rel1 : RelY Y F Zb CR cs s1 := RelY.keepR H hrel k1 (fun j (hj : j = Y.SL d) => by omega)
  have fr1 : Fr Y L d s s1 :=
    fr_of_keepR hLD hdD.le k1 (fun j (hj : j = Y.SL d) => by rw [hj]; exact free_SL Y hLD)
  have ctx1 := CtxAt.of_fr hctx hl fr1
  -- the second operand
  obtain ⟨k2, v2, c2⟩ := HV.callN_specV H y (r := Y.SC d) hLD hl hy (by omega) rel1.rel.env ctx1 (by omega)
  set s2 := ((Y.callN L y (Y.SC d)).run s1).val with hs2
  have rel2 : RelY Y F Zb CR cs s2 := RelY.keepR H rel1 k2 (fun j (hj : j = Y.SC d) => by omega)
  have fr2 : Fr Y L d s1 s2 :=
    fr_of_keepR hLD hdD.le k2 (fun j (hj : j = Y.SC d) => by rw [hj]; exact free_SC Y hLD)
  have u2 : s2.reg (Y.SL d) = (x.eval F.E ctx : ℤ) := by
    rw [k2.1 _ (by omega) (by omega), v1]
  -- the comparison
  set s3 := ((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).val with hs3
  have e3 : s3 = s2.setReg (Y.ST d) ((cmpOp c).app (s2.reg (Y.SL d)) (s2.reg (Y.SC d))) := rfl
  have k3 : KeepR Y (· = Y.ST d) s2 s3 := by rw [e3]; exact keepR_setReg _ _ _
  have rel3 : RelY Y F Zb CR cs s3 := RelY.keepR H rel2 k3 (fun j (hj : j = Y.ST d) => by omega)
  have fr3 : Fr Y L d s2 s3 :=
    fr_of_keepR hLD hdD.le k3 (fun j (hj : j = Y.ST d) => by rw [hj]; exact free_ST Y hLD)
  have frA : Fr Y L d s s3 := Fr.trans (Fr.trans fr1 fr2) fr3
  have t3 : s3.reg (Y.ST d) = if c.test (x.eval F.E ctx) (y.eval F.E ctx) then 1 else 0 := by
    rw [e3, sR_self, u2, v2, cmpY_app]
  have t3a : (s3.reg (Y.ST d)).natAbs ≤ 1 := by rw [t3]; split <;> simp
  have c3 : ((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).cost ≤ 8 * cB F.Z :=
    opr_cost_le (Z := F.Z) hWZ (by omega) (by omega) (by omega) (by rw [u2]; simp only [Int.natAbs_natCast]; omega)
      (by rw [v2]; simp only [Int.natAbs_natCast]; omega)
      (by rw [u2, v2, cmpY_app]; split <;> simp)
  have c4 : acc (Y.ST d) (s3.reg (Y.ST d)) ≤ cB F.Z := F1bW1l.acc_le (Z := F.Z) (a := Y.ST d) (x := s3.reg (Y.ST d)) (by omega) (by omega)
  have hcb := one_le_cB F.Z
  have arr3 : s3.arr = s.arr := by rw [k3.2.1, k2.2.1, k1.2.1]
  have out3 : s3.out = s.out := by rw [k3.2.2, k2.2.2, k1.2.2]
  have hsum : (2 * KN * szNE x + 8) * cB F.Z + (2 * KN * szNE y + 8) * cB F.Z + 8 * cB F.Z + cB F.Z +
      cB F.Z = (2 * KN * (szNE x + szNE y) + 26) * cB F.Z := by ring
  refine ⟨s3, ((Y.callN L x (Y.SL d)).run s).cost + (((Y.callN L y (Y.SC d)).run s1).cost +
      (((opr (cmpOp c) (Y.ST d) (Y.SL d) (Y.SC d)).run s2).cost + (acc (Y.ST d) (s3.reg (Y.ST d)) + 1))),
    rel3, CtxAt.of_fr hctx hl frA, Fr.toY frA, out3, arr3, by omega, ?_, ?_⟩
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

end LinearQuerySynthesis.IBC.D11G.GY.Hinted
