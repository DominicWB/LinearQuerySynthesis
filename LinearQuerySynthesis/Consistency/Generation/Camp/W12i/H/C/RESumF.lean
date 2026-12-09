import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgV

set_option autoImplicit false

/-!
 # Case RESumF of the template compiler

The left-nested sum `(⋯((0 + f 0) + f 1) + ⋯) + f (M-1)`: the constant `0` (one B2 call), then per
iteration the term (the body, at depth `d + 1`) and one addition into the accumulator `SL d` (one B2 call).
The cost is accounted by a potential (`rep_pot`): after `u` iterations, the template cost of the first `u`
terms, the gate compile of the first `u` terms and their shares.
-/

/-! ## Section definitions (`wc_sumF_succ`, `re_sumFV`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- The gate compile of one more term of the left-nested sum. -/
theorem wc_sumF_succ (cs : CS) (g : ℕ → WExp) (u : ℕ) :
    (cs.wc F (cs.ins (XC.sumF (u + 1) g))).val.1 = (cs.wc F (cs.ins (XC.sumF u g))).val.1 ++
      ((cs.nextE F (XC.sumF u g)).wc F ((cs.nextE F (XC.sumF u g)).ins (g u))).val.1 ++
      (((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
        [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).val.1 ∧
    (cs.wc F (cs.ins (XC.sumF (u + 1) g))).cost = (cs.wc F (cs.ins (XC.sumF u g))).cost +
      ((cs.nextE F (XC.sumF u g)).wc F ((cs.nextE F (XC.sumF u g)).ins (g u))).cost +
      (((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
        [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).cost ∧
    (cs.ins (XC.sumF (u + 1) g)).length = (cs.ins (XC.sumF u g)).length +
      ((cs.nextE F (XC.sumF u g)).ins (g u)).length + 1 := by
  obtain ⟨h1, -⟩ := ins_sumF_succ (F := F) cs g u
  obtain ⟨a1, -, a3⟩ := wc_append F cs (cs.ins (XC.sumF u g) ++ (cs.nextE F (XC.sumF u g)).ins (g u))
    [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]
  obtain ⟨b1, -, b3⟩ := wc_append F cs (cs.ins (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).ins (g u))
  have e : cs.adv F (cs.ins (XC.sumF u g) ++ (cs.nextE F (XC.sumF u g)).ins (g u)) =
      (cs.nextE F (XC.sumF u g)).nextE F (g u) := by rw [adv_append]; rfl
  rw [h1]
  refine ⟨?_, ?_, by simp only [List.length_append, List.length_singleton]⟩
  · rw [a1, b1, e]; rfl
  · rw [a3, b3, e]; rfl

set_option maxHeartbeats 2000000 in
theorem re_sumFV (H : HypV Y F Zb KN KZ KB) (m : NE) (t : RT.RE) (ht : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) t L d (codeRE Y t L d)) (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.sumF m t) L d (codeRE Y (.sumF m t) L d) := by
  intro hD ctx bctx cs s hctx hB hLt hvars hg hfit hrel hc
  have hsz : szRE (.sumF m t) = szNE m + szRE t + 1 := rfl
  have h1m := one_le_szNE m
  have h1t := one_le_szRE t
  have hLm : m.Lt F.E ctx F.Z := hLt.1
  have hLt' : ∀ r < m.eval F.E ctx, D12.reLtV F.E F.Z Zb (ctx ++ [r]) t := hLt.2
  have hMV : m.eval F.E ctx ≤ m.vb F.E bctx := NE.eval_le_vb H.tabOK hB m
  have hMZ : m.eval F.E ctx < 2 ^ F.Z := NE.lt_root hLm
  set g : ℕ → WExp := fun r => wex F t (ctx ++ [r]) with hgdef
  have hw : wex F (.sumF m t) ctx = XC.sumF (m.eval F.E ctx) g := by
    simp only [wex, RT.RE.eval, RT.shift_sumF]; rfl
  have hev : ((RT.RE.sumF m t).evalC F.E F.sh ctx).cost = (m.evalC F.E ctx).cost +
      ∑ r ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [r])).cost + cN r 1) := by
    simp only [RT.RE.evalC, cost_bind, NE.evalC_val, sumFC_cost, zero_add]
  have hob : (RT.RE.sumF m t).ob F.E bctx =
      m.ob + m.vb F.E bctx * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1) := rfl
  have hbgE : D12.reBg F.E F.Z ctx (.sumF m t) =
      ((List.range (m.eval F.E ctx)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum := rfl
  rw [hw, hev, hob, hsz, hbgE]
  rw [hw] at hvars hfit
  have hcode : codeRE Y (.sumF m t) L d = Y.sumFP L d m (codeRE Y t (L + 1) (d + 1)) := rfl
  rw [hcode]
  -- the numbers
  have hfr := H.fr
  have hb8 := H.b8
  have hWZ : 1 ≤ F.Z := H.Z1
  have hW1 := H.W1
  have hga := H.ga
  have hg3 := H.g3
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSBd : Y.SB = Y.b + 8 + Y.D := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSLd : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have hSR1 : Y.SR (d + 1) = Y.b + 8 + Y.D + 4 * (d + 1) := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hZ1 : 1 ≤ F.Z := by omega
  have hP : cB F.Z ≤ F.v + cB F.Z := Nat.le_add_left _ _
  have hone := one_le_cB F.Z
  have hKN : 2 * KN + 34 ≤ KX KN KZ KB := by simp only [KX]; omega
  have hKB : KB + 96 ≤ KX KN KZ KB := by simp only [KX]; omega
  have hK9 : 9 ≤ KX KN KZ KB := by simp only [KX]; omega
  have fSC : Free Y L d (Y.SC d) := free_SC Y (by omega)
  have fST : Free Y L d (Y.ST d) := free_ST Y (by omega)
  have fSL : Free Y L d (Y.SL d) := free_SL Y (by omega)
  have fSR : Free Y L d (Y.SR d) := free_SR Y (by omega)
  have fCL : Free Y L d (Y.CB + L) := free_CB Y (by omega)
  have fb : Free Y L d Y.b := ⟨le_rfl, fun j _ => by omega, fun j _ => by omega⟩
  have fb6 : Free Y L d (Y.b + 6) := ⟨by omega, fun j _ => by omega, fun j _ => by omega⟩
  -- the count
  obtain ⟨k1, v1, c1⟩ := callN_specV H m (r := Y.SC d) (by omega) hctx hLm (by omega) hrel.env hc (by omega)
  set s1 := ((Y.callN L m (Y.SC d)).run s).val with hs1
  -- the zero register
  set s2 := ((mvi (Y.ST d) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.ST d) 0 := rfl
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.ST d) (k := 0) (by omega) (by simp)
  have k2 : KeepR Y (fun j => j = Y.SC d ∨ j = Y.ST d) s s2 := by
    rw [e2]; exact KeepR.trans k1 (keepR_setReg s1 _ _)
  have rel2 : RelV Y F Zb cs s2 := RelV.keep H hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> (subst h; omega))
  have r2T : s2.reg (Y.ST d) = ((0 : ℕ) : ℤ) := by rw [e2, sR_self]; simp
  have r2C : s2.reg (Y.SC d) = (m.eval F.E ctx : ℤ) := by rw [e2, sR_ne _ _ (by omega), v1]
  -- the constant `0`
  have hfit0 : Fit F (cs.nextE F (XC.sumF 0 g)) := by
    obtain ⟨a, b⟩ := nextE_sumF_mono (F := F) cs g (Nat.zero_le (m.eval F.E ctx))
    exact Fit.mono F hfit a b le_rfl
  have ec0 : cs.ins (XC.sumF 0 g) = [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)] := by
    rw [show XC.sumF 0 g = WExp.cst 0 from rfl, (ins_cst cs 0).1]; rfl
  have e0 : cs.adv F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)] = cs.nextE F (XC.sumF 0 g) := by rw [CS.nextE, ec0]
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := callB_specV H .cst (ri := Y.ST d) (rj := Y.ST d) (rc := Y.ST d)
    (rd := Y.SL d) (cs := cs) (s := s2) (i := 0) (j := 0) (c := ((0 : ℕ) : ℤ)) rel2 hg (by rw [e0]; exact hfit0)
    r2T r2T r2T trivial (by positivity) (by positivity) (by simp) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  rw [e0] at d1 d2
  set s3 := ((Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d)).run s2).val with hs3
  -- the loop variable
  set s4 := ((mvi (Y.CB + L) 0).run s3).val with hs4
  have e4 : s4 = s3.setReg (Y.CB + L) 0 := rfl
  have c4 := mvi_cost_le (Z := F.Z) (s := s3) (d := Y.CB + L) (k := 0) (by omega) (by simp)
  have k4 : KeepR Y (· = Y.CB + L) s3 s4 := by rw [e4]; exact keepR_setReg s3 _ _
  -- the invariant and the potential
  let I : ℕ → St → Prop := fun u s' =>
    RelV Y F Zb (cs.nextE F (XC.sumF u g)) s' ∧ Good F (cs.nextE F (XC.sumF u g)) ∧
      s'.reg (Y.SL d) = (cs.res (XC.sumF u g) : ℤ) ∧
      s'.out = s.out ++ tp F (cs.wc F (cs.ins (XC.sumF u g))).val.1 ∧ Fr Y L d s s' ∧
      Win F.W cs.nv (cs.nextE F (XC.sumF u g)).nv s s' ∧ s'.reg (Y.CB + L) = u ∧
      s'.reg (Y.SC d) = (m.eval F.E ctx : ℤ) ∧ CtxAt s' Y.CB ctx
  let Φ : ℕ → ℕ := fun u => ∑ r ∈ Finset.range u, (t.evalC F.E F.sh (ctx ++ [r])).cost +
    KX KN KZ KB * szRE t * ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb +
    KX KN KZ KB * (u * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
      (cs.wc F (cs.ins (XC.sumF u g))).val.1.length + (cs.ins (XC.sumF u g)).length * (F.W + 1)) *
      (F.v + cB F.Z) + u * (8 * cB F.Z)
  have fr3 : Fr Y L d s2 s3 := fr_of (Ch := fun j => j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SL d) (by omega) (by omega)
    (fun j hj hn => d4 j hj (fun h => hn (Or.inl h)) (fun h => hn (Or.inr (Or.inl h)))
      (fun h => hn (Or.inr (Or.inr h))))
    (fun j hj => by rcases hj with h | h | h <;> rw [h] <;> first | exact fb | exact fb6 | exact fSL)
    (fun A hA h1 _ => d5 A (by omega) h1)
  have fr2 : Fr Y L d s s2 := fr_of_keepR (Ch := fun j => j = Y.SC d ∨ j = Y.ST d) (by omega) (by omega) k2
    (fun j hj => by rcases hj with h | h <;> rw [h] <;> first | exact fSC | exact fST)
  have fr34 : Fr Y L d s3 s4 := fr_of_keepR (Ch := (· = Y.CB + L)) (by omega) (by omega) k4
    (fun j hj => by rw [hj]; exact fCL)
  have fr4 : Fr Y L d s s4 := Fr.trans (Fr.trans fr2 fr3) fr34
  have hn0 : (cs.nextE F (XC.sumF 0 g)).nv = cs.nv + 1 := by rw [nextE_nv, ec0]; rfl
  have hmono : ∀ u, cs.nv ≤ (cs.nextE F (XC.sumF u g)).nv := fun u => by
    have := (nextE_sumF_mono (F := F) cs g (Nat.zero_le u)).2; omega
  have h0 : I 0 s4 := by
    refine ⟨RelV.keep H d1 k4.1 (fun A _ => by rw [k4.2.1]) (fun j hj => by subst hj; omega), d2, ?_, ?_, fr4,
      ?_, by rw [e4, sR_self]; rfl, ?_, CtxAt.of_fr hc hctx fr4⟩
    · rw [e4, sR_ne _ _ (by omega), d3, show cs.res (XC.sumF 0 g) = cs.nv from rfl]
    · rw [k4.2.2, d7, k2.2.2, ec0]
    · rw [hn0]
      exact Win.trans (Win.trans (Win.of_arr (by rw [k2.2.1])) d6 le_rfl (by omega))
        (Win.of_arr (by rw [k4.2.1])) (by omega) le_rfl
    · rw [e4, sR_ne _ _ (by omega), d4 _ (by omega) (by omega) (by omega) (by omega), r2C]
  -- one iteration
  have hstep : ∀ u < m.eval F.E ctx, ∀ s', I u s' →
      I (u + 1) ((Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d)
        (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1))).run s').val ∧
      Φ u + ((Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d)
        (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1))).run s').cost ≤ Φ (u + 1) := by
    intro u hu s' hI
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := hI
    have hnext := nextE_sumF_succ (F := F) cs g u
    have hins := ins_sumF_succ (F := F) cs g u
    obtain ⟨w1, -, w3⟩ := wc_sumF_succ (F := F) cs g u
    have hfit1 : Fit F (cs.nextE F (XC.sumF (u + 1) g)) := by
      obtain ⟨a, b⟩ := nextE_sumF_mono (F := F) cs g (show u + 1 ≤ m.eval F.E ctx by omega)
      exact Fit.mono F hfit a b le_rfl
    have hfit1' : Fit F ((cs.nextE F (XC.sumF u g)).nextE F (g u)) := by
      rw [hnext] at hfit1
      obtain ⟨a, b⟩ := adv_mono (F := F) ((cs.nextE F (XC.sumF u g)).nextE F (g u))
        [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]
      exact Fit.mono F hfit1 a b le_rfl
    have hVt : (g u).VarsLt (cs.nextE F (XC.sumF u g)).t := (varsLt_sumF _ hvars).1 u hu
    -- the term
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := ht (L + 1) (d + 1) (by omega) (ctx ++ [u]) (bctx ++ [m.vb F.E bctx])
      (cs.nextE F (XC.sumF u g)) s' (by simp [hctx]) (hB.snoc (by omega)) (hLt' u hu) hVt i2 hfit1' i1
      (ctxAt_snoc i9 (by rw [hctx]; exact i7))
    set s'' := ((codeRE Y t (L + 1) (d + 1)).run s').val with hs''
    have b4' : s''.out = s'.out ++ tp F ((cs.nextE F (XC.sumF u g)).wc F
        ((cs.nextE F (XC.sumF u g)).ins (g u))).val.1 := b4
    have b6' : Win F.W (cs.nextE F (XC.sumF u g)).nv ((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv s' s'' := b6
    have b7' : ((codeRE Y t (L + 1) (d + 1)).run s').cost ≤ (t.evalC F.E F.sh (ctx ++ [u])).cost +
        KX KN KZ KB * szRE t * D12.reBg F.E F.Z (ctx ++ [u]) t * cB Zb +
        KX KN KZ KB * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1) +
          ((cs.nextE F (XC.sumF u g)).wc F ((cs.nextE F (XC.sumF u g)).ins (g u))).val.1.length +
          ((cs.nextE F (XC.sumF u g)).ins (g u)).length * (F.W + 1)) * (F.v + cB F.Z) := b7
    have r''L : s''.reg (Y.SL d) = (cs.res (XC.sumF u g) : ℤ) := by
      rw [show Y.SL d = Y.SB + (4 * d + 1) from rfl, b5.2.2.1 _ (by omega)]; exact i3
    have r''CL : s''.reg (Y.CB + L) = u := by rw [b5.2.1 L (by omega)]; exact i7
    have r''C : s''.reg (Y.SC d) = (m.eval F.E ctx : ℤ) := by
      rw [show Y.SC d = Y.SB + (4 * d + 2) from rfl, b5.2.2.1 _ (by omega)]; exact i8
    -- the addition
    have hres1 : cs.res (XC.sumF u g) < (cs.nextE F (XC.sumF u g)).nv :=
      res_lt (XC.sumF u g) cs hg.vm ((varsLt_sumF _ hvars).2 u (by omega))
    have hres2 : (cs.nextE F (XC.sumF u g)).res (g u) < ((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv :=
      res_lt (g u) _ i2.vm hVt
    have hnv12 : (cs.nextE F (XC.sumF u g)).nv ≤ ((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv := by
      simp only [nextE_nv]; omega
    have hnvZ : ((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv < 2 ^ F.Z := by
      obtain ⟨f1, -⟩ := hfit1'
      have : ((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv + 2 ≤
          (((cs.nextE F (XC.sumF u g)).nextE F (g u)).nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    obtain ⟨e1, e2', e3, e4', e5, e6, e7, e8⟩ := callB_specV H .add (ri := Y.SL d) (rj := Y.SR (d + 1))
      (rc := Y.SL d) (rd := Y.SL d) (cs := (cs.nextE F (XC.sumF u g)).nextE F (g u)) (s := s'')
      (i := cs.res (XC.sumF u g)) (j := (cs.nextE F (XC.sumF u g)).res (g u))
      (c := ((cs.res (XC.sumF u g) : ℕ) : ℤ)) b1 b2 (by rw [hnext] at hfit1; exact hfit1) r''L b3 r''L
      ⟨by omega, by omega⟩ (by omega) (by omega) (by simp only [Int.natAbs_natCast]; omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    set s''' := ((Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d) (Y.SL d)).run s'').val with hs'''
    have e7' : s'''.out = s''.out ++ tp F (((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
        [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).val.1 := e7
    have e8' : ((Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d) (Y.SL d)).run s'').cost ≤ KB * 0 +
        (KB + 96) * ((((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
          [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).val.1.length + F.W + 1) *
          (F.v + cB F.Z) := e8
    -- the loop variable
    set s4' := ((opi .add (Y.CB + L) (Y.CB + L) 1).run s''').val with hs4'
    have e4'' : s4' = s'''.setReg (Y.CB + L) (s'''.reg (Y.CB + L) + 1) := rfl
    have k4' : KeepR Y (· = Y.CB + L) s''' s4' := by rw [e4'']; exact keepR_setReg s''' _ _
    have r'''CL : s'''.reg (Y.CB + L) = u := by
      rw [e4' _ (by omega) (by omega) (by omega) (by omega)]; exact r''CL
    have fr''' : Fr Y L d s'' s''' := fr_of (Ch := fun j => j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SL d) (by omega)
      (by omega)
      (fun j hj hn => e4' j hj (fun h => hn (Or.inl h)) (fun h => hn (Or.inr (Or.inl h)))
        (fun h => hn (Or.inr (Or.inr h))))
      (fun j hj => by rcases hj with h | h | h <;> rw [h] <;> first | exact fb | exact fb6 | exact fSL)
      (fun A hA h1 _ => e5 A (by omega) h1)
    have fr4' : Fr Y L d s''' s4' := fr_of_keepR (Ch := (· = Y.CB + L)) (by omega) (by omega) k4'
      (fun j hj => by rw [hj]; exact fCL)
    have fr' : Fr Y L d s s4' := Fr.trans (Fr.trans (Fr.trans i5 (Fr.mono b5 (by omega) (by omega))) fr''') fr4'
    have eqv : ((Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d)
        (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1))).run s').val = s4' := rfl
    rw [eqv]
    refine ⟨⟨?_, ?_, ?_, ?_, fr', ?_, ?_, ?_, CtxAt.of_fr hc hctx fr'⟩, ?_⟩
    · rw [hnext]; exact RelV.keep H e1 k4'.1 (fun A _ => by rw [k4'.2.1]) (fun j hj => by subst hj; omega)
    · rw [hnext]; exact e2'
    · rw [e4'', sR_ne _ _ (by omega), e3, hins.2]
    · rw [k4'.2.2, e7', b4', i4, w1]; simp only [tp_append, List.append_assoc]
    · rw [hnext, adv_nv, List.length_singleton]
      have m1 : cs.nv ≤ (cs.nextE F (XC.sumF u g)).nv := hmono u
      exact Win.trans (Win.trans (Win.trans i6 b6' m1 hnv12) e6 (by omega) (by omega))
        (Win.of_arr (by rw [k4'.2.1])) (by omega) le_rfl
    · show s4'.reg (Y.CB + L) = ((u + 1 : ℕ) : ℤ)
      rw [e4'', sR_self, r'''CL]; push_cast; ring
    · show s4'.reg (Y.SC d) = (m.eval F.E ctx : ℤ)
      rw [e4'', sR_ne _ _ (by omega), e4' _ (by omega) (by omega) (by omega) (by omega)]; exact r''C
    · -- the potential grows by the cost of the iteration
      have c4' := opi_cost_le (Z := F.Z) (s := s''') (o := .add) (d := Y.CB + L) (x := Y.CB + L) (k := 1) hZ1
        (by omega) (by omega) (by norm_num) (by rw [r'''CL]; simp only [Int.natAbs_natCast]; omega)
        (by rw [r'''CL]; show ((u : ℤ) + 1).natAbs < _; omega)
      have ec : ((Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d)
          (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1))).run s').cost =
          ((codeRE Y t (L + 1) (d + 1)).run s').cost +
          (((Y.callB .add (Y.SL d) (Y.SR (d + 1)) (Y.SL d) (Y.SL d)).run s'').cost +
            ((opi .add (Y.CB + L) (Y.CB + L) 1).run s''').cost) := rfl
      have sh := callB_share (K := KX KN KZ KB) (P := F.v + cB F.Z) (W := F.W)
        (g := (((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
          [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).val.1.length) hKB
      have hbs : ((List.range (u + 1)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum =
          ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum + D12.reBg F.E F.Z (ctx ++ [u]) t :=
        lsum_succ _ u
      have idb : KX KN KZ KB * szRE t * (((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum +
          D12.reBg F.E F.Z (ctx ++ [u]) t) * cB Zb =
          KX KN KZ KB * szRE t * ((List.range u).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb +
          KX KN KZ KB * szRE t * D12.reBg F.E F.Z (ctx ++ [u]) t * cB Zb := by ring
      simp only [Φ]
      rw [Finset.sum_range_succ, hbs, idb, w1, w3, List.length_append, List.length_append]
      have id : KX KN KZ KB * ((u + 1) * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
          ((cs.wc F (cs.ins (XC.sumF u g))).val.1.length +
            ((cs.nextE F (XC.sumF u g)).wc F ((cs.nextE F (XC.sumF u g)).ins (g u))).val.1.length +
            (((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
              [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).val.1.length) +
          ((cs.ins (XC.sumF u g)).length + ((cs.nextE F (XC.sumF u g)).ins (g u)).length + 1) * (F.W + 1)) *
          (F.v + cB F.Z) =
          KX KN KZ KB * (u * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1)) +
            (cs.wc F (cs.ins (XC.sumF u g))).val.1.length + (cs.ins (XC.sumF u g)).length * (F.W + 1)) *
            (F.v + cB F.Z) +
          KX KN KZ KB * (szRE t * (t.ob F.E (bctx ++ [m.vb F.E bctx]) + 1) +
            ((cs.nextE F (XC.sumF u g)).wc F ((cs.nextE F (XC.sumF u g)).ins (g u))).val.1.length +
            ((cs.nextE F (XC.sumF u g)).ins (g u)).length * (F.W + 1)) * (F.v + cB F.Z) +
          KX KN KZ KB * ((((cs.nextE F (XC.sumF u g)).nextE F (g u)).wc F
              [.w (.add (cs.res (XC.sumF u g)) ((cs.nextE F (XC.sumF u g)).res (g u)))]).val.1.length +
            1 * (F.W + 1)) * (F.v + cB F.Z) := by ring
      rw [id]
      have hm8 : (u + 1) * (8 * cB F.Z) = u * (8 * cB F.Z) + 8 * cB F.Z := by ring
      rw [hm8]
      omega
  -- the loop
  obtain ⟨iM, ic⟩ := rep_pot (Y.SC d) (Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d)
    (Y.SR (d + 1)) (Y.SL d) (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1))) I Φ s4 (m.eval F.E ctx)
    (by rw [e4, sR_ne _ _ (by omega), d4 _ (by omega) (by omega) (by omega) (by omega), r2C]) hstep h0
  obtain ⟨j1, j2, j3, j4, j5, j6, -, -, -⟩ := iM
  set s5 := ((Prog.rep (.reg (Y.SC d)) (Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d)
    (Y.SR (d + 1)) (Y.SL d) (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1)))).run s4).val with hs5
  -- the result register
  have e6' : ((Y.sumFP L d m (codeRE Y t (L + 1) (d + 1))).run s).val = s5.setReg (Y.SR d) (s5.reg (Y.SL d)) :=
    rfl
  have k6 : KeepR Y (· = Y.SR d) s5 (s5.setReg (Y.SR d) (s5.reg (Y.SL d))) := keepR_setReg s5 _ _
  have fr6 : Fr Y L d s (s5.setReg (Y.SR d) (s5.reg (Y.SL d))) :=
    Fr.trans j5 (fr_of_keepR (Ch := (· = Y.SR d)) (by omega) (by omega) k6 (fun j hj => by rw [hj]; exact fSR))
  have hnvM : (cs.nextE F (XC.sumF (m.eval F.E ctx) g)).nv < 2 ^ F.Z := by
    obtain ⟨f1, -⟩ := hfit
    have : (cs.nextE F (XC.sumF (m.eval F.E ctx) g)).nv + 2 ≤
        ((cs.nextE F (XC.sumF (m.eval F.E ctx) g)).nv + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hresM : cs.res (XC.sumF (m.eval F.E ctx) g) < (cs.nextE F (XC.sumF (m.eval F.E ctx) g)).nv :=
    res_lt _ cs hg.vm hvars
  rw [e6']
  refine ⟨RelV.keep H j1 k6.1 (fun A _ => by rw [k6.2.1]) (fun j hj => by subst hj; omega), j2,
    by rw [sR_self, j3], by rw [k6.2.2, j4], fr6, Win.trans j6 (Win.of_arr (by rw [k6.2.1])) (hmono _) le_rfl, ?_⟩
  -- the cost
  have c6 := mv_cost_le (Z := F.Z) (s := s5) (d := Y.SR d) (x := Y.SL d) (by omega) (by omega)
    (by rw [j3]; simp only [Int.natAbs_natCast]; omega)
  have ec : ((Y.sumFP L d m (codeRE Y t (L + 1) (d + 1))).run s).cost =
      ((Y.callN L m (Y.SC d)).run s).cost + (((mvi (Y.ST d) 0).run s1).cost +
        (((Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d)).run s2).cost + (((mvi (Y.CB + L) 0).run s3).cost +
          (((Prog.rep (.reg (Y.SC d)) (Prog.seq (codeRE Y t (L + 1) (d + 1)) (Prog.seq (Y.callB .add (Y.SL d)
            (Y.SR (d + 1)) (Y.SL d) (Y.SL d)) (opi .add (Y.CB + L) (Y.CB + L) 1)))).run s4).cost +
            ((mv (Y.SR d) (Y.SL d)).run s5).cost)))) := rfl
  rw [ec]
  have hacc : acc (Y.SC d) (m.eval F.E ctx) ≤ cB F.Z := acc_le (by omega) (by simp only [Int.natAbs_natCast]; omega)
  have hcN : cN (m.eval F.E ctx) 1 ≤ cB F.Z := cN_le_cB hMZ (one_lt_two_pow hZ1)
  have hM1 : m.eval F.E ctx * cN (m.eval F.E ctx) 1 ≤ m.eval F.E ctx * cB F.Z := Nat.mul_le_mul_left _ hcN
  have hΦ0 : ((Y.callB .cst (Y.ST d) (Y.ST d) (Y.ST d) (Y.SL d)).run s2).cost ≤ Φ 0 := by
    -- the constant `0`: one charge `KB · cstW cst 0 = KB`, paid by the share `2 KB + 96 ≤ KX`
    have sh := callB_share (K := KX KN KZ KB) (KB := KB + KB) (P := F.v + cB F.Z) (W := F.W)
      (g := (cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]).val.1.length) (by simp only [KX]; omega)
    have hl : (cs.ins (XC.sumF 0 g)).length = 1 := rfl
    have hc0 : D12.cstWH .cst ((0 : ℕ) : ℤ) F.Z Zb = (F.Z + 1) ^ 2 := cstWH_zero F.Z Zb
    have hXP : 0 < ((cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]).val.1.length + F.W + 1) * (F.v + cB F.Z) :=
      Nat.mul_pos (by omega) (by omega)
    have e : (KB + KB + 96) * ((cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z) = (KB + 96) * ((cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z) + KB * (((cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z)) := by ring
    have hKX : KB * (F.Z + 1) ^ 2 ≤ KB * (((cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z)) := Nat.mul_le_mul_left _ sq_le_trafficH
    rw [hc0] at d8
    simp only [Φ, Finset.range_zero, Finset.sum_empty, List.range_zero, List.map_nil, List.sum_nil, mul_zero,
      zero_mul, zero_add, add_zero, hl]
    rw [show cs.wc F (cs.ins (XC.sumF 0 g)) = cs.wc F [XK.ins .cst 0 0 ((0 : ℕ) : ℤ)] from rfl]
    omega
  have hCb : ∑ r ∈ Finset.range (m.eval F.E ctx), (t.evalC F.E F.sh (ctx ++ [r])).cost ≤
      ∑ r ∈ Finset.range (m.eval F.E ctx), ((t.evalC F.E F.sh (ctx ++ [r])).cost + cN r 1) :=
    Finset.sum_le_sum fun r _ => Nat.le_add_right _ _
  have ha := loop_arithC (K := KX KN KZ KB) (KN := KN) (A := szNE m) (Q := szRE t) (M := m.eval F.E ctx)
    (V := m.vb F.E bctx) (mob := m.ob) (o := t.ob F.E (bctx ++ [m.vb F.E bctx]))
    (G := (cs.wc F (cs.ins (XC.sumF (m.eval F.E ctx) g))).val.1.length)
    (I := (cs.ins (XC.sumF (m.eval F.E ctx) g)).length) (W := F.W) (P := F.v + cB F.Z) (c := cB F.Z) (c0 := 34)
    hK9 hKN hMV hP
  have hbm : KX KN KZ KB * szRE t *
      ((List.range (m.eval F.E ctx)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb ≤
      KX KN KZ KB * (szNE m + szRE t + 1) *
      ((List.range (m.eval F.E ctx)).map fun r => D12.reBg F.E F.Z (ctx ++ [r]) t).sum * cB Zb :=
    bg_mono (by omega) le_rfl
  simp only [Φ] at ic hΦ0
  have e9 : (2 * KN * szNE m + 34 + 9 * m.eval F.E ctx) * cB F.Z = (2 * KN * szNE m + 8) * cB F.Z +
      8 * cB F.Z + 8 * cB F.Z + 8 * cB F.Z + 2 * cB F.Z + m.eval F.E ctx * cB F.Z +
      m.eval F.E ctx * (8 * cB F.Z) := by ring
  omega

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

