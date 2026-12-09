import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.RECst
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW

set_option autoImplicit false

/-!
 # Two-width form of the case XTDiv of the template compiler

`codeXT Y (.div a c) L d`: evaluate the index templates `a`, `c` into `SL d`, `SC d` (F1a), add the
variable shift to each and read the variable map (the registers `i`, `j` of the operands), one `div`
instruction through B2 (result register into `SR d`), then bind the next variable to it (`setVM`).
-/

/-! ## Section definitions (`ldv`, `ldv_spec`, `xt_divV`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}



/-- Load the variable named by an index template: evaluate it into `r`, add the shift, read the variable
map into `r` (`tmp` is scratch). -/
private def ldv (Y : Lay) (L : ℕ) (e : NE) (r tmp : ℕ) : Prog :=
  .seq (Y.callN L e r) (.seq (opr .add r r (Y.b + 7)) (Lay.rdVM r r tmp))

private theorem ldv_spec (H : HypV Y F Zb KN KZ KB) (e : NE) {L r tmp : ℕ} {ctx : List ℕ} {cs : CS} {s : St}
    (hL : L ≤ Y.D) (hctx : ctx.length = L) (he : e.Lt F.E ctx F.Z) (hsz : szNE e ≤ Y.D)
    (hrel : RelV Y F Zb cs s) (hg : Good F cs) (hfit : Fit F cs) (hc : CtxAt s Y.CB ctx)
    (hu : e.eval F.E ctx + F.sh < cs.t) (hr8 : Y.b + 8 ≤ r) (hr : r < Y.BB) (ht : tmp < Y.BB)
    (hne : r ≠ tmp) :
    KeepR Y (fun j => j = r ∨ j = tmp) s ((ldv Y L e r tmp).run s).val ∧
      ((ldv Y L e r tmp).run s).val.reg r = cs.vm (e.eval F.E ctx + F.sh) ∧
      ((ldv Y L e r tmp).run s).cost ≤ (e.evalC F.E ctx).cost + (2 * KN * szNE e + 32) * cB F.Z := by
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hW1 := H.W1
  have hWZ : 1 ≤ F.Z := H.Z1
  have hsh := H.sh
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hZ1 : 1 ≤ F.Z := by omega
  have hav := NE.lt_root he
  obtain ⟨k1, v1, c1⟩ := callN_specV H e (r := r) hL hctx he hsz hrel.env hc hr
  set s1 := ((Y.callN L e r).run s).val with hs1
  have r17 : s1.reg (Y.b + 7) = F.sh := by
    rw [k1.1 _ (by omega) (show Y.b + 7 ≠ r by omega)]; exact hrel.rsh
  set s2 := ((opr .add r r (Y.b + 7)).run s1).val with hs2
  have e2 : s2 = s1.setReg r (s1.reg r + s1.reg (Y.b + 7)) := rfl
  have v2 : s2.reg r = ((e.eval F.E ctx + F.sh : ℕ) : ℤ) := by
    rw [e2, sR_self, v1, r17, Nat.cast_add]
  have k2 : KeepR Y (fun j => j = r ∨ j = r) s s2 := k1.trans (by rw [e2]; exact keepR_setReg _ _ _)
  have rel2 : RelV Y F Zb cs s2 := RelV.of_frame hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> rw [h] <;> omega) (by omega) (by omega) hga
  have c2 := opr_cost_le (Z := F.Z) (s := s1) (o := .add) (d := r) (x := r) (y := Y.b + 7) hZ1
    (by omega) (by omega) (by omega) (by rw [v1]; simp only [Int.natAbs_natCast]; omega)
    (by rw [r17]; simp only [Int.natAbs_natCast]; omega)
    (by rw [v1, r17]; show ((e.eval F.E ctx : ℤ) + (F.sh : ℤ)).natAbs < _; omega)
  obtain ⟨k3, v3, c3⟩ := rdVM_specV (rd := r) (tmp := tmp) rel2 hg hfit v2 hu hZ1 (by omega) (by omega)
    (by omega) hne
  have eval : ((ldv Y L e r tmp).run s).val = ((Lay.rdVM r r tmp).run s2).val := rfl
  have ecost : ((ldv Y L e r tmp).run s).cost = ((Y.callN L e r).run s).cost +
      (((opr .add r r (Y.b + 7)).run s1).cost + ((Lay.rdVM r r tmp).run s2).cost) := rfl
  rw [eval, ecost]
  refine ⟨(k2.trans k3).mono fun j hj => ?_, v3, ?_⟩
  · rcases hj with (h | h) | (h | h)
    exacts [Or.inl h, Or.inl h, Or.inl h, Or.inr h]
  · have ex1 : (2 * KN * szNE e + 8) * cB F.Z = 2 * KN * szNE e * cB F.Z + 8 * cB F.Z := by ring
    have ex2 : (2 * KN * szNE e + 32) * cB F.Z = 2 * KN * szNE e * cB F.Z + 32 * cB F.Z := by ring
    omega

theorem xt_divV (H : HypV Y F Zb KN KZ KB) (a c : NE)  (L d : ℕ) :
    XTSpecV Y F Zb (KX KN KZ KB) (.div a c) L d (codeXT Y (.div a c) L d) := by
  intro hD ctx bctx cs s hctx hB hlt hok hg hfit hrel hc
  -- the code as two loads, the instruction and the binding
  have hrun : ((codeXT Y (.div a c) L d).run s).val = ((Prog.seq (ldv Y L a (Y.SL d) (Y.ST d))
        (.seq (ldv Y L c (Y.SC d) (Y.ST d)) (.seq (Y.callB .div (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d))
          (Y.setVM (Y.SR d) (Y.ST d))))).run s).val ∧
      ((codeXT Y (.div a c) L d).run s).cost = ((Prog.seq (ldv Y L a (Y.SL d) (Y.ST d))
        (.seq (ldv Y L c (Y.SC d) (Y.ST d)) (.seq (Y.callB .div (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d))
          (Y.setVM (Y.SR d) (Y.ST d))))).run s).cost :=
    ⟨rfl, by simp only [codeXT, ldv, run_seq_cost, run_seq_val]; omega⟩
  rw [hrun.1, hrun.2]
  simp only [run_seq_val, run_seq_cost]
  -- the numbers of the layout
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hW1 := H.W1
  have hWZ : 1 ≤ F.Z := H.Z1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hCBd : Y.CB = Y.b + 8 := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSLd : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have hD' : L + d + (szNE a + szNE c + 1) ≤ Y.D := hD
  -- the entry
  have hxe : xent F (.div a c) ctx = .div (a.eval F.E ctx + F.sh) (c.eval F.E ctx + F.sh) := rfl
  rw [hxe] at hok hfit ⊢
  obtain ⟨e1, e2, e3, e4⟩ := cc_div F cs (a.eval F.E ctx + F.sh) (c.eval F.E ctx + F.sh)
  rw [e4] at hfit
  rw [e1, e2, e4]
  obtain ⟨hua, huc⟩ : a.eval F.E ctx + F.sh < cs.t ∧ c.eval F.E ctx + F.sh < cs.t := (XLetsOK.cons hok).1
  have hvu := hg.vm _ hua
  have hvc := hg.vm _ huc
  obtain ⟨hfk, hft⟩ := hfit
  have hfk' : (cs.adv F [XIns.div (cs.vm (a.eval F.E ctx + F.sh)) (cs.vm (c.eval F.E ctx + F.sh))]).k +
      (cs.nv + 1 + 2) * (F.W + 1) < 2 ^ F.Z := hfk
  have hnvW : cs.nv + 1 + 2 ≤ (cs.nv + 1 + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hfit0 : Fit F cs := Fit.mono F ⟨hfk, hft⟩
    (show cs.k ≤ cs.k + (cs.wc F [XIns.div (cs.vm (a.eval F.E ctx + F.sh))
      (cs.vm (c.eval F.E ctx + F.sh))]).val.1.length by omega)
    (show cs.nv ≤ cs.nv + 1 by omega) (show cs.t ≤ cs.t + 1 by omega)
  have hea : a.Lt F.E ctx F.Z := hlt.1
  have hec : c.Lt F.E ctx F.Z := hlt.2
  -- the operands
  obtain ⟨k13, v3, c13⟩ := ldv_spec H a (r := Y.SL d) (tmp := Y.ST d) (by omega) hctx hea (by omega) hrel hg
    hfit0 hc hua (by omega) (by omega) (by omega) (by omega)
  set s3 := ((ldv Y L a (Y.SL d) (Y.ST d)).run s).val with hs3
  have rel3 : RelV Y F Zb cs s3 := RelV.of_frame hrel k13.1 (fun A _ => by rw [k13.2.1])
    (fun j hj => by rcases hj with h | h <;> subst h <;> omega) (by omega) (by omega) hga
  have hc3 : CtxAt s3 Y.CB ctx := fun i hi => by
    rw [k13.1 _ (by omega) (fun h => by rcases h with h | h <;> omega)]; exact hc i hi
  obtain ⟨k36, v6, c36⟩ := ldv_spec H c (r := Y.SC d) (tmp := Y.ST d) (by omega) hctx hec (by omega) rel3 hg
    hfit0 hc3 huc (by omega) (by omega) (by omega) (by omega)
  set s6 := ((ldv Y L c (Y.SC d) (Y.ST d)).run s3).val with hs6
  have k16 := k13.trans k36
  have rel6 : RelV Y F Zb cs s6 := RelV.of_frame hrel k16.1 (fun A _ => by rw [k16.2.1])
    (fun j hj => by rcases hj with (h | h) | (h | h) <;> subst h <;> omega) (by omega) (by omega) hga
  have l6 : s6.reg (Y.SL d) = ((cs.vm (a.eval F.E ctx + F.sh) : ℕ) : ℤ) := by
    rw [k36.1 _ (by omega) (fun h => by rcases h with h | h <;> omega), v3]
  -- the instruction
  obtain ⟨r7, g7, v7, k7, a7, w7, o7, c7⟩ := callB_specV H .div (ri := Y.SL d) (rj := Y.SC d) (rc := Y.SL d)
    (rd := Y.SR d) (c := ((cs.vm (a.eval F.E ctx + F.sh) : ℕ) : ℤ)) rel6 hg
    (Fit.mono F ⟨hfk, hft⟩ le_rfl le_rfl (show cs.t ≤ cs.t + 1 by omega)) l6 v6 l6 ⟨hvu, hvc⟩ (by omega)
    (by omega) (by simp only [Int.natAbs_natCast]; omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  set s7 := ((Y.callB .div (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d)).run s6).val with hs7
  have o7' : s7.out = s6.out ++ tp F (cs.wc F [XIns.div (cs.vm (a.eval F.E ctx + F.sh))
      (cs.vm (c.eval F.E ctx + F.sh))]).val.1 := o7
  have c7' : ((Y.callB .div (Y.SL d) (Y.SC d) (Y.SL d) (Y.SR d)).run s6).cost ≤
      (KB + 96) * ((cs.wc F [XIns.div (cs.vm (a.eval F.E ctx + F.sh))
        (cs.vm (c.eval F.E ctx + F.sh))]).val.1.length + F.W + 1) * (F.v + cB F.Z) := by
    have h0 : D12.cstWH XK.div ((cs.vm (a.eval F.E ctx + F.sh) : ℕ) : ℤ) F.Z Zb = 0 := rfl
    rw [h0, Nat.mul_zero, Nat.zero_add] at c7
    exact c7
  -- the binding
  obtain ⟨r8, k8, a8, o8, c8⟩ := setVM_specV H (r := Y.SR d) (tmp := Y.ST d) r7 v7 (by omega)
    (by rw [adv_t]; exact hft) (by omega) (by omega) (by omega)
  set s8 := ((Y.setVM (Y.SR d) (Y.ST d)).run s7).val with hs8
  refine ⟨r8, good_bind F g7 (show cs.nv < cs.nv + 1 by omega), by rw [o8, o7', k16.2.2], ?_, ?_, ?_⟩
  · refine fr_of (Ch := fun j => (j = Y.SL d ∨ j = Y.ST d ∨ j = Y.SC d) ∨
        (j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SR d ∨ j = Y.b + 5)) (by omega) (by omega)
      (fun j hj hn => ?_) (fun j hj => ?_) (fun A hA h1 h2 => ?_)
    · have n1 : j ≠ Y.SL d := fun h => hn (Or.inl (Or.inl h))
      have n2 : j ≠ Y.ST d := fun h => hn (Or.inl (Or.inr (Or.inl h)))
      have n3 : j ≠ Y.SC d := fun h => hn (Or.inl (Or.inr (Or.inr h)))
      have n4 : j ≠ Y.b := fun h => hn (Or.inr (Or.inl h))
      have n5 : j ≠ Y.b + 6 := fun h => hn (Or.inr (Or.inr (Or.inl h)))
      have n6 : j ≠ Y.SR d := fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl h))))
      have n7 : j ≠ Y.b + 5 := fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr h))))
      rw [k8 j hj n2 n7, k7 j hj n4 n5 n6,
        k16.1 j hj (fun h => by rcases h with (h | h) | (h | h); exacts [n1 h, n2 h, n3 h, n2 h])]
    · rcases hj with (h | h | h) | (h | h | h | h) <;> subst h
      · exact free_SL Y (by omega)
      · exact free_ST Y (by omega)
      · exact free_SC Y (by omega)
      · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low le_rfl (by omega)
      · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low (by omega) (by omega)
      · exact free_SR Y (by omega)
      · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low (by omega) (by omega)
    · rw [a8 A h2, a7 A (by omega) h1, k16.2.1]
  · intro x hx
    rw [a8 1 (by norm_num), w7 x hx, k16.2.1]
  · -- the cost
    have hev : (a.evalC F.E ctx).cost + (c.evalC F.E ctx).cost ≤
        ((RT.XT.div a c).evalC F.E F.sh ctx).cost := by
      simp only [RT.XT.evalC, cost_bind, cost_pure]; omega
    have hX := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.arith_one (K := KX KN KZ KB) (A := KN) (B := KB) (S := szNE a + szNE c)
      (O := (RT.XT.div a c).ob F.E bctx)
      (G := (cs.wc F [XIns.div (cs.vm (a.eval F.E ctx + F.sh)) (cs.vm (c.eval F.E ctx + F.sh))]).val.1.length)
      (n := [XIns.div (cs.vm (a.eval F.E ctx + F.sh)) (cs.vm (c.eval F.E ctx + F.sh))].length) (W := F.W)
      (V := F.v + cB F.Z) (c := cB F.Z) (c0 := 88) (by unfold KX; omega) (by unfold KX; omega)
      (Nat.le_add_left _ _) (by simp)
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hev (Nat.zero_le _))
      (Nat.zero_le _)) hX)
    have ex1 : (2 * KN * szNE a + 32) * cB F.Z = 2 * KN * szNE a * cB F.Z + 32 * cB F.Z := by ring
    have ex2 : (2 * KN * szNE c + 32) * cB F.Z = 2 * KN * szNE c * cB F.Z + 32 * cB F.Z := by ring
    have ex3 : (2 * KN * (szNE a + szNE c) + 88) * cB F.Z =
        2 * KN * szNE a * cB F.Z + 2 * KN * szNE c * cB F.Z + 88 * cB F.Z := by ring
    omega


end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

