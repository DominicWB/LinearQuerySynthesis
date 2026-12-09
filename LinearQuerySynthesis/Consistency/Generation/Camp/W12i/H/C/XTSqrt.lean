import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.RECst
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW

set_option autoImplicit false

/-!
 # Two-width form of the case XTSqrt of the template compiler

`codeXT Y (.sqrt a) L d`: evaluate the index template `a` into `SL d` (F1a), add the variable shift, read
the variable map (the register `i` of the operand), one `sqrt` instruction through B2 (result register into
`SR d`), then bind the next variable to it (`setVM`).
-/

/-! ## Section definitions (`xt_sqrtV`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}



theorem xt_sqrtV (H : HypV Y F Zb KN KZ KB) (a : NE)  (L d : ℕ) :
    XTSpecV Y F Zb (KX KN KZ KB) (.sqrt a) L d (codeXT Y (.sqrt a) L d) := by
  intro hD ctx bctx cs s hctx hB hlt hok hg hfit hrel hc
  -- the numbers of the layout
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hW1 := H.W1
  have hWZ : 1 ≤ F.Z := H.Z1
  have hsh := H.sh
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSLd : Y.SL d = Y.b + 8 + Y.D + 4 * d + 1 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hD' : L + d + (szNE a + 1) ≤ Y.D := hD
  have hZ1 : 1 ≤ F.Z := by omega
  -- the entry
  have hxe : xent F (.sqrt a) ctx = .sqrt (a.eval F.E ctx + F.sh) := rfl
  rw [hxe] at hok hfit ⊢
  obtain ⟨e1, e2, e3, e4⟩ := cc_sqrt F cs (a.eval F.E ctx + F.sh)
  rw [e4] at hfit
  rw [e1, e2, e4]
  have hua : a.eval F.E ctx + F.sh < cs.t := (XLetsOK.cons hok).1
  have hvu := hg.vm _ hua
  obtain ⟨hfk, hft⟩ := hfit
  have hfk' : (cs.adv F [XIns.sqrt (cs.vm (a.eval F.E ctx + F.sh))]).k + (cs.nv + 1 + 2) * (F.W + 1) <
      2 ^ F.Z := hfk
  have hnvW : cs.nv + 1 + 2 ≤ (cs.nv + 1 + 2) * (F.W + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hfit0 : Fit F cs := Fit.mono F ⟨hfk, hft⟩
    (show cs.k ≤ cs.k + (cs.wc F [XIns.sqrt (cs.vm (a.eval F.E ctx + F.sh))]).val.1.length by omega)
    (show cs.nv ≤ cs.nv + 1 by omega) (show cs.t ≤ cs.t + 1 by omega)
  have he : a.Lt F.E ctx F.Z := hlt
  have hav := NE.lt_root he
  -- the index template into `SL d`
  obtain ⟨k1, v1, c1⟩ := callN_specV H a (r := Y.SL d) (L := L) (by omega) hctx he (by omega) hrel.env hc
    (by omega)
  set s1 := ((Y.callN L a (Y.SL d)).run s).val with hs1
  have r17 : s1.reg (Y.b + 7) = F.sh := by
    rw [k1.1 _ (by omega) (show Y.b + 7 ≠ Y.SL d by omega)]; exact hrel.rsh
  -- the shift
  set s2 := ((opr .add (Y.SL d) (Y.SL d) (Y.b + 7)).run s1).val with hs2
  have e2' : s2 = s1.setReg (Y.SL d) (s1.reg (Y.SL d) + s1.reg (Y.b + 7)) := rfl
  have v2 : s2.reg (Y.SL d) = ((a.eval F.E ctx + F.sh : ℕ) : ℤ) := by
    rw [e2', sR_self, v1, r17, Nat.cast_add]
  have k2 : KeepR Y (fun j => j = Y.SL d ∨ j = Y.SL d) s s2 :=
    k1.trans (by rw [e2']; exact keepR_setReg _ _ _)
  have rel2 : RelV Y F Zb cs s2 := RelV.of_frame hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> subst h <;> omega) (by omega) (by omega) hga
  have c2 := opr_cost_le (Z := F.Z) (s := s1) (o := .add) (d := Y.SL d) (x := Y.SL d) (y := Y.b + 7) hZ1
    (by omega) (by omega) (by omega) (by rw [v1]; simp only [Int.natAbs_natCast]; omega)
    (by rw [r17]; simp only [Int.natAbs_natCast]; omega)
    (by rw [v1, r17]; show ((a.eval F.E ctx : ℤ) + (F.sh : ℤ)).natAbs < _; omega)
  -- the variable map: the register of the operand into `SL d`
  obtain ⟨k3, v3, c3⟩ := rdVM_specV (rd := Y.SL d) (tmp := Y.ST d) rel2 hg hfit0 v2 hua hZ1 (by omega)
    (by omega) (by omega) (by omega)
  set s3 := ((Lay.rdVM (Y.SL d) (Y.SL d) (Y.ST d)).run s2).val with hs3
  have k13 := k2.trans k3
  have rel3 : RelV Y F Zb cs s3 := RelV.of_frame hrel k13.1 (fun A _ => by rw [k13.2.1])
    (fun j hj => by rcases hj with (h | h) | (h | h) <;> subst h <;> omega) (by omega) (by omega) hga
  -- the instruction
  obtain ⟨r4, g4, v4, k4, a4, w4, o4, c4⟩ := callB_specV H .sqrt (ri := Y.SL d) (rj := Y.SL d) (rc := Y.SL d)
    (rd := Y.SR d) (c := ((cs.vm (a.eval F.E ctx + F.sh) : ℕ) : ℤ)) rel3 hg
    (Fit.mono F ⟨hfk, hft⟩ le_rfl le_rfl (show cs.t ≤ cs.t + 1 by omega)) v3 v3 v3 hvu (by omega) (by omega)
    (by simp only [Int.natAbs_natCast]; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  set s4 := ((Y.callB .sqrt (Y.SL d) (Y.SL d) (Y.SL d) (Y.SR d)).run s3).val with hs4
  have o4' : s4.out = s3.out ++ tp F (cs.wc F [XIns.sqrt (cs.vm (a.eval F.E ctx + F.sh))]).val.1 := o4
  have c4' : ((Y.callB .sqrt (Y.SL d) (Y.SL d) (Y.SL d) (Y.SR d)).run s3).cost ≤
      (KB + 96) * ((cs.wc F [XIns.sqrt (cs.vm (a.eval F.E ctx + F.sh))]).val.1.length + F.W + 1) *
        (F.v + cB F.Z) := by
    have h0 : D12.cstWH XK.sqrt ((cs.vm (a.eval F.E ctx + F.sh) : ℕ) : ℤ) F.Z Zb = 0 := rfl
    rw [h0, Nat.mul_zero, Nat.zero_add] at c4
    exact c4
  -- the binding
  obtain ⟨r5, k5, a5, o5, c5⟩ := setVM_specV H (r := Y.SR d) (tmp := Y.ST d) r4 v4 (by omega)
    (by rw [adv_t]; exact hft) (by omega) (by omega) (by omega)
  set s5 := ((Y.setVM (Y.SR d) (Y.ST d)).run s4).val with hs5
  have eval : ((codeXT Y (.sqrt a) L d).run s).val = s5 := rfl
  have ecost : ((codeXT Y (.sqrt a) L d).run s).cost = ((Y.callN L a (Y.SL d)).run s).cost +
      (((opr .add (Y.SL d) (Y.SL d) (Y.b + 7)).run s1).cost +
      (((Lay.rdVM (Y.SL d) (Y.SL d) (Y.ST d)).run s2).cost +
      (((Y.callB .sqrt (Y.SL d) (Y.SL d) (Y.SL d) (Y.SR d)).run s3).cost +
      ((Y.setVM (Y.SR d) (Y.ST d)).run s4).cost))) := rfl
  rw [ecost, eval]
  refine ⟨r5, good_bind F g4 (show cs.nv < cs.nv + 1 by omega), by rw [o5, o4', k13.2.2], ?_, ?_, ?_⟩
  · refine fr_of (Ch := fun j => (j = Y.SL d ∨ j = Y.ST d) ∨
        (j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SR d ∨ j = Y.b + 5)) (by omega) (by omega)
      (fun j hj hn => ?_) (fun j hj => ?_) (fun A hA h1 h2 => ?_)
    · rw [k5 j hj (fun h => hn (Or.inl (Or.inr h))) (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inr h))))),
        k4 j hj (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr (Or.inl h))))
          (fun h => hn (Or.inr (Or.inr (Or.inr (Or.inl h))))),
        k13.1 j hj (fun h => hn (by
          rcases h with (h | h) | (h | h)
          exacts [Or.inl (Or.inl h), Or.inl (Or.inl h), Or.inl (Or.inl h), Or.inl (Or.inr h)]))]
    · rcases hj with (h | h) | (h | h | h | h) <;> subst h
      · exact free_SL Y (by omega)
      · exact free_ST Y (by omega)
      · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low le_rfl (by omega)
      · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low (by omega) (by omega)
      · exact free_SR Y (by omega)
      · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low (by omega) (by omega)
    · rw [a5 A h2, a4 A (by omega) h1, k13.2.1]
  · intro x hx
    rw [a5 1 (by norm_num), w4 x hx, k13.2.1]
  · -- the cost
    have hev : (a.evalC F.E ctx).cost ≤ ((RT.XT.sqrt a).evalC F.E F.sh ctx).cost := by
      simp only [RT.XT.evalC, cost_bind, cost_pure]; omega
    have hX := _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.arith_one (K := KX KN KZ KB) (A := KN) (B := KB) (S := szNE a)
      (O := (RT.XT.sqrt a).ob F.E bctx)
      (G := (cs.wc F [XIns.sqrt (cs.vm (a.eval F.E ctx + F.sh))]).val.1.length)
      (n := [XIns.sqrt (cs.vm (a.eval F.E ctx + F.sh))].length) (W := F.W) (V := F.v + cB F.Z) (c := cB F.Z)
      (c0 := 56) (by unfold KX; omega) (by unfold KX; omega) (Nat.le_add_left _ _) (by simp)
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hev (Nat.zero_le _))
      (Nat.zero_le _)) hX)
    have ex1 : (2 * KN * szNE a + 8) * cB F.Z = 2 * KN * szNE a * cB F.Z + 8 * cB F.Z := by ring
    have ex2 : (2 * KN * szNE a + 56) * cB F.Z = 2 * KN * szNE a * cB F.Z + 56 * cB F.Z := by ring
    omega


end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

