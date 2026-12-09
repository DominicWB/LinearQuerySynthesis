import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.RECst
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.BgW
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.BgW

set_option autoImplicit false

/-!
 # Two-width form of the case XTE of the template compiler

`codeXT Y (.e x) L d`: the code of the expression (its specification, a hypothesis), then bind the next
variable to the register of its value (`setVM`). That register is compiled: it is a variable's register or
a new one (`F1bW1i.wcomp_reg_lt`), so `Good` is kept.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}


/-- The extra node of an entry pays for the binding. -/
theorem arith_e {K S O G m V c : ℕ} (hK : 24 ≤ K) (hc : c ≤ V) :
    K * (S * (O + 1) + G + m) * V + 24 * c ≤ K * ((S + 1) * (O + 1) + G + m) * V := by
  have h1 : 24 * c ≤ K * (O + 1) * V :=
    Nat.mul_le_mul (le_trans hK (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hc
  have h2 : K * ((S + 1) * (O + 1) + G + m) * V = K * (S * (O + 1) + G + m) * V + K * (O + 1) * V := by
    ring
  omega

theorem xt_eV (H : HypV Y F Zb KN KZ KB) (x : RT.RE) (hx : ∀ L d, RESpecV Y F Zb (KX KN KZ KB) x L d (codeRE Y x L d)) (L d : ℕ) :
    XTSpecV Y F Zb (KX KN KZ KB) (.e x) L d (codeXT Y (.e x) L d) := by
  intro hD ctx bctx cs s hctx hB hlt hok hg hfit hrel hc
  -- the numbers of the layout
  have hfr := H.fr
  have hb8 := H.b8
  have hW1 := H.W1
  have hWZ : 1 ≤ F.Z := H.Z1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have hD' : L + d + (szRE x + 1) ≤ Y.D := hD
  -- the entry: the expression, then the binding
  have hxe : xent F (.e x) ctx = .e (wex F x ctx) := rfl
  rw [hxe] at hok hfit ⊢
  obtain ⟨e1, e2, e3, e4⟩ := cc_e F cs (wex F x ctx)
  rw [e4] at hfit
  rw [e1, e2, e4]
  have hvars : (wex F x ctx).VarsLt cs.t := (XLetsOK.cons hok).1
  have hfitE : Fit F (cs.nextE F (wex F x ctx)) :=
    Fit.mono F hfit le_rfl le_rfl (show cs.t ≤ cs.t + 1 by omega)
  -- the expression
  obtain ⟨r1, g1, v1, o1, f1, w1, c1⟩ := hx L d (by omega) ctx bctx cs s hctx hB hlt hvars hg hfitE hrel hc
  set s1 := ((codeRE Y x L d).run s).val with hs1
  -- the register of its value is compiled
  have hres : cs.res (wex F x ctx) < (cs.nextE F (wex F x ctx)).nv := by
    obtain ⟨-, q2, q3⟩ := compEC_val cs.vm (wex F x ctx) cs.nv
    have h1 := wcomp_reg_lt (wex F x ctx) cs.nv hvars hg.vm
    have h2 := ins_length cs (wex F x ctx)
    rw [nextE_nv]
    show (compEC cs.vm (wex F x ctx) cs.nv).val.2.1 < _
    rw [q2]; omega
  have hxZ : cs.res (wex F x ctx) < 2 ^ F.Z := by
    obtain ⟨f1', -⟩ := hfitE
    have : (cs.nextE F (wex F x ctx)).nv + 2 ≤ ((cs.nextE F (wex F x ctx)).nv + 2) * (F.W + 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  -- the binding
  obtain ⟨r2, k2, a2, o2, c2⟩ := setVM_specV H (cs := cs.nextE F (wex F x ctx)) (r := Y.SR d) (tmp := Y.ST d)
    r1 v1 hxZ (by rw [nextE_t]; exact hfit.2) (by omega) (by omega) (by omega)
  set s2 := ((Y.setVM (Y.SR d) (Y.ST d)).run s1).val with hs2
  have eval : ((codeXT Y (.e x) L d).run s).val = s2 := rfl
  have ecost : ((codeXT Y (.e x) L d).run s).cost =
      ((codeRE Y x L d).run s).cost + ((Y.setVM (Y.SR d) (Y.ST d)).run s1).cost := rfl
  rw [ecost, eval]
  refine ⟨r2, good_bind F g1 hres, by rw [o2, o1], ?_, ?_, ?_⟩
  · refine Fr.trans f1 (fr_of (Ch := fun j => j = Y.ST d ∨ j = Y.b + 5) (by omega) (by omega)
      (fun j hj hn => k2 j hj (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h))) (fun j hj => ?_)
      (fun A _ _ h2 => a2 A h2))
    rcases hj with h | h <;> subst h
    · exact free_ST Y (by omega)
    · exact _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.free_low (by omega) (by omega)
  · exact Win.trans w1 (Win.of_arr (a2 1 (by norm_num))) (by rw [nextE_nv]; omega) le_rfl
  · -- the cost
    have hev : (x.evalC F.E F.sh ctx).cost ≤ ((RT.XT.e x).evalC F.E F.sh ctx).cost := by
      simp only [RT.XT.evalC, cost_bind, cost_pure]; omega
    have hX := arith_e (K := KX KN KZ KB) (S := szRE x) (O := x.ob F.E bctx)
      (G := (cs.wc F (cs.ins (wex F x ctx))).val.1.length) (m := (cs.ins (wex F x ctx)).length * (F.W + 1))
      (V := F.v + cB F.Z) (c := cB F.Z) (by unfold KX; omega) (Nat.le_add_left _ _)
    have hbg : KX KN KZ KB * szRE x * D12.reBg F.E F.Z ctx x * cB Zb ≤
        KX KN KZ KB * szXT (.e x) * D12.xtBg F.E F.Z ctx (.e x) * cB Zb :=
      _root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.HV.bg_leW (show szRE x ≤ szXT (.e x) by simp only [szXT]; omega)
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hev (Nat.zero_le _)) hbg) hX)
    omega


end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

