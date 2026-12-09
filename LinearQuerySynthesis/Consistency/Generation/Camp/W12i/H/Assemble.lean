import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.RE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XTE
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XTDiv
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XTSqrt
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XTIte
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XPBase
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XPOfFn
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XPLoop
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.C.XPLet

set_option autoImplicit false

/-! # The two-width template compiler, assembled -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- **Every entry node meets its specification.** -/
theorem xt_specV (H : HypV Y F Zb KN KZ KB) :
    ∀ (x : RT.XT) (L d : ℕ), XTSpecV Y F Zb (KX KN KZ KB) x L d (codeXT Y x L d)
  | .e x, L, d => xt_eV H x (re_specV H x) L d
  | .div a c, L, d => xt_divV H a c L d
  | .sqrt a, L, d => xt_sqrtV H a L d
  | .ite c x y a b, L, d => xt_iteV H c x y a b (xt_specV H a) (xt_specV H b) L d

/-- **Every program node meets its specification.** -/
theorem xp_specV (H : HypV Y F Zb KN KZ KB) :
    ∀ (q : RT.XP) (L d : ℕ), XPSpecV Y F Zb (KX KN KZ KB) q L d (codeXP Y q L d)
  | .nil, L, d => xp_nilV H L d
  | .one t, L, d => xp_oneV H t (xt_specV H t) L d
  | .app p q, L, d => xp_appV H p q (xp_specV H p) (xp_specV H q) L d
  | .ofFn m t, L, d => xp_ofFnV H m t (xt_specV H t) L d
  | .loop m q, L, d => xp_loopV H m q (xp_specV H q) L d
  | .letN a q, L, d => xp_letNV H a q (xp_specV H q) L d

/-!  ## The entry: the hinted `F1bVH` -/

/-- The share of the one extra instruction slot `+ 1` in the traffic pays for the set-up `b + 4 := 0`. -/
theorem le_succ_shareV {K A G I W P B c1 c2 m X : ℕ} (hm : m ≤ K * (W + 1) * P)
    (h : X ≤ c1 + c2 + B + K * (A + G + I * (W + 1)) * P) :
    m + X ≤ c1 + c2 + (K * (A + G + (I + 1) * (W + 1)) * P + B) := by
  have : K * (A + G + (I + 1) * (W + 1)) * P = K * (A + G + I * (W + 1)) * P + K * (W + 1) * P := by ring
  omega

/--
 **F1b at two widths with the size hints**, from the F1a in the forms and
the hinted instruction layer `B2VH`. Same program and constant as the unhinted `f1bV_of`: `b + 4:= 0`, then
`codeXP` at context length `0`, depth `0`, scratch depth `szXP q`; `K = KX KN KZ KB`. The hint registers
`4 = Zs`, `5 = Zb` of the precondition lie below the base `b ≥ 64`; every node keeps them (`RelV.h4`, `h5`).
-/
theorem f1bVH_of {PN : ℕ → ℕ → ℕ → NE → ℕ → ℕ → ℕ → Prog} {PZ : ℕ → ℕ → ℕ → ZE → ℕ → ℕ → ℕ → Prog}
    {PB : XK → ℕ → ℕ → Prog} (hN : F1aNE PN KN) (hZ : F1aZE PZ KZ) (hB : D12.B2VH PB KB) : D12.F1bVH := by
  refine ⟨fun g T q b a => .seq (mvi (b + 4) 0) (codeXP ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ q 0 0),
    KX KN KZ KB, ?_⟩
  intro g T q b a hb hga hg3 Zs Zb v sh W z0 z1 k t nv E R vm hW1 hZb hfr hsh hLt hTab hok hvm htq hz0 hz1 hrows
    hfit e kr B tab s hs
  obtain ⟨h1, hq4, hq5, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hs
  have H : HypV ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ ⟨Zs, v, kr, B, tab, e, E, W, z0, z1, sh⟩ Zb KN KZ KB :=
    ⟨hN, hZ, hB, hW1, hZb, by show b + 8 + 5 * szXP q + (a + szXP q) < 2 ^ Zs; omega, hsh, hTab, hga, hg3,
      by show 8 ≤ b; omega⟩
  have hst : (D12.stepV E sh q W z0 z1 k R vm t nv).val =
      (CS.cc ⟨Zs, v, kr, B, tab, e, E, W, z0, z1, sh⟩ ⟨k, R, vm, t, nv⟩ ((q.eval E []).map (XE.shift sh))).val := by
    rw [D12.stepV_val, stepC_eq_compC, val_bind, RT.XP.evalC_val]; rfl
  have hstc : (D12.stepV E sh q W z0 z1 k R vm t nv).cost = (q.evalC E sh []).cost +
      (lcC ⟨k, R, vm, t, nv⟩ ((q.eval E []).map (XE.shift sh))).cost := by
    rw [D12.stepV_cost, RT.XP.evalC_val]; rfl
  -- the set-up `b + 4 := 0`
  have h2Z : 2 ^ (Zs + 1) = 2 * 2 ^ Zs := by rw [pow_succ]; ring
  have hm : ((mvi (b + 4) 0).run s).cost ≤ KX KN KZ KB * (W + 1) * (v + cB Zs) := by
    have c0 := mvi_cost_le (Z := Zs) (s := s) (d := b + 4) (k := 0) (by omega) (by simp)
    have h8 : 8 ≤ KX KN KZ KB * (W + 1) :=
      le_trans (show 8 ≤ KX KN KZ KB by unfold KX; omega) (Nat.le_mul_of_pos_right _ (by omega))
    calc ((mvi (b + 4) 0).run s).cost ≤ 8 * cB Zs := c0
      _ ≤ KX KN KZ KB * (W + 1) * (v + cB Zs) := Nat.mul_le_mul h8 (Nat.le_add_left _ _)
  have r1 : RelV ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ ⟨Zs, v, kr, B, tab, e, E, W, z0, z1, sh⟩ Zb ⟨k, R, vm, t, nv⟩
      (s.setReg (b + 4) 0) :=
    ⟨_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame h1 (fun j hj => sR_ne s 0 (by omega)) rfl, h2,
      by show (s.setReg (b + 4) 0).reg b = (k : ℤ); rw [sR_ne s 0 (by omega)]; exact h3,
      by show (s.setReg (b + 4) 0).reg (b + 1) = (W : ℤ); rw [sR_ne s 0 (by omega)]; exact h4,
      by show (s.setReg (b + 4) 0).reg (b + 2) = (z0 : ℤ); rw [sR_ne s 0 (by omega)]; exact h5,
      by show (s.setReg (b + 4) 0).reg (b + 3) = (z1 : ℤ); rw [sR_ne s 0 (by omega)]; exact h6,
      sR_self s _ _,
      by show (s.setReg (b + 4) 0).reg (b + 5) = (t : ℤ); rw [sR_ne s 0 (by omega)]; exact h7,
      by show (s.setReg (b + 4) 0).reg (b + 6) = (nv : ℤ); rw [sR_ne s 0 (by omega)]; exact h8,
      by show (s.setReg (b + 4) 0).reg (b + 7) = (sh : ℤ); rw [sR_ne s 0 (by omega)]; exact h9,
      h10, h11,
      by show (s.setReg (b + 4) 0).reg 4 = (Zs : ℤ); rw [sR_ne s 0 (by omega)]; exact hq4,
      by show (s.setReg (b + 4) 0).reg 5 = (Zb : ℤ); rw [sR_ne s 0 (by omega)]; exact hq5⟩
  -- the template code
  obtain ⟨o1, -, o3, o4, o5, o6⟩ := xp_specV H q 0 0 (by show 0 + 0 + szXP q ≤ szXP q; omega) [] []
    ⟨k, R, vm, t, nv⟩ (s.setReg (b + 4) 0) rfl ⟨rfl, fun _ => le_rfl⟩ hLt hok ⟨hvm, hrows, hz0, hz1⟩
    (by rw [hst] at hfit; simp only [Fit, CS.next, ent, List.length_map]; exact ⟨by omega, by omega⟩)
    r1 (fun i hi => absurd hi (Nat.not_lt_zero i))
  have ev : ((Prog.seq (mvi (b + 4) 0) (codeXP ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ q 0 0)).run s).val =
      ((codeXP ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ q 0 0).run (s.setReg (b + 4) 0)).val := rfl
  have ec : ((Prog.seq (mvi (b + 4) 0) (codeXP ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ q 0 0)).run s).cost =
      ((mvi (b + 4) 0).run s).cost + ((codeXP ⟨g, T, b, a, szXP q, PN, PZ, PB⟩ q 0 0).run (s.setReg (b + 4) 0)).cost :=
    rfl
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [hst, ev]
    refine ⟨o3, ?_, ?_, ?_, o1.rows, o1.vm, fun j hj => (o4.1 j hj).trans (sR_ne s 0 (by omega)),
      fun A hA hA1 hA2 => (o4.2.2.2 A (by show A < a + 0; omega) hA1 hA2).trans rfl,
      fun x hx => (o5 x hx).trans rfl, o1.rW, o1.rz0, o1.rz1, o1.rsh⟩
    · have r := o1.rk; simp only [CS.next] at r; exact_mod_cast r
    · have r := o1.rt; simp only [CS.next, ent, List.length_map] at r; exact_mod_cast r
    · have r := o1.rnv; simp only [CS.next] at r; exact_mod_cast r
  · dsimp only
    rw [ec, hstc, hst]
    exact le_succ_shareV hm o6

end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

