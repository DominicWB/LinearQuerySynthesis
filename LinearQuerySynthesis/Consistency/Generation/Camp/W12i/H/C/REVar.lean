import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.H.ToolV

set_option autoImplicit false

/-!
 # Case REVar of the template compiler

`codeRE Y (.var a) L d`: evaluate the index template `a` into `ST d` (F1a), add the variable shift
(register `b + 7`), read the variable map (array `2`) into `SR d`. No instruction is compiled: the compile
state is unchanged and the register of the value is `vm (a + sh)`.
-/

/-! ## Section definitions (`re_varV`) -/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

namespace HV

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

theorem re_varV (H : HypV Y F Zb KN KZ KB) (a : NE)  (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.var a) L d (codeRE Y (.var a) L d) := by
  intro hD ctx bctx cs s hctx hB hlt hvars hg hfit hrel hc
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
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hD' : L + d + (szNE a + 1) ≤ Y.D := hD
  have hZ1 : 1 ≤ F.Z := by omega
  -- the word expression: one variable, no instruction
  have hw : wex F (.var a) ctx = .var (a.eval F.E ctx + F.sh) := rfl
  have hi : cs.ins (.var (a.eval F.E ctx + F.sh)) = [] := rfl
  have hres : cs.res (.var (a.eval F.E ctx + F.sh)) = cs.vm (a.eval F.E ctx + F.sh) := rfl
  have hut : a.eval F.E ctx + F.sh < cs.t := by rw [hw] at hvars; exact hvars
  rw [hw, nextE_var] at hfit
  rw [hw, nextE_var, hi, hres]
  have he : a.Lt F.E ctx F.Z := hlt
  have hav := NE.lt_root he
  -- the index template into `ST d`
  obtain ⟨k1, v1, c1⟩ := callN_specV H a (r := Y.ST d) (L := L) (by omega) hctx he (by omega) hrel.env hc
    (by omega)
  set s1 := ((Y.callN L a (Y.ST d)).run s).val with hs1
  have r17 : s1.reg (Y.b + 7) = F.sh := by
    rw [k1.1 _ (by omega) (show Y.b + 7 ≠ Y.ST d by omega)]; exact hrel.rsh
  -- the shift
  set s2 := ((opr .add (Y.ST d) (Y.ST d) (Y.b + 7)).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.ST d) (s1.reg (Y.ST d) + s1.reg (Y.b + 7)) := rfl
  have v2 : s2.reg (Y.ST d) = ((a.eval F.E ctx + F.sh : ℕ) : ℤ) := by
    rw [e2, sR_self, v1, r17, Nat.cast_add]
  have k2 : KeepR Y (fun j => j = Y.ST d ∨ j = Y.ST d) s s2 :=
    k1.trans (by rw [e2]; exact keepR_setReg _ _ _)
  have rel2 : RelV Y F Zb cs s2 := RelV.of_frame hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> subst h <;> omega) (by omega) (by omega) hga
  have c2 := opr_cost_le (Z := F.Z) (s := s1) (o := .add) (d := Y.ST d) (x := Y.ST d) (y := Y.b + 7) hZ1
    (by omega) (by omega) (by omega) (by rw [v1]; simp only [Int.natAbs_natCast]; omega)
    (by rw [r17]; simp only [Int.natAbs_natCast]; omega)
    (by rw [v1, r17]; show ((a.eval F.E ctx : ℤ) + (F.sh : ℤ)).natAbs < _; omega)
  -- the variable map
  obtain ⟨k3, v3, c3⟩ := rdVM_specV (rd := Y.SR d) (tmp := Y.SC d) rel2 hg hfit v2 hut hZ1 (by omega)
    (by omega) (by omega) (by omega)
  set s3 := ((Lay.rdVM (Y.SR d) (Y.ST d) (Y.SC d)).run s2).val with hs3
  have k13 := k2.trans k3
  have eval : ((codeRE Y (.var a) L d).run s).val = s3 := rfl
  have ecost : ((codeRE Y (.var a) L d).run s).cost = ((Y.callN L a (Y.ST d)).run s).cost +
      (((opr .add (Y.ST d) (Y.ST d) (Y.b + 7)).run s1).cost +
        ((Lay.rdVM (Y.SR d) (Y.ST d) (Y.SC d)).run s2).cost) := rfl
  rw [ecost, eval]
  have hCh : ∀ j, ((j = Y.ST d ∨ j = Y.ST d) ∨ (j = Y.SR d ∨ j = Y.SC d)) → Free Y L d j := by
    intro j hj
    rcases hj with (h | h) | (h | h) <;> subst h
    · exact free_ST Y (by omega)
    · exact free_ST Y (by omega)
    · exact free_SR Y (by omega)
    · exact free_SC Y (by omega)
  refine ⟨RelV.of_frame hrel k13.1 (fun A _ => by rw [k13.2.1]) (fun j hj => ?_) (by omega) (by omega) hga,
    hg, v3, ?_, fr_of_keepR (by omega) (by omega) k13 hCh, Win.of_arr (by rw [k13.2.1]), ?_⟩
  · rcases hj with (h | h) | (h | h) <;> subst h <;> omega
  · rw [k13.2.2]
    show s.out = s.out ++ tp F []
    rw [tp_nil, List.append_nil]
  · -- the cost
    have hev : (a.evalC F.E ctx).cost ≤ ((RT.RE.var a).evalC F.E F.sh ctx).cost := by
      simp only [RT.RE.evalC, cost_bind, cost_pure]; omega
    have hX : (2 * KN * szNE a + 32) * cB F.Z ≤ KX KN KZ KB * (szRE (RT.RE.var a) *
        ((RT.RE.var a).ob F.E bctx + 1) + (cs.wc F []).val.1.length + ([] : List XIns).length * (F.W + 1)) *
        (F.v + cB F.Z) := by
      have e0 : (cs.wc F []).val.1.length + ([] : List XIns).length * (F.W + 1) = 0 := by
        rw [show (cs.wc F []).val.1.length = 0 from rfl, List.length_nil, Nat.zero_mul]
      rw [Nat.add_assoc _ (cs.wc F []).val.1.length, e0, add_zero]
      have h1 : 2 * KN * szNE a + 32 ≤ KX KN KZ KB * szRE (RT.RE.var a) := by
        show _ ≤ KX KN KZ KB * (szNE a + 1)
        have hk : 2 * KN ≤ KX KN KZ KB := by unfold KX; omega
        have := Nat.mul_le_mul_right (szNE a) hk
        have h32 : 32 ≤ KX KN KZ KB := by unfold KX; omega
        rw [Nat.mul_succ]; omega
      calc (2 * KN * szNE a + 32) * cB F.Z ≤ (KX KN KZ KB * szRE (RT.RE.var a)) * cB F.Z :=
            Nat.mul_le_mul_right _ h1
        _ ≤ KX KN KZ KB * (szRE (RT.RE.var a) * ((RT.RE.var a).ob F.E bctx + 1)) * (F.v + cB F.Z) :=
            Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
              (Nat.le_add_left _ _)
    refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add hev (Nat.zero_le _)) hX)
    have ex1 : (2 * KN * szNE a + 8) * cB F.Z = 2 * KN * szNE a * cB F.Z + 8 * cB F.Z := by ring
    have ex2 : (2 * KN * szNE a + 32) * cB F.Z = 2 * KN * szNE a * cB F.Z + 32 * cB F.Z := by ring
    omega


end HV

end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

