import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.ToolV

set_option autoImplicit false

/-!
 # Case RECst of the template compiler

`codeRE Y (.cst z) L d`: evaluate the integer template `z` into `SC d` (F1a), zero `ST d` (B2 needs natural
operands `i`, `j`), then one `cst` instruction through B2; the register of its row lands in `SR d`.
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen SLC Refined Refined.XC RandomSubcubic

namespace F1bW1l

open F1bW1i

namespace TwoW

variable {Y : Lay} {F : Fx} {Zb KN KZ KB : ℕ}

/-- A register among `b, …, b + 7` may be overwritten by any node. -/
theorem free_low {L d r : ℕ} (h1 : Y.b ≤ r) (h2 : r < Y.b + 8) : Free Y L d r :=
  ⟨h1, fun j _ => by simp only [Lay.CB]; omega, fun j _ => by simp only [Lay.SB]; omega⟩

/-- The traffic of one evaluation and one instruction fits the node's traffic. -/
theorem arith_one {K A B S O G n W V c c0 : ℕ} (hA : 2 * A + c0 ≤ K) (hB : B + 96 ≤ K)
    (hc : c ≤ V) (hn : 1 ≤ n) :
    (2 * A * S + c0) * c + (B + 96) * (G + W + 1) * V ≤ K * ((S + 1) * (O + 1) + G + n * (W + 1)) * V := by
  have h1 : 2 * A * S ≤ K * S := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * A * S + c0 ≤ K * (S + 1) := by rw [Nat.mul_succ]; omega
  have h3 : (2 * A * S + c0) * c ≤ K * ((S + 1) * (O + 1)) * V :=
    Nat.mul_le_mul (le_trans h2 (Nat.mul_le_mul le_rfl (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))) hc
  have h4 : W + 1 ≤ n * (W + 1) := Nat.le_mul_of_pos_left _ hn
  have h5 : (B + 96) * (G + W + 1) * V ≤ K * (G + n * (W + 1)) * V :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hB (by omega))
  calc (2 * A * S + c0) * c + (B + 96) * (G + W + 1) * V
      ≤ K * ((S + 1) * (O + 1)) * V + K * (G + n * (W + 1)) * V := Nat.add_le_add h3 h5
    _ = K * ((S + 1) * (O + 1) + G + n * (W + 1)) * V := by ring

theorem re_cstV (H : HypV Y F Zb KN KZ KB) (z : ZE)  (L d : ℕ) :
    RESpecV Y F Zb (KX KN KZ KB) (.cst z) L d (codeRE Y (.cst z) L d) := by
  intro hD ctx bctx cs s hctx hB hlt hvars hg hfit hrel hc
  -- the numbers of the layout
  have hfr := H.fr
  have hb8 := H.b8
  have hga := H.ga
  have hg3 := H.g3
  have hW1 := H.W1
  have hWZ : 1 ≤ F.Z := H.Z1
  have hBBd : Y.BB = Y.b + 8 + 5 * Y.D := rfl
  have hAAd : Y.AA = Y.a + Y.D := rfl
  have hSRd : Y.SR d = Y.b + 8 + Y.D + 4 * d := rfl
  have hSCd : Y.SC d = Y.b + 8 + Y.D + 4 * d + 2 := rfl
  have hSTd : Y.ST d = Y.b + 8 + Y.D + 4 * d + 3 := rfl
  have h2Z : 2 ^ (F.Z + 1) = 2 * 2 ^ F.Z := by rw [pow_succ]; ring
  have hD' : L + d + (szZE z + 1) ≤ Y.D := hD
  -- the word expression: one constant, one instruction
  have hw : wex F (.cst z) ctx = .cst (z.eval F.E ctx) := rfl
  have hn : cs.nextE F (.cst (z.eval F.E ctx)) = cs.adv F [XK.cst.ins 0 0 (z.eval F.E ctx)] := rfl
  have hi : cs.ins (.cst (z.eval F.E ctx)) = [XK.cst.ins 0 0 (z.eval F.E ctx)] := rfl
  have hres : cs.res (.cst (z.eval F.E ctx)) = cs.nv := rfl
  rw [hw, hn] at hfit
  rw [hw, hn, hi, hres]
  -- the width of the constant: the index width if its template is below `2^Zs`, else the wide width `Zb`
  obtain ⟨Zc, hZc, he, hcase⟩ : ∃ Zc, F.Z ≤ Zc ∧ z.Lt F.E ctx Zc ∧
      ((z.Lt F.E ctx F.Z ∧ Zc = F.Z) ∨ (¬ z.Lt F.E ctx F.Z ∧ Zc = Zb)) := by
    by_cases hz : z.Lt F.E ctx F.Z
    · exact ⟨F.Z, le_rfl, hz, Or.inl ⟨hz, rfl⟩⟩
    · exact ⟨Zb, H.Zb, hlt, Or.inr ⟨hz, rfl⟩⟩
  have hzv := ZE.lt_root he
  -- the constant into `SC d`
  obtain ⟨k1, v1, c1⟩ := callZ_specW H hZc z (r := Y.SC d) (L := L) (by omega) hctx he (by omega) hrel.env hc
    (by omega)
  set s1 := ((Y.callZ L z (Y.SC d)).run s).val with hs1
  -- `ST d := 0`
  set s2 := ((mvi (Y.ST d) 0).run s1).val with hs2
  have e2 : s2 = s1.setReg (Y.ST d) 0 := rfl
  have k2 : KeepR Y (fun j => j = Y.SC d ∨ j = Y.ST d) s s2 :=
    k1.trans (by rw [e2]; exact keepR_setReg _ _ _)
  have rel2 : RelV Y F cs s2 := RelV.of_frame hrel k2.1 (fun A _ => by rw [k2.2.1])
    (fun j hj => by rcases hj with h | h <;> subst h <;> omega) (by omega) (by omega) hga
  have c2 := mvi_cost_le (Z := F.Z) (s := s1) (d := Y.ST d) (k := 0) (by omega) (by simp)
  have hri : s2.reg (Y.ST d) = ((0 : ℕ) : ℤ) := by rw [e2, sR_self]; rfl
  have hrc : s2.reg (Y.SC d) = z.eval F.E ctx := by rw [e2, sR_ne _ _ (by omega), v1]
  -- the instruction
  obtain ⟨r3, g3, v3, k3, a3, w3, o3, c3⟩ := callB_specW H .cst (ri := Y.ST d) (rj := Y.ST d) (rc := Y.SC d)
    (rd := Y.SR d) hZc rel2 hg hfit hri hri hrc trivial (by positivity) (by positivity) hzv (by omega) (by omega)
    (by omega) (by omega) (by omega)
  set s3 := ((Y.callB .cst (Y.ST d) (Y.ST d) (Y.SC d) (Y.SR d)).run s2).val with hs3
  have eval : ((codeRE Y (.cst z) L d).run s).val = s3 := rfl
  have ecost : ((codeRE Y (.cst z) L d).run s).cost = ((Y.callZ L z (Y.SC d)).run s).cost +
      (((mvi (Y.ST d) 0).run s1).cost + ((Y.callB .cst (Y.ST d) (Y.ST d) (Y.SC d) (Y.SR d)).run s2).cost) := rfl
  rw [ecost, eval]
  refine ⟨r3, g3, v3, ?_, ?_, ?_, ?_⟩
  · rw [o3, k2.2.2]
  · refine fr_of (Ch := fun j => (j = Y.SC d ∨ j = Y.ST d) ∨ (j = Y.b ∨ j = Y.b + 6 ∨ j = Y.SR d))
      (by omega) (by omega) (fun j hj hn => ?_) (fun j hj => ?_) (fun A hA h1 _ => ?_)
    · rw [k3 j hj (fun h => hn (Or.inr (Or.inl h))) (fun h => hn (Or.inr (Or.inr (Or.inl h))))
        (fun h => hn (Or.inr (Or.inr (Or.inr h)))), k2.1 j hj (fun h => hn (Or.inl h))]
    · rcases hj with (h | h) | (h | h | h) <;> subst h
      · exact free_SC Y (by omega)
      · exact free_ST Y (by omega)
      · exact free_low le_rfl (by omega)
      · exact free_low (by omega) (by omega)
      · exact free_SR Y (by omega)
    · rw [a3 A (by omega) h1, k2.2.1]
  · intro x hx
    rw [w3 x hx, k2.2.1]
  · -- the cost
    have hev : (z.evalC F.E ctx).cost ≤ ((RT.RE.cst z).evalC F.E F.sh ctx).cost := by
      simp only [RT.RE.evalC, cost_bind, cost_pure]; omega
    have hcw := cstW_le (κ := .cst) hzv
    have h24 : (KB + 24) * ((cs.wc F [XK.cst.ins 0 0 (z.eval F.E ctx)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z) ≤ (KB + 96) * ((cs.wc F [XK.cst.ins 0 0 (z.eval F.E ctx)]).val.1.length + F.W + 1) *
        (F.v + cB F.Z) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    have hKc : KB * D12.cstW .cst (z.eval F.E ctx) ≤ KB * cB Zc := Nat.mul_le_mul_left _ hcw
    rcases hcase with ⟨hz, hZe⟩ | ⟨hz, hZe⟩
    · -- a narrow constant: every charge at the index width, no wide constant
      rw [hZe] at c1 c3 hKc
      have hX := arith_one (K := KX KN KZ KB) (A := KZ) (B := KB) (S := szZE z) (O := (RT.RE.cst z).ob F.E bctx)
        (G := (cs.wc F [XK.cst.ins 0 0 (z.eval F.E ctx)]).val.1.length)
        (n := [XK.cst.ins 0 0 (z.eval F.E ctx)].length) (W := F.W) (V := F.v + cB F.Z) (c := cB F.Z)
        (c0 := 88 + KB) (by unfold KX; omega) (by unfold KX; omega) (Nat.le_add_left _ _) (by simp)
      refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add hev (Nat.zero_le _)) hX)
      have ex1 : (2 * KZ * szZE z + 8) * cB F.Z = 2 * KZ * szZE z * cB F.Z + 8 * cB F.Z := by ring
      have ex2 : (2 * KZ * szZE z + (88 + KB)) * cB F.Z =
          2 * KZ * szZE z * cB F.Z + 88 * cB F.Z + KB * cB F.Z := by ring
      omega
    · -- a wide constant: its template evaluation, its copy and its bits at the wide width, one wide count
      rw [hZe] at c1 c3 hKc
      have hbg : D12.reBg F.E F.Z ctx (RT.RE.cst z) = 1 := by simp [D12.reBg, hz]
      have hsz : szRE (RT.RE.cst z) = szZE z + 1 := rfl
      have hX := arith_one (K := KX KN KZ KB) (A := KZ) (B := KB) (S := szZE z) (O := (RT.RE.cst z).ob F.E bctx)
        (G := (cs.wc F [XK.cst.ins 0 0 (z.eval F.E ctx)]).val.1.length)
        (n := [XK.cst.ins 0 0 (z.eval F.E ctx)].length) (W := F.W) (V := F.v + cB F.Z) (c := cB F.Z)
        (c0 := 8) (by unfold KX; omega) (by unfold KX; omega) (Nat.le_add_left _ _) (by simp)
      have hb1 : 2 * KZ * szZE z + 80 + KB ≤ KX KN KZ KB * (szZE z + 1) := by
        have : 2 * KZ * szZE z ≤ KX KN KZ KB * szZE z := Nat.mul_le_mul_right _ (by unfold KX; omega)
        rw [Nat.mul_succ]; unfold KX at this ⊢; omega
      have hb2 : (2 * KZ * szZE z + 80 + KB) * cB Zb ≤ KX KN KZ KB * (szZE z + 1) * 1 * cB Zb := by
        rw [Nat.mul_one]; exact Nat.mul_le_mul_right _ hb1
      rw [hbg, hsz]
      refine le_trans ?_ (Nat.add_le_add (Nat.add_le_add hev hb2) hX)
      have ex1 : (2 * KZ * szZE z + 8) * cB Zb = 2 * KZ * szZE z * cB Zb + 8 * cB Zb := by ring
      have ex2 : (2 * KZ * szZE z + 80 + KB) * cB Zb =
          2 * KZ * szZE z * cB Zb + 80 * cB Zb + KB * cB Zb := by ring
      have ex3 : (2 * KZ * szZE z + 8) * cB F.Z = 2 * KZ * szZE z * cB F.Z + 8 * cB F.Z := by ring
      omega


end TwoW

end F1bW1l

end IBC

end LinearQuerySynthesis

