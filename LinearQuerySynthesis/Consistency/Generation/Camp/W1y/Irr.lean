import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith5

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `irrTestP F fs Bg c B`: `c:= [irrTest Fv]` by trial division over the `Bg = 2^{(size Fv - 1)/2 + 1}`
  candidates, scratch `c + 1 … c + 19`; `irrTestP_spec`.
* `findIrrP d c B`: `c:= findIrr dv` (`dv` in register `d`), scratch `c + 1 … c + 27`; `findIrrP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-- The trial-division test of one candidate divisor. -/
def tdiv (Fv g : ℕ) : Bool := decide (g < 2) || decide (pmod Fv g ≠ 0)

theorem irrTest_eq (Fv : ℕ) : irrTest Fv = (List.range (2 ^ ((Fv.size - 1) / 2 + 1))).all (tdiv Fv) := rfl

theorem all_range_succ (p : ℕ → Bool) (i : ℕ) :
    (List.range (i + 1)).all p = ((List.range i).all p && p i) := by
  rw [List.range_succ, List.all_append]; simp

theorem find_range_succ (p : ℕ → Bool) (i : ℕ) :
    (List.range (i + 1)).find? p = ((List.range i).find? p).or (if p i then some i else none) := by
  rw [List.range_succ, List.find?_append]
  congr 1
  by_cases h : p i <;> simp [h]

/-- One candidate divisor `g` (register `c + 1`). -/
def irrBody (F fs c B : ℕ) : Prog := Prog.seqs [
  .ins (.op .lt (.reg (c + 2)) (.reg (c + 1)) (.imm 2)),
  .ite (.reg (c + 2)) .skip (Prog.seqs [
     sizeP (c + 1) (c + 3) B,
     pmodP F (c + 1) (c + 3) fs (c + 5) B,
     .ins (.op .eq (.reg (c + 19)) (.reg (c + 5)) (.imm 0)),
     .ins (.op .sub (.reg (c + 19)) (.imm 1) (.reg (c + 19))),
     .ins (.op .mul (.reg c) (.reg c) (.reg (c + 19)))]),
  .ins (.op .add (.reg (c + 1)) (.reg (c + 1)) (.imm 1))]

/-- `c := [irrTest Fv]`. -/
def irrTestP (F fs Bg c B : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.imm 1), .mov (.reg (c + 1)) (.imm 0)]) (.rep (.reg Bg) (irrBody F fs c B))

theorem b2n_le (b : Bool) : (if b then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

theorem lt_ite (a b : ℕ) : (if (a : ℤ) < (b : ℤ) then (1 : ℤ) else 0) = ((if a < b then 1 else 0 : ℕ) : ℤ) := by
  by_cases h : a < b <;> simp [h]

theorem eq_ite (a b : ℕ) : (if (a : ℤ) = (b : ℤ) then (1 : ℤ) else 0) = ((if a = b then 1 else 0 : ℕ) : ℤ) := by
  by_cases h : a = b <;> simp [h]

theorem b2n_le' (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega

theorem irrBody_spec {Z F fs c B Fv Bv i : ℕ} (b : Bool) (t : St) (hZ : 2 ≤ Z) (hF : F < 2 ^ Z)
    (hfs : fs < 2 ^ Z) (hc : c + 20 < 2 ^ Z) (hB : B < 2 ^ Z) (hFw : F < c ∨ c + 20 ≤ F)
    (hfsw : fs < c ∨ c + 20 ≤ fs) (hBw : B < c ∨ c + 20 ≤ B) (tF : t.reg F = (Fv : ℤ))
    (tfs : t.reg fs = (Fv.size : ℤ)) (tB : t.reg B = (Bv : ℤ)) (t1 : t.reg (c + 1) = (i : ℤ))
    (t0 : t.reg c = ((if b then 1 else 0 : ℕ) : ℤ)) (hFB : Fv < 2 ^ Bv) (hiB : i < 2 ^ Bv) (hBZ : Bv + 2 ≤ Z) :
    Frm c (c + 20) t ((irrBody F fs c B).run t).val ∧
      ((irrBody F fs c B).run t).val.reg (c + 1) = ((i + 1 : ℕ) : ℤ) ∧
      ((irrBody F fs c B).run t).val.reg c = ((if (b && tdiv Fv i) then 1 else 0 : ℕ) : ℤ) ∧
      ((irrBody F fs c B).run t).cost ≤ (Fv.size * (16 * Bv + 16) + 4 * Bv + 12) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hFsB : Fv.size ≤ Bv := Nat.size_le.2 hFB
  have e1 : Ev t (.ins (.op .lt (.reg (c + 2)) (.reg (c + 1)) (.imm 2)))
      (t.setReg (c + 2) ((if i < 2 then 1 else 0 : ℕ) : ℤ)) (uC Z) := by
    refine Ev.op ?_ (by omega) (aok_reg (by omega) t1 (by omega)) (aok_lit 2 (by simp; omega))
      (natAbs_cast_lt (lt_of_le_of_lt (b2n_le' _) (by omega)))
    regs; simp only [t1]; exact_mod_cast lt_ite i 2
  set ta := t.setReg (c + 2) ((if i < 2 then 1 else 0 : ℕ) : ℤ) with hta
  have ta0 : ta.reg c = ((if b then 1 else 0 : ℕ) : ℤ) := by rw [hta]; regs; exact t0
  have ta1 : ta.reg (c + 1) = (i : ℤ) := by rw [hta]; regs; exact t1
  -- the test, or the trial division
  obtain ⟨tb, eb, fb, b0, b1, cb⟩ : ∃ tb : St, Ev ta (.ite (.reg (c + 2)) .skip (Prog.seqs [
     sizeP (c + 1) (c + 3) B, pmodP F (c + 1) (c + 3) fs (c + 5) B,
     .ins (.op .eq (.reg (c + 19)) (.reg (c + 5)) (.imm 0)),
     .ins (.op .sub (.reg (c + 19)) (.imm 1) (.reg (c + 19))),
     .ins (.op .mul (.reg c) (.reg c) (.reg (c + 19)))])) tb
       ((Fv.size * (16 * Bv + 16) + 4 * Bv + 10) * uC Z) ∧ Frm c (c + 20) t tb ∧
      tb.reg c = ((if (b && tdiv Fv i) then 1 else 0 : ℕ) : ℤ) ∧ tb.reg (c + 1) = (i : ℤ) ∧ True := by
    by_cases hi : i < 2
    · have ei : Ev ta (.ite (.reg (c + 2)) .skip (Prog.seqs [
          sizeP (c + 1) (c + 3) B, pmodP F (c + 1) (c + 3) fs (c + 5) B,
          .ins (.op .eq (.reg (c + 19)) (.reg (c + 5)) (.imm 0)),
          .ins (.op .sub (.reg (c + 19)) (.imm 1) (.reg (c + 19))),
          .ins (.op .mul (.reg c) (.reg c) (.reg (c + 19)))])) ta (uC Z + 0) :=
        Ev.iteT (by omega) (by rw [hta]; regs; exact natAbs_cast_lt (lt_of_le_of_lt (b2n_le' _) (by omega)))
          (by rw [hta]; regs; simp [hi]) (Ev.skip ta)
      refine ⟨ta, ei.mono ?_, Frm.set (by omega) (by omega), ?_, ta1, trivial⟩
      · have : uC Z ≤ 10 * uC Z := by omega
        have := Nat.zero_le ((Fv.size * (16 * Bv + 16) + 4 * Bv) * uC Z)
        calc uC Z + 0 ≤ 10 * uC Z := by omega
          _ ≤ (Fv.size * (16 * Bv + 16) + 4 * Bv + 10) * uC Z := Nat.mul_le_mul_right _ (by omega)
      · rw [ta0]; simp [tdiv, hi]
    · have hi2 : 2 ≤ i := by omega
      have hg0 : i ≠ 0 := by omega
      obtain ⟨z1, z2, z3⟩ := sizeP_spec (Z := Z) (x := c + 1) (c := c + 3) (B := B) (X := i) (Bv := Bv) ta (by omega)
        (by omega) (by omega) hB (by omega) (by omega) ta1 (by rw [hta]; regs; exact tB) hiB (by omega)
      set tc := ((sizeP (c + 1) (c + 3) B).run ta).val with htc
      have tcF : tc.reg F = Fv := by rw [z2.1 F (by omega), hta]; regs; exact tF
      have tcfs : tc.reg fs = Fv.size := by rw [z2.1 fs (by omega), hta]; regs; exact tfs
      have tcB : tc.reg B = Bv := by rw [z2.1 B (by omega), hta]; regs; exact tB
      have tc1 : tc.reg (c + 1) = i := by rw [z2.1 (c + 1) (by omega)]; exact ta1
      obtain ⟨r1, r2, r3⟩ := pmodP_spec (Z := Z) (a := F) (f := c + 1) (fs := c + 3) (u := fs) (c := c + 5) (B := B)
        (A := Fv) (F := i) (Fu := Fv.size) (Bv := Bv) tc hZ hF (by omega) (by omega) hfs (by omega) hB
        (by omega) (by omega) (by omega) (by omega) (by omega) tcF tc1 z1 tcfs tcB hg0 hFB hiB hBZ
        (lt_of_le_of_lt hFsB (lt_trans (lt_two_pow_self' Bv) hBz))
      set td := ((pmodP F (c + 1) (c + 3) fs (c + 5) B).run tc).val with htd
      have hpm : pmodAux i Fv.size Fv = pmod Fv i := rfl
      rw [hpm] at r1
      have hpmZ : pmod Fv i < 2 ^ Z := by
        have := (pmod_spec hg0 Fv).1
        exact lt_of_lt_of_le this (le_trans (two_pow_le (by have := Nat.size_le.2 hiB; omega)) hBz.le)
      obtain ⟨zz, hzz⟩ : ∃ zz : ℕ, zz = if pmod Fv i = 0 then 1 else 0 := ⟨_, rfl⟩
      have hzz1 : zz ≤ 1 := by rw [hzz]; exact b2n_le' _
      have hprod : (if b then 1 else 0) * (1 - zz) ≤ 1 := by
        have := b2n_le b
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with e | e <;> rw [e] <;> omega
      have td0 : td.reg c = ((if b then 1 else 0 : ℕ) : ℤ) := by
        rw [r2.1 c (by omega), z2.1 c (by omega)]; exact ta0
      have e2 : Ev td (Prog.seqs [.ins (.op .eq (.reg (c + 19)) (.reg (c + 5)) (.imm 0)),
          .ins (.op .sub (.reg (c + 19)) (.imm 1) (.reg (c + 19))),
          .ins (.op .mul (.reg c) (.reg c) (.reg (c + 19)))])
          (((td.setReg (c + 19) (zz : ℤ)).setReg (c + 19) ((1 - zz : ℕ) : ℤ)).setReg c
            (((if b then 1 else 0) * (1 - zz) : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + 0))) := by
        refine (opZ Z (x := (zz : ℤ)) ?_ (by omega) (aok_reg (by omega) r1 hpmZ) (aok_lit 0 (by simp))
          (natAbs_cast_lt (by omega))).seq ((opZ Z (x := ((1 - zz : ℕ) : ℤ)) ?_ (by omega)
          (aok_lit 1 (by simp; omega)) (aok_reg (X := zz) (by omega) (by regs) (by omega))
          (natAbs_cast_lt (by omega))).seq ((opZ Z (x := (((if b then 1 else 0) * (1 - zz) : ℕ) : ℤ)) ?_
          (by omega) (aok_reg (X := if b then 1 else 0) (by omega) (by regs; exact td0)
            (lt_of_le_of_lt (b2n_le _) (by omega)))
          (aok_reg (X := 1 - zz) (by omega) (by regs) (by omega))
          (natAbs_cast_lt (by omega))).seq (Ev.skip _)))
        · regs; simp only [r1]; rw [hzz]; exact_mod_cast eq_ite (pmod Fv i) 0
        · regs; push_cast [hzz1]; ring
        · regs; rw [td0]; push_cast [hzz1]; ring
      have ei : Ev ta (.ite (.reg (c + 2)) .skip (Prog.seqs [
          sizeP (c + 1) (c + 3) B, pmodP F (c + 1) (c + 3) fs (c + 5) B,
          .ins (.op .eq (.reg (c + 19)) (.reg (c + 5)) (.imm 0)),
          .ins (.op .sub (.reg (c + 19)) (.imm 1) (.reg (c + 19))),
          .ins (.op .mul (.reg c) (.reg c) (.reg (c + 19)))]))
          (((td.setReg (c + 19) (zz : ℤ)).setReg (c + 19) ((1 - zz : ℕ) : ℤ)).setReg c
            (((if b then 1 else 0) * (1 - zz) : ℕ) : ℤ))
          (uC Z + ((4 * Bv + 3) * uC Z + ((Fv.size * (16 * Bv + 16) + 3) * uC Z +
            (uC Z + (uC Z + (uC Z + 0)))))) := by
        refine Ev.iteF (by omega) (by rw [hta]; regs; simp [hi]) ((Ev.of z3).seq ((Ev.of r3).seq ?_))
        exact e2
      refine ⟨_, ei.mono (le_of_eq (by ring)), ?_, ?_, ?_, trivial⟩
      · exact ((((Frm.set (s := t) (lo := c) (hi := c + 20) (r := c + 2) (x := _) (by omega) (by omega)).trans
          (z2.mono (by omega) (by omega))).trans (r2.mono (by omega) (by omega))).set' (by omega) (by omega)).set'
          (by omega) (by omega) |>.set' (le_refl c) (by omega)
      · regs; congr 1
        rw [hzz]
        cases b <;> by_cases h : pmod Fv i = 0 <;> simp [tdiv, h, hi]
      · regs; rw [r2.1 (c + 1) (by omega)]; exact tc1
  have e3 : Ev tb (.ins (.op .add (.reg (c + 1)) (.reg (c + 1)) (.imm 1))) (tb.setReg (c + 1) ((i + 1 : ℕ) : ℤ))
      (uC Z) :=
    opZ Z (by regs; rw [b1]; push_cast; ring) (by omega) (aok_reg (by omega) b1 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))
  have E : Ev t (irrBody F fs c B) (tb.setReg (c + 1) ((i + 1 : ℕ) : ℤ))
      (uC Z + ((Fv.size * (16 * Bv + 16) + 4 * Bv + 10) * uC Z + (uC Z + 0))) :=
    e1.seq (eb.seq (e3.seq (Ev.skip _)))
  rw [E.1]
  refine ⟨fb.set' (by omega) (by omega), by regs, by regs; exact b0, E.2.trans (le_of_eq (by ring))⟩

theorem irrTestP_spec {Z F fs Bg c B Fv Bv : ℕ} (s : St) (hZ : 2 ≤ Z) (hF : F < 2 ^ Z) (hfs : fs < 2 ^ Z)
    (hBg : Bg < 2 ^ Z) (hc : c + 20 < 2 ^ Z) (hB : B < 2 ^ Z) (hFw : F < c ∨ c + 20 ≤ F)
    (hfsw : fs < c ∨ c + 20 ≤ fs) (hBgw : Bg < c ∨ c + 20 ≤ Bg) (hBw : B < c ∨ c + 20 ≤ B)
    (hFv : s.reg F = (Fv : ℤ)) (hFs : s.reg fs = (Fv.size : ℤ))
    (hBgv : s.reg Bg = ((2 ^ ((Fv.size - 1) / 2 + 1) : ℕ) : ℤ)) (hBv : s.reg B = (Bv : ℤ))
    (hFB : Fv < 2 ^ Bv) (hgB : 2 ^ ((Fv.size - 1) / 2 + 1) ≤ 2 ^ Bv) (hBZ : Bv + 2 ≤ Z) :
    ((irrTestP F fs Bg c B).run s).val.reg c = ((if irrTest Fv then 1 else 0 : ℕ) : ℤ) ∧
      Frm c (c + 20) s ((irrTestP F fs Bg c B).run s).val ∧
      ((irrTestP F fs Bg c B).run s).cost ≤
        (2 ^ ((Fv.size - 1) / 2 + 1) * (Fv.size * (16 * Bv + 16) + 4 * Bv + 13) + 3) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  set Gn := 2 ^ ((Fv.size - 1) / 2 + 1) with hGn
  have E1 : Ev s (Prog.block [.mov (.reg c) (.imm 1), .mov (.reg (c + 1)) (.imm 0)])
      ((s.setReg c ((1 : ℕ) : ℤ)).setReg (c + 1) ((0 : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (movZ Z rfl (by omega) (aok_lit 1 (by simp; omega))).seq ((movZ Z rfl (by omega) (aok_lit 0 (by simp))).seq
      (Ev.skip _))
  let I : ℕ → St → Prop := fun m t => Frm c (c + 20) s t ∧ t.reg (c + 1) = ((Gn - m : ℕ) : ℤ) ∧
    t.reg c = ((if (List.range (Gn - m)).all (tdiv Fv) then 1 else 0 : ℕ) : ℤ)
  have hst : ∀ m t, m < Gn → I (m + 1) t →
      I m ((irrBody F fs c B).run t).val ∧
        ((irrBody F fs c B).run t).cost ≤ (Fv.size * (16 * Bv + 16) + 4 * Bv + 12) * uC Z := by
    intro m t hm ⟨hfr, h1, h0⟩
    obtain ⟨b1, b2, b3, b4⟩ := irrBody_spec (Z := Z) (F := F) (fs := fs) (c := c) (B := B) (Fv := Fv) (Bv := Bv)
      (i := Gn - (m + 1)) _ t hZ hF hfs hc hB hFw hfsw hBw (by rw [hfr.1 F (by omega)]; exact hFv)
      (by rw [hfr.1 fs (by omega)]; exact hFs) (by rw [hfr.1 B (by omega)]; exact hBv) h1 h0 hFB (by omega) hBZ
    refine ⟨⟨hfr.trans b1, by rw [b2]; congr 2; omega, ?_⟩, b4⟩
    rw [b3, show Gn - m = Gn - (m + 1) + 1 by omega, all_range_succ]
  have hI : I Gn ((s.setReg c ((1 : ℕ) : ℤ)).setReg (c + 1) ((0 : ℕ) : ℤ)) :=
    ⟨(Frm.set (le_refl c) (by omega)).set' (by omega) (by omega), by rw [Nat.sub_self]; regs,
      by rw [Nat.sub_self]; regs; simp⟩
  obtain ⟨⟨hfr, -, h0⟩, hcost⟩ := rep_spec I _ (by omega) hBg (by regs; exact hBgv) (by omega) hst hI
  rw [Nat.sub_zero, ← irrTest_eq] at h0
  have E : Ev s (irrTestP F fs Bg c B) _ _ := E1.seq (Ev.of hcost)
  rw [E.1]
  exact ⟨h0, hfr, E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis
