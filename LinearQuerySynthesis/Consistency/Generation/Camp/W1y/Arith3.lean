import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `pmulP x y c B`: `c:= pmul X Y` (`size X + size Y ≤ Bv`), scratch `c + 1 … c + 9`; `pmulP_spec`.
* `pmodP a f fs u c B`: `c:= pmodAux F Fu A` (`F ≠ 0`, `fs = size F`, `A < 2^{Bv}`), scratch
  `c + 1 … c + 13`; `pmodP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-! ### The carry-less product -/

/-- One bit of the multiplier. -/
def pmulBody (c B : ℕ) : Prog := Prog.seqs [
  .ins (.op .mod (.reg (c + 3)) (.reg (c + 2)) (.imm 2)),
  .ite (.reg (c + 3)) (.seq (xorP c (c + 1) (c + 4) B) (.ins (.mov (.reg c) (.reg (c + 4))))) .skip,
  .ins (.op .add (.reg (c + 1)) (.reg (c + 1)) (.reg (c + 1))),
  .ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2))]

/-- `c := pmul X Y`. -/
def pmulP (x y c B : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y)])
    (.rep (.reg B) (pmulBody c B))

theorem pmul_step (a b : ℕ) :
    pmul a b = (if b % 2 = 1 then a else 0) ^^^ pmul (a + a) (b / 2) := by
  by_cases hb : b = 0
  · subst hb; simp [GenS.FieldC.pmul_zero]
  · exact GenS.FieldC.pmul_ne_zero hb

theorem pmulP_spec {Z x y c B X Y Bv : ℕ} (s : St) (hZ : 2 ≤ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z)
    (hc : c + 10 < 2 ^ Z) (hB : B < 2 ^ Z) (hxw : x < c ∨ c + 10 ≤ x) (hyw : y < c ∨ c + 10 ≤ y)
    (hBw : B < c ∨ c + 10 ≤ B) (hX : s.reg x = (X : ℤ)) (hY : s.reg y = (Y : ℤ)) (hBv : s.reg B = (Bv : ℤ))
    (hXY : X.size + Y.size ≤ Bv) (hBZ : 2 * Bv + 2 ≤ Z) :
    ((pmulP x y c B).run s).val.reg c = ((pmul X Y : ℕ) : ℤ) ∧ Frm c (c + 10) s ((pmulP x y c B).run s).val ∧
      ((pmulP x y c B).run s).cost ≤ (Bv * (10 * Bv + 11) + 4) * uC Z := by
  have hBz : 2 ^ (2 * Bv + 1) < 2 ^ Z := two_pow_lt (by omega)
  have hBB : 2 ^ Bv ≤ 2 ^ (2 * Bv + 1) := two_pow_le (by omega)
  have hBv2 : Bv < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' Bv) (by omega)
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hXs : X < 2 ^ X.size := Nat.lt_size_self X
  have hYs : Y < 2 ^ Y.size := Nat.lt_size_self Y
  have hXB : X < 2 ^ Bv := lt_of_lt_of_le hXs (two_pow_le (by omega))
  have hYB : Y < 2 ^ Bv := lt_of_lt_of_le hYs (two_pow_le (by omega))
  have E1 : Ev s (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y)])
      (((s.setReg c ((0 : ℕ) : ℤ)).setReg (c + 1) X).setReg (c + 2) Y) (uN Z 3) := by
    refine Ev.blk_cons (movZ Z ?_ ?_ ?_) <| Ev.blk_cons (movZ Z ?_ ?_ ?_) <| Ev.blk_cons (movZ Z ?_ ?_ ?_) <|
      Ev.blk_nil _
    all_goals first
      | rfl
      | omega
      | (regs; first | exact hX | exact hY)
      | exact aok_reg hx (by regs; exact hX) (by omega)
      | exact aok_reg hy (by regs; exact hY) (by omega)
      | (show Int.natAbs _ < _; simp; done)
      | (show Int.natAbs _ < _; simp; omega)
  let I : ℕ → St → Prop := fun m t => ∃ Acc : ℕ, Frm c (c + 10) s t ∧
    t.reg (c + 1) = ((X * 2 ^ (Bv - m) : ℕ) : ℤ) ∧ t.reg (c + 2) = ((Y / 2 ^ (Bv - m) : ℕ) : ℤ) ∧
    t.reg c = (Acc : ℤ) ∧ Acc ^^^ pmul (X * 2 ^ (Bv - m)) (Y / 2 ^ (Bv - m)) = pmul X Y ∧
    Acc < 2 ^ (X.size + (Bv - m))
  have hst : ∀ m t, m < Bv → I (m + 1) t →
      I m ((pmulBody c B).run t).val ∧ ((pmulBody c B).run t).cost ≤ (10 * Bv + 10) * uC Z := by
    intro m t hm ⟨Acc, hf, h1, h2, h0, hinv, hAcc⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Bv - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h1 h2 hinv hAcc
    have hi' : Bv - m = i + 1 := by omega
    obtain ⟨a, ha⟩ : ∃ a, a = X * 2 ^ i := ⟨_, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, b = Y / 2 ^ i := ⟨_, rfl⟩
    rw [← ha, ← hb] at hinv; rw [← ha] at h1; rw [← hb] at h2
    have hpi : 2 ^ i < 2 ^ Bv := two_pow_lt (by omega)
    have haB : a < 2 ^ (X.size + i) := by
      rw [ha, pow_add]; exact Nat.mul_lt_mul_of_pos_right hXs (Nat.two_pow_pos _)
    have haZ : a + a < 2 ^ (2 * Bv + 1) := by
      have : 2 ^ (X.size + i) ≤ 2 ^ (2 * Bv) := two_pow_le (by omega)
      have e : 2 ^ (2 * Bv + 1) = 2 * 2 ^ (2 * Bv) := by rw [pow_succ]; ring
      omega
    have hbY : b ≤ Y := hb ▸ Nat.div_le_self _ _
    have hAccZ : Acc < 2 ^ (2 * Bv + 1) := lt_of_lt_of_le hAcc (two_pow_le (by omega))
    have hnext_a : X * 2 ^ (Bv - m) = a + a := by rw [hi', ha, pow_succ]; ring
    have hnext_b : Y / 2 ^ (Bv - m) = b / 2 := by rw [hi', hb, size_div_pow]
    -- the bit
    have e1 : Ev t (.ins (.op .mod (.reg (c + 3)) (.reg (c + 2)) (.imm 2))) (t.setReg (c + 3) ((b % 2 : ℕ) : ℤ))
        (uC Z) := by
      refine Ev.op ?_ (by omega) (aok_reg (by omega) h2 (by omega)) (show Int.natAbs 2 < 2 ^ Z by simp; omega)
        (natAbs_cast_lt (by omega))
      regs; rw [h2]; push_cast; omega
    set t1 := t.setReg (c + 3) ((b % 2 : ℕ) : ℤ) with ht1
    -- the conditional exclusive or
    obtain ⟨t2, Acc', hE2, hf2, h21, h22, h20, hAcc'⟩ : ∃ (t2 : St) (Acc' : ℕ), Ev t1
        (.ite (.reg (c + 3)) (.seq (xorP c (c + 1) (c + 4) B) (.ins (.mov (.reg c) (.reg (c + 4))))) .skip) t2
        ((10 * Bv + 7) * uC Z) ∧ Frm c (c + 10) s t2 ∧ t2.reg (c + 1) = (a : ℤ) ∧ t2.reg (c + 2) = (b : ℤ) ∧
        t2.reg c = (Acc' : ℤ) ∧ Acc' = Acc ^^^ (if b % 2 = 1 then a else 0) := by
      by_cases hb1 : b % 2 = 1
      · have hbne : b ≠ 0 := by omega
        have hiY : i < Y.size := by
          by_contra hh
          have : Y < 2 ^ i := lt_of_lt_of_le hYs (two_pow_le (by omega))
          rw [hb, Nat.div_eq_of_lt this] at hbne; exact hbne rfl
        have haBv : a < 2 ^ Bv := lt_of_lt_of_le haB (two_pow_le (by omega))
        have hAccBv : Acc < 2 ^ Bv := lt_of_lt_of_le hAcc (two_pow_le (by omega))
        obtain ⟨x1, x2, x3⟩ := xorP_spec (x := c) (y := c + 1) (c := c + 4) (B := B) (X := Acc) (Y := a) (Bv := Bv)
          t1 hZ (by omega) (by omega) (by omega) hB (by omega) (by omega) (by omega)
          (by rw [ht1]; regs; exact h0) (by rw [ht1]; regs; exact h1)
          (by rw [ht1]; regs; rw [hf.1 B (by omega)]; exact hBv) hAccBv haBv (by omega)
        set tx := ((xorP c (c + 1) (c + 4) B).run t1).val with htx
        have hxl : Acc ^^^ a < 2 ^ Bv := Nat.xor_lt_two_pow hAccBv haBv
        refine ⟨tx.setReg c ((Acc ^^^ a : ℕ) : ℤ), Acc ^^^ a, ?_, ?_, ?_, ?_, ?_, by rw [ite_eq_left hb1]⟩
        · have em : Ev tx (.ins (.mov (.reg c) (.reg (c + 4)))) (tx.setReg c ((Acc ^^^ a : ℕ) : ℤ)) (uC Z) :=
            movZ Z (by regs; exact x1) (by omega) (aok_reg (by omega) x1 (by omega))
          have ei : Ev t1 (.ite (.reg (c + 3)) (.seq (xorP c (c + 1) (c + 4) B) (.ins (.mov (.reg c) (.reg (c + 4)))))
              .skip) (tx.setReg c ((Acc ^^^ a : ℕ) : ℤ)) (uC Z + ((10 * Bv + 5) * uC Z + uC Z)) :=
            Ev.iteT (by omega) (by rw [ht1]; regs; exact natAbs_cast_lt (by omega))
              (by rw [ht1]; regs; rw [hb1]; norm_num) ((Ev.of x3).seq em)
          exact ei.mono (le_of_eq (by ring))
        · exact ((hf.set' (by omega) (by omega)).trans (x2.mono (by omega) (le_refl _))).set' (le_refl c) (by omega)
        · rw [reg_set_ne (by omega), x2.1 (c + 1) (by omega), ht1]; regs; exact h1
        · rw [reg_set_ne (by omega), x2.1 (c + 2) (by omega), ht1]; regs; exact h2
        · rw [reg_set_eq rfl]
      · have ei : Ev t1 (.ite (.reg (c + 3)) (.seq (xorP c (c + 1) (c + 4) B) (.ins (.mov (.reg c) (.reg (c + 4)))))
            .skip) t1 (uC Z + 0) := Ev.iteF (by omega) (by rw [ht1]; regs; push_cast; omega) (Ev.skip t1)
        refine ⟨t1, Acc, ei.mono (by nlinarith [Nat.zero_le (uC Z), Nat.zero_le (Bv * uC Z)]),
          hf.set' (by omega) (by omega), by rw [ht1]; regs; exact h1, by rw [ht1]; regs; exact h2,
          by rw [ht1]; regs; exact h0, by rw [ite_eq_right hb1, Nat.xor_zero]⟩
    -- the doubling and the halving
    have e3 : Ev t2 (Prog.seqs [.ins (.op .add (.reg (c + 1)) (.reg (c + 1)) (.reg (c + 1))),
        .ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2))])
        ((t2.setReg (c + 1) ((a + a : ℕ) : ℤ)).setReg (c + 2) ((b / 2 : ℕ) : ℤ)) (2 * uC Z) := by
      have e31 : Ev t2 (.ins (.op .add (.reg (c + 1)) (.reg (c + 1)) (.reg (c + 1))))
          (t2.setReg (c + 1) ((a + a : ℕ) : ℤ)) (uC Z) :=
        opZ Z ?_ (by omega) (aok_reg (by omega) h21 (by omega)) (aok_reg (by omega) h21 (by omega))
          (natAbs_cast_lt (by omega))
      · have e32 : Ev (t2.setReg (c + 1) ((a + a : ℕ) : ℤ)) (.ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2)))
            ((t2.setReg (c + 1) ((a + a : ℕ) : ℤ)).setReg (c + 2) ((b / 2 : ℕ) : ℤ)) (uC Z) :=
          opZ Z ?_ (by omega) (aok_reg (by omega) (by regs; exact h22) (by omega))
            (show Int.natAbs 2 < 2 ^ Z by simp; omega) (natAbs_cast_lt (by omega))
        · exact (e31.seq (e32.seq (Ev.skip _))).mono (by omega)
        · regs; rw [h22]; push_cast; omega
      · regs; rw [h21]; push_cast; ring
    have E : Ev t (pmulBody c B) ((t2.setReg (c + 1) ((a + a : ℕ) : ℤ)).setReg (c + 2) ((b / 2 : ℕ) : ℤ))
        (uC Z + ((10 * Bv + 7) * uC Z + 2 * uC Z)) := e1.seq (hE2.seq e3)
    rw [E.1]
    refine ⟨⟨Acc', ((hf2.set' (by omega) (by omega)).set' (by omega) (by omega)), ?_, ?_, ?_, ?_, ?_⟩,
      E.2.trans (le_of_eq (by ring))⟩
    · rw [hnext_a]; regs
    · rw [hnext_b]; regs
    · regs; exact h20
    · rw [hnext_a, hnext_b, hAcc', Nat.xor_assoc, ← pmul_step, hinv]
    · rw [hAcc', hi']
      apply Nat.xor_lt_two_pow
      · exact lt_of_lt_of_le hAcc (two_pow_le (by omega))
      · split_ifs
        · exact lt_of_lt_of_le haB (two_pow_le (by omega))
        · exact Nat.two_pow_pos _
  have hI : I Bv (((s.setReg c ((0 : ℕ) : ℤ)).setReg (c + 1) X).setReg (c + 2) Y) := by
    refine ⟨0, ((Frm.set (le_refl c) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [Nat.sub_self, pow_zero, Nat.mul_one]; regs
    · rw [Nat.sub_self, pow_zero, Nat.div_one]; regs
    · regs
    · rw [Nat.sub_self, pow_zero, Nat.mul_one, Nat.div_one, Nat.zero_xor]
    · exact Nat.two_pow_pos _
  obtain ⟨⟨Acc, hf, -, -, hv, hinv, -⟩, hcost⟩ := rep_spec I _ (by omega) hB (by regs; exact hBv) hBv2 hst hI
  rw [Nat.sub_zero, Nat.div_eq_of_lt hYB, GenS.FieldC.pmul_zero, Nat.xor_zero] at hinv
  have E : Ev s (pmulP x y c B) _ _ := (E1.mono (le_of_eq (uN_eq Z 3))).seq (Ev.of hcost)
  rw [E.1]
  exact ⟨by rw [hv, hinv], hf, E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis
