import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith4

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `gpowP x k f fs pw c B G`: `c:= (X ^ K).val` in `Fld n` (right-to-left squaring, `Gv` rounds,
  `K < 2^{Gv}`), scratch `c + 1 … c + 30`; `gpowP_spec`.
* `bitP x h c`: `c:= X / 2^H % 2`, scratch `c + 1`; `bitP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-! ### Powers -/

/-- One round of the right-to-left squaring. -/
def gpowBody (f fs pw c B : ℕ) : Prog := Prog.seqs [
  .ins (.op .mod (.reg (c + 3)) (.reg (c + 2)) (.imm 2)),
  .ite (.reg (c + 3)) (.seq (mulGP c (c + 1) f fs pw (c + 4) B) (.ins (.mov (.reg c) (.reg (c + 4))))) .skip,
  mulGP (c + 1) (c + 1) f fs pw (c + 4) B,
  .ins (.mov (.reg (c + 1)) (.reg (c + 4))),
  .ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2))]

/-- `c := (X ^ K).val`. -/
def gpowP (x k f fs pw c B G : ℕ) : Prog :=
  .seq (Prog.seqs [.ins (.op .mod (.reg c) (.imm 1) (.reg pw)), .ins (.mov (.reg (c + 1)) (.reg x)),
    .ins (.mov (.reg (c + 2)) (.reg k))]) (.rep (.reg G) (gpowBody f fs pw c B))

theorem aok_lit {Z : ℕ} {s : St} (k : ℤ) (h : k.natAbs < 2 ^ Z) : ArgOK Z Z s (.imm k) := h

theorem fld_val_lt {n : ℕ} (X : Fld n) : X.val < 2 ^ ((modulus n).size - 1) := X.isLt

theorem fld_mul_val {n : ℕ} (X Y : Fld n) :
    pmod (pmul X.val Y.val) (modulus n) % 2 ^ ((modulus n).size - 1) = (X * Y).val := rfl

theorem gpow_step {n : ℕ} (R Bs : Fld n) (k : ℕ) :
    R * Bs ^ k = (if k % 2 = 1 then R * Bs else R) * (Bs * Bs) ^ (k / 2) := by
  have hk := Nat.div_add_mod k 2
  split_ifs with h
  · conv_lhs => rw [← hk, h]
    rw [pow_succ, pow_mul, sq]; ring
  · have h0 : k % 2 = 0 := by omega
    conv_lhs => rw [← hk, h0]
    rw [Nat.add_zero, pow_mul, sq]

theorem gpowP_spec {Z x k f fs pw c B G K Bv Gv n : ℕ} (X : Fld n) (s : St) (hZ : 2 ≤ Z) (hx : x < 2 ^ Z)
    (hk : k < 2 ^ Z) (hf : f < 2 ^ Z) (hfs : fs < 2 ^ Z) (hpw : pw < 2 ^ Z) (hc : c + 31 < 2 ^ Z)
    (hB : B < 2 ^ Z) (hG : G < 2 ^ Z) (hxw : x < c ∨ c + 31 ≤ x) (hkw : k < c ∨ c + 31 ≤ k)
    (hfw : f < c ∨ c + 31 ≤ f) (hfsw : fs < c ∨ c + 31 ≤ fs) (hpww : pw < c ∨ c + 31 ≤ pw)
    (hBw : B < c ∨ c + 31 ≤ B) (hGw : G < c ∨ c + 31 ≤ G) (hX : s.reg x = (X.val : ℤ))
    (hK : s.reg k = (K : ℤ)) (hF : s.reg f = (modulus n : ℤ)) (hFs : s.reg fs = ((modulus n).size : ℤ))
    (hPW : s.reg pw = ((2 ^ ((modulus n).size - 1) : ℕ) : ℤ)) (hBv : s.reg B = (Bv : ℤ))
    (hGv : s.reg G = (Gv : ℤ)) (hKG : K < 2 ^ Gv) (hKZ : K < 2 ^ Z) (hGZ : Gv < 2 ^ Z)
    (hFB : (modulus n).size + (modulus n).size ≤ Bv) (hBZ : 2 * Bv + 2 ≤ Z) :
    ((gpowP x k f fs pw c B G).run s).val.reg c = ((X ^ K).val : ℤ) ∧
      Frm c (c + 31) s ((gpowP x k f fs pw c B G).run s).val ∧
      ((gpowP x k f fs pw c B G).run s).cost ≤ (Gv * (60 * (Bv + 1) ^ 2 + 6) + 4) * uC Z := by
  set F := modulus n with hFdef
  have hF0 : F ≠ 0 := by
    have := (findIrr_spec (one_le_fieldDeg n)).1
    intro h; rw [hFdef, modulus] at h; rw [h] at this; simp at this
  have hBz : 2 ^ (2 * Bv + 1) < 2 ^ Z := two_pow_lt (by omega)
  have hPWZ : 2 ^ (F.size - 1) < 2 ^ Z := two_pow_lt (by omega)
  have hpos : 0 < 2 ^ (F.size - 1) := Nat.two_pow_pos _
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hXv : X.val < 2 ^ Z := lt_trans X.isLt hPWZ
  -- the prefix
  have E1 : Ev s (Prog.seqs [.ins (.op .mod (.reg c) (.imm 1) (.reg pw)), .ins (.mov (.reg (c + 1)) (.reg x)),
      .ins (.mov (.reg (c + 2)) (.reg k))])
      (((s.setReg c (((1 : Fld n).val : ℕ) : ℤ)).setReg (c + 1) (X.val : ℤ)).setReg (c + 2) (K : ℤ))
      (uC Z + (uC Z + (uC Z + 0))) := by
    refine (opZ Z ?_ (by omega) (aok_lit 1 (by simp; omega)) (aok_reg hpw hPW hPWZ)
      (natAbs_cast_lt (lt_trans (1 : Fld n).isLt hPWZ))).seq ((movZ Z (by regs; exact hX) (by omega)
        (aok_reg hx (by regs; exact hX) hXv)).seq ((movZ Z (by regs; exact hK) (by omega)
          (aok_reg hk (by regs; exact hK) hKZ)).seq (Ev.skip _)))
    regs; rw [hPW, GenS.FieldC.one_val']; norm_cast
  let I : ℕ → St → Prop := fun m t => ∃ R Bs : Fld n, Frm c (c + 31) s t ∧ t.reg c = (R.val : ℤ) ∧
    t.reg (c + 1) = (Bs.val : ℤ) ∧ t.reg (c + 2) = ((K / 2 ^ (Gv - m) : ℕ) : ℤ) ∧
    R * Bs ^ (K / 2 ^ (Gv - m)) = X ^ K
  have hst : ∀ m t, m < Gv → I (m + 1) t →
      I m ((gpowBody f fs pw c B).run t).val ∧
        ((gpowBody f fs pw c B).run t).cost ≤ 60 * (Bv + 1) ^ 2 * uC Z + 5 * uC Z := by
    intro m t hm ⟨R, Bs, hfr, h0, h1, h2, hinv⟩
    obtain ⟨kk, hkk⟩ : ∃ kk, kk = K / 2 ^ (Gv - (m + 1)) := ⟨_, rfl⟩
    rw [← hkk] at h2 hinv
    have hkkK : kk ≤ K := hkk ▸ Nat.div_le_self _ _
    have hnext : K / 2 ^ (Gv - m) = kk / 2 := by
      rw [hkk, ← size_div_pow, show Gv - (m + 1) + 1 = Gv - m by omega]
    have tf : t.reg f = F := by rw [hfr.1 f (by omega)]; exact hF
    have tfs : t.reg fs = F.size := by rw [hfr.1 fs (by omega)]; exact hFs
    have tpw : t.reg pw = ((2 ^ (F.size - 1) : ℕ) : ℤ) := by rw [hfr.1 pw (by omega)]; exact hPW
    have tB : t.reg B = Bv := by rw [hfr.1 B (by omega)]; exact hBv
    -- the bit
    have e1 : Ev t (.ins (.op .mod (.reg (c + 3)) (.reg (c + 2)) (.imm 2))) (t.setReg (c + 3) ((kk % 2 : ℕ) : ℤ))
        (uC Z) := by
      refine Ev.op ?_ (by omega) (aok_reg (by omega) h2 (by omega)) (aok_lit 2 (by simp; omega))
        (natAbs_cast_lt (by omega))
      regs; rw [h2]; push_cast; omega
    set t1 := t.setReg (c + 3) ((kk % 2 : ℕ) : ℤ) with ht1
    have t1c : t1.reg c = (R.val : ℤ) := by rw [ht1]; regs; exact h0
    have t11 : t1.reg (c + 1) = (Bs.val : ℤ) := by rw [ht1]; regs; exact h1
    -- the conditional product
    obtain ⟨t2, hE2, hf2, h2c, h21, h22, hc2⟩ : ∃ t2 : St, Ev t1
        (.ite (.reg (c + 3)) (.seq (mulGP c (c + 1) f fs pw (c + 4) B) (.ins (.mov (.reg c) (.reg (c + 4))))) .skip)
        t2 (30 * (Bv + 1) ^ 2 * uC Z + 2 * uC Z) ∧ Frm c (c + 31) s t2 ∧
        t2.reg c = ((if kk % 2 = 1 then R * Bs else R).val : ℤ) ∧ t2.reg (c + 1) = (Bs.val : ℤ) ∧
        t2.reg (c + 2) = (kk : ℤ) ∧ (∀ j, j ∈ [f, fs, pw, B] → t2.reg j = t.reg j) := by
      by_cases hb : kk % 2 = 1
      · obtain ⟨g1, g2, g3⟩ := mulGP_spec (Z := Z) (x := c) (y := c + 1) (f := f) (fs := fs) (pw := pw) (c := c + 4)
          (B := B) (X := R.val) (Y := Bs.val) (F := F) (Bv := Bv) t1 hZ (by omega) (by omega) hf hfs hpw (by omega)
          hB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) t1c t11
          (by rw [ht1]; regs; exact tf) (by rw [ht1]; regs; exact tfs) (by rw [ht1]; regs; exact tpw)
          (by rw [ht1]; regs; exact tB) hF0 R.isLt Bs.isLt hFB hBZ
        set tm := ((mulGP c (c + 1) f fs pw (c + 4) B).run t1).val with htm
        rw [fld_mul_val] at g1
        have em : Ev tm (.ins (.mov (.reg c) (.reg (c + 4)))) (tm.setReg c ((R * Bs).val : ℤ)) (uC Z) :=
          movZ Z (by regs; exact g1) (by omega) (aok_reg (by omega) g1 (lt_trans (R * Bs).isLt hPWZ))
        have ei : Ev t1 (.ite (.reg (c + 3)) (.seq (mulGP c (c + 1) f fs pw (c + 4) B)
            (.ins (.mov (.reg c) (.reg (c + 4))))) .skip) (tm.setReg c ((R * Bs).val : ℤ))
            (uC Z + (30 * (Bv + 1) ^ 2 * uC Z + uC Z)) :=
          Ev.iteT (by omega) (by rw [ht1]; regs; exact natAbs_cast_lt (by omega))
            (by rw [ht1]; regs; rw [hb]; norm_num) ((Ev.of g3).seq em)
        refine ⟨_, ei.mono (le_of_eq (by ring)), ?_, ?_, ?_, ?_, ?_⟩
        · exact ((hfr.set' (by omega) (by omega)).trans (g2.mono (by omega) (by omega))).set' (le_refl c) (by omega)
        · rw [ite_eq_left hb]; regs
        · rw [reg_set_ne (by omega), g2.1 (c + 1) (by omega)]; exact t11
        · rw [reg_set_ne (by omega), g2.1 (c + 2) (by omega), ht1]; regs; exact h2
        · intro j hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rw [reg_set_ne (by omega), g2.1 j (by omega), ht1, reg_set_ne (by omega)]
      · have ei : Ev t1 (.ite (.reg (c + 3)) (.seq (mulGP c (c + 1) f fs pw (c + 4) B)
            (.ins (.mov (.reg c) (.reg (c + 4))))) .skip) t1 (uC Z + 0) :=
          Ev.iteF (by omega) (by rw [ht1]; regs; push_cast; omega) (Ev.skip t1)
        refine ⟨t1, ei.mono (by omega), hfr.set' (by omega) (by omega), ?_, t11, ?_, ?_⟩
        · rw [ite_eq_right hb]; exact t1c
        · rw [ht1]; regs; exact h2
        · intro j hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rw [ht1, reg_set_ne (by omega)]
    have t2f : t2.reg f = F := by rw [hc2 f (by simp)]; exact tf
    have t2fs : t2.reg fs = F.size := by rw [hc2 fs (by simp)]; exact tfs
    have t2pw : t2.reg pw = ((2 ^ (F.size - 1) : ℕ) : ℤ) := by rw [hc2 pw (by simp)]; exact tpw
    have t2B : t2.reg B = Bv := by rw [hc2 B (by simp)]; exact tB
    -- the square
    obtain ⟨q1, q2, q3⟩ := mulGP_spec (Z := Z) (x := c + 1) (y := c + 1) (f := f) (fs := fs) (pw := pw) (c := c + 4)
      (B := B) (X := Bs.val) (Y := Bs.val) (F := F) (Bv := Bv) t2 hZ (by omega) (by omega) hf hfs hpw (by omega)
      hB (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h21 h21 t2f t2fs t2pw t2B hF0 Bs.isLt
      Bs.isLt hFB hBZ
    set t3 := ((mulGP (c + 1) (c + 1) f fs pw (c + 4) B).run t2).val with ht3
    rw [fld_mul_val] at q1
    have t3c : t3.reg c = ((if kk % 2 = 1 then R * Bs else R).val : ℤ) := by rw [q2.1 c (by omega)]; exact h2c
    have t32 : t3.reg (c + 2) = (kk : ℤ) := by rw [q2.1 (c + 2) (by omega)]; exact h22
    have e3 : Ev t3 (Prog.seqs [.ins (.mov (.reg (c + 1)) (.reg (c + 4))),
        .ins (.op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2))])
        ((t3.setReg (c + 1) ((Bs * Bs).val : ℤ)).setReg (c + 2) ((kk / 2 : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
      (movZ Z (x := ((Bs * Bs).val : ℤ)) (by regs; exact q1) (by omega)
        (aok_reg (by omega) q1 (lt_trans (Bs * Bs).isLt hPWZ))).seq
        ((opZ Z (x := ((kk / 2 : ℕ) : ℤ)) (by regs; rw [t32]; push_cast; omega) (by omega) (aok_reg (by omega) (by regs; exact t32)
          (by omega)) (aok_lit 2 (by simp; omega))
          (natAbs_cast_lt (by have := Nat.div_le_self kk 2; omega))).seq (Ev.skip _))
    have E : Ev t (gpowBody f fs pw c B) ((t3.setReg (c + 1) ((Bs * Bs).val : ℤ)).setReg (c + 2) ((kk / 2 : ℕ) : ℤ))
        (uC Z + ((30 * (Bv + 1) ^ 2 * uC Z + 2 * uC Z) + (30 * (Bv + 1) ^ 2 * uC Z + (uC Z + (uC Z + 0))))) :=
      e1.seq (hE2.seq ((Ev.of q3).seq e3))
    rw [E.1]
    refine ⟨⟨if kk % 2 = 1 then R * Bs else R, Bs * Bs, ?_, ?_, by regs, ?_, ?_⟩, E.2.trans (le_of_eq (by ring))⟩
    · exact ((hf2.trans (q2.mono (by omega) (by omega))).set' (by omega) (by omega)).set' (by omega) (by omega)
    · regs; exact t3c
    · rw [hnext]; regs
    · rw [hnext, ← gpow_step, hinv]
  have hI : I Gv (((s.setReg c (((1 : Fld n).val : ℕ) : ℤ)).setReg (c + 1) (X.val : ℤ)).setReg (c + 2) (K : ℤ)) :=
    ⟨1, X, ((Frm.set (le_refl c) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega), by regs,
      by regs, by rw [Nat.sub_self, pow_zero, Nat.div_one]; regs, by rw [Nat.sub_self, pow_zero, Nat.div_one, one_mul]⟩
  obtain ⟨⟨R, Bs, hfr, h0, -, -, hinv⟩, hcost⟩ := rep_spec I _ (by omega) hG (by regs; exact hGv) hGZ hst hI
  rw [Nat.sub_zero, Nat.div_eq_of_lt hKG, pow_zero, mul_one] at hinv
  have E : Ev s (gpowP x k f fs pw c B G) _ _ := E1.seq (Ev.of hcost)
  rw [E.1]
  refine ⟨by rw [h0, hinv], hfr, E.2.trans (le_of_eq (by ring))⟩

/-! ### Bits -/

/-- `c := X / 2^H % 2`. -/
def bitP (x h c : ℕ) : Prog :=
  Prog.seqs [pw2P h (c + 1), .ins (.op .div (.reg c) (.reg x) (.reg (c + 1))),
    .ins (.op .mod (.reg c) (.reg c) (.imm 2))]

theorem bitP_spec {Z x h c X H : ℕ} (s : St) (hZ : 2 ≤ Z) (hx : x < 2 ^ Z) (hh : h < 2 ^ Z) (hc : c + 2 < 2 ^ Z)
    (hxw : x < c ∨ c + 2 ≤ x) (hhw : h < c ∨ c + 2 ≤ h) (hX : s.reg x = (X : ℤ)) (hH : s.reg h = (H : ℤ))
    (hXZ : X < 2 ^ Z) (hHZ : H + 1 ≤ Z) :
    ((bitP x h c).run s).val.reg c = ((X / 2 ^ H % 2 : ℕ) : ℤ) ∧ Frm c (c + 2) s ((bitP x h c).run s).val ∧
      ((bitP x h c).run s).cost ≤ (2 * H + 4) * uC Z := by
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := h) (r := c + 1) (K := H) s (by omega) (by omega) hh (by omega) hH
    hHZ
  set s1 := ((pw2P h (c + 1)).run s).val with hs1
  have s1x : s1.reg x = X := by rw [w2.1 x (by omega)]; exact hX
  have hpZ : 2 ^ H < 2 ^ Z := two_pow_lt (by omega)
  have E : Ev s (bitP x h c) ((s1.setReg c ((X / 2 ^ H : ℕ) : ℤ)).setReg c ((X / 2 ^ H % 2 : ℕ) : ℤ))
      ((2 * H + 2) * uC Z + (uC Z + (uC Z + 0))) :=
    (Ev.of w3).seq ((opZ Z (x := ((X / 2 ^ H : ℕ) : ℤ)) (by regs; rw [s1x, w1]; push_cast; rfl) (by omega) (aok_reg hx s1x hXZ)
      (aok_reg (by omega) w1 hpZ) (natAbs_cast_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hXZ))).seq
      ((opZ Z (x := ((X / 2 ^ H % 2 : ℕ) : ℤ)) (by regs; push_cast; omega) (by omega)
        (aok_reg (X := X / 2 ^ H) (by omega) (by regs) (lt_of_le_of_lt
        (Nat.div_le_self _ _) hXZ)) (aok_lit 2 (by simp; omega))
        (natAbs_cast_lt (by omega))).seq (Ev.skip _)))
  rw [E.1]
  refine ⟨by regs, ((w2.mono (by omega) (by omega)).set' (le_refl c) (by omega)).set' (le_refl c) (by omega),
    E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis
