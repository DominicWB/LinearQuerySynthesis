import LinearQuerySynthesis.Consistency.Generation.Camp.W12f.Arith
import LinearQuerySynthesis.Refined.GenCostT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Main

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! Supporting definitions and lemmas (`TabW'`, `tz5`, `rt_eq`, `rtBody`, `RtV`, `cE5`, ...). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-- `TabW` specification (`Steps.lean`). -/
def TabW' (F : ℕ → ℕ → ℕ → ℤ) : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → Prog) (K : ℕ), ∀ A b a Zi, 8 ≤ b → A < a → b + a < 2 ^ Zi →
    ∀ n p : ℕ, Triple (fun s => s.reg 0 = n ∧ s.reg 1 = p ∧ ∀ i, s.arr A i = 0) (P A b a)
      (fun s s' => (∀ i, s'.arr A i = F n p i) ∧ (∀ j < b, s'.reg j = s.reg j) ∧
        (∀ B < a, B ≠ A → s'.arr B = s.arr B) ∧ s'.out = s.out)
      (K * BdG n p * cB Zi)

theorem tz5 (n p r i : ℕ) : (WRowT.envWRb n p r).tz 5 i =
    if i < fieldDeg n * fieldDeg n * fieldDeg n then
      GFB.rt n (i / fieldDeg n / fieldDeg n) (i / fieldDeg n % fieldDeg n) (i % fieldDeg n) else 0 := by
  simp [WRowT.envWRb, WRowT.tzRb, WRowT.tzR]

theorem rt_eq (n u v h : ℕ) : GFB.rt n u v h = (((GFB.e n u * GFB.e n v).val / 2 ^ h % 2 : ℕ) : ℤ) :=
  GenS.FieldC.bz_eq _ _

/-- One entry of table 5. -/
def rtBody (b : ℕ) : Prog :=
  .seq (Prog.seqs [.ins (.op .mod (.reg (b + 24)) (.reg (b + 21)) (.reg b)),
    .ins (.op .div (.reg (b + 25)) (.reg (b + 21)) (.reg b)), .ins (.op .mod (.reg (b + 26)) (.reg (b + 25)) (.reg b)),
    .ins (.op .div (.reg (b + 27)) (.reg (b + 25)) (.reg b))]) <|
  .seq (pw2P (b + 27) (b + 28)) <| .seq (.ins (.op .mod (.reg (b + 28)) (.reg (b + 28)) (.reg (b + 4)))) <|
  .seq (pw2P (b + 26) (b + 29)) <| .seq (.ins (.op .mod (.reg (b + 29)) (.reg (b + 29)) (.reg (b + 4)))) <|
  .seq (mulGP (b + 28) (b + 29) (b + 2) (b + 3) (b + 4) (b + 30) (b + 1)) (bitP (b + 30) (b + 24) (b + 22))

/-- The numbers of table 5 in their registers. -/
def RtV (b n : ℕ) (t : St) : Prop :=
  t.reg b = (fieldDeg n : ℤ) ∧ t.reg (b + 1) = ((2 * fieldDeg n + 4 : ℕ) : ℤ) ∧ t.reg (b + 2) = (modulus n : ℤ) ∧
    t.reg (b + 3) = ((modulus n).size : ℤ) ∧ t.reg (b + 4) = ((2 ^ fieldDeg n : ℕ) : ℤ)

/-- The time of one entry of table 5, in units. -/
def cE5 (n : ℕ) : ℕ := 4 + (2 * fieldDeg n + 2) + 1 + (2 * fieldDeg n + 2) + 1 + 30 * (2 * fieldDeg n + 4 + 1) ^ 2 +
  (2 * fieldDeg n + 4)

theorem e_lt (n u : ℕ) : (GFB.e n u).val < 2 ^ fieldDeg n := by
  have := (GFB.e n u).isLt; rwa [_root_.LinearQuerySynthesis.Gen.PrmC.modulus_size, Nat.add_sub_cancel] at this

theorem rtBody_spec {Z b n k : ℕ} (t : St) (_hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hv : RtV b n t) (hk : t.reg (b + 21) = (k : ℤ)) (hkl : k < fieldDeg n * fieldDeg n * fieldDeg n)
    (hkZ : k < 2 ^ Z) :
    let t' := ((rtBody b).run t).val
    t'.reg (b + 22) = GFB.rt n (k / fieldDeg n / fieldDeg n) (k / fieldDeg n % fieldDeg n) (k % fieldDeg n) ∧
      Frm (b + 22) (b + 128) t t' ∧ ((rtBody b).run t).cost ≤ cE5 n * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  obtain ⟨vb, vBv, vF, vFs, vpw⟩ := hv
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hsize := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  have hmZ : 2 ^ fieldDeg n < 2 ^ Z := two_pow_lt (by omega)
  have hmZ' : fieldDeg n < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' _) hmZ.le
  set m := fieldDeg n with hmd
  have hm0 : 0 < m := by omega
  have hh : k % m < m := Nat.mod_lt _ hm0
  have hv' : k / m % m < m := Nat.mod_lt _ hm0
  have hu : k / m / m < m := by
    rw [Nat.div_lt_iff_lt_mul hm0, Nat.div_lt_iff_lt_mul hm0]
    calc k < m * m * m := hkl
      _ = m * m * m := rfl
  have hy : k / m ≤ k := Nat.div_le_self _ _
  have E1 : Ev t (Prog.seqs [.ins (.op .mod (.reg (b + 24)) (.reg (b + 21)) (.reg b)),
      .ins (.op .div (.reg (b + 25)) (.reg (b + 21)) (.reg b)), .ins (.op .mod (.reg (b + 26)) (.reg (b + 25)) (.reg b)),
      .ins (.op .div (.reg (b + 27)) (.reg (b + 25)) (.reg b))])
      ((((t.setReg (b + 24) ((k % m : ℕ) : ℤ)).setReg (b + 25) ((k / m : ℕ) : ℤ)).setReg (b + 26) ((k / m % m : ℕ) : ℤ)).setReg
        (b + 27) ((k / m / m : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
    (opZ Z (by regs; rw [hk, vb]; push_cast; rfl) (by omega) (aok_reg (by omega) hk hkZ) (aok_reg (by omega) vb hmZ')
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hk, vb]; push_cast; rfl) (by omega) (aok_reg (by omega) (by regs; exact hk) hkZ)
      (aok_reg (by omega) (by regs; exact vb) hmZ') (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [vb]; push_cast; rfl) (by omega) (aok_reg (X := k / m) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact vb) hmZ') (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [vb]; push_cast; rfl) (by omega) (aok_reg (X := k / m) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact vb) hmZ') (natAbs_cast_lt (by omega))).seq (Ev.skip _))))
  set t1 := (((t.setReg (b + 24) ((k % m : ℕ) : ℤ)).setReg (b + 25) ((k / m : ℕ) : ℤ)).setReg (b + 26)
    ((k / m % m : ℕ) : ℤ)).setReg (b + 27) ((k / m / m : ℕ) : ℤ) with ht1
  have k1 : ∀ x, x < b + 24 → t1.reg x = t.reg x := fun x hx => by rw [ht1]; regs
  -- `e_u`
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := b + 27) (r := b + 28) (K := k / m / m) t1 (by omega) (by omega)
    (by omega) (by omega) (by rw [ht1]; regs) (by omega)
  set t2 := ((pw2P (b + 27) (b + 28)).run t1).val with ht2
  have t2pw : t2.reg (b + 4) = ((2 ^ m : ℕ) : ℤ) := by rw [w2.1 _ (by omega), k1 _ (by omega)]; exact vpw
  have e2 : Ev t2 (.ins (.op .mod (.reg (b + 28)) (.reg (b + 28)) (.reg (b + 4))))
      (t2.setReg (b + 28) ((GFB.e n (k / m / m)).val : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [w1, t2pw, e_val']; push_cast; rfl) (by omega)
      (aok_reg (by omega) w1 (lt_of_lt_of_le (two_pow_lt hu) hmZ.le)) (aok_reg (by omega) t2pw hmZ)
      (natAbs_cast_lt (lt_trans (e_lt n _) hmZ))
  set t3 := t2.setReg (b + 28) ((GFB.e n (k / m / m)).val : ℤ) with ht3
  have k3 : ∀ x, x < b + 28 → t3.reg x = t1.reg x := fun x hx => by
    rw [ht3, reg_set_ne (by omega), w2.1 x (by omega)]
  -- `e_v`
  obtain ⟨x1, x2, x3⟩ := pw2P_spec (Z := Z) (k := b + 26) (r := b + 29) (K := k / m % m) t3 (by omega) (by omega)
    (by omega) (by omega) (by rw [k3 _ (by omega), ht1]; regs) (by omega)
  set t4 := ((pw2P (b + 26) (b + 29)).run t3).val with ht4
  have t4pw : t4.reg (b + 4) = ((2 ^ m : ℕ) : ℤ) := by
    rw [x2.1 _ (by omega), k3 _ (by omega), k1 _ (by omega)]; exact vpw
  have e4 : Ev t4 (.ins (.op .mod (.reg (b + 29)) (.reg (b + 29)) (.reg (b + 4))))
      (t4.setReg (b + 29) ((GFB.e n (k / m % m)).val : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [x1, t4pw, e_val']; push_cast; rfl) (by omega)
      (aok_reg (by omega) x1 (lt_of_lt_of_le (two_pow_lt hv') hmZ.le)) (aok_reg (by omega) t4pw hmZ)
      (natAbs_cast_lt (lt_trans (e_lt n _) hmZ))
  set t5 := t4.setReg (b + 29) ((GFB.e n (k / m % m)).val : ℤ) with ht5
  have k5 : ∀ x, x < b + 28 → t5.reg x = t1.reg x := fun x hx => by
    rw [ht5, reg_set_ne (by omega), x2.1 x (by omega), k3 x (by omega)]
  have t528 : t5.reg (b + 28) = ((GFB.e n (k / m / m)).val : ℤ) := by
    rw [ht5, reg_set_ne (by omega), x2.1 _ (by omega), ht3]; regs
  -- the product
  obtain ⟨q1, q2, q3⟩ := mulGP_spec (Z := Z) (x := b + 28) (y := b + 29) (f := b + 2) (fs := b + 3) (pw := b + 4)
    (c := b + 30) (B := b + 1) (X := (GFB.e n (k / m / m)).val) (Y := (GFB.e n (k / m % m)).val) (F := modulus n)
    (Bv := 2 * m + 4) t5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) t528 (by rw [ht5]; regs)
    (by rw [k5 _ (by omega), k1 _ (by omega)]; exact vF) (by rw [k5 _ (by omega), k1 _ (by omega)]; exact vFs)
    (by rw [k5 _ (by omega), k1 _ (by omega), hsize, Nat.add_sub_cancel]; exact vpw)
    (by rw [k5 _ (by omega), k1 _ (by omega)]; exact vBv)
    (by have := (findIrr_spec (one_le_fieldDeg n)).1; intro h; rw [modulus] at h; rw [h] at this; simp at this)
    (GFB.e n _).isLt (GFB.e n _).isLt (by omega) (by omega)
  rw [fld_mul_val] at q1
  set t6 := ((mulGP (b + 28) (b + 29) (b + 2) (b + 3) (b + 4) (b + 30) (b + 1)).run t5).val with ht6
  have hXv : (GFB.e n (k / m / m) * GFB.e n (k / m % m)).val < 2 ^ m := by
    have := (GFB.e n (k / m / m) * GFB.e n (k / m % m)).isLt; rwa [hsize, Nat.add_sub_cancel] at this
  obtain ⟨b1, b2, b3⟩ := bitP_spec (Z := Z) (x := b + 30) (h := b + 24) (c := b + 22)
    (X := (GFB.e n (k / m / m) * GFB.e n (k / m % m)).val) (H := k % m) t6 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) q1 (by rw [q2.1 _ (by omega), k5 _ (by omega), ht1]; regs) (by omega) (by omega)
  have E : Ev t (rtBody b) ((bitP (b + 30) (b + 24) (b + 22)).run t6).val
      (uC Z + (uC Z + (uC Z + (uC Z + 0))) + ((2 * (k / m / m) + 2) * uC Z + (uC Z + ((2 * (k / m % m) + 2) * uC Z +
        (uC Z + (30 * (2 * m + 4 + 1) ^ 2 * uC Z + (2 * (k % m) + 4) * uC Z)))))) :=
    E1.seq ((Ev.of w3).seq (e2.seq ((Ev.of x3).seq (e4.seq ((Ev.of q3).seq (Ev.of b3))))))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by rw [b1, rt_eq], ?_, E.2.trans ?_⟩
  · exact ((((((((Frm.set (s := t) (lo := b + 22) (hi := b + 128) (r := b + 24) (x := _) (by omega) (by omega)).set'
      (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).trans
      (w2.mono (by omega) (by omega))).set' (by omega) (by omega)).trans (x2.mono (by omega) (by omega))).set'
      (by omega) (by omega) |>.trans (q2.mono (by omega) (by omega))).trans (b2.mono (by omega) (by omega))
  · have a1 : (2 * (k / m / m) + 2) * uC Z ≤ (2 * m + 2) * uC Z := Nat.mul_le_mul_right _ (by omega)
    have a2 : (2 * (k / m % m) + 2) * uC Z ≤ (2 * m + 2) * uC Z := Nat.mul_le_mul_right _ (by omega)
    have a3 : (2 * (k % m) + 4) * uC Z ≤ (2 * m + 4) * uC Z := Nat.mul_le_mul_right _ (by omega)
    unfold cE5
    have e : (4 + (2 * m + 2) + 1 + (2 * m + 2) + 1 + 30 * (2 * m + 4 + 1) ^ 2 + (2 * m + 4)) * uC Z =
        uC Z + (uC Z + (uC Z + (uC Z + 0))) + ((2 * m + 2) * uC Z + (uC Z + ((2 * m + 2) * uC Z +
        (uC Z + (30 * (2 * m + 4 + 1) ^ 2 * uC Z + (2 * m + 4) * uC Z))))) := by ring
    rw [e]; omega

/-- **The program of table 5.** -/
def rtP (A b : ℕ) : Prog :=
  .seq (prmA b) (.seq (Prog.seqs [.ins (.op .mul (.reg (b + 14)) (.reg b) (.reg b)),
    .ins (.op .mul (.reg (b + 14)) (.reg (b + 14)) (.reg b))]) (wrLoop A (b + 21) (b + 22) (b + 14) (rtBody b)))

/-- The invariant of the writer of table 5. -/
def RInv (b a A n : ℕ) (s0 t : St) : Prop :=
  RtV b n t ∧ (∀ j < b, t.reg j = s0.reg j) ∧ (∀ B < a, B ≠ A → t.arr B = s0.arr B) ∧ t.out = s0.out

theorem RtV.frm {b n : ℕ} {t t' : St} (h : RtV b n t) (hf : ∀ j, j < b + 5 → t'.reg j = t.reg j) : RtV b n t' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  exact ⟨by rw [hf b (by omega)]; exact h0, by rw [hf _ (by omega)]; exact h1, by rw [hf _ (by omega)]; exact h2,
    by rw [hf _ (by omega)]; exact h3, by rw [hf _ (by omega)]; exact h4⟩

theorem rt_bit (n u v h : ℕ) : (GFB.rt n u v h).natAbs < 2 ^ 1 := by rw [rt_eq]; exact bit_lt

theorem cube_lt {n Z : ℕ} (h : 4 * n + 20 ≤ Z) : fieldDeg n * fieldDeg n * fieldDeg n < 2 ^ Z := by
  have hm := fieldDeg_le n
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : fieldDeg n * fieldDeg n * fieldDeg n ≤ 2 ^ n * 2 ^ n * 2 ^ n := by gcongr <;> omega
  have h3 : 2 ^ n * 2 ^ n * 2 ^ n < 2 ^ Z := by
    rw [← pow_add, ← pow_add]; exact two_pow_lt (by omega)
  omega

/-- The time of table 5 in units. -/
def Tot5 (n : ℕ) : ℕ :=
  costA n + 2 + (1 + fieldDeg n * fieldDeg n * fieldDeg n * (3 + cE5 n))

theorem rt_main {Z A b a n p : ℕ} (r : ℕ) (s0 : St) (hb : 8 ≤ b) (hA : A < a) (hbZ : b + 128 < 2 ^ Z) (haZ : a < 2 ^ Z)
    (hnZ : 4 * n + 20 ≤ Z) (h0 : s0.reg 0 = (n : ℤ)) (_h1 : s0.reg 1 = (p : ℤ)) (hz : ∀ i, s0.arr A i = 0) :
    (∀ i, ((rtP A b).run s0).val.arr A i = (WRowT.envWRb n p r).tz 5 i) ∧
      (∀ j < b, ((rtP A b).run s0).val.reg j = s0.reg j) ∧
      (∀ B < a, B ≠ A → ((rtP A b).run s0).val.arr B = s0.arr B) ∧ ((rtP A b).run s0).val.out = s0.out ∧
      ((rtP A b).run s0).cost ≤ Tot5 n * uC Z := by
  have hZ8 := Z_ge_8 hbZ
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hc := cube_lt hnZ
  obtain ⟨a0, a1, a2, a3, a4, -, af, ac⟩ := prmA_spec (Z := Z) (b := b) (n := n) s0 hb hbZ hnZ h0
  set s1 := ((prmA b).run s0).val with hs1
  set m := fieldDeg n with hmd
  have hmm : m * m < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hc
  have hmZ : m < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hmm
  have e1 : Ev s1 (Prog.seqs [.ins (.op .mul (.reg (b + 14)) (.reg b) (.reg b)),
      .ins (.op .mul (.reg (b + 14)) (.reg (b + 14)) (.reg b))])
      ((s1.setReg (b + 14) ((m * m : ℕ) : ℤ)).setReg (b + 14) ((m * m * m : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (opZ Z (by regs; rw [a0]; push_cast; rfl) (by omega) (aok_reg (by omega) a0 hmZ) (aok_reg (by omega) a0 hmZ)
      (natAbs_cast_lt hmm)).seq
    ((opZ Z (by regs; rw [a0]; push_cast; rfl) (by omega) (aok_reg (X := m * m) (by omega) (by regs) hmm)
      (aok_reg (by omega) (by regs; exact a0) hmZ) (natAbs_cast_lt hc)).seq (Ev.skip _))
  set s2 := (s1.setReg (b + 14) ((m * m : ℕ) : ℤ)).setReg (b + 14) ((m * m * m : ℕ) : ℤ) with hs2
  have I2 : RInv b a A n s0 s2 :=
    ⟨RtV.frm (t := s1) ⟨a0, a1, a2, a3, a4⟩ (fun j hj => by rw [hs2]; regs) ,
      fun j hj => by rw [hs2]; regs; exact af.1 j (by omega), fun B _ _ => by rw [hs2]; simp [af.2.1],
      by rw [hs2]; simp [af.2.2]⟩
  have W := wrLoop_spec A (b + 21) (b + 22) (b + 14) (rtBody b) (m * m * m) Z 1 (cE5 n * uC Z)
    (fun k => GFB.rt n (k / m / m) (k / m % m) (k % m)) (RInv b a A n s0) (by omega) (by omega)
    (by omega) (by omega) (by omega) hc (by omega) (fun k _ => rt_bit n _ _ _)
    (fun t i x h => ⟨h.1, h.2.1, fun B hB hBA => by rw [setArr_arr_ne hBA]; exact h.2.2.1 B hB hBA, h.2.2.2⟩)
    (fun t x h => ⟨h.1.frm (fun j hj => reg_set_ne (by omega)), fun j hj => by rw [reg_set_ne (by omega)]; exact h.2.1 j hj,
      h.2.2.1, h.2.2.2⟩)
    (fun k hk t ⟨ht, htk⟩ => by
      obtain ⟨e1, e2, e3⟩ := rtBody_spec (Z := Z) (b := b) (n := n) (k := k) t hb hbZ hnZ ht.1 htk hk (by omega)
      refine ⟨⟨⟨ht.1.frm (fun j hj => e2.1 j (by omega)), fun j hj => by rw [e2.1 j (by omega)]; exact ht.2.1 j hj,
        fun B hB hBA => by rw [e2.2.1]; exact ht.2.2.1 B hB hBA, by rw [e2.2.2]; exact ht.2.2.2⟩,
        by rw [e2.1 _ (by omega)]; exact htk, e1, by rw [e2.2.1]⟩, e3⟩)
  obtain ⟨⟨J3, A3⟩, c3⟩ := W s2 ⟨I2, by rw [hs2]; regs, fun i => by rw [hs2]; simp [af.2.1, hz]⟩
  have E : Ev s0 (rtP A b) ((wrLoop A (b + 21) (b + 22) (b + 14) (rtBody b)).run s2).val
      (costA n * uC Z + ((uC Z + (uC Z + 0)) +
        ((3 * Z + 4) + m * m * m * (3 * cB Z + cE5 n * uC Z + 10 * Z + 2 * 1 + 8)))) :=
    (Ev.of ac).seq (e1.seq (Ev.of c3))
  rw [E.1]
  refine ⟨fun i => ?_, J3.2.1, J3.2.2.1, J3.2.2.2, E.2.trans ?_⟩
  · rw [A3 i, tz5]
  · have w := wr_cost (Z := Z) (len := m * m * m) (c := cE5 n)
    unfold Tot5
    have e : (costA n + 2 + (1 + m * m * m * (3 + cE5 n))) * uC Z =
        costA n * uC Z + ((uC Z + (uC Z + 0)) + (1 + m * m * m * (3 + cE5 n)) * uC Z) := by ring
    rw [e]; omega

theorem Tot5_le (n p : ℕ) : Tot5 n ≤ 3000 * ((2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2) := by
  have hm := fieldDeg_le n
  have hm1 := one_le_fieldDeg n
  have cA := costA_le n
  have hN1 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ Nat.one_le_two_pow
  have hp1 : 1 ≤ (n + p + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk1 : 1 ≤ n + 1 := by omega
  have hc5 : 3 + cE5 n ≤ 1500 * (n + 1) ^ 2 := by
    have : 2 * fieldDeg n + 4 + 1 ≤ 7 * (n + 1) := by omega
    have h2 : (2 * fieldDeg n + 4 + 1) ^ 2 ≤ (7 * (n + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    unfold cE5; nlinarith
  have hcube : fieldDeg n * fieldDeg n * fieldDeg n ≤ (n + 1) ^ 3 := by
    calc fieldDeg n * fieldDeg n * fieldDeg n ≤ (n + 1) * (n + 1) * (n + 1) := by gcongr
      _ = (n + 1) ^ 3 := by ring
  generalize hX : (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 = X
  have hX12 : (n + 1) ^ 12 ≤ X := by
    rw [← hX]
    calc (n + 1) ^ 12 = 1 * (n + 1) ^ 12 * 1 := by ring
      _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_right _ hN1) hp1
  have hX2 : (2 ^ n) ^ 2 * (n + 1) ^ 2 ≤ X := by
    rw [← hX]
    calc (2 ^ n) ^ 2 * (n + 1) ^ 2 = (2 ^ n) ^ 2 * (n + 1) ^ 2 * 1 := by ring
      _ ≤ (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk1 (by norm_num))) hp1
  have q1 : fieldDeg n * fieldDeg n * fieldDeg n * (3 + cE5 n) ≤ 1500 * X := by
    calc _ ≤ (n + 1) ^ 3 * (1500 * (n + 1) ^ 2) := Nat.mul_le_mul hcube hc5
      _ = 1500 * (n + 1) ^ 5 := by ring
      _ ≤ 1500 * X := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hk1 (by norm_num)).trans hX12)
  have q3 : 1 ≤ X := le_trans (Nat.one_le_pow _ _ hk1) hX12
  unfold Tot5; omega

/--  **The field table of `envWRb`** (`WRbFieldTab` in its `TabW` form, for every `R`). -/
theorem rtTab (R : ℕ → ℕ → ℕ) : TabW' (fun n p i => (WRowT.envWRb n p (R n p)).tz 5 i) := by
  refine ⟨fun A b _ => rtP A b, 2 * 117 ^ 2 * 3000, fun A b a Zi hb hA hZi n p s ⟨h0, h1, hz⟩ => ?_⟩
  obtain ⟨w1, w2, w3, -⟩ := width_facts b a Zi n p hZi
  obtain ⟨t1, t2, t3, t4, tc⟩ := rt_main (A := A) (a := a) (p := p) (R n p) s hb hA w1 w2 w3 h0 h1 hz
  refine ⟨⟨t1, t2, t3, t4⟩, tc.trans ?_⟩
  have hT := Tot5_le n p
  have hU := uC_le Zi (vA2 n p) (_root_.LinearQuerySynthesis.IBC.W12f.v_pos n p)
  have hB : (2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2 ≤ BdG n p := by
    unfold BdG; exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  calc Tot5 n * uC (Zi + 8 * vA2 n p + 50) ≤ (3000 * ((2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2)) *
        (2 * 117 ^ 2 * vA2 n p ^ 2 * cB Zi) := Nat.mul_le_mul hT hU
    _ = 2 * 117 ^ 2 * 3000 * ((2 ^ n) ^ 2 * (n + 1) ^ 12 * (n + p + 1) ^ 2 * vA2 n p ^ 2) * cB Zi := by ring
    _ ≤ 2 * 117 ^ 2 * 3000 * BdG n p * cB Zi := by gcongr

end W1y

end IBC

end LinearQuerySynthesis

