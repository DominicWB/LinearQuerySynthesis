import LinearQuerySynthesis.Refined.GenCostT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Prm3

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
With the numbers of `prmP b` in their registers (`PrmV`) and the table index `k` in register `b + 21`,
`caBody b` puts `caF n p r (k / S7) (k % S7)` into register `b + 22`: the level `i = k / S7` and offset
`z = k % S7`, the number `s = s_{i+1}` (`siP`), the digits `h = z % m`, `κ = z / m % (s+1)`,
`j = z / m / (s+1)`, the power `lab j ^ κ` (`gpowP`) and its bit `h` (`bitP`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-! ### The level and the number `s` of an entry -/

/-- `i := k / S`, `z := k % S`, `s := s_{i+1}` (registers `b + 24, b + 25, b + 26`). -/
def headP (b S : ℕ) : Prog :=
  .seq (Prog.seqs [.ins (.op .div (.reg (b + 24)) (.reg (b + 21)) (.reg S)),
    .ins (.op .mod (.reg (b + 25)) (.reg (b + 21)) (.reg S))]) (siP (b + 24) (b + 6) (b + 5) (b + 26))

theorem headP_spec {Z b S n p k Sv : ℕ} (t : St) (_hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hVB : VB n p < 2 ^ Z) (hS : b ≤ S) (hS' : S < b + 20) (hv : PrmV b n p t) (hk : t.reg (b + 21) = (k : ℤ))
    (hSv : t.reg S = (Sv : ℤ)) (hkl : k < Prm.J n * Sv) (hSZ : Sv < 2 ^ Z) (hlZ : Prm.J n * Sv < 2 ^ Z) :
    let t' := ((headP b S).run t).val
    t'.reg (b + 24) = ((k / Sv : ℕ) : ℤ) ∧ t'.reg (b + 25) = ((k % Sv : ℕ) : ℤ) ∧
      t'.reg (b + 26) = (Prm.s n (k / Sv + 1) : ℤ) ∧ Frm (b + 24) (b + 31) t t' ∧ k / Sv < Prm.J n ∧
      ((headP b S).run t).cost ≤ (5 * Prm.J n + 7) * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le (show 9 ≤ Z by omega); simpa using this
  have hV := P6_le_VB n p
  obtain ⟨d1, -⟩ := P6_facts n p
  have hS0 : 0 < Sv := by
    rcases Nat.eq_zero_or_pos Sv with h | h
    · rw [h, Nat.mul_zero] at hkl; omega
    · exact h
  have hkZ : k < 2 ^ Z := by omega
  have hkS : k / Sv < Prm.J n := by rw [Nat.div_lt_iff_lt_mul hS0]; exact hkl
  have hmod : k % Sv < Sv := Nat.mod_lt _ hS0
  obtain ⟨v0, v1, -, -, -, -, -, v5, v6, -⟩ := hv
  have e1 : Ev t (Prog.seqs [.ins (.op .div (.reg (b + 24)) (.reg (b + 21)) (.reg S)),
      .ins (.op .mod (.reg (b + 25)) (.reg (b + 21)) (.reg S))])
      ((t.setReg (b + 24) ((k / Sv : ℕ) : ℤ)).setReg (b + 25) ((k % Sv : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (opZ Z (by regs; rw [hk, hSv]; push_cast; rfl) (by omega) (aok_reg (by omega) hk hkZ) (aok_reg (by omega) hSv hSZ)
      (natAbs_cast_lt (by have := Nat.div_le_self k Sv; omega))).seq
    ((opZ Z (by regs; rw [hk, hSv]; push_cast; rfl) (by omega) (aok_reg (by omega) (by regs; exact hk) hkZ)
      (aok_reg (by omega) (by regs; exact hSv) hSZ) (natAbs_cast_lt (by omega))).seq (Ev.skip _))
  set t1 := (t.setReg (b + 24) ((k / Sv : ℕ) : ℤ)).setReg (b + 25) ((k % Sv : ℕ) : ℤ) with ht1
  have hNZ : 2 ^ n < 2 ^ Z := by
    have : 2 ^ n ≤ (Prm.J n + 1) * 2 ^ (n + 1) := le_trans (two_pow_le (by omega))
      (Nat.le_mul_of_pos_left _ (by omega))
    omega
  obtain ⟨s1, s2, s3⟩ := siP_spec (Z := Z) (ii := b + 24) (jj := b + 6) (nn := b + 5) (c := b + 26) (n := n)
    (I := k / Sv) t1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [ht1]; regs) (by rw [ht1]; regs; exact v6) (by rw [ht1]; regs; exact v5) (by omega) (by omega) hNZ
  have E : Ev t (headP b S) ((siP (b + 24) (b + 6) (b + 5) (b + 26)).run t1).val
      (uC Z + (uC Z + 0) + (5 * Prm.J n + 5) * uC Z) := e1.seq (Ev.of s3)
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by rw [s2.1 _ (by omega), ht1]; regs, by rw [s2.1 _ (by omega), ht1]; regs, s1,
    ((Frm.set (by omega) (by omega)).set' (by omega) (by omega)).trans (s2.mono (by omega) (by omega)), hkS,
    E.2.trans (le_of_eq (by ring))⟩

theorem lab_val' (n j : ℕ) : (DecC.lab n j).val = (j + 1) % 2 ^ fieldDeg n := by
  rw [GenS.FieldC.lab_val, GenS.FieldC.fP, _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size, Nat.add_sub_cancel]

theorem len_lt_G {x y : ℕ} (h : y ≤ 2 * x + 1) : y < 2 ^ Gf x := by
  have := Nat.le_pow_clog (b := 2) (by norm_num) (x + 1)
  unfold Gf; rw [pow_succ]; omega

/-! ### Table 7 (`ca`) -/

/-- The digits of an entry of `ca`. -/
def caMid (b : ℕ) : Prog := Prog.seqs [
  .ins (.op .mod (.reg (b + 31)) (.reg (b + 25)) (.reg b)), .ins (.op .div (.reg (b + 32)) (.reg (b + 25)) (.reg b)),
  .ins (.op .add (.reg (b + 33)) (.reg (b + 26)) (.imm 1)), .ins (.op .mod (.reg (b + 34)) (.reg (b + 32)) (.reg (b + 33))),
  .ins (.op .div (.reg (b + 35)) (.reg (b + 32)) (.reg (b + 33))), .ins (.op .add (.reg (b + 36)) (.reg (b + 35)) (.imm 1)),
  .ins (.op .mod (.reg (b + 36)) (.reg (b + 36)) (.reg (b + 4)))]

/-- **One entry of `ca`.** -/
def caBody (b : ℕ) : Prog :=
  .seq (headP b (b + 12)) (.seq (caMid b) (.seq (gpowP (b + 36) (b + 34) (b + 2) (b + 3) (b + 4) (b + 37) (b + 1) (b + 18))
    (bitP (b + 37) (b + 31) (b + 22))))

/-- The time of one entry of `ca`, in units. -/
def cE7 (n : ℕ) : ℕ :=
  5 * Prm.J n + 14 + (Gf (Prm.J n * WRowT.S7 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) + (2 * fieldDeg n + 4)

theorem caMid_spec {Z b z s m : ℕ} (t : St) (hbZ : b + 128 < 2 ^ Z) (hm : t.reg b = (m : ℤ))
    (hz : t.reg (b + 25) = (z : ℤ)) (hs : t.reg (b + 26) = (s : ℤ)) (hpw : t.reg (b + 4) = ((2 ^ m : ℕ) : ℤ))
    (hzZ : z + 1 < 2 ^ Z) (hsZ : s + 1 < 2 ^ Z) (hmZ : 2 ^ m < 2 ^ Z) (hm1 : 1 ≤ m) :
    let t' := ((caMid b).run t).val
    t'.reg (b + 31) = ((z % m : ℕ) : ℤ) ∧ t'.reg (b + 34) = ((z / m % (s + 1) : ℕ) : ℤ) ∧
      t'.reg (b + 36) = (((z / m / (s + 1) + 1) % 2 ^ m : ℕ) : ℤ) ∧ Frm (b + 31) (b + 37) t t' ∧
      ((caMid b).run t).cost ≤ 7 * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le (show 2 ≤ Z by omega); simpa using this
  have hmZ' : m < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' m) hmZ.le
  have hy : z / m ≤ z := Nat.div_le_self _ _
  have hj : z / m / (s + 1) ≤ z := le_trans (Nat.div_le_self _ _) hy
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos _
  have E : Ev t (caMid b) (((((((t.setReg (b + 31) ((z % m : ℕ) : ℤ)).setReg (b + 32) ((z / m : ℕ) : ℤ)).setReg (b + 33)
      ((s + 1 : ℕ) : ℤ)).setReg (b + 34) ((z / m % (s + 1) : ℕ) : ℤ)).setReg (b + 35) ((z / m / (s + 1) : ℕ) : ℤ)).setReg
      (b + 36) ((z / m / (s + 1) + 1 : ℕ) : ℤ)).setReg (b + 36) (((z / m / (s + 1) + 1) % 2 ^ m : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0))))))) :=
    (opZ Z (by regs; rw [hz, hm]; push_cast; rfl) (by omega) (aok_reg (by omega) hz (by omega)) (aok_reg (by omega) hm hmZ')
      (natAbs_cast_lt (by have := Nat.mod_lt z (show 0 < m by omega); omega))).seq
    ((opZ Z (by regs; rw [hz, hm]; push_cast; rfl) (by omega) (aok_reg (by omega) (by regs; exact hz) (by omega))
      (aok_reg (by omega) (by regs; exact hm) hmZ') (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hs]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact hs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt hsZ)).seq
    ((opZ Z (by regs; push_cast; rfl) (by omega) (aok_reg (X := z / m) (by omega) (by regs) (by omega))
      (aok_reg (X := s + 1) (by omega) (by regs) hsZ)
      (natAbs_cast_lt (by have := Nat.mod_lt (z / m) (show 0 < s + 1 by omega); omega))).seq
    ((opZ Z (by regs; push_cast; rfl) (by omega) (aok_reg (X := z / m) (by omega) (by regs) (by omega))
      (aok_reg (X := s + 1) (by omega) (by regs) hsZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := z / m / (s + 1)) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hpw]; push_cast; rfl) (by omega)
      (aok_reg (X := z / m / (s + 1) + 1) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hpw) hmZ)
      (natAbs_cast_lt (by have := Nat.mod_lt (z / m / (s + 1) + 1) hpos; omega))).seq (Ev.skip _)))))))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by regs, by regs, by regs, ?_, E.2.trans (by omega)⟩
  exact ((((((Frm.set (s := t) (lo := b + 31) (hi := b + 37) (r := b + 31) (x := _) (by omega) (by omega)).set'
    (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set'
    (by omega) (by omega)).set' (by omega) (by omega)

theorem s_le (n i : ℕ) : Prm.s n (i + 1) ≤ 2 ^ n := by
  rw [s_eq]; exact le_trans (Nat.div_le_self _ _) (itS_le n _)

theorem caF_eq (n p r i z : ℕ) : WRowT.caF n p r i z =
    ((((DecC.lab n (z / fieldDeg n / (Prm.s n (i + 1) + 1))) ^ (z / fieldDeg n % (Prm.s n (i + 1) + 1))).val /
      2 ^ (z % fieldDeg n) % 2 : ℕ) : ℤ) := by
  unfold WRowT.caF; exact GenS.FieldC.bz_eq _ _

theorem caBody_spec {Z b n p k : ℕ} (r : ℕ) (t : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hVB : VB n p < 2 ^ Z) (hv : PrmV b n p t) (hk : t.reg (b + 21) = (k : ℤ)) (hkl : k < Prm.J n * WRowT.S7 n) :
    let t' := ((caBody b).run t).val
    t'.reg (b + 22) = WRowT.caF n p r (k / WRowT.S7 n) (k % WRowT.S7 n) ∧ Frm (b + 22) (b + 128) t t' ∧
      ((caBody b).run t).cost ≤ cE7 n * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have hV := P6_le_VB n p
  obtain ⟨-, -, -, -, -, d6, -, -, d9, -, -, -⟩ := P6_facts n p
  have hS7 : WRowT.S7 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n := rfl
  rw [← hS7] at d6 d9
  have hv' := hv
  obtain ⟨-, -, vb, vBv, vF, vFs, vpw, -, -, -, -, -, v12, -, -, -, -, -, v18, -⟩ := hv'
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hJ1 : 1 ≤ Prm.J n := by
    rcases Nat.eq_zero_or_pos (Prm.J n) with h | h
    · rw [h, Nat.zero_mul] at hkl; omega
    · exact h
  have hSl : WRowT.S7 n ≤ Prm.J n * WRowT.S7 n := Nat.le_mul_of_pos_left _ hJ1
  have hmZ : 2 ^ fieldDeg n < 2 ^ Z := two_pow_lt (by omega)
  have hBz : 2 ^ (2 * fieldDeg n + 4) < 2 ^ Z := two_pow_lt (by omega)
  have hsize := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  -- the level and `s`
  obtain ⟨h24, h25, h26, f1, hiJ, c1⟩ := headP_spec (Z := Z) (b := b) (S := b + 12) (n := n) (p := p) (k := k)
    (Sv := WRowT.S7 n) t hb hbZ hnZ hVB (by omega) (by omega) hv hk v12 hkl (by omega) (by omega)
  set t1 := ((headP b (b + 12)).run t).val with ht1
  set i := k / WRowT.S7 n with hi
  set z := k % WRowT.S7 n with hz
  have hS0 : 0 < WRowT.S7 n := by
    rcases Nat.eq_zero_or_pos (WRowT.S7 n) with h | h
    · rw [h, Nat.mul_zero] at hkl; omega
    · exact h
  have hzS : z < WRowT.S7 n := Nat.mod_lt _ hS0
  have hsN := s_le n i
  have hN1 : 2 ^ (n + 1) < 2 ^ Z := two_pow_lt (by omega)
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hzZ' : z + 1 < 2 ^ Z := by
    have a1 : z < WRowT.S7 n := hzS
    have a2 : WRowT.S7 n + 1 ≤ P6 n p := d6
    omega
  have hsZ' : Prm.s n (i + 1) + 1 < 2 ^ Z := by omega
  -- the digits
  obtain ⟨m31, m34, m36, f2, c2⟩ := caMid_spec (Z := Z) (b := b) (z := z) (s := Prm.s n (i + 1)) (m := fieldDeg n)
    t1 hbZ (by rw [f1.1 b (by omega)]; exact vb) h25 h26 (by rw [f1.1 (b + 4) (by omega)]; exact vpw) hzZ'
    hsZ' hmZ hm1
  set t2 := ((caMid b).run t1).val with ht2
  set sv := Prm.s n (i + 1) with hsv
  set j := z / fieldDeg n / (sv + 1) with hj
  set K := z / fieldDeg n % (sv + 1) with hK
  have k2 : ∀ x, x < b + 24 → t2.reg x = t.reg x := fun x hx => by rw [f2.1 x (by omega), f1.1 x (by omega)]
  have hKz : K ≤ z := le_trans (Nat.mod_le _ _) (Nat.div_le_self _ _)
  -- the power
  obtain ⟨g1, g2, g3⟩ := gpowP_spec (Z := Z) (x := b + 36) (k := b + 34) (f := b + 2) (fs := b + 3) (pw := b + 4)
    (c := b + 37) (B := b + 1) (G := b + 18) (K := K) (Bv := 2 * fieldDeg n + 4) (Gv := Gf (Prm.J n * WRowT.S7 n))
    (n := n) (DecC.lab n j) t2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [m36, lab_val']) m34 (by rw [k2 _ (by omega)]; exact vF) (by rw [k2 _ (by omega)]; exact vFs)
    (by rw [k2 _ (by omega), hsize, Nat.add_sub_cancel]; exact vpw) (by rw [k2 _ (by omega)]; exact vBv)
    (by rw [k2 _ (by omega)]; exact v18) (len_lt_G (by omega)) (by omega)
    (by have := clog_le_self (Prm.J n * WRowT.S7 n + 1); unfold Gf; omega) (by omega) (by omega)
  set t3 := ((gpowP (b + 36) (b + 34) (b + 2) (b + 3) (b + 4) (b + 37) (b + 1) (b + 18)).run t2).val with ht3
  have hXv : (DecC.lab n j ^ K).val < 2 ^ fieldDeg n := by
    have := (DecC.lab n j ^ K).isLt; rwa [hsize, Nat.add_sub_cancel] at this
  have hhm : z % fieldDeg n < fieldDeg n := Nat.mod_lt _ (by omega)
  obtain ⟨b1, b2, b3⟩ := bitP_spec (Z := Z) (x := b + 37) (h := b + 31) (c := b + 22) (X := (DecC.lab n j ^ K).val)
    (H := z % fieldDeg n) t3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g1
    (by rw [g2.1 (b + 31) (by omega)]; exact m31) (by omega) (by omega)
  have E : Ev t (caBody b) ((bitP (b + 37) (b + 31) (b + 22)).run t3).val
      ((5 * Prm.J n + 7) * uC Z + (7 * uC Z + ((Gf (Prm.J n * WRowT.S7 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) *
        uC Z + (2 * (z % fieldDeg n) + 4) * uC Z))) :=
    (Ev.of c1).seq ((Ev.of c2).seq ((Ev.of g3).seq (Ev.of b3)))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by rw [b1, caF_eq], ?_, E.2.trans ?_⟩
  · exact (((f1.mono (by omega) (by omega)).trans (f2.mono (by omega) (by omega))).trans
      (g2.mono (by omega) (by omega))).trans (b2.mono (by omega) (by omega))
  · have : (2 * (z % fieldDeg n) + 4) * uC Z ≤ (2 * fieldDeg n + 4) * uC Z := Nat.mul_le_mul_right _ (by omega)
    unfold cE7
    have e : (5 * Prm.J n + 14 + (Gf (Prm.J n * WRowT.S7 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) +
        (2 * fieldDeg n + 4)) * uC Z = (5 * Prm.J n + 7) * uC Z + (7 * uC Z +
        ((Gf (Prm.J n * WRowT.S7 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) * uC Z + (2 * fieldDeg n + 4) * uC Z)) := by
      ring
    rw [e]; omega

end W1y

end IBC

end LinearQuerySynthesis
