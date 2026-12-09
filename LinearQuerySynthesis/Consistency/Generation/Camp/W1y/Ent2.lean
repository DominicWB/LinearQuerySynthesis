import LinearQuerySynthesis.Refined.GenCostT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Ent1

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `bnBody b`: `bnF n p r (k / S6) (k % S6)` = bit `z/s % m` of `lab (z % s) ^ (2 (z/s/m) + 1)`;
* `cmBody b`: `cmF n p r (k / S8) (k % S8)` = bit `z % m` of `lab j ^ β · e v` (`mulGP` for the product).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-! ### Table 6 (`bn`) -/

/-- The digits of an entry of `bn`. -/
def bnMid (b : ℕ) : Prog := Prog.seqs [
  .ins (.op .mod (.reg (b + 31)) (.reg (b + 25)) (.reg (b + 26))),
  .ins (.op .div (.reg (b + 32)) (.reg (b + 25)) (.reg (b + 26))),
  .ins (.op .mod (.reg (b + 33)) (.reg (b + 32)) (.reg b)), .ins (.op .div (.reg (b + 34)) (.reg (b + 32)) (.reg b)),
  .ins (.op .add (.reg (b + 35)) (.reg (b + 34)) (.reg (b + 34))), .ins (.op .add (.reg (b + 35)) (.reg (b + 35)) (.imm 1)),
  .ins (.op .add (.reg (b + 36)) (.reg (b + 31)) (.imm 1)), .ins (.op .mod (.reg (b + 36)) (.reg (b + 36)) (.reg (b + 4)))]

/-- **One entry of `bn`.** -/
def bnBody (b : ℕ) : Prog :=
  .seq (headP b (b + 11)) (.seq (bnMid b) (.seq (gpowP (b + 36) (b + 35) (b + 2) (b + 3) (b + 4) (b + 37) (b + 1) (b + 17))
    (bitP (b + 37) (b + 33) (b + 22))))

/-- The time of one entry of `bn`, in units. -/
def cE6 (n p : ℕ) : ℕ :=
  5 * Prm.J n + 15 + (Gf (Prm.J n * WRowT.S6 n p) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) + (2 * fieldDeg n + 4)

theorem bnMid_spec {Z b z s m : ℕ} (t : St) (hbZ : b + 128 < 2 ^ Z) (hm : t.reg b = (m : ℤ))
    (hz : t.reg (b + 25) = (z : ℤ)) (hs : t.reg (b + 26) = (s : ℤ)) (hpw : t.reg (b + 4) = ((2 ^ m : ℕ) : ℤ))
    (hzZ : 2 * z + 2 < 2 ^ Z) (hsZ : s < 2 ^ Z) (hmZ : 2 ^ m < 2 ^ Z) (hm1 : 1 ≤ m) :
    let t' := ((bnMid b).run t).val
    t'.reg (b + 33) = ((z / s % m : ℕ) : ℤ) ∧ t'.reg (b + 35) = ((2 * (z / s / m) + 1 : ℕ) : ℤ) ∧
      t'.reg (b + 36) = (((z % s + 1) % 2 ^ m : ℕ) : ℤ) ∧ Frm (b + 31) (b + 37) t t' ∧
      ((bnMid b).run t).cost ≤ 8 * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le (show 2 ≤ Z by omega); simpa using this
  have hmZ' : m < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' m) hmZ.le
  have hy : z / s ≤ z := Nat.div_le_self _ _
  have hu : z / s / m ≤ z := le_trans (Nat.div_le_self _ _) hy
  have hj : z % s ≤ z := Nat.mod_le _ _
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos _
  have E : Ev t (bnMid b) ((((((((t.setReg (b + 31) ((z % s : ℕ) : ℤ)).setReg (b + 32) ((z / s : ℕ) : ℤ)).setReg (b + 33)
      ((z / s % m : ℕ) : ℤ)).setReg (b + 34) ((z / s / m : ℕ) : ℤ)).setReg (b + 35) ((z / s / m + z / s / m : ℕ) : ℤ)).setReg
      (b + 35) ((2 * (z / s / m) + 1 : ℕ) : ℤ)).setReg (b + 36) ((z % s + 1 : ℕ) : ℤ)).setReg (b + 36)
      (((z % s + 1) % 2 ^ m : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0)))))))) :=
    (opZ Z (by regs; rw [hz, hs]; push_cast; rfl) (by omega) (aok_reg (by omega) hz (by omega))
      (aok_reg (by omega) hs hsZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hz, hs]; push_cast; rfl) (by omega) (aok_reg (by omega) (by regs; exact hz) (by omega))
      (aok_reg (by omega) (by regs; exact hs) hsZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hm]; push_cast; rfl) (by omega) (aok_reg (X := z / s) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hm) hmZ')
      (natAbs_cast_lt (by have := Nat.mod_lt (z / s) (show 0 < m by omega); omega))).seq
    ((opZ Z (by regs; rw [hm]; push_cast; rfl) (by omega) (aok_reg (X := z / s) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hm) hmZ') (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := z / s / m) (by omega) (by regs) (by omega))
      (aok_reg (X := z / s / m) (by omega) (by regs) (by omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega)
      (aok_reg (X := z / s / m + z / s / m) (by omega) (by regs) (by omega)) (aok_lit 1 (by simp; omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := z % s) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hpw]; push_cast; rfl) (by omega) (aok_reg (X := z % s + 1) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hpw) hmZ)
      (natAbs_cast_lt (by have := Nat.mod_lt (z % s + 1) hpos; omega))).seq (Ev.skip _))))))))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by regs, by regs, by regs, ?_, E.2.trans (by omega)⟩
  exact (((((((Frm.set (s := t) (lo := b + 31) (hi := b + 37) (r := b + 31) (x := _) (by omega) (by omega)).set'
    (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set'
    (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)

theorem bnF_eq (n p r i z : ℕ) : WRowT.bnF n p r i z =
    ((((DecC.lab n (z % Prm.s n (i + 1))) ^ (2 * (z / Prm.s n (i + 1) / fieldDeg n) + 1)).val /
      2 ^ (z / Prm.s n (i + 1) % fieldDeg n) % 2 : ℕ) : ℤ) := by
  unfold WRowT.bnF; exact GenS.FieldC.bz_eq _ _

theorem bnBody_spec {Z b n p k : ℕ} (r : ℕ) (t : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hVB : VB n p < 2 ^ Z) (hv : PrmV b n p t) (hk : t.reg (b + 21) = (k : ℤ)) (hkl : k < Prm.J n * WRowT.S6 n p) :
    let t' := ((bnBody b).run t).val
    t'.reg (b + 22) = WRowT.bnF n p r (k / WRowT.S6 n p) (k % WRowT.S6 n p) ∧ Frm (b + 22) (b + 128) t t' ∧
      ((bnBody b).run t).cost ≤ cE6 n p * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have hV := P6_le_VB n p
  obtain ⟨-, -, -, -, d5, -, -, d8, -, -, -, -⟩ := P6_facts n p
  have hS6 : WRowT.S6 n p = Prm.L n p * fieldDeg n * WRowT.sB n := rfl
  rw [← hS6] at d5 d8
  have hv' := hv
  obtain ⟨-, -, vb, vBv, vF, vFs, vpw, -, -, -, -, v11, -, -, -, -, -, v17, -, -⟩ := hv'
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hJ1 : 1 ≤ Prm.J n := by
    rcases Nat.eq_zero_or_pos (Prm.J n) with h | h
    · rw [h, Nat.zero_mul] at hkl; omega
    · exact h
  have hSl : WRowT.S6 n p ≤ Prm.J n * WRowT.S6 n p := Nat.le_mul_of_pos_left _ hJ1
  have hmZ : 2 ^ fieldDeg n < 2 ^ Z := two_pow_lt (by omega)
  have hsize := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  obtain ⟨h24, h25, h26, f1, hiJ, c1⟩ := headP_spec (Z := Z) (b := b) (S := b + 11) (n := n) (p := p) (k := k)
    (Sv := WRowT.S6 n p) t hb hbZ hnZ hVB (by omega) (by omega) hv hk v11 hkl (by omega) (by omega)
  set t1 := ((headP b (b + 11)).run t).val with ht1
  set i := k / WRowT.S6 n p with hi
  set z := k % WRowT.S6 n p with hz
  have hS0 : 0 < WRowT.S6 n p := by
    rcases Nat.eq_zero_or_pos (WRowT.S6 n p) with h | h
    · rw [h, Nat.mul_zero] at hkl; omega
    · exact h
  have hzS : z < WRowT.S6 n p := Nat.mod_lt _ hS0
  have hsN := s_le n i
  have hN1 : 2 ^ (n + 1) < 2 ^ Z := two_pow_lt (by omega)
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hzZ' : 2 * z + 2 < 2 ^ Z := by
    have a1 : z < WRowT.S6 n p := hzS
    have a2 : WRowT.S6 n p + 1 ≤ P6 n p := d5
    omega
  have hsZ' : Prm.s n (i + 1) < 2 ^ Z := by omega
  obtain ⟨m33, m35, m36, f2, c2⟩ := bnMid_spec (Z := Z) (b := b) (z := z) (s := Prm.s n (i + 1)) (m := fieldDeg n)
    t1 hbZ (by rw [f1.1 b (by omega)]; exact vb) h25 h26 (by rw [f1.1 (b + 4) (by omega)]; exact vpw) hzZ'
    hsZ' hmZ hm1
  set t2 := ((bnMid b).run t1).val with ht2
  set sv := Prm.s n (i + 1) with hsv
  set jl := z % sv with hjl
  set K := 2 * (z / sv / fieldDeg n) + 1 with hK
  have k2 : ∀ x, x < b + 24 → t2.reg x = t.reg x := fun x hx => by rw [f2.1 x (by omega), f1.1 x (by omega)]
  have hKz : K ≤ 2 * z + 1 := by
    have : z / sv / fieldDeg n ≤ z := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    omega
  obtain ⟨g1, g2, g3⟩ := gpowP_spec (Z := Z) (x := b + 36) (k := b + 35) (f := b + 2) (fs := b + 3) (pw := b + 4)
    (c := b + 37) (B := b + 1) (G := b + 17) (K := K) (Bv := 2 * fieldDeg n + 4) (Gv := Gf (Prm.J n * WRowT.S6 n p))
    (n := n) (DecC.lab n jl) t2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [m36, lab_val']) m35 (by rw [k2 _ (by omega)]; exact vF) (by rw [k2 _ (by omega)]; exact vFs)
    (by rw [k2 _ (by omega), hsize, Nat.add_sub_cancel]; exact vpw) (by rw [k2 _ (by omega)]; exact vBv)
    (by rw [k2 _ (by omega)]; exact v17) (len_lt_G (by omega)) (by omega)
    (by have := clog_le_self (Prm.J n * WRowT.S6 n p + 1); unfold Gf; omega) (by omega) (by omega)
  set t3 := ((gpowP (b + 36) (b + 35) (b + 2) (b + 3) (b + 4) (b + 37) (b + 1) (b + 17)).run t2).val with ht3
  have hXv : (DecC.lab n jl ^ K).val < 2 ^ fieldDeg n := by
    have := (DecC.lab n jl ^ K).isLt; rwa [hsize, Nat.add_sub_cancel] at this
  have hhm : z / sv % fieldDeg n < fieldDeg n := Nat.mod_lt _ (by omega)
  obtain ⟨b1, b2, b3⟩ := bitP_spec (Z := Z) (x := b + 37) (h := b + 33) (c := b + 22) (X := (DecC.lab n jl ^ K).val)
    (H := z / sv % fieldDeg n) t3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) g1
    (by rw [g2.1 (b + 33) (by omega)]; exact m33) (by omega) (by omega)
  have E : Ev t (bnBody b) ((bitP (b + 37) (b + 33) (b + 22)).run t3).val
      ((5 * Prm.J n + 7) * uC Z + (8 * uC Z + ((Gf (Prm.J n * WRowT.S6 n p) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) *
        uC Z + (2 * (z / sv % fieldDeg n) + 4) * uC Z))) :=
    (Ev.of c1).seq ((Ev.of c2).seq ((Ev.of g3).seq (Ev.of b3)))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by rw [b1, bnF_eq], ?_, E.2.trans ?_⟩
  · exact (((f1.mono (by omega) (by omega)).trans (f2.mono (by omega) (by omega))).trans
      (g2.mono (by omega) (by omega))).trans (b2.mono (by omega) (by omega))
  · have : (2 * (z / sv % fieldDeg n) + 4) * uC Z ≤ (2 * fieldDeg n + 4) * uC Z := Nat.mul_le_mul_right _ (by omega)
    unfold cE6
    have e : (5 * Prm.J n + 15 + (Gf (Prm.J n * WRowT.S6 n p) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) +
        (2 * fieldDeg n + 4)) * uC Z = (5 * Prm.J n + 7) * uC Z + (8 * uC Z +
        ((Gf (Prm.J n * WRowT.S6 n p) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) * uC Z +
          (2 * fieldDeg n + 4) * uC Z)) := by
      ring
    rw [e]; omega

/-! ### Table 8 (`cm`) -/

/-- The digits of an entry of `cm`. -/
def cmMid (b : ℕ) : Prog := Prog.seqs [
  .ins (.op .mod (.reg (b + 31)) (.reg (b + 25)) (.reg b)), .ins (.op .div (.reg (b + 32)) (.reg (b + 25)) (.reg b)),
  .ins (.op .mod (.reg (b + 33)) (.reg (b + 32)) (.reg b)), .ins (.op .div (.reg (b + 34)) (.reg (b + 32)) (.reg b)),
  .ins (.op .add (.reg (b + 35)) (.reg (b + 26)) (.imm 1)), .ins (.op .mod (.reg (b + 36)) (.reg (b + 34)) (.reg (b + 35))),
  .ins (.op .div (.reg (b + 37)) (.reg (b + 34)) (.reg (b + 35))), .ins (.op .add (.reg (b + 38)) (.reg (b + 37)) (.imm 1)),
  .ins (.op .mod (.reg (b + 38)) (.reg (b + 38)) (.reg (b + 4)))]

/-- **One entry of `cm`.** -/
def cmBody (b : ℕ) : Prog :=
  .seq (headP b (b + 13)) (.seq (cmMid b) (.seq (gpowP (b + 38) (b + 36) (b + 2) (b + 3) (b + 4) (b + 39) (b + 1) (b + 19))
    (.seq (pw2P (b + 33) (b + 70)) (.seq (.ins (.op .mod (.reg (b + 70)) (.reg (b + 70)) (.reg (b + 4))))
      (.seq (mulGP (b + 39) (b + 70) (b + 2) (b + 3) (b + 4) (b + 71) (b + 1)) (bitP (b + 71) (b + 31) (b + 22)))))))

/-- The time of one entry of `cm`, in units. -/
def cE8 (n : ℕ) : ℕ :=
  (5 * Prm.J n + 7) + 9 + (Gf (Prm.J n * WRowT.S8 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) +
    (2 * fieldDeg n + 2) + 1 + 30 * (2 * fieldDeg n + 4 + 1) ^ 2 + (2 * fieldDeg n + 4)

theorem cmMid_spec {Z b z s m : ℕ} (t : St) (hbZ : b + 128 < 2 ^ Z) (hm : t.reg b = (m : ℤ))
    (hz : t.reg (b + 25) = (z : ℤ)) (hs : t.reg (b + 26) = (s : ℤ)) (hpw : t.reg (b + 4) = ((2 ^ m : ℕ) : ℤ))
    (hzZ : z + 1 < 2 ^ Z) (hsZ : s + 1 < 2 ^ Z) (hmZ : 2 ^ m < 2 ^ Z) (hm1 : 1 ≤ m) :
    let t' := ((cmMid b).run t).val
    t'.reg (b + 31) = ((z % m : ℕ) : ℤ) ∧ t'.reg (b + 33) = ((z / m % m : ℕ) : ℤ) ∧
      t'.reg (b + 36) = ((z / m / m % (s + 1) : ℕ) : ℤ) ∧
      t'.reg (b + 38) = (((z / m / m / (s + 1) + 1) % 2 ^ m : ℕ) : ℤ) ∧ Frm (b + 31) (b + 39) t t' ∧
      ((cmMid b).run t).cost ≤ 9 * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le (show 2 ≤ Z by omega); simpa using this
  have hmZ' : m < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' m) hmZ.le
  have hy : z / m ≤ z := Nat.div_le_self _ _
  have hy2 : z / m / m ≤ z := le_trans (Nat.div_le_self _ _) hy
  have hj : z / m / m / (s + 1) ≤ z := le_trans (Nat.div_le_self _ _) hy2
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos _
  have E : Ev t (cmMid b) (((((((((t.setReg (b + 31) ((z % m : ℕ) : ℤ)).setReg (b + 32) ((z / m : ℕ) : ℤ)).setReg (b + 33)
      ((z / m % m : ℕ) : ℤ)).setReg (b + 34) ((z / m / m : ℕ) : ℤ)).setReg (b + 35) ((s + 1 : ℕ) : ℤ)).setReg
      (b + 36) ((z / m / m % (s + 1) : ℕ) : ℤ)).setReg (b + 37) ((z / m / m / (s + 1) : ℕ) : ℤ)).setReg (b + 38)
      ((z / m / m / (s + 1) + 1 : ℕ) : ℤ)).setReg (b + 38) (((z / m / m / (s + 1) + 1) % 2 ^ m : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0))))))))) :=
    (opZ Z (by regs; rw [hz, hm]; push_cast; rfl) (by omega) (aok_reg (by omega) hz (by omega))
      (aok_reg (by omega) hm hmZ') (natAbs_cast_lt (by have := Nat.mod_lt z (show 0 < m by omega); omega))).seq
    ((opZ Z (by regs; rw [hz, hm]; push_cast; rfl) (by omega) (aok_reg (by omega) (by regs; exact hz) (by omega))
      (aok_reg (by omega) (by regs; exact hm) hmZ') (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hm]; push_cast; rfl) (by omega) (aok_reg (X := z / m) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hm) hmZ')
      (natAbs_cast_lt (by have := Nat.mod_lt (z / m) (show 0 < m by omega); omega))).seq
    ((opZ Z (by regs; rw [hm]; push_cast; rfl) (by omega) (aok_reg (X := z / m) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hm) hmZ') (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hs]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact hs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt hsZ)).seq
    ((opZ Z (by regs; push_cast; rfl) (by omega) (aok_reg (X := z / m / m) (by omega) (by regs) (by omega))
      (aok_reg (X := s + 1) (by omega) (by regs) hsZ)
      (natAbs_cast_lt (by have := Nat.mod_lt (z / m / m) (show 0 < s + 1 by omega); omega))).seq
    ((opZ Z (by regs; push_cast; rfl) (by omega) (aok_reg (X := z / m / m) (by omega) (by regs) (by omega))
      (aok_reg (X := s + 1) (by omega) (by regs) hsZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := z / m / m / (s + 1)) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hpw]; push_cast; rfl) (by omega)
      (aok_reg (X := z / m / m / (s + 1) + 1) (by omega) (by regs) (by omega))
      (aok_reg (by omega) (by regs; exact hpw) hmZ)
      (natAbs_cast_lt (by have := Nat.mod_lt (z / m / m / (s + 1) + 1) hpos; omega))).seq (Ev.skip _)))))))))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by regs, by regs, by regs, by regs, ?_, E.2.trans (by omega)⟩
  exact ((((((((Frm.set (s := t) (lo := b + 31) (hi := b + 39) (r := b + 31) (x := _) (by omega) (by omega)).set'
    (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set'
    (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)

theorem e_val' (n v : ℕ) : (GFB.e n v).val = 2 ^ v % 2 ^ fieldDeg n := by
  rw [GenS.FieldC.e_val, GenS.FieldC.fP, _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size, Nat.add_sub_cancel]

theorem cmF_eq (n p r i z : ℕ) : WRowT.cmF n p r i z =
    ((((DecC.lab n (z / fieldDeg n / fieldDeg n / (Prm.s n (i + 1) + 1))) ^
      (z / fieldDeg n / fieldDeg n % (Prm.s n (i + 1) + 1)) * GFB.e n (z / fieldDeg n % fieldDeg n)).val /
      2 ^ (z % fieldDeg n) % 2 : ℕ) : ℤ) := by
  unfold WRowT.cmF; exact GenS.FieldC.bz_eq _ _

theorem cmBody_spec {Z b n p k : ℕ} (r : ℕ) (t : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hVB : VB n p < 2 ^ Z) (hv : PrmV b n p t) (hk : t.reg (b + 21) = (k : ℤ)) (hkl : k < Prm.J n * WRowT.S8 n) :
    let t' := ((cmBody b).run t).val
    t'.reg (b + 22) = WRowT.cmF n p r (k / WRowT.S8 n) (k % WRowT.S8 n) ∧ Frm (b + 22) (b + 128) t t' ∧
      ((cmBody b).run t).cost ≤ cE8 n * uC Z := by
  intro t'
  have hZ8 := Z_ge_8 hbZ
  have hV := P6_le_VB n p
  obtain ⟨-, -, -, -, -, -, d7, -, -, d10, -, -⟩ := P6_facts n p
  have hS8 : WRowT.S8 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n * fieldDeg n := rfl
  rw [← hS8] at d7 d10
  have hv' := hv
  obtain ⟨-, -, vb, vBv, vF, vFs, vpw, -, -, -, -, -, -, v13, -, -, -, -, -, v19⟩ := hv'
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hJ1 : 1 ≤ Prm.J n := by
    rcases Nat.eq_zero_or_pos (Prm.J n) with h | h
    · rw [h, Nat.zero_mul] at hkl; omega
    · exact h
  have hSl : WRowT.S8 n ≤ Prm.J n * WRowT.S8 n := Nat.le_mul_of_pos_left _ hJ1
  have hmZ : 2 ^ fieldDeg n < 2 ^ Z := two_pow_lt (by omega)
  have hsize := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  obtain ⟨h24, h25, h26, f1, hiJ, c1⟩ := headP_spec (Z := Z) (b := b) (S := b + 13) (n := n) (p := p) (k := k)
    (Sv := WRowT.S8 n) t hb hbZ hnZ hVB (by omega) (by omega) hv hk v13 hkl (by omega) (by omega)
  set t1 := ((headP b (b + 13)).run t).val with ht1
  set i := k / WRowT.S8 n with hi
  set z := k % WRowT.S8 n with hz
  have hS0 : 0 < WRowT.S8 n := by
    rcases Nat.eq_zero_or_pos (WRowT.S8 n) with h | h
    · rw [h, Nat.mul_zero] at hkl; omega
    · exact h
  have hzS : z < WRowT.S8 n := Nat.mod_lt _ hS0
  have hsN := s_le n i
  have hN1 : 2 ^ (n + 1) < 2 ^ Z := two_pow_lt (by omega)
  have h2n : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hzZ' : z + 1 < 2 ^ Z := by
    have a1 : z < WRowT.S8 n := hzS
    have a2 : WRowT.S8 n + 1 ≤ P6 n p := d7
    omega
  have hsZ' : Prm.s n (i + 1) + 1 < 2 ^ Z := by omega
  obtain ⟨m31, m33, m36, m38, f2, c2⟩ := cmMid_spec (Z := Z) (b := b) (z := z) (s := Prm.s n (i + 1))
    (m := fieldDeg n) t1 hbZ (by rw [f1.1 b (by omega)]; exact vb) h25 h26 (by rw [f1.1 (b + 4) (by omega)]; exact vpw)
    hzZ' hsZ' hmZ hm1
  set t2 := ((cmMid b).run t1).val with ht2
  set sv := Prm.s n (i + 1) with hsv
  set jv := z / fieldDeg n / fieldDeg n / (sv + 1) with hjv
  set K := z / fieldDeg n / fieldDeg n % (sv + 1) with hK
  set v := z / fieldDeg n % fieldDeg n with hvd
  have k2 : ∀ x, x < b + 24 → t2.reg x = t.reg x := fun x hx => by rw [f2.1 x (by omega), f1.1 x (by omega)]
  have hKz : K ≤ z := le_trans (Nat.mod_le _ _) (le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  have hvm : v < fieldDeg n := Nat.mod_lt _ (by omega)
  obtain ⟨g1, g2, g3⟩ := gpowP_spec (Z := Z) (x := b + 38) (k := b + 36) (f := b + 2) (fs := b + 3) (pw := b + 4)
    (c := b + 39) (B := b + 1) (G := b + 19) (K := K) (Bv := 2 * fieldDeg n + 4) (Gv := Gf (Prm.J n * WRowT.S8 n))
    (n := n) (DecC.lab n jv) t2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [m38, lab_val']) m36 (by rw [k2 _ (by omega)]; exact vF) (by rw [k2 _ (by omega)]; exact vFs)
    (by rw [k2 _ (by omega), hsize, Nat.add_sub_cancel]; exact vpw) (by rw [k2 _ (by omega)]; exact vBv)
    (by rw [k2 _ (by omega)]; exact v19) (len_lt_G (by omega)) (by omega)
    (by have := clog_le_self (Prm.J n * WRowT.S8 n + 1); unfold Gf; omega) (by omega) (by omega)
  set t3 := ((gpowP (b + 38) (b + 36) (b + 2) (b + 3) (b + 4) (b + 39) (b + 1) (b + 19)).run t2).val with ht3
  have k3 : ∀ x, x < b + 39 → t3.reg x = t2.reg x := fun x hx => g2.1 x (by omega)
  -- `e v`
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := b + 33) (r := b + 70) (K := v) t3 (by omega) (by omega) (by omega)
    (by omega) (by rw [k3 _ (by omega)]; exact m33) (by omega)
  set t4 := ((pw2P (b + 33) (b + 70)).run t3).val with ht4
  have t4pw : t4.reg (b + 4) = ((2 ^ fieldDeg n : ℕ) : ℤ) := by
    rw [w2.1 _ (by omega), k3 _ (by omega), k2 _ (by omega)]; exact vpw
  have hpv : 2 ^ v < 2 ^ fieldDeg n := two_pow_lt hvm
  have e5 : Ev t4 (.ins (.op .mod (.reg (b + 70)) (.reg (b + 70)) (.reg (b + 4))))
      (t4.setReg (b + 70) ((GFB.e n v).val : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [w1, t4pw, e_val']; push_cast; rfl) (by omega) (aok_reg (by omega) w1 (by omega))
      (aok_reg (by omega) t4pw hmZ) (natAbs_cast_lt (by rw [e_val']; have := Nat.mod_le (2 ^ v) (2 ^ fieldDeg n); omega))
  set t5 := t4.setReg (b + 70) ((GFB.e n v).val : ℤ) with ht5
  have k5 : ∀ x, x < b + 70 → t5.reg x = t3.reg x := fun x hx => by
    rw [ht5, reg_set_ne (by omega), w2.1 x (by omega)]
  -- the product
  obtain ⟨q1, q2, q3⟩ := mulGP_spec (Z := Z) (x := b + 39) (y := b + 70) (f := b + 2) (fs := b + 3) (pw := b + 4)
    (c := b + 71) (B := b + 1) (X := (DecC.lab n jv ^ K).val) (Y := (GFB.e n v).val) (F := modulus n)
    (Bv := 2 * fieldDeg n + 4) t5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [k5 _ (by omega)]; exact g1) (by rw [ht5]; regs)
    (by rw [k5 _ (by omega), k3 _ (by omega), k2 _ (by omega)]; exact vF)
    (by rw [k5 _ (by omega), k3 _ (by omega), k2 _ (by omega)]; exact vFs)
    (by rw [k5 _ (by omega), k3 _ (by omega), k2 _ (by omega), hsize, Nat.add_sub_cancel]; exact vpw)
    (by rw [k5 _ (by omega), k3 _ (by omega), k2 _ (by omega)]; exact vBv)
    (by have := (findIrr_spec (one_le_fieldDeg n)).1; intro h; rw [modulus] at h; rw [h] at this; simp at this)
    (DecC.lab n jv ^ K).isLt (GFB.e n v).isLt (by omega) (by omega)
  rw [fld_mul_val] at q1
  set t6 := ((mulGP (b + 39) (b + 70) (b + 2) (b + 3) (b + 4) (b + 71) (b + 1)).run t5).val with ht6
  have hXv : (DecC.lab n jv ^ K * GFB.e n v).val < 2 ^ fieldDeg n := by
    have := (DecC.lab n jv ^ K * GFB.e n v).isLt; rwa [hsize, Nat.add_sub_cancel] at this
  have hhm : z % fieldDeg n < fieldDeg n := Nat.mod_lt _ (by omega)
  obtain ⟨b1, b2, b3⟩ := bitP_spec (Z := Z) (x := b + 71) (h := b + 31) (c := b + 22)
    (X := (DecC.lab n jv ^ K * GFB.e n v).val) (H := z % fieldDeg n) t6 (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) q1 (by rw [q2.1 _ (by omega), k5 _ (by omega), k3 _ (by omega)]; exact m31) (by omega)
    (by omega)
  have E : Ev t (cmBody b) ((bitP (b + 71) (b + 31) (b + 22)).run t6).val
      ((5 * Prm.J n + 7) * uC Z + (9 * uC Z + ((Gf (Prm.J n * WRowT.S8 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) *
        uC Z + ((2 * v + 2) * uC Z + (uC Z + (30 * (2 * fieldDeg n + 4 + 1) ^ 2 * uC Z +
          (2 * (z % fieldDeg n) + 4) * uC Z)))))) :=
    (Ev.of c1).seq ((Ev.of c2).seq ((Ev.of g3).seq ((Ev.of w3).seq (e5.seq ((Ev.of q3).seq (Ev.of b3))))))
  have ht' : t' = _ := E.1
  rw [ht']
  refine ⟨by rw [b1, cmF_eq], ?_, E.2.trans ?_⟩
  · exact (((((f1.mono (by omega) (by omega)).trans (f2.mono (by omega) (by omega))).trans
      (g2.mono (by omega) (by omega))).trans (w2.mono (by omega) (by omega))).set' (by omega) (by omega) |>.trans
      (q2.mono (by omega) (by omega))).trans (b2.mono (by omega) (by omega))
  · have a1 : (2 * (z % fieldDeg n) + 4) * uC Z ≤ (2 * fieldDeg n + 4) * uC Z := Nat.mul_le_mul_right _ (by omega)
    have a2 : (2 * v + 2) * uC Z ≤ (2 * fieldDeg n + 2) * uC Z := Nat.mul_le_mul_right _ (by omega)
    unfold cE8
    have e : ((5 * Prm.J n + 7) + 9 + (Gf (Prm.J n * WRowT.S8 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) +
        (2 * fieldDeg n + 2) + 1 + 30 * (2 * fieldDeg n + 4 + 1) ^ 2 + (2 * fieldDeg n + 4)) * uC Z =
        (5 * Prm.J n + 7) * uC Z + (9 * uC Z + ((Gf (Prm.J n * WRowT.S8 n) * (60 * (2 * fieldDeg n + 4 + 1) ^ 2 + 6) + 4) *
        uC Z + ((2 * fieldDeg n + 2) * uC Z + (uC Z + (30 * (2 * fieldDeg n + 4 + 1) ^ 2 * uC Z +
          (2 * fieldDeg n + 4) * uC Z))))) := by ring
    rw [e]; omega

end W1y

end IBC

end LinearQuerySynthesis
