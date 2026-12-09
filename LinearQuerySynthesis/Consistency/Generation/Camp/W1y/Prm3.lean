import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Prm2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `prmB b`: `J` (`schedP`), `sB`, `cJ = clog (J + 1)`, `L = (p + 10 + cJ) / 2`; `prmB_spec`.
* `prmC b`: `S6, S7, S8`, the table lengths and their exponent bounds `Gf`; `prmC_spec`.
* `P6` bounds: every number of the stage is below `P6 n p` (or `4 P6 + …`, `VB n p`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-! ### Bounds by `P6` -/

theorem prod_succ_le (a b : ℕ) : a * b + 1 ≤ (a + 1) * (b + 1) := by ring_nf; omega

theorem le_mul_one {a b : ℕ} (h : 1 ≤ b) : a ≤ a * b := Nat.le_mul_of_pos_right a h

theorem sq_succ_le (s : ℕ) : s * (s + 1) + 1 ≤ (s + 1) * (s + 1) := by ring_nf; omega

theorem P6_facts (n p : ℕ) :
    let J := Prm.J n; let s := WRowT.sB n; let m := fieldDeg n; let L := Prm.L n p
    J + 1 ≤ P6 n p ∧ s + 1 ≤ P6 n p ∧ m + 1 ≤ P6 n p ∧ L + 1 ≤ P6 n p ∧
    L * m * s + 1 ≤ P6 n p ∧ s * (s + 1) * m + 1 ≤ P6 n p ∧ s * (s + 1) * m * m + 1 ≤ P6 n p ∧
    J * (L * m * s) + 1 ≤ P6 n p ∧ J * (s * (s + 1) * m) + 1 ≤ P6 n p ∧
    J * (s * (s + 1) * m * m) + 1 ≤ P6 n p ∧ L * m + 1 ≤ P6 n p ∧ s * (s + 1) + 1 ≤ P6 n p := by
  intro J s m L
  have hP : P6 n p = (J + 1) * (s + 1) * (s + 1) * (m + 1) * (m + 1) * (L + 1) := rfl
  have hpos : 0 < P6 n p := by rw [hP]; positivity
  have dv : ∀ Q, Q ∣ P6 n p → Q ≤ P6 n p := fun Q h => Nat.le_of_dvd hpos h
  have d1 : J + 1 ≤ P6 n p := dv _ ⟨(s + 1) * (s + 1) * (m + 1) * (m + 1) * (L + 1), by rw [hP]; ring⟩
  have d2 : s + 1 ≤ P6 n p := dv _ ⟨(J + 1) * (s + 1) * (m + 1) * (m + 1) * (L + 1), by rw [hP]; ring⟩
  have d3 : m + 1 ≤ P6 n p := dv _ ⟨(J + 1) * (s + 1) * (s + 1) * (m + 1) * (L + 1), by rw [hP]; ring⟩
  have d4 : L + 1 ≤ P6 n p := dv _ ⟨(J + 1) * (s + 1) * (s + 1) * (m + 1) * (m + 1), by rw [hP]; ring⟩
  have d5 : (L + 1) * (m + 1) * (s + 1) ≤ P6 n p := dv _ ⟨(J + 1) * (s + 1) * (m + 1), by rw [hP]; ring⟩
  have d6 : (s + 1) * (s + 1) * (m + 1) ≤ P6 n p := dv _ ⟨(J + 1) * (m + 1) * (L + 1), by rw [hP]; ring⟩
  have d7 : (s + 1) * (s + 1) * (m + 1) * (m + 1) ≤ P6 n p := dv _ ⟨(J + 1) * (L + 1), by rw [hP]; ring⟩
  have d8 : (J + 1) * ((L + 1) * (m + 1) * (s + 1)) ≤ P6 n p := dv _ ⟨(s + 1) * (m + 1), by rw [hP]; ring⟩
  have d9 : (J + 1) * ((s + 1) * (s + 1) * (m + 1)) ≤ P6 n p := dv _ ⟨(m + 1) * (L + 1), by rw [hP]; ring⟩
  have d10 : (J + 1) * ((s + 1) * (s + 1) * (m + 1) * (m + 1)) ≤ P6 n p := dv _ ⟨L + 1, by rw [hP]; ring⟩
  have d11 : (L + 1) * (m + 1) ≤ P6 n p := dv _ ⟨(J + 1) * (s + 1) * (s + 1) * (m + 1), by rw [hP]; ring⟩
  have d12 : (s + 1) * (s + 1) ≤ P6 n p := dv _ ⟨(J + 1) * (m + 1) * (m + 1) * (L + 1), by rw [hP]; ring⟩
  have u1 : L * m + 1 ≤ (L + 1) * (m + 1) := prod_succ_le L m
  have u2 : L * m * s + 1 ≤ (L + 1) * (m + 1) * (s + 1) :=
    (prod_succ_le (L * m) s).trans (Nat.mul_le_mul_right _ u1)
  have u3 : s * (s + 1) * m + 1 ≤ (s + 1) * (s + 1) * (m + 1) :=
    (prod_succ_le (s * (s + 1)) m).trans (Nat.mul_le_mul_right _ (sq_succ_le s))
  have u4 : s * (s + 1) * m * m + 1 ≤ (s + 1) * (s + 1) * (m + 1) * (m + 1) :=
    (prod_succ_le (s * (s + 1) * m) m).trans (Nat.mul_le_mul_right _ u3)
  refine ⟨d1, d2, d3, d4, u2.trans d5, u3.trans d6, u4.trans d7, ?_, ?_, ?_, u1.trans d11,
    (sq_succ_le s).trans d12⟩
  · exact ((prod_succ_le J _).trans (Nat.mul_le_mul_left _ u2)).trans d8
  · exact ((prod_succ_le J _).trans (Nat.mul_le_mul_left _ u3)).trans d9
  · exact ((prod_succ_le J _).trans (Nat.mul_le_mul_left _ u4)).trans d10

theorem Z_ge_8 {Z b : ℕ} (h : b + 128 < 2 ^ Z) : 8 ≤ Z := by
  by_contra hc
  have : 2 ^ Z ≤ 2 ^ 7 := two_pow_le (by omega)
  norm_num at this; omega

theorem P6_le_VB (n p : ℕ) : 4 * P6 n p + 4 * ((Prm.J n + 1) * 2 ^ (n + 1)) + p + 16 * n + 64 ≤ VB n p := le_refl _

theorem J1_pow (n : ℕ) : 2 * (Prm.J n + 1) + 1 ≤ 4 * ((Prm.J n + 1) * 2 ^ (n + 1)) := by
  have : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
  nlinarith

theorem J1_pow' (n : ℕ) : (Prm.J n + 1) * 2 ^ n ≤ (Prm.J n + 1) * 2 ^ (n + 1) :=
  Nat.mul_le_mul_left _ (two_pow_le (by omega))

theorem thirtytwo_le_cB (Z : ℕ) : 32 * Z ≤ cB Z := by
  have : Z ≤ Z * Z := Nat.le_mul_self Z
  unfold cB; nlinarith

/-! ### Chunk B: `J, sB, cJ, L` -/

/-- Chunk B. -/
def prmB (b : ℕ) : Prog :=
  .seq (schedP (b + 32) (b + 6) (b + 33) (b + 34) (b + 35)) <|
  .seq (.ins (.op .add (.reg (b + 7)) (.reg (b + 6)) (.imm 1))) <|
  .seq (sBP (b + 5) (b + 6) (b + 32)) <|
  .seq (.ins (.mov (.reg (b + 8)) (.reg (b + 32)))) <|
  .seq (clogP (b + 7) (b + 7) (b + 32)) <|
  Prog.seqs [.ins (.mov (.reg (b + 9)) (.reg (b + 32))), .ins (.op .add (.reg (b + 10)) (.reg 1) (.reg (b + 9))),
    .ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 10)), .ins (.op .div (.reg (b + 10)) (.reg (b + 10)) (.imm 2))]

/-- The time of chunk B, in units. -/
def costB (n : ℕ) : ℕ := 8 * (181 * n + 5) + 12 * Prm.J n + 17

theorem prmB_spec {Z b n p : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hVB : VB n p < 2 ^ Z) (h0 : s.reg 0 = (n : ℤ)) (h1 : s.reg 1 = (p : ℤ))
    (h5 : s.reg (b + 5) = ((2 ^ n : ℕ) : ℤ)) :
    let s' := ((prmB b).run s).val
    s'.reg (b + 6) = (Prm.J n : ℤ) ∧ s'.reg (b + 8) = (WRowT.sB n : ℤ) ∧ s'.reg (b + 10) = (Prm.L n p : ℤ) ∧
      Frm (b + 6) (b + 64) s s' ∧ ((prmB b).run s).cost ≤ costB n * uC Z := by
  intro s'
  have hZ : 20 ≤ Z := by omega
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le (show 9 ≤ Z by omega); simpa using this
  have hV := P6_le_VB n p
  have hJp := J1_pow n
  have hJp' := J1_pow' n
  -- the schedule
  obtain ⟨q1, -, -, q4, q5, q6, q7⟩ := schedP_spec n (b + 32) (b + 6) (b + 33) (b + 34) (b + 35) Z (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) s h0
  set s1 := ((schedP (b + 32) (b + 6) (b + 33) (b + 34) (b + 35)).run s).val with hs1
  have f1 : Frm (b + 6) (b + 64) s s1 :=
    ⟨fun j hj => q4 j (by omega) (by omega) (by omega) (by omega) (by omega), q5, q6⟩
  have c1 : ((schedP (b + 32) (b + 6) (b + 33) (b + 34) (b + 35)).run s).cost ≤ (181 * n + 5) * (8 * uC Z) := by
    refine q7.trans (Nat.mul_le_mul_left _ ?_)
    have := cB_mono (show n + 10 ≤ Z by omega)
    have := thirtytwo_le_cB Z
    unfold uC; omega
  have s15 : s1.reg (b + 5) = ((2 ^ n : ℕ) : ℤ) := by rw [f1.1 (b + 5) (by omega)]; exact h5
  have s11 : s1.reg 1 = (p : ℤ) := by rw [f1.1 1 (by omega)]; exact h1
  have e2 : Ev s1 (.ins (.op .add (.reg (b + 7)) (.reg (b + 6)) (.imm 1))) (s1.setReg (b + 7) ((Prm.J n + 1 : ℕ) : ℤ))
      (uC Z) :=
    opZ Z (by regs; rw [q1]; push_cast; ring) (by omega) (aok_reg (by omega) q1 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))
  set s2 := s1.setReg (b + 7) ((Prm.J n + 1 : ℕ) : ℤ) with hs2
  obtain ⟨r1, r2, r3⟩ := sBP_spec (Z := Z) (nn := b + 5) (jj := b + 6) (c := b + 32) (n := n) s2 (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by rw [hs2]; regs; exact s15) (by rw [hs2]; regs; exact q1)
    (by omega) (by omega)
  set s3 := ((sBP (b + 5) (b + 6) (b + 32)).run s2).val with hs3
  have hsB := (P6_facts n p).2.1
  have e4 : Ev s3 (.ins (.mov (.reg (b + 8)) (.reg (b + 32)))) (s3.setReg (b + 8) (WRowT.sB n : ℤ)) (uC Z) :=
    movZ Z (by regs; exact r1) (by omega) (aok_reg (by omega) r1 (by omega))
  set s4 := s3.setReg (b + 8) (WRowT.sB n : ℤ) with hs4
  have s47 : s4.reg (b + 7) = ((Prm.J n + 1 : ℕ) : ℤ) := by
    rw [hs4, reg_set_ne (by omega), r2.1 (b + 7) (by omega), hs2]; regs
  obtain ⟨g1, g2, g3⟩ := clogP_spec (Z := Z) (x := b + 7) (k := b + 7) (c := b + 32) (X := Prm.J n + 1) (K := Prm.J n + 1) s4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s47 s47 (clog_le_self _) (by omega) (by omega)
  set s5 := ((clogP (b + 7) (b + 7) (b + 32)).run s4).val with hs5
  have s51 : s5.reg 1 = (p : ℤ) := by
    rw [g2.1 1 (by omega), hs4, reg_set_ne (by omega), r2.1 1 (by omega), hs2]; regs; exact s11
  have hcl := clog_le_self (Prm.J n + 1)
  have hL : Prm.L n p = (p + Nat.clog 2 (Prm.J n + 1) + 10) / 2 := by
    show (p + 10 + Nat.clog 2 (Prm.J n + 1)) / 2 = _; congr 1; omega
  have e6 : Ev s5 (Prog.seqs [.ins (.mov (.reg (b + 9)) (.reg (b + 32))),
      .ins (.op .add (.reg (b + 10)) (.reg 1) (.reg (b + 9))), .ins (.op .add (.reg (b + 10)) (.reg (b + 10)) (.imm 10)),
      .ins (.op .div (.reg (b + 10)) (.reg (b + 10)) (.imm 2))])
      ((((s5.setReg (b + 9) (Nat.clog 2 (Prm.J n + 1) : ℤ)).setReg (b + 10) ((p + Nat.clog 2 (Prm.J n + 1) : ℕ) : ℤ)).setReg
        (b + 10) ((p + Nat.clog 2 (Prm.J n + 1) + 10 : ℕ) : ℤ)).setReg (b + 10) (Prm.L n p : ℤ))
      (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
    (movZ Z (by regs; exact g1) (by omega) (aok_reg (by omega) g1 (by omega))).seq
    ((opZ Z (by regs; rw [s51]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact s51) (by omega))
      (aok_reg (X := Nat.clog 2 (Prm.J n + 1)) (by omega) (by regs) (by omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega)
      (aok_reg (X := p + Nat.clog 2 (Prm.J n + 1)) (by omega) (by regs) (by omega)) (aok_lit 10 (by simp; omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hL]; push_cast; omega) (by omega)
      (aok_reg (X := p + Nat.clog 2 (Prm.J n + 1) + 10) (by omega) (by regs) (by omega)) (aok_lit 2 (by simp; omega))
      (natAbs_cast_lt (by rw [hL]; omega))).seq (Ev.skip _))))
  have E : Ev s (prmB b) ((((s5.setReg (b + 9) (Nat.clog 2 (Prm.J n + 1) : ℤ)).setReg (b + 10)
      ((p + Nat.clog 2 (Prm.J n + 1) : ℕ) : ℤ)).setReg (b + 10) ((p + Nat.clog 2 (Prm.J n + 1) + 10 : ℕ) : ℤ)).setReg (b + 10)
        (Prm.L n p : ℤ))
      ((181 * n + 5) * (8 * uC Z) + (uC Z + ((7 * Prm.J n + 3) * uC Z + (uC Z + ((5 * (Prm.J n + 1) + 3) * uC Z +
        (uC Z + (uC Z + (uC Z + (uC Z + 0))))))))) :=
    (Ev.of c1).seq (e2.seq ((Ev.of r3).seq (e4.seq ((Ev.of g3).seq e6))))
  have hs' : s' = _ := E.1
  rw [hs']
  refine ⟨?_, ?_, by regs, ?_, E.2.trans (le_of_eq (by unfold costB; ring))⟩
  · rw [reg_set_ne (by omega), reg_set_ne (by omega), reg_set_ne (by omega), reg_set_ne (by omega),
      g2.1 (b + 6) (by omega), hs4, reg_set_ne (by omega), r2.1 (b + 6) (by omega), hs2, reg_set_ne (by omega)]
    exact q1
  · rw [reg_set_ne (by omega), reg_set_ne (by omega), reg_set_ne (by omega), reg_set_ne (by omega),
      g2.1 (b + 8) (by omega), hs4]; regs
  · exact (((((((f1.set' (by omega) (by omega)).trans (r2.mono (by omega) (by omega))).set' (by omega)
      (by omega)).trans (g2.mono (by omega) (by omega))).set' (by omega) (by omega)).set' (by omega) (by omega)).set'
      (by omega) (by omega)).set' (by omega) (by omega)

/-! ### Chunk C: `S6, S7, S8`, the lengths and the exponent bounds -/

/-- `g := clog (X + 1) + 1` for `X` in register `len`. -/
def gP (len g tmp w : ℕ) : Prog :=
  .seq (.ins (.op .add (.reg tmp) (.reg len) (.imm 1))) (.seq (clogP tmp tmp w) (.ins (.op .add (.reg g) (.reg w) (.imm 1))))

theorem gP_spec {Z len g tmp w X : ℕ} (s : St) (hZ : 2 ≤ Z) (hlen : len < 2 ^ Z) (hg : g < 2 ^ Z)
    (htmp : tmp < 2 ^ Z) (hw : w + 3 < 2 ^ Z) (_hgt : g ≠ tmp) (_hgw : g < w ∨ w + 3 ≤ g) (htw : tmp < w ∨ w + 3 ≤ tmp)
    (hX : s.reg len = (X : ℤ)) (hXZ : 2 * (X + 1) + 1 < 2 ^ Z) :
    ((gP len g tmp w).run s).val.reg g = (Gf X : ℤ) ∧
      (∀ j, j ≠ g → j ≠ tmp → (j < w ∨ w + 3 ≤ j) → ((gP len g tmp w).run s).val.reg j = s.reg j) ∧
      ((gP len g tmp w).run s).val.arr = s.arr ∧ ((gP len g tmp w).run s).val.out = s.out ∧
      ((gP len g tmp w).run s).cost ≤ (5 * X + 10) * uC Z := by
  have e1 : Ev s (.ins (.op .add (.reg tmp) (.reg len) (.imm 1))) (s.setReg tmp ((X + 1 : ℕ) : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [hX]; push_cast; ring) htmp (aok_reg hlen hX (by omega)) (aok_lit 1 (by simp; omega))
      (natAbs_cast_lt (by omega))
  obtain ⟨c1, c2, c3⟩ := clogP_spec (Z := Z) (x := tmp) (k := tmp) (c := w) (X := X + 1) (K := X + 1)
    (s.setReg tmp ((X + 1 : ℕ) : ℤ)) hZ htmp htmp (by omega) htw htw (by regs) (by regs) (clog_le_self _) hXZ
    (by omega)
  set s2 := ((clogP tmp tmp w).run (s.setReg tmp ((X + 1 : ℕ) : ℤ))).val with hs2
  have hcl := clog_le_self (X + 1)
  have e3 : Ev s2 (.ins (.op .add (.reg g) (.reg w) (.imm 1))) (s2.setReg g (Gf X : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [c1]; unfold Gf; push_cast; ring) hg (aok_reg (by omega) c1 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by unfold Gf; omega))
  have E : Ev s (gP len g tmp w) (s2.setReg g (Gf X : ℤ)) (uC Z + ((5 * (X + 1) + 3) * uC Z + uC Z)) :=
    e1.seq ((Ev.of c3).seq e3)
  rw [E.1]
  refine ⟨by regs, fun j h1 h2 h3 => ?_, c2.2.1, c2.2.2, E.2.trans (le_of_eq (by ring))⟩
  rw [reg_set_ne h1, c2.1 j h3, reg_set_ne h2]

/-- Chunk C. -/
def prmC (b : ℕ) : Prog := .seq (Prog.seqs [
  .ins (.op .mul (.reg (b + 11)) (.reg (b + 10)) (.reg b)),
  .ins (.op .mul (.reg (b + 11)) (.reg (b + 11)) (.reg (b + 8))),
  .ins (.op .add (.reg (b + 12)) (.reg (b + 8)) (.imm 1)),
  .ins (.op .mul (.reg (b + 12)) (.reg (b + 8)) (.reg (b + 12))),
  .ins (.op .mul (.reg (b + 12)) (.reg (b + 12)) (.reg b)),
  .ins (.op .mul (.reg (b + 13)) (.reg (b + 12)) (.reg b)),
  .ins (.op .mul (.reg (b + 14)) (.reg (b + 6)) (.reg (b + 11))),
  .ins (.op .mul (.reg (b + 15)) (.reg (b + 6)) (.reg (b + 12))),
  .ins (.op .mul (.reg (b + 16)) (.reg (b + 6)) (.reg (b + 13)))]) <|
  .seq (gP (b + 14) (b + 17) (b + 20) (b + 32)) <|
  .seq (gP (b + 15) (b + 18) (b + 20) (b + 32)) (gP (b + 16) (b + 19) (b + 20) (b + 32))

/-- The time of chunk C, in units. -/
def costC (n p : ℕ) : ℕ :=
  9 + (5 * (Prm.J n * WRowT.S6 n p) + 10) + (5 * (Prm.J n * WRowT.S7 n) + 10) + (5 * (Prm.J n * WRowT.S8 n) + 10)

theorem prmC_vals {Z b n p : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hVB : VB n p < 2 ^ Z)
    (hm : s.reg b = (fieldDeg n : ℤ)) (hJ : s.reg (b + 6) = (Prm.J n : ℤ)) (hs : s.reg (b + 8) = (WRowT.sB n : ℤ))
    (hL : s.reg (b + 10) = (Prm.L n p : ℤ)) :
    Ev s (Prog.seqs [
      .ins (.op .mul (.reg (b + 11)) (.reg (b + 10)) (.reg b)),
      .ins (.op .mul (.reg (b + 11)) (.reg (b + 11)) (.reg (b + 8))),
      .ins (.op .add (.reg (b + 12)) (.reg (b + 8)) (.imm 1)),
      .ins (.op .mul (.reg (b + 12)) (.reg (b + 8)) (.reg (b + 12))),
      .ins (.op .mul (.reg (b + 12)) (.reg (b + 12)) (.reg b)),
      .ins (.op .mul (.reg (b + 13)) (.reg (b + 12)) (.reg b)),
      .ins (.op .mul (.reg (b + 14)) (.reg (b + 6)) (.reg (b + 11))),
      .ins (.op .mul (.reg (b + 15)) (.reg (b + 6)) (.reg (b + 12))),
      .ins (.op .mul (.reg (b + 16)) (.reg (b + 6)) (.reg (b + 13)))])
      (((((((((s.setReg (b + 11) ((Prm.L n p * fieldDeg n : ℕ) : ℤ)).setReg (b + 11) (WRowT.S6 n p : ℤ)).setReg
        (b + 12) ((WRowT.sB n + 1 : ℕ) : ℤ)).setReg (b + 12) ((WRowT.sB n * (WRowT.sB n + 1) : ℕ) : ℤ)).setReg
        (b + 12) (WRowT.S7 n : ℤ)).setReg (b + 13) (WRowT.S8 n : ℤ)).setReg (b + 14)
        ((Prm.J n * WRowT.S6 n p : ℕ) : ℤ)).setReg (b + 15) ((Prm.J n * WRowT.S7 n : ℕ) : ℤ)).setReg (b + 16)
        ((Prm.J n * WRowT.S8 n : ℕ) : ℤ)) (uN Z 9) := by
  have hV := P6_le_VB n p
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := P6_facts n p
  have hP : 4 * P6 n p < 2 ^ Z := by omega
  have hS6 : WRowT.S6 n p = Prm.L n p * fieldDeg n * WRowT.sB n := rfl
  have hS7 : WRowT.S7 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n := rfl
  have hS8 : WRowT.S8 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n * fieldDeg n := rfl
  have hZ8 := Z_ge_8 hbZ
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le (show 2 ≤ Z by omega); simpa using this
  set L := Prm.L n p with hLd
  set m := fieldDeg n with hmd
  set sb := WRowT.sB n with hsbd
  set J := Prm.J n with hJd
  have hLm : L * m < 2 ^ Z := by omega
  have h6 : L * m * sb < 2 ^ Z := by omega
  have h71 : sb + 1 < 2 ^ Z := by omega
  have h72 : sb * (sb + 1) < 2 ^ Z := by omega
  have h7 : sb * (sb + 1) * m < 2 ^ Z := by omega
  have h8 : sb * (sb + 1) * m * m < 2 ^ Z := by omega
  have l6 : J * (L * m * sb) < 2 ^ Z := by omega
  have l7 : J * (sb * (sb + 1) * m) < 2 ^ Z := by omega
  have l8 : J * (sb * (sb + 1) * m * m) < 2 ^ Z := by omega
  have hmZ : m < 2 ^ Z := by omega
  have hJZ : J < 2 ^ Z := by omega
  have hLZ : L < 2 ^ Z := by omega
  have hsZ : sb < 2 ^ Z := by omega
  refine Ev.seq (opZ Z (x := ((L * m : ℕ) : ℤ)) (by regs; rw [hL, hm]; push_cast; ring) (by omega)
      (aok_reg (by omega) hL hLZ) (aok_reg (by omega) hm hmZ) (natAbs_cast_lt hLm)) <|
    Ev.seq (opZ Z (x := ((L * m * sb : ℕ) : ℤ)) (by regs; rw [hs]; push_cast; ring) (by omega)
      (aok_reg (X := L * m) (by omega) (by regs) hLm) (aok_reg (by omega) (by regs; exact hs) hsZ)
      (natAbs_cast_lt h6)) <|
    Ev.seq (opZ Z (x := ((sb + 1 : ℕ) : ℤ)) (by regs; rw [hs]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact hs) hsZ) (aok_lit 1 (by simp; omega)) (natAbs_cast_lt h71)) <|
    Ev.seq (opZ Z (x := ((sb * (sb + 1) : ℕ) : ℤ)) (by regs; rw [hs]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact hs) hsZ) (aok_reg (X := sb + 1) (by omega) (by regs) h71)
      (natAbs_cast_lt h72)) <|
    Ev.seq (opZ Z (x := ((sb * (sb + 1) * m : ℕ) : ℤ)) (by regs; rw [hm]; push_cast; ring) (by omega)
      (aok_reg (X := sb * (sb + 1)) (by omega) (by regs) h72) (aok_reg (by omega) (by regs; exact hm) hmZ)
      (natAbs_cast_lt h7)) <|
    Ev.seq (opZ Z (x := ((sb * (sb + 1) * m * m : ℕ) : ℤ)) (by regs; rw [hm]; push_cast; ring) (by omega)
      (aok_reg (X := sb * (sb + 1) * m) (by omega) (by regs) h7) (aok_reg (by omega) (by regs; exact hm) hmZ)
      (natAbs_cast_lt h8)) <|
    Ev.seq (opZ Z (x := ((J * (L * m * sb) : ℕ) : ℤ)) (by regs; rw [hJ]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact hJ) hJZ) (aok_reg (X := L * m * sb) (by omega) (by regs) h6)
      (natAbs_cast_lt l6)) <|
    Ev.seq (opZ Z (x := ((J * (sb * (sb + 1) * m) : ℕ) : ℤ)) (by regs; rw [hJ]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact hJ) hJZ) (aok_reg (X := sb * (sb + 1) * m) (by omega) (by regs) h7)
      (natAbs_cast_lt l7)) <|
    Ev.seq (opZ Z (x := ((J * (sb * (sb + 1) * m * m) : ℕ) : ℤ)) (by regs; rw [hJ]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact hJ) hJZ) (aok_reg (X := sb * (sb + 1) * m * m) (by omega) (by regs) h8)
      (natAbs_cast_lt l8)) <|
    Ev.skip _

theorem prmC_spec {Z b n p : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hVB : VB n p < 2 ^ Z)
    (hm : s.reg b = (fieldDeg n : ℤ)) (hJ : s.reg (b + 6) = (Prm.J n : ℤ)) (hs : s.reg (b + 8) = (WRowT.sB n : ℤ))
    (hL : s.reg (b + 10) = (Prm.L n p : ℤ)) :
    let s' := ((prmC b).run s).val
    s'.reg (b + 11) = (WRowT.S6 n p : ℤ) ∧ s'.reg (b + 12) = (WRowT.S7 n : ℤ) ∧ s'.reg (b + 13) = (WRowT.S8 n : ℤ) ∧
      s'.reg (b + 14) = ((Prm.J n * WRowT.S6 n p : ℕ) : ℤ) ∧ s'.reg (b + 15) = ((Prm.J n * WRowT.S7 n : ℕ) : ℤ) ∧
      s'.reg (b + 16) = ((Prm.J n * WRowT.S8 n : ℕ) : ℤ) ∧
      s'.reg (b + 17) = (Gf (Prm.J n * WRowT.S6 n p) : ℤ) ∧ s'.reg (b + 18) = (Gf (Prm.J n * WRowT.S7 n) : ℤ) ∧
      s'.reg (b + 19) = (Gf (Prm.J n * WRowT.S8 n) : ℤ) ∧ Frm (b + 11) (b + 64) s s' ∧
      ((prmC b).run s).cost ≤ costC n p * uC Z := by
  intro s'
  have hZ : 2 ≤ Z := by
    by_contra h
    have : 2 ^ Z ≤ 2 := by
      calc 2 ^ Z ≤ 2 ^ 1 := two_pow_le (by omega)
        _ = 2 := by norm_num
    omega
  have hV := P6_le_VB n p
  obtain ⟨-, -, -, -, -, -, -, d8, d9, d10, -, -⟩ := P6_facts n p
  have E1 := prmC_vals s hb hbZ hVB hm hJ hs hL
  set s1 := ((((((((s.setReg (b + 11) ((Prm.L n p * fieldDeg n : ℕ) : ℤ)).setReg (b + 11) (WRowT.S6 n p : ℤ)).setReg
        (b + 12) ((WRowT.sB n + 1 : ℕ) : ℤ)).setReg (b + 12) ((WRowT.sB n * (WRowT.sB n + 1) : ℕ) : ℤ)).setReg
        (b + 12) (WRowT.S7 n : ℤ)).setReg (b + 13) (WRowT.S8 n : ℤ)).setReg (b + 14)
        ((Prm.J n * WRowT.S6 n p : ℕ) : ℤ)).setReg (b + 15) ((Prm.J n * WRowT.S7 n : ℕ) : ℤ)).setReg (b + 16)
        ((Prm.J n * WRowT.S8 n : ℕ) : ℤ) with hs1
  have hS6 : WRowT.S6 n p = Prm.L n p * fieldDeg n * WRowT.sB n := rfl
  have hS7 : WRowT.S7 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n := rfl
  have hS8 : WRowT.S8 n = WRowT.sB n * (WRowT.sB n + 1) * fieldDeg n * fieldDeg n := rfl
  rw [← hS6] at d8; rw [← hS7] at d9; rw [← hS8] at d10
  obtain ⟨a1, a2, a3, a4, a5⟩ := gP_spec (Z := Z) (len := b + 14) (g := b + 17) (tmp := b + 20) (w := b + 32)
    (X := Prm.J n * WRowT.S6 n p) s1 hZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [hs1]; regs) (by omega)
  set s2 := ((gP (b + 14) (b + 17) (b + 20) (b + 32)).run s1).val with hs2
  obtain ⟨b1, b2, b3, b4, b5⟩ := gP_spec (Z := Z) (len := b + 15) (g := b + 18) (tmp := b + 20) (w := b + 32)
    (X := Prm.J n * WRowT.S7 n) s2 hZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [a2 (b + 15) (by omega) (by omega) (by omega), hs1]; regs) (by omega)
  set s3 := ((gP (b + 15) (b + 18) (b + 20) (b + 32)).run s2).val with hs3
  obtain ⟨c1, c2, c3, c4, c5⟩ := gP_spec (Z := Z) (len := b + 16) (g := b + 19) (tmp := b + 20) (w := b + 32)
    (X := Prm.J n * WRowT.S8 n) s3 hZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by rw [b2 (b + 16) (by omega) (by omega) (by omega), a2 (b + 16) (by omega) (by omega) (by omega), hs1]; regs)
    (by omega)
  set s4 := ((gP (b + 16) (b + 19) (b + 20) (b + 32)).run s3).val with hs4
  have E : Ev s (prmC b) s4 (uN Z 9 + ((5 * (Prm.J n * WRowT.S6 n p) + 10) * uC Z +
      ((5 * (Prm.J n * WRowT.S7 n) + 10) * uC Z + (5 * (Prm.J n * WRowT.S8 n) + 10) * uC Z))) :=
    E1.seq ((Ev.of a5).seq ((Ev.of b5).seq (Ev.of c5)))
  have hs' : s' = s4 := E.1
  rw [hs']
  have k : ∀ j, j < b + 17 ∨ (b + 20 < j ∧ j < b + 32) ∨ b + 35 ≤ j → s4.reg j = s1.reg j := fun j hj => by
    rw [c2 j (by omega) (by omega) (by omega), b2 j (by omega) (by omega) (by omega), a2 j (by omega) (by omega) (by omega)]
  refine ⟨by rw [k _ (by omega), hs1]; regs, by rw [k _ (by omega), hs1]; regs, by rw [k _ (by omega), hs1]; regs,
    by rw [k _ (by omega), hs1]; regs, by rw [k _ (by omega), hs1]; regs, by rw [k _ (by omega), hs1]; regs,
    by rw [c2 _ (by omega) (by omega) (by omega), b2 _ (by omega) (by omega) (by omega)]; exact a1,
    by rw [c2 _ (by omega) (by omega) (by omega)]; exact b1, c1, ⟨fun j hj => ?_, ?_, ?_⟩, E.2.trans ?_⟩
  · rw [k j (by omega), hs1]; regs
  · rw [c3, b3, a3]; rfl
  · rw [c4, b4, a4]; rfl
  · rw [uN_eq]; unfold costC; apply le_of_eq; ring

/-! ### The whole parameter stage -/

/-- **The parameter stage.** -/
def prmP (b : ℕ) : Prog := .seq (prmA b) (.seq (prmB b) (prmC b))

theorem prmP_spec {Z b n p : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (hVB : VB n p < 2 ^ Z) (h0 : s.reg 0 = (n : ℤ)) (h1 : s.reg 1 = (p : ℤ)) :
    PrmV b n p ((prmP b).run s).val ∧ Frm b (b + 64) s ((prmP b).run s).val ∧
      ((prmP b).run s).cost ≤ (costA n + costB n + costC n p) * uC Z := by
  obtain ⟨a0, a1, a2, a3, a4, a5, af, ac⟩ := prmA_spec (Z := Z) (b := b) (n := n) s hb hbZ hnZ h0
  set s1 := ((prmA b).run s).val with hs1
  have s10 : s1.reg 0 = n := by rw [af.1 0 (by omega)]; exact h0
  have s11 : s1.reg 1 = p := by rw [af.1 1 (by omega)]; exact h1
  obtain ⟨b6, b8, b10, bf, bc⟩ := prmB_spec (Z := Z) (b := b) (n := n) (p := p) s1 hb hbZ hnZ hVB s10 s11 a5
  set s2 := ((prmB b).run s1).val with hs2
  obtain ⟨c11, c12, c13, c14, c15, c16, c17, c18, c19, cf, cc⟩ := prmC_spec (Z := Z) (b := b) (n := n) (p := p) s2
    hb hbZ hVB (by rw [bf.1 b (by omega)]; exact a0) b6 b8 b10
  set s3 := ((prmC b).run s2).val with hs3
  have E : Ev s (prmP b) s3 (costA n * uC Z + (costB n * uC Z + costC n p * uC Z)) :=
    (Ev.of ac).seq ((Ev.of bc).seq (Ev.of cc))
  rw [E.1]
  have k2 : ∀ j, j < b + 11 → s3.reg j = s2.reg j := fun j hj => cf.1 j (by omega)
  have k1 : ∀ j, j < b + 6 → s3.reg j = s1.reg j := fun j hj => by rw [k2 j (by omega), bf.1 j (by omega)]
  refine ⟨⟨by rw [k1 0 (by omega)]; exact s10, by rw [k1 1 (by omega)]; exact s11, by rw [k1 b (by omega)]; exact a0,
    by rw [k1 (b + 1) (by omega)]; exact a1, by rw [k1 (b + 2) (by omega)]; exact a2,
    by rw [k1 (b + 3) (by omega)]; exact a3, by rw [k1 (b + 4) (by omega)]; exact a4,
    by rw [k1 (b + 5) (by omega)]; exact a5, by rw [k2 (b + 6) (by omega)]; exact b6,
    by rw [k2 (b + 8) (by omega)]; exact b8, by rw [k2 (b + 10) (by omega)]; exact b10,
    c11, c12, c13, c14, c15, c16, c17, c18, c19⟩,
    (af.trans (bf.mono (by omega) (le_refl _))).trans (cf.mono (by omega) (le_refl _)),
    E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis
