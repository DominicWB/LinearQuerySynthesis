import LinearQuerySynthesis.Refined.GenCostT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Prm1
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Irr2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
From `n, p` in registers `0, 1`, `prmP b` computes into registers `b, b + 1, …`:
`m = fieldDeg n`, `Bv = 2m + 4`, `f = modulus n`, `size f`, `2^m`, `2^n`, `J`, `sB`, `L`, `S6`, `S7`, `S8`,
the table lengths `J·S6, J·S7, J·S8` and the exponent bounds `G = clog (len + 1) + 1`; scratch from `b + 32`.
`prmP_spec`: the values (`PrmV`), registers below `b`, the arrays and the tape kept, the time.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined GF2

/-- The exponent bound of a table of length `x`. -/
def Gf (x : ℕ) : ℕ := Nat.clog 2 (x + 1) + 1

/-- One product `(J+1)(sB+1)²(m+1)²(L+1)` dominating the table numbers. -/
def P6 (n p : ℕ) : ℕ :=
  (Prm.J n + 1) * (WRowT.sB n + 1) * (WRowT.sB n + 1) * (fieldDeg n + 1) * (fieldDeg n + 1) * (Prm.L n p + 1)

/-- **The value bound** of the parameter stage. -/
def VB (n p : ℕ) : ℕ := 4 * P6 n p + 4 * ((Prm.J n + 1) * 2 ^ (n + 1)) + p + 16 * n + 64

/-- **The numbers in their registers.** -/
def PrmV (b n p : ℕ) (t : St) : Prop :=
  t.reg 0 = n ∧ t.reg 1 = p ∧ t.reg b = (fieldDeg n : ℤ) ∧ t.reg (b + 1) = ((2 * fieldDeg n + 4 : ℕ) : ℤ) ∧
  t.reg (b + 2) = (modulus n : ℤ) ∧ t.reg (b + 3) = ((modulus n).size : ℤ) ∧
  t.reg (b + 4) = ((2 ^ fieldDeg n : ℕ) : ℤ) ∧ t.reg (b + 5) = ((2 ^ n : ℕ) : ℤ) ∧
  t.reg (b + 6) = (Prm.J n : ℤ) ∧ t.reg (b + 8) = (WRowT.sB n : ℤ) ∧ t.reg (b + 10) = (Prm.L n p : ℤ) ∧
  t.reg (b + 11) = (WRowT.S6 n p : ℤ) ∧ t.reg (b + 12) = (WRowT.S7 n : ℤ) ∧ t.reg (b + 13) = (WRowT.S8 n : ℤ) ∧
  t.reg (b + 14) = ((Prm.J n * WRowT.S6 n p : ℕ) : ℤ) ∧ t.reg (b + 15) = ((Prm.J n * WRowT.S7 n : ℕ) : ℤ) ∧
  t.reg (b + 16) = ((Prm.J n * WRowT.S8 n : ℕ) : ℤ) ∧
  t.reg (b + 17) = (Gf (Prm.J n * WRowT.S6 n p) : ℤ) ∧ t.reg (b + 18) = (Gf (Prm.J n * WRowT.S7 n) : ℤ) ∧
  t.reg (b + 19) = (Gf (Prm.J n * WRowT.S8 n) : ℤ)


theorem modulus_lt (n : ℕ) : modulus n < 2 ^ (fieldDeg n + 1) := by
  rw [← _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size]; exact Nat.lt_size_self _

theorem fieldDeg_le (n : ℕ) : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega

theorem fieldDeg_eq (n : ℕ) : n + (if n = 0 then 1 else 0) = fieldDeg n := by
  unfold fieldDeg; split_ifs with h <;> omega

/-! ### Chunk A: `m, Bv, f, size f, 2^m, 2^n` -/

/-- Chunk A. -/
def prmA (b : ℕ) : Prog := .seq (Prog.seqs [
  .ins (.op .eq (.reg (b + 6)) (.reg 0) (.imm 0)),
  .ins (.op .add (.reg b) (.reg 0) (.reg (b + 6))),
  .ins (.op .mul (.reg (b + 1)) (.reg b) (.imm 2)),
  .ins (.op .add (.reg (b + 1)) (.reg (b + 1)) (.imm 4))]) <| .seq (findIrrP b (b + 32) (b + 1)) <|
  .seq (Prog.seqs [.ins (.mov (.reg (b + 2)) (.reg (b + 32))), .ins (.op .add (.reg (b + 3)) (.reg b) (.imm 1))]) <|
  Prog.seqs [pw2P b (b + 4), pw2P 0 (b + 5)]

/-- The time of chunk A, in units. -/
def costA (n : ℕ) : ℕ :=
  2 ^ fieldDeg n * (cF (fieldDeg n) (2 * fieldDeg n + 4) + 1) + 4 * fieldDeg n + 2 * n + 16

theorem prmA_spec {Z b n : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 128 < 2 ^ Z) (hnZ : 4 * n + 20 ≤ Z)
    (h0 : s.reg 0 = (n : ℤ)) :
    let s' := ((prmA b).run s).val
    s'.reg b = (fieldDeg n : ℤ) ∧ s'.reg (b + 1) = ((2 * fieldDeg n + 4 : ℕ) : ℤ) ∧
      s'.reg (b + 2) = (modulus n : ℤ) ∧ s'.reg (b + 3) = ((modulus n).size : ℤ) ∧
      s'.reg (b + 4) = ((2 ^ fieldDeg n : ℕ) : ℤ) ∧ s'.reg (b + 5) = ((2 ^ n : ℕ) : ℤ) ∧
      Frm b (b + 64) s s' ∧ ((prmA b).run s).cost ≤ costA n * uC Z := by
  intro s'
  have hZ : 20 ≤ Z := by omega
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le (show 2 ≤ Z by omega); simpa using this
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hnZ' : n < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' n) (two_pow_le (by omega))
  have hmZ' : 2 * fieldDeg n + 4 < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' _) (two_pow_le (by omega))
  set m := fieldDeg n with hm
  have e1 : Ev s (Prog.seqs [
      .ins (.op .eq (.reg (b + 6)) (.reg 0) (.imm 0)), .ins (.op .add (.reg b) (.reg 0) (.reg (b + 6))),
      .ins (.op .mul (.reg (b + 1)) (.reg b) (.imm 2)), .ins (.op .add (.reg (b + 1)) (.reg (b + 1)) (.imm 4))])
      ((((s.setReg (b + 6) ((if n = 0 then 1 else 0 : ℕ) : ℤ)).setReg b (m : ℤ)).setReg (b + 1)
        ((2 * m : ℕ) : ℤ)).setReg (b + 1) ((2 * m + 4 : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
    (opZ Z (by regs; simp only [h0]; exact_mod_cast eq_ite n 0) (by omega) (aok_reg (by omega) h0 hnZ')
      (aok_lit 0 (by simp)) (natAbs_cast_lt (lt_of_le_of_lt (b2n_le' _) (by omega)))).seq
    ((opZ Z (by regs; rw [h0, hm, ← fieldDeg_eq]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact h0) hnZ')
      (aok_reg (X := if n = 0 then 1 else 0) (by omega) (by regs) (lt_of_le_of_lt (b2n_le' _) (by omega)))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := m) (by omega) (by regs) (by omega))
      (aok_lit 2 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := 2 * m) (by omega) (by regs) (by omega))
      (aok_lit 4 (by simp; omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _))))
  set s1 := (((s.setReg (b + 6) ((if n = 0 then 1 else 0 : ℕ) : ℤ)).setReg b (m : ℤ)).setReg (b + 1)
        ((2 * m : ℕ) : ℤ)).setReg (b + 1) ((2 * m + 4 : ℕ) : ℤ) with hs1
  obtain ⟨f1, f2, f3⟩ := findIrrP_spec (Z := Z) (d := b) (c := b + 32) (B := b + 1) (dv := m) (Bv := 2 * m + 4) s1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hs1]; regs) (by rw [hs1]; regs)
    (by omega) (by omega)
  set s2 := ((findIrrP b (b + 32) (b + 1)).run s1).val with hs2
  have hf : findIrr m = modulus n := rfl
  rw [hf] at f1
  have hfZ : modulus n < 2 ^ Z := lt_of_lt_of_le (modulus_lt n) (two_pow_le (by omega))
  have s2b : s2.reg b = m := by rw [f2.1 b (by omega), hs1]; regs
  have s20 : s2.reg 0 = n := by rw [f2.1 0 (by omega), hs1]; regs; exact h0
  have e2 : Ev s2 (Prog.seqs [.ins (.mov (.reg (b + 2)) (.reg (b + 32))), .ins (.op .add (.reg (b + 3)) (.reg b) (.imm 1))])
      ((s2.setReg (b + 2) (modulus n : ℤ)).setReg (b + 3) ((m + 1 : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (movZ Z (by regs; exact f1) (by omega) (aok_reg (by omega) f1 hfZ)).seq
    ((opZ Z (by regs; rw [s2b]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact s2b) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _))
  set s3 := (s2.setReg (b + 2) (modulus n : ℤ)).setReg (b + 3) ((m + 1 : ℕ) : ℤ) with hs3
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := b) (r := b + 4) (K := m) s3 (by omega) (by omega) (by omega)
    (by omega) (by rw [hs3]; regs; exact s2b) (by omega)
  set s4 := ((pw2P b (b + 4)).run s3).val with hs4
  obtain ⟨v1, v2, v3⟩ := pw2P_spec (Z := Z) (k := 0) (r := b + 5) (K := n) s4 (by omega) (by omega) (by omega)
    (by omega) (by rw [w2.1 0 (by omega), hs3]; regs; exact s20) (by omega)
  set s5 := ((pw2P 0 (b + 5)).run s4).val with hs5
  have E : Ev s (prmA b) s5 (uC Z + (uC Z + (uC Z + (uC Z + 0))) + ((2 * m + 6 + 2 ^ m * (cF m (2 * m + 4) + 1)) * uC Z +
      ((uC Z + (uC Z + 0)) + ((2 * m + 2) * uC Z + ((2 * n + 2) * uC Z + 0))))) :=
    e1.seq ((Ev.of f3).seq ((e2.seq ((Ev.of w3).seq ((Ev.of v3).seq (Ev.skip _))))))
  have hs' : s' = s5 := E.1
  rw [hs']
  have hsz := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  refine ⟨?_, ?_, ?_, ?_, ?_, v1, ?_, E.2.trans (le_of_eq (by unfold costA; ring))⟩
  · rw [v2.1 b (by omega), w2.1 b (by omega), hs3]; regs; exact s2b
  · rw [v2.1 (b + 1) (by omega), w2.1 (b + 1) (by omega), hs3]; regs
    rw [f2.1 (b + 1) (by omega), hs1]; regs
  · rw [v2.1 (b + 2) (by omega), w2.1 (b + 2) (by omega), hs3]; regs
  · rw [v2.1 (b + 3) (by omega), w2.1 (b + 3) (by omega), hs3, hsz]; regs; rfl
  · rw [v2.1 (b + 4) (by omega), w1]
  · exact ((((((((Frm.set (s := s) (lo := b) (hi := b + 64) (r := b + 6) (x := _) (by omega) (by omega)).set'
      (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).trans
      (f2.mono (by omega) (by omega))).set' (by omega) (by omega)).set' (by omega) (by omega)).trans
      (w2.mono (by omega) (by omega))).trans (v2.mono (by omega) (by omega))

end W1y

end IBC

end LinearQuerySynthesis
