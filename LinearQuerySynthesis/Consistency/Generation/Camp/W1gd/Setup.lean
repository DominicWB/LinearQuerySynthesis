import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Loop
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.SchedB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEvW
import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Comp

set_option autoImplicit false

/-!
* `setupP b Kz`: from `n, p` in registers `0, 1`, the atoms `[n, p, J n]` into registers `b, b + 1, b + 2`
 (`schedP` for `J n`, scratch `b + 3 … b + 6`) and the value width `Kz (n + p + 1) + 2` into register
 `b + 7`; **`setupP_spec`**: values, frame (registers outside `b … b + 7`, the arrays and the tape kept) and
 the time `≤ 10^6 (Kz + 4)^2 Q^3 cB Zi`, `Q = n + p + 1`, when `b + 8 < 2^Zi`;
* `cB_add`, `cB_12`, `cB_le_sq`, `le_cB`: the charge `cB` of a sum, of a shifted width, of a value width;
* `Q3_le_BdG`: `(n + p + 1)^3 ≤ BdG n p`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen W1jB

/-! ### Charge bounds -/


theorem cB_12 (Z : ℕ) : cB (Z + 12) ≤ 625 * cB Z := by
  have h : 2 * (Z + 12) + 1 ≤ 25 * (2 * Z + 1) := by omega
  have h2 := Nat.pow_le_pow_left h 2
  unfold cB
  calc 4 * (2 * (Z + 12) + 1) ^ 2 ≤ 4 * (25 * (2 * Z + 1)) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 625 * (4 * (2 * Z + 1) ^ 2) := by ring

theorem cB_le_sq (D : ℕ) : cB D ≤ 16 * (D + 1) ^ 2 := by
  have h2 := Nat.pow_le_pow_left (show 2 * D + 1 ≤ 2 * (D + 1) by omega) 2
  unfold cB
  calc 4 * (2 * D + 1) ^ 2 ≤ 4 * (2 * (D + 1)) ^ 2 := Nat.mul_le_mul_left _ h2
    _ = 16 * (D + 1) ^ 2 := by ring

theorem le_cB (Z : ℕ) : Z ≤ cB Z ∧ 4 ≤ cB Z := by
  have h : 2 * Z + 1 ≤ (2 * Z + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  unfold cB; constructor <;> omega

theorem cB_mono' {x y : ℕ} (h : x ≤ y) : cB x ≤ cB y  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.cB_mono, *]

theorem Q3_le_BdG (n p : ℕ) : (n + p + 1) ^ 3 ≤ W1jB.BdG n p := by
  unfold W1jB.BdG
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ vA2 n p ^ 2 := Nat.one_le_pow _ _ hv
  have h3 : (n + p + 1) ^ 3 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by
    calc (n + p + 1) ^ 3 = 1 * (n + p + 1) ^ 3 * 1 := by ring
      _ ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) h2
  omega

/-- The polynomial bound of the setup's time. -/
theorem setup_arith {n Q Kz Zi D : ℕ} (hQ : n + 1 ≤ Q) (hD : D = (Kz + 4) * Q) :
    2 * (Zi + D + 1) + 2 * (Zi + D + 1) + (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + n + 11)) +
      (3 * (Zi + D + 1) + cB D) + (3 * (Zi + D + 1) + cB D) + (3 * (Zi + D + 1) + cB D) +
      (3 * (Zi + D + 1) + cB D) ≤ 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB Zi := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  set X := cB Zi with hX
  have hQ1 : 1 ≤ Q := by omega
  have hcD : cB D ≤ 16 * (D + 1) ^ 2 := cB_le_sq D
  have hcn : cB (n + 10) ≤ 16 * (n + 11) ^ 2 := cB_le_sq (n + 10)
  have hn11 : n + 11 ≤ 11 * Q := by omega
  have hKQ : (Kz + 4) * Q = Kz * Q + 4 * Q := by ring
  have hD1 : D + 1 ≤ 2 * ((Kz + 4) * Q) := by omega
  set M := (Kz + 4) ^ 2 * Q ^ 3 * X with hM
  have hQ3 : Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
  have hQ2 : Q ^ 2 ≤ Q ^ 3 := Nat.pow_le_pow_right hQ1 (by norm_num)
  have hK2 : Kz + 4 ≤ (Kz + 4) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hK16 : 16 ≤ (Kz + 4) ^ 2 := by
    have := Nat.pow_le_pow_left (show 4 ≤ Kz + 4 by omega) 2; simpa using this
  have hQ3X : Q ^ 3 ≤ Q ^ 3 * X := Nat.le_mul_of_pos_right _ (by omega)
  have hQ2X : Q ^ 2 ≤ Q ^ 2 * X := Nat.le_mul_of_pos_right _ (by omega)
  have m1 : X ≤ M := by
    have : 1 ≤ (Kz + 4) ^ 2 * Q ^ 3 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc X = 1 * X := by ring
      _ ≤ (Kz + 4) ^ 2 * Q ^ 3 * X := Nat.mul_le_mul_right _ this
  have m2 : (Kz + 4) * Q ≤ M := by
    calc (Kz + 4) * Q ≤ (Kz + 4) ^ 2 * (Q ^ 3 * X) := Nat.mul_le_mul hK2 (hQ3.trans hQ3X)
      _ = M := by rw [hM]; ring
  have m3 : (Kz + 4) ^ 2 * Q ^ 2 ≤ M := by
    calc (Kz + 4) ^ 2 * Q ^ 2 ≤ (Kz + 4) ^ 2 * (Q ^ 3 * X) := Nat.mul_le_mul_left _ (hQ2.trans hQ3X)
      _ = M := by rw [hM]; ring
  have m4 : 16 * (Q ^ 3 * X) ≤ M := by
    calc 16 * (Q ^ 3 * X) ≤ (Kz + 4) ^ 2 * (Q ^ 3 * X) := Nat.mul_le_mul_right _ hK16
      _ = M := by rw [hM]; ring
  have hD2 : (D + 1) ^ 2 ≤ 4 * ((Kz + 4) ^ 2 * Q ^ 2) := by
    calc (D + 1) ^ 2 ≤ (2 * ((Kz + 4) * Q)) ^ 2 := Nat.pow_le_pow_left hD1 2
      _ = 4 * ((Kz + 4) ^ 2 * Q ^ 2) := by ring
  have hs : (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + n + 11)) ≤ 2600000 * (Q ^ 3 * X) := by
    have a1 : 181 * n + 5 ≤ 186 * Q := by omega
    have a2 : (n + 11) ^ 2 ≤ (11 * Q) ^ 2 := Nat.pow_le_pow_left hn11 2
    have a2' : (11 * Q) ^ 2 = 121 * Q ^ 2 := by ring
    have hQQ : Q ≤ Q ^ 2 := Nat.le_self_pow (by norm_num) Q
    have a3 : 7 * cB (n + 10) + 16 * (Zi + n + 11) ≤ 13552 * Q ^ 2 + 176 * Q + 16 * Zi := by omega
    have a4 : 13552 * Q ^ 2 + 176 * Q + 16 * Zi ≤ 13744 * (Q ^ 2 * X) := by
      have : Zi ≤ Q ^ 2 * X := hZc.trans (Nat.le_mul_of_pos_left _ (by positivity))
      omega
    calc (181 * n + 5) * (7 * cB (n + 10) + 16 * (Zi + n + 11)) ≤ 186 * Q * (13744 * (Q ^ 2 * X)) :=
          Nat.mul_le_mul a1 (a3.trans a4)
      _ = 2556384 * (Q ^ 3 * X) := by ring
      _ ≤ 2600000 * (Q ^ 3 * X) := Nat.mul_le_mul_right _ (by norm_num)
  have h5 : 2600000 * (Q ^ 3 * X) ≤ 162500 * M := by
    have := Nat.mul_le_mul_left 162500 m4; omega
  have e8 : 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * X = 1000000 * M := by rw [hM]; ring
  rw [e8]
  omega

/-! ### The setup -/

/-- **The setup**: atoms `[n, p, J n]` into registers `b, b + 1, b + 2`, the width `Kz (n + p + 1) + 2` into
register `b + 7`. -/
def setupP (b Kz : ℕ) : Prog :=
  .seq (.ins (.mov (.reg b) (.reg 0)))
    (.seq (.ins (.mov (.reg (b + 1)) (.reg 1)))
      (.seq (schedP (b + 3) (b + 2) (b + 4) (b + 5) (b + 6))
        (.seq (.ins (.op .add (.reg (b + 7)) (.reg 0) (.reg 1)))
          (.seq (.ins (.op .add (.reg (b + 7)) (.reg (b + 7)) (.imm 1)))
            (.seq (.ins (.op .mul (.reg (b + 7)) (.reg (b + 7)) (.imm (Kz : ℤ))))
              (.ins (.op .add (.reg (b + 7)) (.reg (b + 7)) (.imm 2))))))))

theorem run_movRR (d r : ℕ) (s : St) :
    ((Prog.ins (.mov (.reg d) (.reg r))).run s).val = s.setReg d (s.reg r) ∧
    ((Prog.ins (.mov (.reg d) (.reg r))).run s).cost = acc r (s.reg r) + acc d (s.reg r) := ⟨rfl, rfl⟩

theorem reg_set (s : St) (d r : ℕ) (x : ℤ) : (s.setReg d x).reg r = if r = d then x else s.reg r := by
  simp only [St.setReg, Function.update_apply]

/-- **The setup meets its specification.** -/
theorem setupP_spec (n p b Kz Zi : ℕ) (hb : 8 ≤ b) (hZ : b + 8 < 2 ^ Zi) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) :
    ((setupP b Kz).run s).val.reg b = n ∧ ((setupP b Kz).run s).val.reg (b + 1) = p ∧
    ((setupP b Kz).run s).val.reg (b + 2) = (Prm.J n : ℤ) ∧
    ((setupP b Kz).run s).val.reg (b + 7) = ((Kz * (n + p + 1) + 2 : ℕ) : ℤ) ∧
    (∀ j, (j < b ∨ b + 8 ≤ j) → ((setupP b Kz).run s).val.reg j = s.reg j) ∧
    ((setupP b Kz).run s).val.arr = s.arr ∧ ((setupP b Kz).run s).val.out = s.out ∧
    ((setupP b Kz).run s).cost ≤ 1000000 * (Kz + 4) ^ 2 * (n + p + 1) ^ 3 * cB Zi := by
  set Q := n + p + 1 with hQ
  set D := (Kz + 4) * Q with hD
  have hQ1 : 1 ≤ Q := by omega
  have hKQ : Kz * Q + 4 * Q = D := by rw [hD]; ring
  have hQ4 : 4 ≤ 4 * Q := by omega
  have hDlt : D < 2 ^ D := Nat.lt_two_pow_self
  have hnD : n ≤ D := by omega
  have hpD : p ≤ D := by omega
  have hQD : Q ≤ D := by omega
  have hKzD : Kz ≤ D := by nlinarith
  have hQKD : Q * Kz + 2 ≤ D := by nlinarith
  have hlt : ∀ {m : ℕ}, m ≤ D → m < 2 ^ D := fun hm => lt_of_le_of_lt hm hDlt
  have hb' : ∀ j, j ≤ b + 7 → j < 2 ^ Zi := fun j hj => by omega
  -- the states
  set s1 := s.setReg b (n : ℤ) with hs1
  set s2 := s1.setReg (b + 1) (p : ℤ) with hs2
  have r2 : ∀ j, j ≠ b → j ≠ b + 1 → s2.reg j = s.reg j := fun j h1 h2 => by
    rw [hs2, reg_set, ite_eq_right h2, hs1, reg_set, ite_eq_right h1]
  have e1 : ((Prog.ins (.mov (.reg b) (.reg 0))).run s).val = s1 := by
    rw [(run_movRR b 0 s).1, h0]
  have e2 : ((Prog.ins (.mov (.reg (b + 1)) (.reg 1))).run s1).val = s2 := by
    rw [(run_movRR (b + 1) 1 s1).1, hs1, reg_set, ite_eq_right (by omega), h1]
  have s2_0 : s2.reg 0 = n := by rw [r2 0 (by omega) (by omega), h0]
  obtain ⟨k1, _, _, k4, k5, k6, k7⟩ := schedP_spec n (b + 3) (b + 2) (b + 4) (b + 5) (b + 6) Zi
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (hb' _ (by omega)) (hb' _ (by omega)) (hb' _ (by omega)) (hb' _ (by omega))
    (hb' _ (by omega)) s2 s2_0
  set s3 := ((schedP (b + 3) (b + 2) (b + 4) (b + 5) (b + 6)).run s2).val with hs3
  have r3 : ∀ j, (j < b + 2 ∨ b + 7 ≤ j) → s3.reg j = s2.reg j := fun j hj =>
    k4 j (by omega) (by omega) (by omega) (by omega) (by omega)
  have s3_0 : s3.reg 0 = n := by rw [r3 0 (by omega), s2_0]
  have s3_1 : s3.reg 1 = p := by rw [r3 1 (by omega), r2 1 (by omega) (by omega), h1]
  set s4 := s3.setReg (b + 7) ((n : ℤ) + p) with hs4
  set s5 := s4.setReg (b + 7) ((n : ℤ) + p + 1) with hs5
  set s6 := s5.setReg (b + 7) (((n : ℤ) + p + 1) * Kz) with hs6
  set s7 := s6.setReg (b + 7) (((n : ℤ) + p + 1) * Kz + 2) with hs7
  have e4 : ((Prog.ins (.op .add (.reg (b + 7)) (.reg 0) (.reg 1))).run s3).val = s4 := by
    rw [run_op_val]; show s3.setReg (b + 7) (s3.reg 0 + s3.reg 1) = s4; rw [s3_0, s3_1]
  have s4_7 : s4.reg (b + 7) = (n : ℤ) + p := by rw [hs4, reg_set, ite_eq_left rfl]
  have e5 : ((Prog.ins (.op .add (.reg (b + 7)) (.reg (b + 7)) (.imm 1))).run s4).val = s5 := by
    rw [run_op_val]; show s4.setReg (b + 7) (s4.reg (b + 7) + 1) = s5; rw [s4_7]
  have s5_7 : s5.reg (b + 7) = (n : ℤ) + p + 1 := by rw [hs5, reg_set, ite_eq_left rfl]
  have e6 : ((Prog.ins (.op .mul (.reg (b + 7)) (.reg (b + 7)) (.imm (Kz : ℤ)))).run s5).val = s6 := by
    rw [run_op_val]; show s5.setReg (b + 7) (s5.reg (b + 7) * Kz) = s6; rw [s5_7]
  have s6_7 : s6.reg (b + 7) = ((n : ℤ) + p + 1) * Kz := by rw [hs6, reg_set, ite_eq_left rfl]
  have e7 : ((Prog.ins (.op .add (.reg (b + 7)) (.reg (b + 7)) (.imm 2))).run s6).val = s7 := by
    rw [run_op_val]; show s6.setReg (b + 7) (s6.reg (b + 7) + 2) = s7; rw [s6_7]
  have hval : ((setupP b Kz).run s).val = s7 := by
    simp only [setupP, run_seq_val, e1, e2, ← hs3, e4, e5, e6, e7]
  have r7 : ∀ j, j ≠ b + 7 → s7.reg j = s3.reg j := fun j hj => by
    rw [hs7, reg_set, ite_eq_right hj, hs6, reg_set, ite_eq_right hj, hs5, reg_set, ite_eq_right hj, hs4, reg_set, ite_eq_right hj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hval, r7 b (by omega), r3 b (by omega), hs2, reg_set, ite_eq_right (by omega), hs1, reg_set, ite_eq_left rfl]
  · rw [hval, r7 (b + 1) (by omega), r3 (b + 1) (by omega), hs2, reg_set, ite_eq_left rfl]
  · rw [hval, r7 (b + 2) (by omega)]; exact k1
  · rw [hval, hs7, reg_set, ite_eq_left rfl, hQ]; push_cast; ring
  · intro j hj
    rw [hval, r7 j (by omega), r3 j (by omega), r2 j (by omega) (by omega)]
  · rw [hval]; show s3.arr = s.arr; rw [k5]; rfl
  · rw [hval]; show s3.out = s.out; rw [k6]; rfl
  · -- the time
    simp only [setupP, run_seq_cost, e1, e2, ← hs3, e4, e5, e6]
    have c1 : ((Prog.ins (.mov (.reg b) (.reg 0))).run s).cost ≤ 2 * (Zi + D + 1) := by
      rw [(run_movRR b 0 s).2, h0]
      have := acc_le (hb' 0 (by omega)) (natAbs_lt_of (m := n) rfl (hlt hnD))
      have := acc_le (hb' b (by omega)) (natAbs_lt_of (m := n) rfl (hlt hnD))
      omega
    have c2 : ((Prog.ins (.mov (.reg (b + 1)) (.reg 1))).run s1).cost ≤ 2 * (Zi + D + 1) := by
      rw [(run_movRR (b + 1) 1 s1).2, hs1, reg_set, ite_eq_right (by omega), h1]
      have := acc_le (hb' 1 (by omega)) (natAbs_lt_of (m := p) rfl (hlt hpD))
      have := acc_le (hb' (b + 1) (by omega)) (natAbs_lt_of (m := p) rfl (hlt hpD))
      omega
    have c4 := op_cost .add (b + 7) (.reg 0) (.reg 1) s3 (Zi := Zi) (D := D) (hb' _ le_rfl)
      ⟨hb' 0 (by omega), natAbs_lt_of s3_0 (hlt hnD)⟩ ⟨hb' 1 (by omega), natAbs_lt_of s3_1 (hlt hpD)⟩
      (natAbs_lt_of (m := n + p) (by show s3.reg 0 + s3.reg 1 = _; rw [s3_0, s3_1]; push_cast; ring)
        (hlt (by omega)))
    have c5 := op_cost .add (b + 7) (.reg (b + 7)) (.imm 1) s4 (Zi := Zi) (D := D) (hb' _ le_rfl)
      ⟨hb' _ le_rfl, natAbs_lt_of (m := n + p) (by rw [s4_7]; push_cast; ring) (hlt (by omega))⟩
      (show (1 : ℤ).natAbs < 2 ^ D from hlt (by omega))
      (natAbs_lt_of (m := Q) (by show s4.reg (b + 7) + 1 = _; rw [s4_7, hQ]; push_cast; ring)
        (hlt hQD))
    have c6 := op_cost .mul (b + 7) (.reg (b + 7)) (.imm (Kz : ℤ)) s5 (Zi := Zi) (D := D) (hb' _ le_rfl)
      ⟨hb' _ le_rfl, natAbs_lt_of (m := Q) (by rw [s5_7, hQ]; push_cast; ring) (hlt hQD)⟩
      (show ((Kz : ℕ) : ℤ).natAbs < 2 ^ D by rw [Int.natAbs_natCast]; exact hlt hKzD)
      (natAbs_lt_of (m := Q * Kz) (by show s5.reg (b + 7) * Kz = _; rw [s5_7, hQ]; push_cast; ring)
        (hlt (by omega)))
    have c7 := op_cost .add (b + 7) (.reg (b + 7)) (.imm 2) s6 (Zi := Zi) (D := D) (hb' _ le_rfl)
      ⟨hb' _ le_rfl, natAbs_lt_of (m := Q * Kz) (by rw [s6_7, hQ]; push_cast; ring) (hlt (by omega))⟩
      (show (2 : ℤ).natAbs < 2 ^ D from hlt (by omega))
      (natAbs_lt_of (m := Q * Kz + 2) (by show s6.reg (b + 7) + 2 = _; rw [s6_7, hQ]; push_cast; ring)
        (hlt hQKD))
    have := setup_arith (n := n) (Q := Q) (Kz := Kz) (Zi := Zi) (D := D) (by omega) hD
    omega

end W1gd

end IBC

end LinearQuerySynthesis

