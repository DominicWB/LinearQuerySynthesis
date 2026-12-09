import LinearQuerySynthesis.Refined.GenCostT
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Tab
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Prm2

set_option autoImplicit false

/-!
From the atoms `aMr n p i` in registers `20, …, 30` (`n, p, J` in `20, 21, 22`, `s_{i+1}, s_{i+2}` in `27, 29`),
`parP` writes `parL n p i` into registers `32, …, 40`, with scratch registers `200, …, 259` only:

* `parA`: `m = fieldDeg n = n + [n = 0]` (register 36), `Bv = 2m + 4`, the modulus `findIrr m` by the trial
 division search `findIrrP` (register 32), `size f = m + 1` (33), `2^m = 2^{size f - 1}` (34, `pw2P`);
* `parB`: `L = (p + 10 + ⌈log₂ (J + 1)⌉) / 2` (35), `e_*(L) = ⌈log₂ (2L + 1)⌉` (37), by `clogP`;
* `parC`: `nZ = 1 + L m` (38), `s_{i+1} nZ` (39), `s_{i+2} nZ` (40).

All values are below `2^Z`, `Z = 3 vA2 + 20`, so every step costs at most `uC Z ≤ 8980 vA2²`; the modulus search
costs `O(4^n (n+1)²)` steps, the two `⌈log₂⌉` loops `O(n + p + 1)`: **`parSpec: W1z.ParSpec`**.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

open Exec Gen W1jB Refined GF2 W1y

/-! ### Chunk A: `m`, the modulus, its size, `2^m` -/

/-- Chunk A. -/
def parA : Prog := .seq (Prog.seqs [
  .ins (.op .eq (.reg 206) (.reg 20) (.imm 0)),
  .ins (.op .add (.reg 36) (.reg 20) (.reg 206)),
  .ins (.op .mul (.reg 201) (.reg 36) (.imm 2)),
  .ins (.op .add (.reg 201) (.reg 201) (.imm 4))]) <| .seq (findIrrP 36 232 201) <|
  .seq (Prog.seqs [.ins (.mov (.reg 32) (.reg 232)), .ins (.op .add (.reg 33) (.reg 36) (.imm 1))]) (pw2P 36 34)

/-- The time of chunk A, in units. -/
def costPA (n : ℕ) : ℕ := 2 ^ fieldDeg n * (cF (fieldDeg n) (2 * fieldDeg n + 4) + 1) + 4 * fieldDeg n + 14

theorem parA_spec {Z n : ℕ} (s : St) (hZ9 : 9 ≤ Z) (hnZ : 2 * n + 10 ≤ Z) (h20 : s.reg 20 = (n : ℤ)) :
    let s' := (parA.run s).val
    s'.reg 32 = (modulus n : ℤ) ∧ s'.reg 33 = ((modulus n).size : ℤ) ∧
      s'.reg 34 = ((2 ^ ((modulus n).size - 1) : ℕ) : ℤ) ∧ s'.reg 36 = (fieldDeg n : ℤ) ∧
      (∀ j, j ≠ 32 → j ≠ 33 → j ≠ 34 → j ≠ 36 → (j < 200 ∨ 260 ≤ j) → s'.reg j = s.reg j) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ (parA.run s).cost ≤ costPA n * uC Z := by
  intro s'
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le (show 9 ≤ Z by omega); simpa using this
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  have hnZ' : n < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' n) (two_pow_le (by omega))
  have hmZ' : 2 * fieldDeg n + 4 < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' _) (two_pow_le (by omega))
  set m := fieldDeg n with hm
  have e1 : Ev s (Prog.seqs [
      .ins (.op .eq (.reg 206) (.reg 20) (.imm 0)), .ins (.op .add (.reg 36) (.reg 20) (.reg 206)),
      .ins (.op .mul (.reg 201) (.reg 36) (.imm 2)), .ins (.op .add (.reg 201) (.reg 201) (.imm 4))])
      ((((s.setReg 206 ((if n = 0 then 1 else 0 : ℕ) : ℤ)).setReg 36 (m : ℤ)).setReg 201
        ((2 * m : ℕ) : ℤ)).setReg 201 ((2 * m + 4 : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
    (opZ Z (by regs; simp only [h20]; exact_mod_cast eq_ite n 0) (by omega) (aok_reg (by omega) h20 hnZ')
      (aok_lit 0 (by simp)) (natAbs_cast_lt (lt_of_le_of_lt (b2n_le' _) (by omega)))).seq
    ((opZ Z (by regs; rw [h20, hm, ← fieldDeg_eq]; push_cast; ring) (by omega)
      (aok_reg (by omega) (by regs; exact h20) hnZ')
      (aok_reg (X := if n = 0 then 1 else 0) (by omega) (by regs) (lt_of_le_of_lt (b2n_le' _) (by omega)))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := m) (by omega) (by regs) (by omega))
      (aok_lit 2 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := 2 * m) (by omega) (by regs) (by omega))
      (aok_lit 4 (by simp; omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _))))
  set s1 := (((s.setReg 206 ((if n = 0 then 1 else 0 : ℕ) : ℤ)).setReg 36 (m : ℤ)).setReg 201
        ((2 * m : ℕ) : ℤ)).setReg 201 ((2 * m + 4 : ℕ) : ℤ) with hs1
  obtain ⟨f1, f2, f3⟩ := findIrrP_spec (Z := Z) (d := 36) (c := 232) (B := 201) (dv := m) (Bv := 2 * m + 4) s1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hs1]; regs) (by rw [hs1]; regs)
    (by omega) (by omega)
  set s2 := ((findIrrP 36 232 201).run s1).val with hs2
  have hf : findIrr m = modulus n := rfl
  rw [hf] at f1
  have hfZ : modulus n < 2 ^ Z := lt_of_lt_of_le (modulus_lt n) (two_pow_le (by omega))
  have s2b : s2.reg 36 = m := by rw [f2.1 36 (by omega), hs1]; regs
  have e2 : Ev s2 (Prog.seqs [.ins (.mov (.reg 32) (.reg 232)), .ins (.op .add (.reg 33) (.reg 36) (.imm 1))])
      ((s2.setReg 32 (modulus n : ℤ)).setReg 33 ((m + 1 : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (movZ Z (by regs; exact f1) (by omega) (aok_reg (by omega) f1 hfZ)).seq
    ((opZ Z (by regs; rw [s2b]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact s2b) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _))
  set s3 := (s2.setReg 32 (modulus n : ℤ)).setReg 33 ((m + 1 : ℕ) : ℤ) with hs3
  obtain ⟨w1, w2, w3⟩ := pw2P_spec (Z := Z) (k := 36) (r := 34) (K := m) s3 (by omega) (by omega) (by omega)
    (by omega) (by rw [hs3]; regs; exact s2b) (by omega)
  set s4 := ((pw2P 36 34).run s3).val with hs4
  have E : Ev s parA s4 (uC Z + (uC Z + (uC Z + (uC Z + 0))) + ((2 * m + 6 + 2 ^ m * (cF m (2 * m + 4) + 1)) * uC Z +
      ((uC Z + (uC Z + 0)) + (2 * m + 2) * uC Z))) :=
    e1.seq ((Ev.of f3).seq (e2.seq (Ev.of w3)))
  have hs' : s' = s4 := E.1
  rw [hs']
  have hsz := _root_.LinearQuerySynthesis.Gen.PrmC.modulus_size n
  refine ⟨?_, ?_, ?_, ?_, fun j h32 h33 h34 h36 hj => ?_, ?_, ?_, E.2.trans (le_of_eq (by unfold costPA; ring))⟩
  · rw [w2.1 32 (by omega), hs3]; regs
  · rw [w2.1 33 (by omega), hs3, hsz]; regs; rfl
  · rw [w1, hsz, Nat.add_sub_cancel]
  · rw [w2.1 36 (by omega), hs3]; regs; exact s2b
  · rw [w2.1 j (by omega), hs3, reg_set_ne h33, reg_set_ne h32, f2.1 j (by omega), hs1]; regs
  · rw [w2.2.1, hs3, arr_set, arr_set, f2.2.1, hs1]; simp only [arr_set]
  · rw [w2.2.2, hs3, out_set, out_set, f2.2.2, hs1]; simp only [out_set]

/-! ### Chunk B: `L` and `e_*(L)` -/

/-- Chunk B. -/
def parB : Prog := .seq (.ins (.op .add (.reg 207) (.reg 22) (.imm 1))) <| .seq (clogP 207 207 240) <|
  .seq (Prog.seqs [.ins (.op .add (.reg 35) (.reg 21) (.reg 240)), .ins (.op .add (.reg 35) (.reg 35) (.imm 10)),
    .ins (.op .div (.reg 35) (.reg 35) (.imm 2)), .ins (.op .mul (.reg 208) (.reg 35) (.imm 2)),
    .ins (.op .add (.reg 208) (.reg 208) (.imm 1))]) <|
  .seq (clogP 208 208 244) (.ins (.mov (.reg 37) (.reg 244)))

/-- The time of chunk B, in units. -/
def costPB (n p : ℕ) : ℕ := 5 * (Prm.J n + 1) + 5 * (2 * Prm.L n p + 1) + 13

theorem parB_spec {Z n p : ℕ} (s : St) (hZ9 : 9 ≤ Z) (hPZ : 2 * p + 360 * n + 30 < 2 ^ Z)
    (h21 : s.reg 21 = (p : ℤ)) (h22 : s.reg 22 = (Prm.J n : ℤ)) :
    let s' := (parB.run s).val
    s'.reg 35 = (Prm.L n p : ℤ) ∧ s'.reg 37 = (estar (Prm.L n p) : ℤ) ∧
      (∀ j, j ≠ 35 → j ≠ 37 → (j < 200 ∨ 260 ≤ j) → s'.reg j = s.reg j) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ (parB.run s).cost ≤ costPB n p * uC Z := by
  intro s'
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le (show 9 ≤ Z by omega); simpa using this
  have hJ := Prm.J_le n
  have e1 : Ev s (.ins (.op .add (.reg 207) (.reg 22) (.imm 1))) (s.setReg 207 ((Prm.J n + 1 : ℕ) : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [h22]; push_cast; ring) (by omega) (aok_reg (by omega) h22 (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))
  set s1 := s.setReg 207 ((Prm.J n + 1 : ℕ) : ℤ) with hs1
  have s17 : s1.reg 207 = ((Prm.J n + 1 : ℕ) : ℤ) := by rw [hs1]; regs
  obtain ⟨g1, g2, g3⟩ := clogP_spec (Z := Z) (x := 207) (k := 207) (c := 240) (X := Prm.J n + 1)
    (K := Prm.J n + 1) s1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s17 s17
    (clog_le_self _) (by omega) (by omega)
  set s2 := ((clogP 207 207 240).run s1).val with hs2
  have s21 : s2.reg 21 = (p : ℤ) := by rw [g2.1 21 (by omega), hs1]; regs; exact h21
  have hcl := clog_le_self (Prm.J n + 1)
  have hL : Prm.L n p = (p + Nat.clog 2 (Prm.J n + 1) + 10) / 2 := by
    show (p + 10 + Nat.clog 2 (Prm.J n + 1)) / 2 = _; congr 1; omega
  have hLb : Prm.L n p ≤ p + Prm.J n + 11 := by rw [hL]; omega
  have e2 : Ev s2 (Prog.seqs [.ins (.op .add (.reg 35) (.reg 21) (.reg 240)),
      .ins (.op .add (.reg 35) (.reg 35) (.imm 10)), .ins (.op .div (.reg 35) (.reg 35) (.imm 2)),
      .ins (.op .mul (.reg 208) (.reg 35) (.imm 2)), .ins (.op .add (.reg 208) (.reg 208) (.imm 1))])
      ((((((s2.setReg 35 ((p + Nat.clog 2 (Prm.J n + 1) : ℕ) : ℤ)).setReg 35
        ((p + Nat.clog 2 (Prm.J n + 1) + 10 : ℕ) : ℤ)).setReg 35 (Prm.L n p : ℤ)).setReg 208
        ((2 * Prm.L n p : ℕ) : ℤ)).setReg 208 ((2 * Prm.L n p + 1 : ℕ) : ℤ)))
      (uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0))))) :=
    (opZ Z (by regs; rw [s21, g1]; push_cast; ring) (by omega) (aok_reg (by omega) s21 (by omega))
      (aok_reg (by omega) g1 (by omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega)
      (aok_reg (X := p + Nat.clog 2 (Prm.J n + 1)) (by omega) (by regs) (by omega)) (aok_lit 10 (by simp; omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [hL]; push_cast; omega) (by omega)
      (aok_reg (X := p + Nat.clog 2 (Prm.J n + 1) + 10) (by omega) (by regs) (by omega)) (aok_lit 2 (by simp; omega))
      (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := Prm.L n p) (by omega) (by regs) (by omega))
      (aok_lit 2 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := 2 * Prm.L n p) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _)))))
  set s3 := ((((s2.setReg 35 ((p + Nat.clog 2 (Prm.J n + 1) : ℕ) : ℤ)).setReg 35
        ((p + Nat.clog 2 (Prm.J n + 1) + 10 : ℕ) : ℤ)).setReg 35 (Prm.L n p : ℤ)).setReg 208
        ((2 * Prm.L n p : ℕ) : ℤ)).setReg 208 ((2 * Prm.L n p + 1 : ℕ) : ℤ) with hs3
  have s38 : s3.reg 208 = ((2 * Prm.L n p + 1 : ℕ) : ℤ) := by rw [hs3]; regs
  obtain ⟨k1, k2, k3⟩ := clogP_spec (Z := Z) (x := 208) (k := 208) (c := 244) (X := 2 * Prm.L n p + 1)
    (K := 2 * Prm.L n p + 1) s3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s38 s38
    (clog_le_self _) (by omega) (by omega)
  set s4 := ((clogP 208 208 244).run s3).val with hs4
  have hes : estar (Prm.L n p) = Nat.clog 2 (2 * Prm.L n p + 1) := rfl
  have hesb := clog_le_self (2 * Prm.L n p + 1)
  have e3 : Ev s4 (.ins (.mov (.reg 37) (.reg 244))) (s4.setReg 37 (estar (Prm.L n p) : ℤ)) (uC Z) :=
    movZ Z (by regs; rw [k1, hes]) (by omega) (aok_reg (by omega) k1 (by omega))
  have E : Ev s parB (s4.setReg 37 (estar (Prm.L n p) : ℤ)) (uC Z + ((5 * (Prm.J n + 1) + 3) * uC Z +
      ((uC Z + (uC Z + (uC Z + (uC Z + (uC Z + 0))))) + ((5 * (2 * Prm.L n p + 1) + 3) * uC Z + uC Z)))) :=
    e1.seq ((Ev.of g3).seq (e2.seq ((Ev.of k3).seq e3)))
  have hs' : s' = _ := E.1
  rw [hs']
  refine ⟨?_, by regs, fun j h35 h37 hj => ?_, ?_, ?_, E.2.trans (le_of_eq (by unfold costPB; ring))⟩
  · rw [reg_set_ne (by omega), k2.1 35 (by omega), hs3]; regs
  · rw [reg_set_ne h37, k2.1 j (by omega), hs3]; regs
    rw [g2.1 j (by omega), hs1]; regs
  · rw [arr_set, k2.2.1, hs3]; simp only [arr_set]; rw [g2.2.1, hs1, arr_set]
  · rw [out_set, k2.2.2, hs3]; simp only [out_set]; rw [g2.2.2, hs1, out_set]

/-! ### Chunk C: `nZ` and the two lengths -/

/-- Chunk C. -/
def parC : Prog := Prog.seqs [.ins (.op .mul (.reg 209) (.reg 35) (.reg 36)),
  .ins (.op .add (.reg 38) (.reg 209) (.imm 1)), .ins (.op .mul (.reg 39) (.reg 27) (.reg 38)),
  .ins (.op .mul (.reg 40) (.reg 29) (.reg 38))]

theorem parC_spec {Z L m a b : ℕ} (s : St) (hZ9 : 9 ≤ Z) (hLZ : L < 2 ^ Z) (hmZ : m < 2 ^ Z)
    (hbZ : b < 2 ^ Z) (hLm : 1 + L * m < 2 ^ Z) (hab : a ≤ b) (hb : b * (1 + L * m) < 2 ^ Z)
    (h35 : s.reg 35 = (L : ℤ)) (h36 : s.reg 36 = (m : ℤ)) (h27 : s.reg 27 = (a : ℤ)) (h29 : s.reg 29 = (b : ℤ)) :
    let s' := (parC.run s).val
    s'.reg 38 = ((1 + L * m : ℕ) : ℤ) ∧ s'.reg 39 = ((a * (1 + L * m) : ℕ) : ℤ) ∧
      s'.reg 40 = ((b * (1 + L * m) : ℕ) : ℤ) ∧
      (∀ j, j ≠ 38 → j ≠ 39 → j ≠ 40 → (j < 200 ∨ 260 ≤ j) → s'.reg j = s.reg j) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ (parC.run s).cost ≤ 4 * uC Z := by
  intro s'
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le (show 9 ≤ Z by omega); simpa using this
  have ha : a * (1 + L * m) ≤ b * (1 + L * m) := Nat.mul_le_mul_right _ hab
  have E : Ev s parC ((((s.setReg 209 ((L * m : ℕ) : ℤ)).setReg 38 ((1 + L * m : ℕ) : ℤ)).setReg 39
      ((a * (1 + L * m) : ℕ) : ℤ)).setReg 40 ((b * (1 + L * m) : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
    (opZ Z (by regs; rw [h35, h36]; push_cast; ring) (by omega) (aok_reg (by omega) h35 hLZ)
      (aok_reg (by omega) h36 hmZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; push_cast; ring) (by omega) (aok_reg (X := L * m) (by omega) (by regs) (by omega))
      (aok_lit 1 (by simp; omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h27]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact h27) (by omega))
      (aok_reg (X := 1 + L * m) (by omega) (by regs) (by omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (by regs; rw [h29]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact h29) hbZ)
      (aok_reg (X := 1 + L * m) (by omega) (by regs) (by omega)) (natAbs_cast_lt (by omega))).seq (Ev.skip _))))
  have hs' : s' = _ := E.1
  rw [hs']
  refine ⟨by regs, by regs, by regs, fun j h38 h39 h40 hj => by regs, by simp only [arr_set],
    by simp only [out_set], E.2.trans (le_of_eq (by ring))⟩

end W1gf

end IBC

end LinearQuerySynthesis
