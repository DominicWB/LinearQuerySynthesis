import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.H

set_option autoImplicit false

/-!
# The numbers of the generator on the machine

From `n, p` in registers `0, 1`:
* `prmM b`: `m = fieldDeg n` (`b`), `2^m` (`b + 2`), `2^{m+1}` (`b + 3`), `4^{m+1}` (`b + 4`), `m + 2` (`b + 5`),
 `2m + 3` (`b + 6`), `⌊m/2⌋` (`b + 7`), `K = ⌊m/2⌋ + 1` (`b + 8`), `2^K` (`b + 9`), `2^n` (`b + 10`); `prmM_spec`;
* `prmL b`: `L + 1 = Prm.L n p + 1` (`b + 11`) from the schedule program (`J n`) and `clogP`; `prmL_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y Refined

theorem fieldDeg_eq' (n : ℕ) : n + (if n = 0 then 1 else 0) = fieldDeg n := by
  unfold fieldDeg; split_ifs with h <;> omega

theorem Ev.cs {s s1 s1' : St} {P : Prog} {c : ℕ} (h : Ev s P s1 c) (e : s1 = s1') : Ev s P s1' c := e ▸ h

theorem J_le (n : ℕ) : Prm.J n ≤ 180 * n := Nat.find_min' (Prm.schedule_exists n) (schedule_reaches n)

/-- The numbers `m, 2^m, 2^{m+1}, 4^{m+1}, m + 2, 2m + 3, ⌊m/2⌋, K, 2^K, 2^n`. -/
def prmM (b : ℕ) : Prog := Prog.seqs [
  .ins (.op .eq (.reg (b + 13)) (.reg 0) (.imm 0)),
  .ins (.op .add (.reg b) (.reg 0) (.reg (b + 13))),
  pw2P b (b + 2),
  .ins (.op .add (.reg (b + 14)) (.reg b) (.imm 1)),
  pw2P (b + 14) (b + 3),
  Prog.seqs [
    .ins (.op .mul (.reg (b + 4)) (.reg (b + 3)) (.reg (b + 3))),
    .ins (.op .add (.reg (b + 5)) (.reg b) (.imm 2)),
    .ins (.op .mul (.reg (b + 6)) (.reg b) (.imm 2)),
    .ins (.op .add (.reg (b + 6)) (.reg (b + 6)) (.imm 3)),
    .ins (.op .div (.reg (b + 7)) (.reg b) (.imm 2)),
    .ins (.op .add (.reg (b + 8)) (.reg (b + 7)) (.imm 1))],
  pw2P (b + 8) (b + 9),
  pw2P 0 (b + 10)]

/-- The values of `prmM` in their registers. -/
def MV (b n : ℕ) (t : St) : Prop :=
  t.reg b = (fieldDeg n : ℤ) ∧ t.reg (b + 2) = ((2 ^ fieldDeg n : ℕ) : ℤ) ∧
    t.reg (b + 3) = ((2 ^ (fieldDeg n + 1) : ℕ) : ℤ) ∧
    t.reg (b + 4) = ((2 ^ (fieldDeg n + 1) * 2 ^ (fieldDeg n + 1) : ℕ) : ℤ) ∧
    t.reg (b + 5) = ((fieldDeg n + 2 : ℕ) : ℤ) ∧ t.reg (b + 6) = ((2 * fieldDeg n + 3 : ℕ) : ℤ) ∧
    t.reg (b + 7) = ((fieldDeg n / 2 : ℕ) : ℤ) ∧ t.reg (b + 8) = ((fieldDeg n / 2 + 1 : ℕ) : ℤ) ∧
    t.reg (b + 9) = ((2 ^ (fieldDeg n / 2 + 1) : ℕ) : ℤ) ∧ t.reg (b + 10) = ((2 ^ n : ℕ) : ℤ)

theorem prmM_spec {Z b n : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 20 < 2 ^ Z) (hnZ : 2 * n + 8 ≤ Z)
    (h0 : s.reg 0 = (n : ℤ)) :
    MV b n ((prmM b).run s).val ∧ Frm b (b + 20) s ((prmM b).run s).val ∧
      ((prmM b).run s).cost ≤ (8 * n + 30) * uC Z := by
  have hm1 := one_le_fieldDeg n
  have hmn : fieldDeg n ≤ n + 1 := by unfold fieldDeg; omega
  obtain ⟨m, hm⟩ : ∃ m, m = fieldDeg n := ⟨_, rfl⟩
  rw [← hm] at hm1 hmn
  have hmZ : 2 * (m + 1) + 2 ≤ Z := by omega
  have hpw : ∀ e, e ≤ 2 * (m + 1) + 1 → 2 ^ e < 2 ^ Z := fun e he => Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hsm : ∀ e, e ≤ Z → e < 2 ^ Z := fun e he => small_lt he
  have hnZ' : n < 2 ^ Z := hsm n (by omega)
  -- 1., 2. `m`
  have E1 := evEq (Z := Z) (X := n) (Y := 0) (d := b + 13) (s := s) (by omega) (by omega) (AV.reg (by omega) h0 hnZ')
    (AV.imm (by positivity))
  have E2 := evAdd (Z := Z) (X := n) (Y := if n = 0 then 1 else 0) (d := b)
    (s := s.setReg (b + 13) ((if n = 0 then 1 else 0 : ℕ) : ℤ)) (by omega) (AV.reg (r := 0) (by omega)
      (by rg; exact h0) hnZ') (AV.reg (r := b + 13) (by omega) (by rg) (by split_ifs <;> omega))
    (by rw [fieldDeg_eq', ← hm]; exact hsm m (by omega))
  rw [fieldDeg_eq', ← hm] at E2
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = (s.setReg (b + 13) ((if n = 0 then 1 else 0 : ℕ) : ℤ)).setReg b (m : ℤ) :=
    ⟨_, rfl⟩
  have F2 : Frm b (b + 20) s s2 := by rw [hs2]; exact (Frm.set (by omega) (by omega)).set' (le_refl b) (by omega)
  have s2b : s2.reg b = (m : ℤ) := by rw [hs2]; rg
  -- 3. `2^m`
  obtain ⟨p1, p2, p3⟩ := pw2P_spec (Z := Z) (k := b) (r := b + 2) (K := m) s2 (by omega) (by omega) (by omega)
    (by omega) s2b (by omega)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = ((pw2P b (b + 2)).run s2).val := ⟨_, rfl⟩
  rw [← hs3] at p1 p2
  have s3b : s3.reg b = (m : ℤ) := by rw [p2.1 b (by omega)]; exact s2b
  -- 4., 5. `2^{m+1}`
  have E4 := evAdd (Z := Z) (X := m) (Y := 1) (d := b + 14) (s := s3) (by omega) (AV.reg (r := b) (by omega) s3b
    (hsm m (by omega))) (AV.imm (by omega)) (hsm _ (by omega))
  obtain ⟨s4, hs4⟩ : ∃ s4, s4 = s3.setReg (b + 14) ((m + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  obtain ⟨q1, q2, q3⟩ := pw2P_spec (Z := Z) (k := b + 14) (r := b + 3) (K := m + 1) s4 (by omega) (by omega) (by omega)
    (by omega) (by rw [hs4]; rg) (by omega)
  obtain ⟨s5, hs5⟩ : ∃ s5, s5 = ((pw2P (b + 14) (b + 3)).run s4).val := ⟨_, rfl⟩
  rw [← hs5] at q1 q2
  have s5r : ∀ r, r ≠ b + 3 → r ≠ b + 14 → s5.reg r = s3.reg r := fun r h1 h2 => by
    rw [q2.1 r (by omega), hs4]; rg
  have s5b : s5.reg b = (m : ℤ) := by rw [s5r b (by omega) (by omega)]; exact s3b
  have hPP : 2 ^ (m + 1) * 2 ^ (m + 1) < 2 ^ Z := by rw [← pow_add]; exact hpw _ (by omega)
  -- 6. - 11. the small numbers
  have E6 : Ev s5 (Prog.seqs [
      .ins (.op .mul (.reg (b + 4)) (.reg (b + 3)) (.reg (b + 3))),
      .ins (.op .add (.reg (b + 5)) (.reg b) (.imm 2)),
      .ins (.op .mul (.reg (b + 6)) (.reg b) (.imm 2)),
      .ins (.op .add (.reg (b + 6)) (.reg (b + 6)) (.imm 3)),
      .ins (.op .div (.reg (b + 7)) (.reg b) (.imm 2)),
      .ins (.op .add (.reg (b + 8)) (.reg (b + 7)) (.imm 1))]) _ _ :=
    (evMul (Z := Z) (X := 2 ^ (m + 1)) (Y := 2 ^ (m + 1)) (d := b + 4) (by omega)
      (AV.reg (by omega) q1 (hpw _ (by omega))) (AV.reg (by omega) q1 (hpw _ (by omega))) hPP).seq <|
    (evAdd (Z := Z) (X := m) (Y := 2) (d := b + 5) (by omega) (AV.reg (r := b) (by omega) (by rg; exact s5b)
      (hsm m (by omega))) (AV.imm (hsm 2 (by omega))) (hsm _ (by omega))).seq <|
    (evMul (Z := Z) (X := m) (Y := 2) (d := b + 6) (by omega) (AV.reg (r := b) (by omega) (by rg; exact s5b)
      (hsm m (by omega))) (AV.imm (hsm 2 (by omega))) (hsm _ (by omega))).seq <|
    (evAdd (Z := Z) (X := m * 2) (Y := 3) (d := b + 6) (by omega) (AV.reg (r := b + 6) (by omega) (by rg)
      (hsm _ (by omega))) (AV.imm (hsm 3 (by omega))) (hsm _ (by omega))).seq <|
    (evDiv (Z := Z) (X := m) (Y := 2) (d := b + 7) (by omega) (AV.reg (r := b) (by omega) (by rg; exact s5b)
      (hsm m (by omega))) (AV.imm (hsm 2 (by omega)))).seq <|
    (evAdd (Z := Z) (X := m / 2) (Y := 1) (d := b + 8) (by omega) (AV.reg (r := b + 7) (by omega) (by rg)
      (hsm _ (by omega))) (AV.imm (hsm 1 (by omega))) (hsm _ (by omega))).seq <|
    Ev.skip _
  obtain ⟨s6, hs6⟩ : ∃ s6, s6 = ((((((s5.setReg (b + 4) ((2 ^ (m + 1) * 2 ^ (m + 1) : ℕ) : ℤ)).setReg (b + 5)
      ((m + 2 : ℕ) : ℤ)).setReg (b + 6) ((m * 2 : ℕ) : ℤ)).setReg (b + 6) ((m * 2 + 3 : ℕ) : ℤ)).setReg (b + 7)
      ((m / 2 : ℕ) : ℤ)).setReg (b + 8) ((m / 2 + 1 : ℕ) : ℤ)) := ⟨_, rfl⟩
  -- 12., 13. `2^K`, `2^n`
  obtain ⟨u1, u2, u3⟩ := pw2P_spec (Z := Z) (k := b + 8) (r := b + 9) (K := m / 2 + 1) s6 (by omega) (by omega)
    (by omega) (by omega) (by rw [hs6]; rg) (by omega)
  obtain ⟨s7, hs7⟩ : ∃ s7, s7 = ((pw2P (b + 8) (b + 9)).run s6).val := ⟨_, rfl⟩
  rw [← hs7] at u1 u2
  have s70 : s7.reg 0 = (n : ℤ) := by
    rw [u2.1 0 (by omega), hs6]; rg; rw [s5r 0 (by omega) (by omega), p2.1 0 (by omega), F2.1 0 (by omega)]
    exact h0
  obtain ⟨v1, v2, v3⟩ := pw2P_spec (Z := Z) (k := 0) (r := b + 10) (K := n) s7 (by omega) (by omega) (by omega)
    (by omega) s70 (by omega)
  obtain ⟨s8, hs8⟩ : ∃ s8, s8 = ((pw2P 0 (b + 10)).run s7).val := ⟨_, rfl⟩
  rw [← hs8] at v1 v2
  have E : Ev s (prmM b) s8 _ :=
    E1.seq ((Ev.cs E2 hs2.symm).seq ((Ev.mk' hs3.symm p3).seq ((Ev.cs E4 hs4.symm).seq
      ((Ev.mk' hs5.symm q3).seq ((Ev.cs E6 hs6.symm).seq ((Ev.mk' hs7.symm u3).seq ((Ev.mk' hs8.symm v3).seq
        (Ev.skip _))))))))
  have s8r : ∀ r, r ≠ b + 9 → r ≠ b + 10 → s8.reg r = s6.reg r := fun r h1 h2 => by
    rw [v2.1 r (by omega), u2.1 r (by omega)]
  have s3r : ∀ r, r ≠ b + 2 → s3.reg r = s2.reg r := fun r h1 => p2.1 r (by omega)
  rw [E.1]
  refine ⟨?_, ?_, E.2.trans ?_⟩
  · unfold MV; rw [← hm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, v1⟩
    · rw [s8r b (by omega) (by omega), hs6]; rg; exact s5b
    · rw [s8r (b + 2) (by omega) (by omega), hs6]; rg; rw [s5r (b + 2) (by omega) (by omega)]; exact p1
    · rw [s8r (b + 3) (by omega) (by omega), hs6]; rg; exact q1
    · rw [s8r (b + 4) (by omega) (by omega), hs6]; rg
    · rw [s8r (b + 5) (by omega) (by omega), hs6]; rg
    · rw [s8r (b + 6) (by omega) (by omega), hs6]; rg; congr 1; ring
    · rw [s8r (b + 7) (by omega) (by omega), hs6]; rg
    · rw [s8r (b + 8) (by omega) (by omega), hs6]; rg
    · rw [v2.1 (b + 9) (by omega)]; exact u1
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rw [v2.1 r (by omega), u2.1 r (by omega), hs6]; rg
      rw [s5r r (by omega) (by omega), s3r r (by omega), hs2]; rg
    · rw [v2.2.1, u2.2.1, hs6]; simp only [arr_set]; rw [q2.2.1, hs4]; simp only [arr_set]
      rw [p2.2.1, hs2]; simp only [arr_set]
    · rw [v2.2.2, u2.2.2, hs6]; simp only [out_set]; rw [q2.2.2, hs4]; simp only [out_set]
      rw [p2.2.2, hs2]; simp only [out_set]
  · refine le_trans (le_of_eq (by ring : _ = (2 * m + 2 * (m + 1) + 2 * (m / 2 + 1) + 2 * n + 17) * uC Z)) ?_
    exact Nat.mul_le_mul_right _ (by omega)

/-! ### `L + 1` -/

/--  `L + 1 = (p + 10 + ⌈log₂(J + 1)⌉) / 2 + 1` into `b + 11` (the schedule program, `clogP`). -/
def prmL (b : ℕ) : Prog := Prog.seqs [
  schedP (b + 20) (b + 21) (b + 22) (b + 23) (b + 24),
  .ins (.op .add (.reg (b + 25)) (.reg (b + 21)) (.imm 1)),
  clogP (b + 25) (b + 25) (b + 26),
  .ins (.op .add (.reg (b + 29)) (.reg 1) (.reg (b + 26))),
  .ins (.op .add (.reg (b + 29)) (.reg (b + 29)) (.imm 10)),
  .ins (.op .div (.reg (b + 29)) (.reg (b + 29)) (.imm 2)),
  .ins (.op .add (.reg (b + 11)) (.reg (b + 29)) (.imm 1))]

theorem prmL_spec {Z b n p : ℕ} (s : St) (hb : 8 ≤ b) (hbZ : b + 32 < 2 ^ Z) (hnZ : 400 * n + 2 * p + 64 ≤ Z)
    (h0 : s.reg 0 = (n : ℤ)) (h1 : s.reg 1 = (p : ℤ)) :
    ((prmL b).run s).val.reg (b + 11) = ((Prm.L n p + 1 : ℕ) : ℤ) ∧
      Frm (b + 11) (b + 30) s ((prmL b).run s).val ∧ ((prmL b).run s).cost ≤ 3000 * (n + 1) * uC Z := by
  have hsm : ∀ e, e ≤ Z → e < 2 ^ Z := fun e he => small_lt he
  have hJ := J_le n
  have hJZ : 2 * (Prm.J n + 1) + 1 < 2 ^ Z := hsm _ (by omega)
  have hpJ : p + Prm.J n + 12 < 2 ^ Z := hsm _ (by omega)
  -- the schedule
  obtain ⟨c1, -, -, c4, c5, c6, c7⟩ := schedP_spec n (b + 20) (b + 21) (b + 22) (b + 23) (b + 24) Z (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) s h0
  obtain ⟨s1, hs1⟩ : ∃ s1, s1 = ((schedP (b + 20) (b + 21) (b + 22) (b + 23) (b + 24)).run s).val := ⟨_, rfl⟩
  rw [← hs1] at c1 c4 c5 c6
  have hcB : cB (n + 10) ≤ cB Z := cB_mono (by omega)
  have hu : 7 * cB (n + 10) + 16 * (Z + n + 11) ≤ 8 * uC Z := by
    have : 16 * (Z + n + 11) ≤ cB Z := by unfold cB; nlinarith
    unfold uC; omega
  have E2 := evAdd (Z := Z) (X := Prm.J n) (Y := 1) (d := b + 25) (s := s1) (by omega)
    (AV.reg (r := b + 21) (by omega) c1 (by omega)) (AV.imm (by omega)) (by omega)
  obtain ⟨s2, hs2⟩ : ∃ s2, s2 = s1.setReg (b + 25) ((Prm.J n + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
  have s2v : s2.reg (b + 25) = ((Prm.J n + 1 : ℕ) : ℤ) := by rw [hs2]; rg
  obtain ⟨g1, g2, g3⟩ := clogP_spec (Z := Z) (x := b + 25) (k := b + 25) (c := b + 26) (X := Prm.J n + 1)
    (K := Prm.J n + 1) s2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s2v s2v
    (clog_le_self _) (by omega) (by omega)
  obtain ⟨s3, hs3⟩ : ∃ s3, s3 = ((clogP (b + 25) (b + 25) (b + 26)).run s2).val := ⟨_, rfl⟩
  rw [← hs3] at g1 g2
  have hcJ : Nat.clog 2 (Prm.J n + 1) ≤ Prm.J n + 1 := clog_le_self _
  have s31 : s3.reg 1 = (p : ℤ) := by
    rw [g2.1 1 (by omega), hs2]; rg; rw [c4 1 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h1
  have hpZ : p < 2 ^ Z := hsm p (by omega)
  have E4 : Ev s3 (Prog.seqs [
      .ins (.op .add (.reg (b + 29)) (.reg 1) (.reg (b + 26))),
      .ins (.op .add (.reg (b + 29)) (.reg (b + 29)) (.imm 10)),
      .ins (.op .div (.reg (b + 29)) (.reg (b + 29)) (.imm 2)),
      .ins (.op .add (.reg (b + 11)) (.reg (b + 29)) (.imm 1))]) _ _ :=
    (evAdd (Z := Z) (X := p) (Y := Nat.clog 2 (Prm.J n + 1)) (d := b + 29) (by omega) (AV.reg (r := 1) (by omega)
      s31 hpZ) (AV.reg (r := b + 26) (by omega) g1 (by omega)) (by omega)).seq <|
    (evAdd (Z := Z) (X := p + Nat.clog 2 (Prm.J n + 1)) (Y := 10) (d := b + 29) (by omega)
      (AV.reg (r := b + 29) (by omega) (by rg) (by omega)) (AV.imm (by omega)) (by omega)).seq <|
    (evDiv (Z := Z) (X := p + Nat.clog 2 (Prm.J n + 1) + 10) (Y := 2) (d := b + 29) (by omega)
      (AV.reg (r := b + 29) (by omega) (by rg) (by omega)) (AV.imm (by omega))).seq <|
    (evAdd (Z := Z) (X := (p + Nat.clog 2 (Prm.J n + 1) + 10) / 2) (Y := 1) (d := b + 11) (by omega)
      (AV.reg (r := b + 29) (by omega) (by rg) (by omega)) (AV.imm (by omega)) (by omega)).seq <|
    Ev.skip _
  have E : Ev s (prmL b) _ _ :=
    (Ev.mk' hs1.symm c7).seq ((Ev.cs E2 hs2.symm).seq ((Ev.mk' hs3.symm g3).seq E4))
  rw [E.1]
  refine ⟨?_, ?_, E.2.trans ?_⟩
  · rg; congr 2; unfold Prm.L Prm.cJ; omega
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · rg; rw [g2.1 r (by omega), hs2]; rg; exact c4 r (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp only [arr_set]; rw [g2.2.1, hs2, arr_set]; exact c5
    · simp only [out_set]; rw [g2.2.2, hs2, out_set]; exact c6
  · have hc7 : (181 * n + 5) * (7 * cB (n + 10) + 16 * (Z + n + 11)) ≤ (181 * n + 5) * (8 * uC Z) :=
      Nat.mul_le_mul_left _ hu
    have hK : (5 * (Prm.J n + 1) + 3) * uC Z ≤ (900 * n + 8) * uC Z := Nat.mul_le_mul_right _ (by omega)
    have e1 : (181 * n + 5) * (8 * uC Z) = (1448 * n + 40) * uC Z := by ring
    have e2 : 3000 * (n + 1) * uC Z = (3000 * n + 3000) * uC Z := by ring
    have e3 : (1448 * n + 40) * uC Z + ((900 * n + 8) * uC Z + 6 * uC Z) ≤ (3000 * n + 3000) * uC Z := by
      rw [← Nat.add_mul, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [e2]
    refine le_trans ?_ e3
    rw [← e1]
    omega

end W11aa

end IBC

end LinearQuerySynthesis
