import LinearQuerySynthesis.Consistency.Generation.Camp.W1gf.Coef2

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
`cfP`: `[k < s_{i+1} nZ]` (register 200); if not, entry `0`; else `t = k mod nZ`, `j = k / nZ`
(registers 202, 201), and entry `1` at `t = 0`, `restP` otherwise. By `cfT_get`, `cfT_ge`, `coefC_zero`,
`coefC_pos` this is entry `k` of `cfT n p i`. Time `(6 e_* + 27) uC Zc + cG m uC Zg`, bounded by
`coef_cost`: `≤ 17443500 ((n+1)^5 vA2² + vA2³)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gf

open Exec Gen W1jB Refined GF2 W1y

/-- The row and column of entry `k`, and `[t = 0]`. -/
def headC : Prog := Prog.seqs [.ins (.op .mod (.reg 202) (.reg 41) (.reg 38)),
  .ins (.op .div (.reg 201) (.reg 41) (.reg 38)), .ins (.op .eq (.reg 203) (.reg 202) (.imm 0))]

/-- An entry below the table length. -/
def entryP : Prog := .seq headC (.ite (.reg 203) (.ins (.mov (.reg 42) (.imm 1))) restP)

/-- **One entry of the table.** -/
def cfP : Prog :=
  .seq (.ins (.op .lt (.reg 200) (.reg 41) (.reg 39))) (.ite (.reg 200) entryP (.ins (.mov (.reg 42) (.imm 0))))

/-! ### The time -/

theorem coef_cost (n p : ℕ) :
    (6 * estar (Prm.L n p) + 27) * uC (Zpar n p) + cG (fieldDeg n) * uC (4 * fieldDeg n + 10) ≤
      17443500 * ((n + 1) ^ 5 * vA2 n p ^ 2 + vA2 n p ^ 3) := by
  have hv : 1 ≤ vA2 n p := by unfold vA2; omega
  have hes := W1z.estar_le_vA2 n p
  have hU := uC_Zpar n p
  have hm1 := one_le_fieldDeg n
  have hmn := fieldDeg_le n
  set v := vA2 n p
  have t1 : (6 * estar (Prm.L n p) + 27) * uC (Zpar n p) ≤ 781260 * v ^ 3 := by
    calc (6 * estar (Prm.L n p) + 27) * uC (Zpar n p) ≤ (87 * v) * (8980 * v ^ 2) := Nat.mul_le_mul (by omega) hU
      _ = 781260 * v ^ 3 := by ring
  set m := fieldDeg n
  have hV : uC (4 * m + 10) ≤ 945 * (m + 1) ^ 2 := by unfold uC cB; nlinarith
  have hc : cG m ≤ 551 * (m + 1) ^ 3 := by unfold cG; nlinarith
  have hM : (m + 1) ^ 5 ≤ 32 * (n + 1) ^ 5 := by
    calc (m + 1) ^ 5 ≤ (2 * (n + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      _ = 32 * (n + 1) ^ 5 := by ring
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow _ _ (by omega)
  have t2 : cG m * uC (4 * m + 10) ≤ 16662240 * ((n + 1) ^ 5 * v ^ 2) := by
    calc cG m * uC (4 * m + 10) ≤ (551 * (m + 1) ^ 3) * (945 * (m + 1) ^ 2) := Nat.mul_le_mul hc hV
      _ = 520695 * (m + 1) ^ 5 := by ring
      _ ≤ 520695 * (32 * (n + 1) ^ 5) := Nat.mul_le_mul_left _ hM
      _ = 16662240 * ((n + 1) ^ 5 * 1) := by ring
      _ ≤ 16662240 * ((n + 1) ^ 5 * v ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hv2)
  have e : 17443500 * ((n + 1) ^ 5 * v ^ 2 + v ^ 3) = 16662240 * ((n + 1) ^ 5 * v ^ 2) + 781260 * v ^ 3 +
      (781260 * ((n + 1) ^ 5 * v ^ 2) + 16662240 * v ^ 3) := by ring
  rw [e]
  generalize (n + 1) ^ 5 * v ^ 2 = A at t2 ⊢
  generalize v ^ 3 = B at t1 ⊢
  omega

/-! ### The entry -/

/-- **`CoefSpecW`**: one entry of the table into register `42`. -/
theorem coefSpecW : CoefSpecW := by
  refine ⟨cfP, 17443500, fun n p i k hi hk s ⟨hpar, h41⟩ => ?_⟩
  have r32 : s.reg 32 = (modulus n : ℤ) := hpar 0 (by norm_num)
  have r33 : s.reg 33 = ((modulus n).size : ℤ) := hpar 1 (by norm_num)
  have r34 : s.reg 34 = ((2 ^ ((modulus n).size - 1) : ℕ) : ℤ) := hpar 2 (by norm_num)
  have r35 : s.reg 35 = (Prm.L n p : ℤ) := hpar 3 (by norm_num)
  have r36 : s.reg 36 = (fieldDeg n : ℤ) := hpar 4 (by norm_num)
  have r37 : s.reg 37 = (estar (Prm.L n p) : ℤ) := hpar 5 (by norm_num)
  have r38 : s.reg 38 = (W1z.nZ n p : ℤ) := hpar 6 (by norm_num)
  have r39 : s.reg 39 = ((Prm.s n (i + 1) * W1z.nZ n p : ℕ) : ℤ) := hpar 7 (by norm_num)
  obtain ⟨hZ9, h512, hnZ4, hmZ, hesZ⟩ := Zc_facts n p
  set Z := Zpar n p with hZ
  have hlen := W1z.lenB_lt n p i 12
  rw [show 12 + 3 * vA2 n p + 8 = Z by rw [hZ]; unfold Zpar; omega] at hlen
  have hmono : Prm.s n (i + 1) * W1z.nZ n p ≤ Prm.s n (i + 2) * W1z.nZ n p := Nat.mul_le_mul_right _ (W1z.s_mono n i)
  have hnZ0 : 0 < W1z.nZ n p := by unfold W1z.nZ; omega
  have hcost := coef_cost n p
  rw [← hZ] at hcost
  -- the test `k < s_{i+1} nZ`
  set len1 := Prm.s n (i + 1) * W1z.nZ n p with hlen1
  have e0 : Ev s (.ins (.op .lt (.reg 200) (.reg 41) (.reg 39))) (s.setReg 200 ((if k < len1 then 1 else 0 : ℕ) : ℤ))
      (uC Z) :=
    opZ Z (by regs; simp only [h41, r39]; exact lt_ite k len1) (by omega) (aok_reg (by omega) h41 (by omega))
      (aok_reg (by omega) r39 (by omega)) (natAbs_cast_lt (lt_of_le_of_lt (b2n_le' _) (by omega)))
  set s0 := s.setReg 200 ((if k < len1 then 1 else 0 : ℕ) : ℤ) with hs0
  have f0 : Fz s s0 := (Fz.refl s).set _ (by omega)
  by_cases hk1 : k < len1
  · -- below the length
    have v200 : s0.reg 200 = 1 := by rw [hs0]; regs; simp [hk1]
    set t := k % W1z.nZ n p with ht
    set j := k / W1z.nZ n p with hj
    have htn : t < W1z.nZ n p := Nat.mod_lt _ hnZ0
    have hjk : j ≤ k := Nat.div_le_self _ _
    have s041 : s0.reg 41 = (k : ℤ) := by rw [f0.1 41 (by omega) (by omega)]; exact h41
    have s038 : s0.reg 38 = (W1z.nZ n p : ℤ) := by rw [f0.1 38 (by omega) (by omega)]; exact r38
    have e1 : Ev s0 headC (((s0.setReg 202 (t : ℤ)).setReg 201 (j : ℤ)).setReg 203
        ((if t = 0 then 1 else 0 : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + 0))) :=
      (opZ Z (by regs; rw [s041, s038]; exact (Int.natCast_mod _ _).symm) (by omega)
        (aok_reg (by omega) s041 (by omega)) (aok_reg (by omega) s038 (by omega)) (natAbs_cast_lt (by omega))).seq
      ((opZ Z (by regs; rw [s041, s038]; exact (Int.natCast_div _ _).symm) (by omega)
        (aok_reg (by omega) (by regs; exact s041) (by omega)) (aok_reg (by omega) (by regs; exact s038) (by omega))
        (natAbs_cast_lt (by omega))).seq
      ((opZ Z (by regs; exact_mod_cast eq_ite t 0) (by omega) (aok_reg (X := t) (by omega) (by regs) (by omega))
        (aok_lit 0 (by simp)) (natAbs_cast_lt (lt_of_le_of_lt (b2n_le' _) (by omega)))).seq (Ev.skip _)))
    set s1 := ((s0.setReg 202 (t : ℤ)).setReg 201 (j : ℤ)).setReg 203 ((if t = 0 then 1 else 0 : ℕ) : ℤ) with hs1
    have f1 : Fz s s1 := ((f0.set _ (by omega)).set _ (by omega)).set _ (by omega)
    have hget := cfT_get (n := n) (p := p) (i := i) hk1
    by_cases ht0 : t = 0
    · -- `t = 0`: entry `1`
      have v203 : s1.reg 203 ≠ 0 := by rw [hs1]; regs; simp [ht0]
      have e2 : Ev s1 (.ins (.mov (.reg 42) (.imm 1))) (s1.setReg 42 1) (uC Z) :=
        movZ Z rfl (by omega) (aok_lit 1 (by simp; omega))
      have E : Ev s cfP (s1.setReg 42 1) (uC Z + (uC Z + ((uC Z + (uC Z + (uC Z + 0))) + (uC Z + uC Z)))) :=
        e0.seq (Ev.iteT (by omega) (by rw [v200]; simp; omega) (by rw [v200]; simp)
          (e1.seq (Ev.iteT (by omega) (by rw [hs1]; regs; simp [ht0]; omega) v203 e2)))
      rw [E.1]
      have fF := f1.set (1 : ℤ) (r := 42) (by omega)
      refine ⟨⟨?_, fun r hr h42 => fF.1 r hr h42, fF.2.1, fF.2.2⟩, E.2.trans ?_⟩
      · rw [hget, ← ht, ht0, coefC_zero]; regs; try simp
      · have : uC Z ≤ uC Z * 1 := le_of_eq (mul_one _).symm
        nlinarith
    · -- `t ≥ 1`: the field part
      have v203 : s1.reg 203 = 0 := by rw [hs1]; regs; simp [ht0]
      obtain ⟨q1, q2, q3⟩ := restP_spec (n := n) (p := p) (j := j) (t := t) s1
        (by rw [f1.1 32 (by omega) (by omega)]; exact r32) (by rw [f1.1 33 (by omega) (by omega)]; exact r33)
        (by rw [f1.1 34 (by omega) (by omega)]; exact r34) (by rw [f1.1 35 (by omega) (by omega)]; exact r35)
        (by rw [f1.1 36 (by omega) (by omega)]; exact r36) (by rw [f1.1 37 (by omega) (by omega)]; exact r37)
        (by rw [hs1]; regs) (by rw [hs1]; regs) (by omega) htn (by rw [← hZ]; omega)
      have E : Ev s cfP (restP.run s1).val (uC Z + (uC Z + ((uC Z + (uC Z + (uC Z + 0))) + (uC Z +
          ((6 * estar (Prm.L n p) + 21) * uC Z + cG (fieldDeg n) * uC (4 * fieldDeg n + 10)))))) :=
        e0.seq (Ev.iteT (by omega) (by rw [v200]; simp; omega) (by rw [v200]; simp)
          (e1.seq (Ev.iteF (by omega) v203 (Ev.of q3))))
      rw [E.1]
      have fF := f1.trans q2
      refine ⟨⟨?_, fun r hr h42 => fF.1 r hr h42, fF.2.1, fF.2.2⟩, E.2.trans ?_⟩
      · rw [q1, hget, ← ht, ← hj, coefC_pos ht0]
      · have e : uC Z + (uC Z + ((uC Z + (uC Z + (uC Z + 0))) + (uC Z +
            ((6 * estar (Prm.L n p) + 21) * uC Z + cG (fieldDeg n) * uC (4 * fieldDeg n + 10))))) =
            (6 * estar (Prm.L n p) + 27) * uC Z + cG (fieldDeg n) * uC (4 * fieldDeg n + 10) := by ring
        rw [e]; exact hcost
  · -- beyond the length: entry `0`
    have v200 : s0.reg 200 = 0 := by rw [hs0]; regs; simp [hk1]
    have e2 : Ev s0 (.ins (.mov (.reg 42) (.imm 0))) (s0.setReg 42 0) (uC Z) :=
      movZ Z rfl (by omega) (aok_lit 0 (by simp))
    have E : Ev s cfP (s0.setReg 42 0) (uC Z + (uC Z + uC Z)) := e0.seq (Ev.iteF (by omega) v200 e2)
    rw [E.1]
    have fF := f0.set (0 : ℤ) (r := 42) (by omega)
    refine ⟨⟨?_, fun r hr h42 => fF.1 r hr h42, fF.2.1, fF.2.2⟩, E.2.trans ?_⟩
    · rw [cfT_ge (by omega)]; regs; try simp
    · have : 3 * uC Z ≤ (6 * estar (Prm.L n p) + 27) * uC Z := Nat.mul_le_mul_right _ (by omega)
      omega

end W1gf

end IBC

end LinearQuerySynthesis

