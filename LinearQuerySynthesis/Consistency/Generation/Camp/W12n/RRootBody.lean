import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Isqrt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.Mach
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootMath
import LinearQuerySynthesis.Consistency.Generation.Camp.W1x.RootPh
import LinearQuerySynthesis.Consistency.Generation.Camp.W12n.RRootPh

set_option autoImplicit false

/-!
**`rtBody_runs`**: from `P = 2^pr` (`c+2`), `kk = 2 + ⌊log₂ (2 pr + 1)⌋` (`c+3`), `C_j`, `S_j` (`c+4`, `c+5`)
and `j` (`c+6`), one pass of `rtBody` leaves `C_{j+1}`, `S_{j+1}`, `j + 1` there, writes `C_{j+1}` into
`A₁[j]` and `S_{j+1}` into `A₂[j]` (the Newton square root reaches `⌊√⌊(P + C_j) P / 2⌋⌋` by
`newtonCount_strong`), keeps the registers outside `c … c+15`, the other arrays and the tape, within
`12 iC (V+1) Zi + (kk + 1) · 7 iC (V+1) Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12nR

open Exec Gen W1jB

theorem rtBody_runs (c A₁ A₂ Zi pr V j : ℕ) (t : St) (hA : A₁ ≠ A₂) (hZ : c + 16 + A₁ + A₂ < 2 ^ Zi)
    (hV : 1 ≤ V) (hF1 : 2 * 2 ^ pr * 2 ^ pr < 2 ^ V) (hF3 : 2 * pr + 3 < 2 ^ V) (hj : j + 1 < 2 ^ V)
    (h2 : t.reg (c + 2) = ((2 ^ pr : ℕ) : ℤ))
    (h3 : t.reg (c + 3) = ((2 + Nat.log 2 (2 * pr + 1) : ℕ) : ℤ))
    (h4 : t.reg (c + 4) = ((rC (2 ^ pr) j).1 : ℤ)) (h5 : t.reg (c + 5) = ((rC (2 ^ pr) j).2 : ℤ))
    (h6 : t.reg (c + 6) = (j : ℤ)) :
    ∃ t', Runs (rtBody c A₁ A₂) t t'
        (12 * iC (V + 1) Zi + (2 + Nat.log 2 (2 * pr + 1) + 1) * (7 * iC (V + 1) Zi)) ∧
      t'.reg (c + 2) = ((2 ^ pr : ℕ) : ℤ) ∧ t'.reg (c + 3) = ((2 + Nat.log 2 (2 * pr + 1) : ℕ) : ℤ) ∧
      t'.reg (c + 4) = ((rC (2 ^ pr) (j + 1)).1 : ℤ) ∧ t'.reg (c + 5) = ((rC (2 ^ pr) (j + 1)).2 : ℤ) ∧
      t'.reg (c + 6) = ((j + 1 : ℕ) : ℤ) ∧
      (∀ i, t'.arr A₁ i = if i = j then ((rC (2 ^ pr) (j + 1)).1 : ℤ) else t.arr A₁ i) ∧
      (∀ i, t'.arr A₂ i = if i = j then ((rC (2 ^ pr) (j + 1)).2 : ℤ) else t.arr A₂ i) ∧
      (∀ r, (r < c ∨ c + 16 ≤ r) → t'.reg r = t.reg r) ∧
      (∀ A, A ≠ A₁ → A ≠ A₂ → t'.arr A = t.arr A) ∧ t'.out = t.out := by
  have hc : ∀ i, i ≤ 15 → c + i < 2 ^ Zi := fun i hi => by omega
  have hA1 : A₁ < 2 ^ Zi := by omega
  have hA2 : A₂ < 2 ^ Zi := by omega
  obtain ⟨hC, hS⟩ := rC_le pr j
  have hpc := _root_.LinearQuerySynthesis.IBC.W1x.pow_cases pr
  have hsq := _root_.LinearQuerySynthesis.IBC.W1x.newton_hyp (2 ^ pr) (rC (2 ^ pr) j).1 hpc hC
  obtain ⟨hC'le, hS'le⟩ := _root_.LinearQuerySynthesis.IBC.W1x.rC_step_le (2 ^ pr) _ _ hpc hC hS
  set P := 2 ^ pr with hPdef
  set kk := 2 + Nat.log 2 (2 * pr + 1) with hkk
  set C := (rC P j).1 with hCdef
  set S := (rC P j).2 with hSdef
  set N := (P + C) * P / 2 with hNdef
  set C' := Nat.sqrt N with hC'def
  set S' := S * P / (2 * C') with hS'def
  have hC1 : (rC P (j + 1)).1 = C' := rfl
  have hS1 : (rC P (j + 1)).2 = S' := rfl
  rw [hC1, hS1]
  -- the values
  have hP1 : 1 ≤ P := Nat.one_le_two_pow
  have hPP : P ≤ P * P := Nat.le_mul_of_pos_left P hP1
  have hF1' : 2 * (P * P) < 2 ^ V := by have e : 2 * P * P = 2 * (P * P) := by ring
                                        omega
  have hPCP : (P + C) * P ≤ 2 * (P * P) := by nlinarith
  have hNle : N ≤ (P + C) * P := Nat.div_le_self _ _
  have hNPP : N ≤ P * P := by
    apply Nat.div_le_of_le_mul; omega
  have hSP : S * P ≤ P * P := Nat.mul_le_mul_right _ hS
  have hkk3 : kk ≤ 2 * pr + 3 := by have := Nat.log_le_self 2 (2 * pr + 1); omega
  have hPV : P < 2 ^ V := by omega
  have hCV : C < 2 ^ V := by omega
  have hPCV : P + C < 2 ^ V := by omega
  have hPCPV : (P + C) * P < 2 ^ V := by omega
  have hNV : N < 2 ^ V := by omega
  have hkV : kk < 2 ^ V := by omega
  have hC'V : C' < 2 ^ V := by omega
  have h2C'V : 2 * C' < 2 ^ V := by omega
  have hSV : S < 2 ^ V := by omega
  have hSPV : S * P < 2 ^ V := by omega
  have hS'V : S' < 2 ^ V := by omega
  have hjV : j < 2 ^ V := by omega
  -- the Newton square root
  have hsz : Nat.size N ≤ 2 * pr + 1 := _root_.LinearQuerySynthesis.IBC.W1x.size_le_of_le_sq pr N hNPP
  have hkN : Nat.log 2 (Nat.size N) + 2 ≤ kk := by
    have := Nat.log_mono_right (b := 2) hsz; omega
  have hsqrt : (nwStep N)^[kk] P = C' := newtonCount_strong N P kk hsq.1 hsq.2 hkN
  -- the states
  set t1 := t.setReg (c + 8) ((P + C : ℕ) : ℤ) with ht1
  set t2 := t1.setReg (c + 8) (((P + C) * P : ℕ) : ℤ) with ht2
  set t3 := t2.setReg (c + 8) (N : ℤ) with ht3
  set t4 := t3.setReg (c + 9) (P : ℤ) with ht4
  set t5 := t4.setReg (c + 10) (kk : ℤ) with ht5
  have e58 : t5.reg (c + 8) = (N : ℤ) := by
    rw [ht5, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht4, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht3, setReg_reg_self]
  have e59 : t5.reg (c + 8 + 1) = (P : ℤ) := by
    show t5.reg (c + 9) = _
    rw [ht5, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht4, setReg_reg_self]
  have e510 : t5.reg (c + 8 + 2) = (kk : ℤ) := by
    show t5.reg (c + 10) = _
    rw [ht5, setReg_reg_self]
  have t5fr : ∀ r, r ≠ c + 8 → r ≠ c + 9 → r ≠ c + 10 → t5.reg r = t.reg r := by
    intro r n8 n9 n10
    rw [ht5, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n10, ht4, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n9, ht3, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n8, ht2,
      _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n8, ht1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n8]
  have t5arr : t5.arr = t.arr := rfl
  have t5out : t5.out = t.out := rfl
  obtain ⟨q3, qfr, qarr, qout, qcost⟩ :=
    isq_spec (c + 8) Zi N P kk V (by omega) hV hNV hPV hkV t5 e58 e59 e510
  set t6 := ((isqP (c + 8)).run t5).val with ht6
  have f11 : t6.reg (c + 11) = (C' : ℤ) := by
    have := q3; rw [hsqrt] at this; exact this
  have t6fr : ∀ r, r ≠ c + 8 → r ≠ c + 9 → r ≠ c + 10 → r ≠ c + 11 → r ≠ c + 12 → r ≠ c + 13 →
      r ≠ c + 14 → t6.reg r = t.reg r := by
    intro r n8 n9 n10 n11 n12 n13 n14
    rw [qfr r (by omega), t5fr r n8 n9 n10]
  set t7 := t6.setReg (c + 4) (C' : ℤ) with ht7
  set t8 := t7.setReg (c + 12) ((2 * C' : ℕ) : ℤ) with ht8
  set t9 := t8.setReg (c + 5) ((S * P : ℕ) : ℤ) with ht9
  set t10 := t9.setReg (c + 5) (S' : ℤ) with ht10
  set t11 := t10.setArr A₁ j (C' : ℤ) with ht11
  set t12 := t11.setArr A₂ j (S' : ℤ) with ht12
  set t13 := t12.setReg (c + 6) ((j + 1 : ℕ) : ℤ) with ht13
  have t10fr : ∀ r, r ≠ c + 4 → r ≠ c + 5 → r ≠ c + 8 → r ≠ c + 9 → r ≠ c + 10 → r ≠ c + 11 →
      r ≠ c + 12 → r ≠ c + 13 → r ≠ c + 14 → t10.reg r = t.reg r := by
    intro r n4 n5 n8 n9 n10 n11 n12 n13 n14
    rw [ht10, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n5, ht9, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n5, ht8, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n12, ht7,
      _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ n4, t6fr r n8 n9 n10 n11 n12 n13 n14]
  have t10arr : t10.arr = t.arr := by
    rw [ht10, setReg_arr, ht9, setReg_arr, ht8, setReg_arr, ht7, setReg_arr, qarr, t5arr]
  have t10out : t10.out = t.out := by
    rw [ht10, setReg_out, ht9, setReg_out, ht8, setReg_out, ht7, setReg_out, qout, t5out]
  have g4 : t7.reg (c + 4) = (C' : ℤ) := by rw [ht7, setReg_reg_self]
  have g85 : t8.reg (c + 5) = (S : ℤ) := by
    rw [ht8, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega),
      t6fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5]
  have g82 : t8.reg (c + 2) = (P : ℤ) := by
    rw [ht8, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht7, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega),
      t6fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2]
  have g95 : t9.reg (c + 5) = ((S * P : ℕ) : ℤ) := by rw [ht9, setReg_reg_self]
  have g912 : t9.reg (c + 12) = ((2 * C' : ℕ) : ℤ) := by
    rw [ht9, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht8, setReg_reg_self]
  have k6 : t10.reg (c + 6) = (j : ℤ) := by
    rw [t10fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega), h6]
  have k4 : t10.reg (c + 4) = (C' : ℤ) := by
    rw [ht10, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht9, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht8,
      _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), g4]
  have k5 : t10.reg (c + 5) = (S' : ℤ) := by rw [ht10, setReg_reg_self]
  have l6 : t11.reg (c + 6) = (j : ℤ) := by rw [ht11, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, k6]
  have l5 : t11.reg (c + 5) = (S' : ℤ) := by rw [ht11, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, k5]
  have m6 : t12.reg (c + 6) = (j : ℤ) := by rw [ht12, _root_.LinearQuerySynthesis.IBC.B1a.reg_setArr, l6]
  -- the runs
  have r1 : Runs (.ins (.op .add (.reg (c + 8)) (.reg (c + 2)) (.reg (c + 4)))) t t1 (iC (V + 1) Zi) :=
    op_rr' .add (c + 8) (c + 2) (c + 4) t _
      (by show t.reg (c + 2) + t.reg (c + 4) = _; rw [h2, h4]; push_cast; ring)
      (hc 8 (by norm_num)) (hc 2 (by norm_num)) (hc 4 (by norm_num))
      (by rw [h2]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPV) (by rw [h4]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hCV) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPCV)
  have a8 : t1.reg (c + 8) = ((P + C : ℕ) : ℤ) := by rw [ht1, setReg_reg_self]
  have a2 : t1.reg (c + 2) = (P : ℤ) := by rw [ht1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), h2]
  have r2 : Runs (.ins (.op .mul (.reg (c + 8)) (.reg (c + 8)) (.reg (c + 2)))) t1 t2 (iC (V + 1) Zi) :=
    op_rr' .mul (c + 8) (c + 8) (c + 2) t1 _
      (by show t1.reg (c + 8) * t1.reg (c + 2) = _; rw [a8, a2]; push_cast; ring)
      (hc 8 (by norm_num)) (hc 8 (by norm_num)) (hc 2 (by norm_num))
      (by rw [a8]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPCV) (by rw [a2]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPV) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPCPV)
  have b8 : t2.reg (c + 8) = (((P + C) * P : ℕ) : ℤ) := by rw [ht2, setReg_reg_self]
  have r3 : Runs (.ins (.op .div (.reg (c + 8)) (.reg (c + 8)) (.imm 2))) t2 t3 (iC (V + 1) Zi) :=
    op_ri' .div (c + 8) (c + 8) 2 t2 _
      (by show t2.reg (c + 8) / 2 = _; rw [b8]; exact (Int.natCast_div _ 2).symm)
      (hc 8 (by norm_num)) (hc 8 (by norm_num)) (by rw [b8]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPCPV)
      (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 2) (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hNV)
  have c2 : t3.reg (c + 2) = (P : ℤ) := by
    rw [ht3, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht2, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), a2]
  have r4 : Runs (.ins (.mov (.reg (c + 9)) (.reg (c + 2)))) t3 t4 (iC (V + 1) Zi) :=
    mov_rr' (c + 9) (c + 2) t3 _ c2 (hc 9 (by norm_num)) (hc 2 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPV)
  have d3 : t4.reg (c + 3) = (kk : ℤ) := by
    rw [ht4, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht3, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht2,
      _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht1, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), h3]
  have r5 : Runs (.ins (.mov (.reg (c + 10)) (.reg (c + 3)))) t4 t5 (iC (V + 1) Zi) :=
    mov_rr' (c + 10) (c + 3) t4 _ d3 (hc 10 (by norm_num)) (hc 3 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hkV)
  have r6 : Runs (isqP (c + 8)) t5 t6 ((kk + 1) * (7 * iC (V + 1) Zi)) := ⟨rfl, qcost⟩
  have r7 : Runs (.ins (.mov (.reg (c + 4)) (.reg (c + 11)))) t6 t7 (iC (V + 1) Zi) :=
    mov_rr' (c + 4) (c + 11) t6 _ f11 (hc 4 (by norm_num)) (hc 11 (by norm_num)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hC'V)
  have r8 : Runs (.ins (.op .add (.reg (c + 12)) (.reg (c + 4)) (.reg (c + 4)))) t7 t8 (iC (V + 1) Zi) :=
    op_rr' .add (c + 12) (c + 4) (c + 4) t7 _
      (by show t7.reg (c + 4) + t7.reg (c + 4) = _; rw [g4]; push_cast; ring)
      (hc 12 (by norm_num)) (hc 4 (by norm_num)) (hc 4 (by norm_num))
      (by rw [g4]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hC'V) (by rw [g4]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hC'V) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' h2C'V)
  have r9 : Runs (.ins (.op .mul (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 2)))) t8 t9 (iC (V + 1) Zi) :=
    op_rr' .mul (c + 5) (c + 5) (c + 2) t8 _
      (by show t8.reg (c + 5) * t8.reg (c + 2) = _; rw [g85, g82]; push_cast; ring)
      (hc 5 (by norm_num)) (hc 5 (by norm_num)) (hc 2 (by norm_num))
      (by rw [g85]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hSV) (by rw [g82]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hPV) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hSPV)
  have r10 : Runs (.ins (.op .div (.reg (c + 5)) (.reg (c + 5)) (.reg (c + 12)))) t9 t10 (iC (V + 1) Zi) :=
    op_rr' .div (c + 5) (c + 5) (c + 12) t9 _
      (by show t9.reg (c + 5) / t9.reg (c + 12) = _; rw [g95, g912]; exact (Int.natCast_div _ _).symm)
      (hc 5 (by norm_num)) (hc 5 (by norm_num)) (hc 12 (by norm_num))
      (by rw [g95]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hSPV) (by rw [g912]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' h2C'V) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hS'V)
  have r11 : Runs (.ins (.mov (.idx A₁ (c + 6)) (.reg (c + 4)))) t10 t11 (iC (V + 1) Zi) :=
    mov_ar' A₁ (c + 6) (c + 4) t10 j _ k6 k4 hA1 (hc 6 (by norm_num)) (hc 4 (by norm_num))
      (by omega) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hC'V)
  have r12 : Runs (.ins (.mov (.idx A₂ (c + 6)) (.reg (c + 5)))) t11 t12 (iC (V + 1) Zi) :=
    mov_ar' A₂ (c + 6) (c + 5) t11 j _ l6 l5 hA2 (hc 6 (by norm_num)) (hc 5 (by norm_num))
      (by omega) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hS'V)
  have r13 : Runs (.ins (.op .add (.reg (c + 6)) (.reg (c + 6)) (.imm 1))) t12 t13 (iC (V + 1) Zi) :=
    op_ri' .add (c + 6) (c + 6) 1 t12 _
      (by show t12.reg (c + 6) + 1 = _; rw [m6]; push_cast; ring)
      (hc 6 (by norm_num)) (hc 6 (by norm_num)) (by rw [m6]; exact _root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hjV)
      (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' (n := 1) (by omega)) (_root_.LinearQuerySynthesis.IBC.W1x.natAbs_lt' hj)
  have r : Runs (rtBody c A₁ A₂) t t13 _ :=
    r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq (r10.seq (r11.seq
      (r12.seq (r13.seq (Runs.skip t13)))))))))))))
  refine ⟨t13, r.mono (by omega), ?_, ?_, ?_, ?_, by rw [ht13, setReg_reg_self], ?_, ?_, ?_, ?_, ?_⟩
  · rw [ht13, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht12, setArr_reg, ht11, setArr_reg,
      t10fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), h2]
  · rw [ht13, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht12, setArr_reg, ht11, setArr_reg,
      t10fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), h3]
  · rw [ht13, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht12, setArr_reg, ht11, setArr_reg, k4]
  · rw [ht13, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht12, setArr_reg, ht11, setArr_reg, k5]
  · intro i
    rw [ht13, setReg_arr, ht12, _root_.LinearQuerySynthesis.IBC.W1x.setArr_arr, ht11, _root_.LinearQuerySynthesis.IBC.W1x.setArr_arr, t10arr]
    by_cases hi : i = j <;> simp [hi, hA]
  · intro i
    rw [ht13, setReg_arr, ht12, _root_.LinearQuerySynthesis.IBC.W1x.setArr_arr, ht11, _root_.LinearQuerySynthesis.IBC.W1x.setArr_arr, t10arr]
    by_cases hi : i = j <;> simp [hi, Ne.symm hA]
  · intro r hr
    rw [ht13, _root_.LinearQuerySynthesis.IBC.W1x.setReg_reg_ne _ _ (by omega), ht12, setArr_reg, ht11, setArr_reg,
      t10fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)]
  · intro A h1 h2'
    funext i
    rw [ht13, setReg_arr, ht12, _root_.LinearQuerySynthesis.IBC.W1x.setArr_arr, ht11, _root_.LinearQuerySynthesis.IBC.W1x.setArr_arr, t10arr]
    simp [h1, h2']
  · rw [ht13, setReg_out, ht12, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, ht11, _root_.LinearQuerySynthesis.IBC.B1a.out_setArr, t10out]

end W12nR

end IBC

end LinearQuerySynthesis

