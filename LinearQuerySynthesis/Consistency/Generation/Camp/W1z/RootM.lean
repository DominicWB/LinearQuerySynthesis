import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Root
import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.Atoms

set_option autoImplicit false

/-!
One half-angle step `bodyR IP` on registers `160 = P`, `161 = S` (with `2^q`, `2^{q-1}`, `2q + 4` in registers
`152, 162, 164`): `N = (2^q + P) 2^{q-1}` into register `200`, the start `x = 2^q` and the step count `2q + 4`
into `201, 202`, the square root `IP`, then
`S:= S 2^q / (2C)` and `P:= C` (**`bodyR_spec`**: one step of `haZ q`). The start `x = 2^q` is valid since
`2^{2q-1} ≤ N ≤ 2^{2q}` (`P ≤ 2^q`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1z

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- **One half-angle step.** -/
def bodyR (IP : Prog) : Prog :=
  .seq (.ins (.op .add (.reg 165) (.reg 152) (.reg 160)))
  (.seq (.ins (.op .mul (.reg 200) (.reg 165) (.reg 162)))
  (.seq (.ins (.mov (.reg 201) (.reg 152)))
  (.seq (.ins (.mov (.reg 202) (.reg 164)))
  (.seq IP
  (.seq (.ins (.op .mul (.reg 166) (.reg 161) (.reg 152)))
  (.seq (.ins (.op .mul (.reg 167) (.reg 203) (.imm 2)))
  (.seq (.ins (.op .div (.reg 161) (.reg 166) (.reg 167)))
  (.ins (.mov (.reg 160) (.reg 203))))))))))

/-- The target square root at `c = 200`. -/
def IsqAt (IP : Prog) (KI : ℕ) : Prop :=
  ∀ N x k : ℕ, N < (x + 1) * (x + 1) → x * x ≤ 4 * N → Nat.log 2 (Nat.size N) + 3 ≤ k →
    Triple (fun s => s.reg 200 = N ∧ s.reg (200 + 1) = x ∧ s.reg (200 + 2) = k) IP
      (fun s s' => s'.reg (200 + 3) = (Nat.sqrt N : ℤ) ∧ (∀ j, (j < 200 ∨ 200 + 8 ≤ j) → s'.reg j = s.reg j) ∧
        s'.arr = s.arr ∧ s'.out = s.out)
      (KI * ((k + 1) * (Nat.size N + Nat.size k + 1) ^ 2) * cB 8)

theorem isqAt_of (h : W1jB.IsqrtSub) : ∃ (P : ℕ → Prog) (KI : ℕ), IsqAt (P 200) KI := by
  obtain ⟨P, KI, hP⟩ := h
  exact ⟨P, KI, fun N x k h1 h2 h3 => hP 200 8 (by norm_num) N x k h1 h2 h3⟩

theorem cast_add (a b : ℕ) : Op.app .add (a : ℤ) (b : ℤ) = ((a + b : ℕ) : ℤ) := by
  show (a : ℤ) + b = _; push_cast; rfl
theorem cast_mul (a b : ℕ) : Op.app .mul (a : ℤ) (b : ℤ) = ((a * b : ℕ) : ℤ) := by
  show (a : ℤ) * b = _; push_cast; rfl
theorem cast_div (a b : ℕ) : Op.app .div (a : ℤ) (b : ℤ) = ((a / b : ℕ) : ℤ) := by
  show (a : ℤ) / b = _; rw [Int.natCast_div]

/-- **One half-angle step on the machine.** -/
theorem bodyR_spec {IP : Prog} {KI : ℕ} (hIP : IsqAt IP KI) (q m W : ℕ) (hq : 7 ≤ q) (hW : 2 * q + 8 ≤ W)
    (t : St) (h152 : t.reg 152 = ((2 ^ q : ℕ) : ℤ)) (h162 : t.reg 162 = ((2 ^ (q - 1) : ℕ) : ℤ))
    (h164 : t.reg 164 = ((2 * q + 4 : ℕ) : ℤ)) (h160 : t.reg 160 = ((haZ q m).1 : ℤ))
    (h161 : t.reg 161 = ((haZ q m).2 : ℤ)) :
    ((bodyR IP).run t).val.reg 160 = ((haZ q (m + 1)).1 : ℤ) ∧
    ((bodyR IP).run t).val.reg 161 = ((haZ q (m + 1)).2 : ℤ) ∧
    (∀ r < 200, r ≠ 160 → r ≠ 161 → r ≠ 165 → r ≠ 166 → r ≠ 167 → ((bodyR IP).run t).val.reg r = t.reg r) ∧
    ((bodyR IP).run t).val.arr = t.arr ∧ ((bodyR IP).run t).val.out = t.out ∧
    ((bodyR IP).run t).cost ≤ 8 * AEMz.opc W + KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8 := by
  set P := (haZ q m).1 with hP
  set S := (haZ q m).2 with hS
  have hPle : P ≤ 2 ^ q := haZ_le (by omega) m
  have hSle : S ≤ 2 ^ (q + 1) := haZ_two hq m
  have e2q : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ']; congr 1; omega
  have e2q1 : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  set N := (2 ^ q + P) * 2 ^ (q - 1) with hN
  have hNle : N ≤ 2 ^ q * 2 ^ q := by
    calc N ≤ (2 * 2 ^ q) * 2 ^ (q - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 ^ q * 2 ^ q := by rw [e2q]; ring
  have hNge : 2 ^ q * 2 ^ (q - 1) ≤ N := Nat.mul_le_mul_right _ (by omega)
  have hqq : 2 ^ q * 2 ^ q = 2 ^ (2 * q) := by rw [← pow_add]; ring_nf
  have hW2 : 2 ^ (2 * q + 2) ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 * 2 ^ (2 * q) = 2 ^ (2 * q + 2) := by rw [pow_add]; ring
  have hR : ∀ r : ℕ, r < 256 → r < 2 ^ W := fun r hr =>
    lt_of_lt_of_le hr (le_trans (by norm_num : (256 : ℕ) ≤ 2 ^ 8) (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hbig : ∀ v : ℕ, v ≤ 2 * 2 ^ (2 * q) → ((v : ℕ) : ℤ).natAbs < 2 ^ W := fun v hv =>
    AEMz.natAbs_lt (by have := Nat.two_pow_pos (2 * q); omega)
  have hpq : 2 ^ q ≤ 2 ^ (2 * q) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpos2 := Nat.two_pow_pos (2 * q)
  have hq2 : 2 * q < 2 ^ (2 * q) := Nat.lt_two_pow_self
  have hS2 : S * 2 ^ q ≤ 2 * 2 ^ (2 * q) := by
    calc S * 2 ^ q ≤ (2 * 2 ^ q) * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * 2 ^ (2 * q) := by rw [← hqq]; ring
  -- the states
  set t1 := t.setReg 165 (Op.app .add (t.reg 152) (t.reg 160)) with ht1
  have v1 : t1.reg 165 = ((2 ^ q + P : ℕ) : ℤ) := by
    rw [ht1, AEMz.setReg_same, h152, h160, cast_add]
  set t2 := t1.setReg 200 (Op.app .mul (t1.reg 165) (t1.reg 162)) with ht2
  have v2 : t2.reg 200 = (N : ℤ) := by
    rw [ht2, AEMz.setReg_same, v1, ht1, AEMz.setReg_ne _ _ (by decide), h162, cast_mul]
  set t3 := t2.setReg 201 (t2.reg 152) with ht3
  set t4 := t3.setReg 202 (t3.reg 164) with ht4
  have r4 : ∀ r, r ≠ 165 → r ≠ 200 → r ≠ 201 → r ≠ 202 → t4.reg r = t.reg r := fun r a b c d => by
    rw [ht4, AEMz.setReg_ne _ _ d, ht3, AEMz.setReg_ne _ _ c, ht2, AEMz.setReg_ne _ _ b, ht1,
      AEMz.setReg_ne _ _ a]
  have v4a : t4.reg 200 = (N : ℤ) := by
    rw [ht4, AEMz.setReg_ne _ _ (by decide), ht3, AEMz.setReg_ne _ _ (by decide), v2]
  have v4b : t4.reg (200 + 1) = ((2 ^ q : ℕ) : ℤ) := by
    rw [ht4, AEMz.setReg_ne _ _ (by decide), ht3, AEMz.setReg_same, ht2, AEMz.setReg_ne _ _ (by decide), ht1,
      AEMz.setReg_ne _ _ (by decide), h152]
  have v4c : t4.reg (200 + 2) = ((2 * q + 4 : ℕ) : ℤ) := by
    rw [ht4, AEMz.setReg_same, ht3, AEMz.setReg_ne _ _ (by decide), ht2, AEMz.setReg_ne _ _ (by decide), ht1,
      AEMz.setReg_ne _ _ (by decide), h164]
  -- the square root
  have hpre1 : N < (2 ^ q + 1) * (2 ^ q + 1) := by nlinarith
  have hpre2 : 2 ^ q * 2 ^ q ≤ 4 * N := by
    have : 2 ^ q * 2 ^ q = 2 * (2 ^ q * 2 ^ (q - 1)) := by rw [e2q]; ring
    omega
  have hsz : Nat.size N ≤ 2 * q + 1 := Nat.size_le.2 (by rw [hqq] at hNle; rw [pow_succ]; omega)
  have hpre3 : Nat.log 2 (Nat.size N) + 3 ≤ 2 * q + 4 := by
    have := Nat.log_le_self 2 (Nat.size N); omega
  obtain ⟨⟨i1, i2, i3, i4⟩, ic⟩ := hIP N (2 ^ q) (2 * q + 4) hpre1 hpre2 hpre3 t4 ⟨v4a, v4b, v4c⟩
  set t5 := (IP.run t4).val with ht5
  set C := Nat.sqrt N with hC
  have hCle : C ≤ 2 ^ q := by
    rw [hC]; calc Nat.sqrt N ≤ Nat.sqrt (2 ^ q * 2 ^ q) := Nat.sqrt_le_sqrt hNle
      _ = 2 ^ q := Nat.sqrt_eq _
  have r5 : ∀ r, r < 200 → r ≠ 165 → t5.reg r = t.reg r := fun r h a => by
    rw [i2 r (Or.inl h), r4 r a (by omega) (by omega) (by omega)]
  have v5c : t5.reg 203 = (C : ℤ) := i1
  set t6 := t5.setReg 166 (Op.app .mul (t5.reg 161) (t5.reg 152)) with ht6
  have v6 : t6.reg 166 = ((S * 2 ^ q : ℕ) : ℤ) := by
    rw [ht6, AEMz.setReg_same, r5 161 (by decide) (by decide), r5 152 (by decide) (by decide), h161, h152,
      cast_mul]
  set t7 := t6.setReg 167 (Op.app .mul (t6.reg 203) 2) with ht7
  have v7 : t7.reg 167 = ((2 * C : ℕ) : ℤ) := by
    rw [ht7, AEMz.setReg_same, ht6, AEMz.setReg_ne _ _ (by decide), v5c]
    show (C : ℤ) * 2 = _; push_cast; ring
  set t8 := t7.setReg 161 (Op.app .div (t7.reg 166) (t7.reg 167)) with ht8
  have v8 : t8.reg 161 = ((S * 2 ^ q / (2 * C) : ℕ) : ℤ) := by
    rw [ht8, AEMz.setReg_same, v7, ht7, AEMz.setReg_ne _ _ (by decide), v6, cast_div]
  set t9 := t8.setReg 160 (t8.reg 203) with ht9
  have v9 : t9.reg 160 = (C : ℤ) := by
    rw [ht9, AEMz.setReg_same, ht8, AEMz.setReg_ne _ _ (by decide), ht7, AEMz.setReg_ne _ _ (by decide), ht6,
      AEMz.setReg_ne _ _ (by decide), v5c]
  -- the run
  have e1 : ((Prog.ins (.op .add (.reg 165) (.reg 152) (.reg 160))).run t).val = t1 := rfl
  have e2 : ((Prog.ins (.op .mul (.reg 200) (.reg 165) (.reg 162))).run t1).val = t2 := rfl
  have e3 : ((Prog.ins (.mov (.reg 201) (.reg 152))).run t2).val = t3 := rfl
  have e4 : ((Prog.ins (.mov (.reg 202) (.reg 164))).run t3).val = t4 := rfl
  have e6 : ((Prog.ins (.op .mul (.reg 166) (.reg 161) (.reg 152))).run t5).val = t6 := rfl
  have e7 : ((Prog.ins (.op .mul (.reg 167) (.reg 203) (.imm 2))).run t6).val = t7 := rfl
  have e8 : ((Prog.ins (.op .div (.reg 161) (.reg 166) (.reg 167))).run t7).val = t8 := rfl
  have e9 : ((Prog.ins (.mov (.reg 160) (.reg 203))).run t8).val = t9 := rfl
  have hval : ((bodyR IP).run t).val = t9 := by
    simp only [bodyR, run_seq_val, e1, e2, e3, e4, ← ht5, e6, e7, e8, e9]
  have hcost : ((bodyR IP).run t).cost = ((Prog.ins (.op .add (.reg 165) (.reg 152) (.reg 160))).run t).cost +
      (((Prog.ins (.op .mul (.reg 200) (.reg 165) (.reg 162))).run t1).cost +
      (((Prog.ins (.mov (.reg 201) (.reg 152))).run t2).cost +
      (((Prog.ins (.mov (.reg 202) (.reg 164))).run t3).cost + ((IP.run t4).cost +
      (((Prog.ins (.op .mul (.reg 166) (.reg 161) (.reg 152))).run t5).cost +
      (((Prog.ins (.op .mul (.reg 167) (.reg 203) (.imm 2))).run t6).cost +
      (((Prog.ins (.op .div (.reg 161) (.reg 166) (.reg 167))).run t7).cost +
      ((Prog.ins (.mov (.reg 160) (.reg 203))).run t8).cost))))))) := by
    simp only [bodyR, run_seq_cost, e1, e2, e3, e4, ← ht5, e6, e7, e8]
  rw [hval, hcost]
  refine ⟨v9, ?_, fun r hr a b c d e => ?_, ?_, ?_, ?_⟩
  · rw [ht9, AEMz.setReg_ne _ _ (by decide), v8]; rfl
  · rw [ht9, AEMz.setReg_ne _ _ a, ht8, AEMz.setReg_ne _ _ b, ht7, AEMz.setReg_ne _ _ e, ht6,
      AEMz.setReg_ne _ _ d, r5 r hr c]
  · rw [ht9, AEMz.setReg_arr, ht8, AEMz.setReg_arr, ht7, AEMz.setReg_arr, ht6, AEMz.setReg_arr, i3, ht4,
      AEMz.setReg_arr, ht3, AEMz.setReg_arr, ht2, AEMz.setReg_arr, ht1, AEMz.setReg_arr]
  · rw [ht9, AEMz.setReg_out, ht8, AEMz.setReg_out, ht7, AEMz.setReg_out, ht6, AEMz.setReg_out, i4, ht4,
      AEMz.setReg_out, ht3, AEMz.setReg_out, ht2, AEMz.setReg_out, ht1, AEMz.setReg_out]
  · -- the time
    have c1 := AEMz.opRR_cost (o := .add) (d := 165) (x := 152) (y := 160) (s := t) (hR _ (by decide))
      (hR _ (by decide)) (hR _ (by decide)) (by rw [h152]; exact hbig _ (by omega))
      (by rw [h160]; exact hbig _ (by omega)) (by rw [h152, h160, cast_add]; exact hbig _ (by omega))
    have c2 := AEMz.opRR_cost (o := .mul) (d := 200) (x := 165) (y := 162) (s := t1) (hR _ (by decide))
      (hR _ (by decide)) (hR _ (by decide)) (by rw [v1]; exact hbig _ (by omega))
      (by rw [ht1, AEMz.setReg_ne _ _ (by decide), h162]; exact hbig _ (by omega))
      (by rw [v1, ht1, AEMz.setReg_ne _ _ (by decide), h162, cast_mul]; exact hbig _ (by omega))
    have c3 := movR_cost (d := 201) (r := 152) (s := t2) (hR _ (by decide)) (hR _ (by decide))
      (by rw [ht2, AEMz.setReg_ne _ _ (by decide), ht1, AEMz.setReg_ne _ _ (by decide), h152]
          exact hbig _ (by omega))
    have c4 := movR_cost (d := 202) (r := 164) (s := t3) (hR _ (by decide)) (hR _ (by decide))
      (by rw [ht3, AEMz.setReg_ne _ _ (by decide), ht2, AEMz.setReg_ne _ _ (by decide), ht1,
            AEMz.setReg_ne _ _ (by decide), h164]
          exact hbig _ (by omega))
    have c6 := AEMz.opRR_cost (o := .mul) (d := 166) (x := 161) (y := 152) (s := t5) (hR _ (by decide))
      (hR _ (by decide)) (hR _ (by decide))
      (by rw [r5 161 (by decide) (by decide), h161]; exact hbig _ (by omega))
      (by rw [r5 152 (by decide) (by decide), h152]; exact hbig _ (by omega))
      (by rw [r5 161 (by decide) (by decide), h161, r5 152 (by decide) (by decide), h152, cast_mul]
          exact hbig _ hS2)
    have f7a : (t6.reg 203).natAbs < 2 ^ W := by
      rw [ht6, AEMz.setReg_ne _ _ (by decide), v5c]; exact hbig _ (by omega)
    have f7b : (2 : ℤ).natAbs < 2 ^ W := by
      have e : (2 : ℤ).natAbs = 2 := rfl
      rw [e]; exact hR 2 (by decide)
    have f7c : (Op.app .mul (t6.reg 203) 2).natAbs < 2 ^ W := by
      have e : Op.app .mul (t6.reg 203) 2 = ((2 * C : ℕ) : ℤ) := by
        rw [ht6, AEMz.setReg_ne _ _ (by decide), v5c]; show (C : ℤ) * 2 = _; push_cast; ring
      rw [e]; exact hbig _ (by omega)
    have c7 := AEMz.opRI_cost (o := .mul) (d := 167) (x := 203) (k := 2) (s := t6) (hR _ (by decide))
      (hR _ (by decide)) f7a f7b f7c
    have hdiv : S * 2 ^ q / (2 * C) ≤ S * 2 ^ q := Nat.div_le_self _ _
    have c8 := AEMz.opRR_cost (o := .div) (d := 161) (x := 166) (y := 167) (s := t7) (hR _ (by decide))
      (hR _ (by decide)) (hR _ (by decide))
      (by rw [ht7, AEMz.setReg_ne _ _ (by decide), v6]; exact hbig _ hS2)
      (by rw [v7]; exact hbig _ (by omega))
      (by rw [v7, ht7, AEMz.setReg_ne _ _ (by decide), v6, cast_div]; exact hbig _ (by omega))
    have c9 := movR_cost (d := 160) (r := 203) (s := t8) (hR _ (by decide)) (hR _ (by decide))
      (by rw [ht8, AEMz.setReg_ne _ _ (by decide), ht7, AEMz.setReg_ne _ _ (by decide), ht6,
            AEMz.setReg_ne _ _ (by decide), v5c]
          exact hbig _ (by omega))
    have hsk : Nat.size (2 * q + 4) ≤ 2 * q + 4 := Nat.size_le.2 Nat.lt_two_pow_self
    have hic : KI * ((2 * q + 4 + 1) * (Nat.size N + Nat.size (2 * q + 4) + 1) ^ 2) * cB 8 ≤
        KI * ((2 * q + 5) * (4 * q + 6) ^ 2) * cB 8 := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left (by omega) 2)
    omega

end W1z

end IBC

end LinearQuerySynthesis

