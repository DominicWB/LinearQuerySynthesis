import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.Clr

set_option autoImplicit false

/-!
`wrR = rre bP bB`, `wiR = rim bP bB` (definitionally) are entry `bB - 3` of the root tables `rreL bP (bB - 1)`,
`rimL bP (bB - 1)`, which the target `RootTabW` writes into two scratch arrays. The program: setup, the four
numbers `bP, bB - 1, bB - 3, bB - 2` by the evaluator, `RootTabW` into the scratch arrays, two reads and two
writes, then the clearing loop (`clrP`) returns the scratch arrays to zero.

* **`tab_ez`**: `RootTabW → TabWS (fun n p i => (EWR n p).ez i)`; the time uses `log₂ (bB + bP) ≤ (M + 1) vA2`
 and `(n + p + 1)^3 vA2^2 ≤ BdG` (`Q3v2_le_BdG`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

/-! ### Moves -/

theorem movRI_run (d A r : ℕ) (s : St) :
    ((Prog.ins (.mov (.reg d) (.idx A r))).run s).val = s.setReg d (s.arr A (s.reg r).toNat) ∧
    ((Prog.ins (.mov (.reg d) (.idx A r))).run s).cost =
      acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.arr A (s.reg r).toNat)) +
        acc d (s.arr A (s.reg r).toNat) := ⟨rfl, rfl⟩

theorem movIR_run (A r d : ℕ) (s : St) :
    ((Prog.ins (.mov (.idx A r) (.reg d))).run s).val = s.setArr A (s.reg r).toNat (s.reg d) ∧
    ((Prog.ins (.mov (.idx A r) (.reg d))).run s).cost =
      acc d (s.reg d) + (acc r (s.reg r) + (A.size + acc (s.reg r).toNat (s.reg d))) := ⟨rfl, rfl⟩

theorem movRK_run (d : ℕ) (k : ℤ) (s : St) :
    ((Prog.ins (.mov (.reg d) (.imm k))).run s).val = s.setReg d k ∧
    ((Prog.ins (.mov (.reg d) (.imm k))).run s).cost = k.natAbs.size + 1 + acc d k := ⟨rfl, rfl⟩

/-- Two reads from the root tables at the index in register `b + 8`, two writes into cells `0, 1` of `A`. -/
def rwP (A A₁ A₂ b : ℕ) : Prog :=
  .seq (.ins (.mov (.reg (b + 9)) (.idx A₁ (b + 8))))
    (.seq (.ins (.mov (.reg (b + 10)) (.idx A₂ (b + 8))))
      (.seq (.ins (.mov (.reg (b + 11)) (.imm 0)))
        (.seq (.ins (.mov (.idx A (b + 11)) (.reg (b + 9))))
          (.seq (.ins (.mov (.reg (b + 11)) (.imm 1))) (.ins (.mov (.idx A (b + 11)) (.reg (b + 10))))))))

theorem rwP_spec (A A₁ A₂ b ix Zw D : ℕ) (hA : A < 2 ^ Zw) (hA₁ : A₁ < 2 ^ Zw)
    (hA₂ : A₂ < 2 ^ Zw) (hb : b + 11 < 2 ^ Zw) (hix : ix < 2 ^ D) (hD : 2 ≤ D) (t : St)
    (h8 : t.reg (b + 8) = (ix : ℤ)) (hx : (t.arr A₁ ix).natAbs < 2 ^ D) (hy : (t.arr A₂ ix).natAbs < 2 ^ D) :
    (∀ i, ((rwP A A₁ A₂ b).run t).val.arr A i =
      if i = 1 then t.arr A₂ ix else if i = 0 then t.arr A₁ ix else t.arr A i) ∧
    (∀ B, B ≠ A → ((rwP A A₁ A₂ b).run t).val.arr B = t.arr B) ∧
    (∀ r, r ≠ b + 9 → r ≠ b + 10 → r ≠ b + 11 → ((rwP A A₁ A₂ b).run t).val.reg r = t.reg r) ∧
    ((rwP A A₁ A₂ b).run t).val.out = t.out ∧
    ((rwP A A₁ A₂ b).run t).cost ≤ 24 * (Zw + D + 1) := by
  have hixn : ((ix : ℤ)).toNat = ix := by simp
  set x := t.arr A₁ ix with hxd
  set y := t.arr A₂ ix with hyd
  set t1 := t.setReg (b + 9) x with ht1
  set t2 := t1.setReg (b + 10) y with ht2
  set t3 := t2.setReg (b + 11) 0 with ht3
  set t4 := t3.setArr A 0 x with ht4
  set t5 := t4.setReg (b + 11) 1 with ht5
  set t6 := t5.setArr A 1 y with ht6
  have r1 : t1.reg (b + 8) = ix := by rw [ht1, reg_set, ite_eq_right (by omega), h8]
  have e1 : ((Prog.ins (.mov (.reg (b + 9)) (.idx A₁ (b + 8)))).run t).val = t1 := by
    rw [(movRI_run _ _ _ t).1, h8, hixn]
  have e2 : ((Prog.ins (.mov (.reg (b + 10)) (.idx A₂ (b + 8)))).run t1).val = t2 := by
    rw [(movRI_run _ _ _ t1).1, r1, hixn]; rfl
  have e3 : ((Prog.ins (.mov (.reg (b + 11)) (.imm 0))).run t2).val = t3 := rfl
  have r3a : t3.reg (b + 11) = 0 := by rw [ht3, reg_set, ite_eq_left rfl]
  have r3b : t3.reg (b + 9) = x := by
    rw [ht3, reg_set, ite_eq_right (by omega), ht2, reg_set, ite_eq_right (by omega), ht1, reg_set,
      ite_eq_left rfl]
  have e4 : ((Prog.ins (.mov (.idx A (b + 11)) (.reg (b + 9)))).run t3).val = t4 := by
    rw [(movIR_run _ _ _ t3).1, r3a, r3b]; rfl
  have e5 : ((Prog.ins (.mov (.reg (b + 11)) (.imm 1))).run t4).val = t5 := rfl
  have r5a : t5.reg (b + 11) = 1 := by rw [ht5, reg_set, ite_eq_left rfl]
  have r5b : t5.reg (b + 10) = y := by
    show (t4.setReg (b + 11) 1).reg (b + 10) = y
    rw [reg_set, ite_eq_right (by omega)]
    show (t3.setArr A 0 x).reg (b + 10) = y
    show t3.reg (b + 10) = y
    rw [ht3, reg_set, ite_eq_right (by omega), ht2, reg_set, ite_eq_left rfl]
  have e6 : ((Prog.ins (.mov (.idx A (b + 11)) (.reg (b + 10)))).run t5).val = t6 := by
    rw [(movIR_run _ _ _ t5).1, r5a, r5b]; rfl
  have hval : ((rwP A A₁ A₂ b).run t).val = t6 := by
    simp only [rwP, run_seq_val, e1, e2, e3, e4, e5, e6]
  refine ⟨fun i => ?_, fun B hB => ?_, fun r h9 h10 h11 => ?_, by rw [hval]; rfl, ?_⟩
  · rw [hval]
    show (Function.update t5.arr A (Function.update (t5.arr A) 1 y)) A i = _
    rw [Function.update_self]
    by_cases h1 : i = 1
    · subst h1; rw [Function.update_self, ite_eq_left rfl]
    · rw [Function.update_of_ne h1, ite_eq_right h1]
      show (Function.update t3.arr A (Function.update (t3.arr A) 0 x)) A i = _
      rw [Function.update_self]
      by_cases h0 : i = 0
      · subst h0; rw [Function.update_self, ite_eq_left rfl]
      · rw [Function.update_of_ne h0, ite_eq_right h0]; rfl
  · rw [hval]
    show (Function.update t5.arr A _) B = _
    rw [Function.update_of_ne hB]
    show (Function.update t3.arr A _) B = _
    rw [Function.update_of_ne hB]; rfl
  · rw [hval]
    show (t4.setReg (b + 11) 1).reg r = _
    rw [reg_set, ite_eq_right h11]
    show t3.reg r = _
    rw [ht3, reg_set, ite_eq_right h11, ht2, reg_set, ite_eq_right h10, ht1, reg_set, ite_eq_right h9]
  · simp only [rwP, run_seq_cost, e1, e2, e3, e4, e5]
    have hz : ((0 : ℤ)).natAbs < 2 ^ D := by simp
    have h1z : ((1 : ℤ)).natAbs < 2 ^ D := by
      rw [show ((1 : ℤ)).natAbs = 1 from rfl]; exact Nat.one_lt_two_pow (show D ≠ 0 by omega)
    have hixz : ((ix : ℤ)).natAbs < 2 ^ D := by simpa using hix
    have c1 : ((Prog.ins (.mov (.reg (b + 9)) (.idx A₁ (b + 8)))).run t).cost ≤ 4 * (Zw + D + 1) := by
      rw [(movRI_run _ _ _ t).2, h8, hixn, ← hxd]
      have := acc_le (show b + 8 < 2 ^ Zw by omega) hixz
      have := Nat.size_le.2 hA₁
      have := acc_le hix hx
      have := acc_le (show b + 9 < 2 ^ Zw by omega) hx
      omega
    have c2 : ((Prog.ins (.mov (.reg (b + 10)) (.idx A₂ (b + 8)))).run t1).cost ≤ 4 * (Zw + D + 1) := by
      rw [(movRI_run _ _ _ t1).2, r1, hixn]
      have := acc_le (show b + 8 < 2 ^ Zw by omega) hixz
      have := Nat.size_le.2 hA₂
      have := acc_le (A := D) hix hy
      have := acc_le (show b + 10 < 2 ^ Zw by omega) hy
      have e : t1.arr A₂ ix = y := rfl
      rw [e]; omega
    have c3 : ((Prog.ins (.mov (.reg (b + 11)) (.imm 0))).run t2).cost ≤ 4 * (Zw + D + 1) := by
      rw [(movRK_run _ _ t2).2]
      have := acc_le (show b + 11 < 2 ^ Zw by omega) hz
      have : ((0 : ℤ)).natAbs.size + 1 = 1 := by decide
      omega
    have c4 : ((Prog.ins (.mov (.idx A (b + 11)) (.reg (b + 9)))).run t3).cost ≤ 4 * (Zw + D + 1) := by
      rw [(movIR_run _ _ _ t3).2, r3a, r3b]
      have := acc_le (show b + 9 < 2 ^ Zw by omega) hx
      have := acc_le (show b + 11 < 2 ^ Zw by omega) hz
      have := Nat.size_le.2 hA
      have := acc_le (a := ((0 : ℤ)).toNat) (A := D) (by simp) hx
      omega
    have c5 : ((Prog.ins (.mov (.reg (b + 11)) (.imm 1))).run t4).cost ≤ 4 * (Zw + D + 1) := by
      rw [(movRK_run _ _ t4).2]
      have := acc_le (show b + 11 < 2 ^ Zw by omega) h1z
      have : ((1 : ℤ)).natAbs.size + 1 = 2 := by decide
      omega
    have c6 : ((Prog.ins (.mov (.idx A (b + 11)) (.reg (b + 10)))).run t5).cost ≤ 4 * (Zw + D + 1) := by
      rw [(movIR_run _ _ _ t5).2, r5a, r5b]
      have := acc_le (show b + 10 < 2 ^ Zw by omega) hy
      have := acc_le (show b + 11 < 2 ^ Zw by omega) h1z
      have := Nat.size_le.2 hA
      have := acc_le (a := ((1 : ℤ)).toNat) (A := D) (by simpa using Nat.one_lt_two_pow (show D ≠ 0 by omega)) hy
      omega
    omega

/-! ### Arithmetic -/

theorem log_le_v {x n p M : ℕ} (hx : x ≤ 2 ^ M * (n + p + 1)) : Nat.log 2 x + 1 ≤ (M + 1) * vA2 n p := by
  have hv : vA2 n p = 1 + n + Nat.clog 2 (n + p + 3) := rfl
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp; rw [hv]; nlinarith
  · have h1 : n + p + 3 ≤ 2 ^ Nat.clog 2 (n + p + 3) := Nat.le_pow_clog (by norm_num) _
    have h2 : x < 2 ^ (M + Nat.clog 2 (n + p + 3)) := by
      rw [pow_add]
      calc x ≤ 2 ^ M * (n + p + 1) := hx
        _ < 2 ^ M * 2 ^ Nat.clog 2 (n + p + 3) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have h3 := Nat.log_lt_of_lt_pow (by omega) h2
    rw [hv]; nlinarith

theorem Q3v2_le_BdG (n p : ℕ) : (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ BdG n p := by
  unfold BdG
  have h1 : 1 ≤ (n + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h3 : (n + p + 1) ^ 3 * vA2 n p ^ 2 ≤ (n + 1) ^ 3 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by
    calc (n + p + 1) ^ 3 * vA2 n p ^ 2 = 1 * (n + p + 1) ^ 3 * vA2 n p ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  omega

/-- The time of the integers. -/
theorem ez_arith {M Q v Zi Kz Z bb pr m KR o1 o2 o3 o4 c1 c2 c3 c4 c5 cR crw ccl B : ℕ} (hQ1 : 1 ≤ Q)
    (hv : 1 ≤ v) (hKz : Kz + 4 ≤ M) (hZ : Z + 2 ≤ (Kz + 4) * Q) (hx : bb + pr + 1 ≤ M * Q)
    (hlog : Nat.log 2 (bb + pr + 1) + 1 ≤ M * v) (hm : m + 1 ≤ M * Q) (ho : o1 + o2 + o3 + o4 + 4 ≤ M)
    (hB : Q ^ 3 * v ^ 2 ≤ B)
    (h1 : c1 ≤ 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12))
    (h2 : c2 ≤ 8 * (o1 + 1) * AE.opC Z * cB (Zi + 12)) (h3 : c3 ≤ 8 * (o2 + 1) * AE.opC Z * cB (Zi + 12))
    (h4 : c4 ≤ 8 * (o3 + 1) * AE.opC Z * cB (Zi + 12)) (h5 : c5 ≤ 8 * (o4 + 1) * AE.opC Z * cB (Zi + 12))
    (hR : cR ≤ KR * ((bb + pr + 1) ^ 3 * (Nat.log 2 (bb + pr + 1) + 1)) * cB (Zi + 12))
    (hrw : crw ≤ 24 * ((Zi + 12) + Z + 1))
    (hcl : ccl ≤ (3 * (Zi + 12 + m) + 4) + m * (3 * cB (Zi + 12 + m) + 12 * (Zi + 12 + m) + 10)) :
    c1 + (c2 + (c3 + (c4 + (c5 + (cR + (crw + ccl)))))) ≤ 10 ^ 12 * (KR + 1) * M ^ 7 * B * cB Zi := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  have k12 : cB (Zi + 12) ≤ 625 * cB Zi := cB_12 Zi
  have kA := opC_le (Z := Z) (Kz := Kz) (Q := Q) hZ
  have kL := loop_arith (L := m) (Zi := Zi) (Q := Q) (Y := M) hm hQ1 (by omega)
  have hcl' : ccl ≤ (3 * (Zi + 12 + m) + 4) + m * (3 * cB (Zi + 12 + m) +
      (5 * ((Zi + 12 + m) + (m + 1) + 1) + cB (m + 1)) + 10 * (Zi + 12 + m) + 2 * (m + 1) + 8) := by
    refine hcl.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    omega
  have hM1 : 1 ≤ M := by omega
  generalize hX : cB Zi = X at *
  have hX1 : 1 ≤ X := by omega
  set N := M ^ 7 * (Q ^ 3 * v ^ 2) * X with hN
  -- monotonicity facts
  have hQ3 : 1 ≤ Q ^ 3 := Nat.one_le_pow _ _ hQ1
  have hv2 : 1 ≤ v ^ 2 := Nat.one_le_pow _ _ hv
  have hvv : v ≤ v ^ 2 := Nat.le_self_pow (by norm_num) v
  have hMp : ∀ k, k ≤ 7 → M ^ k ≤ M ^ 7 := fun k hk => Nat.pow_le_pow_right hM1 hk
  have base : ∀ k, k ≤ 7 → M ^ k * (Q ^ 3 * X) ≤ N := fun k hk => by
    rw [hN]
    calc M ^ k * (Q ^ 3 * X) = M ^ k * (Q ^ 3 * 1) * X := by ring
      _ ≤ M ^ 7 * (Q ^ 3 * v ^ 2) * X :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (hMp k hk) (Nat.mul_le_mul_left _ hv2))
  have g1 : 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 625000000 * N := by
    have a : (Kz + 4) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hKz 2
    calc 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 1000000 * M ^ 2 * Q ^ 3 * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ a)) k12
      _ = 625000000 * (M ^ 2 * (Q ^ 3 * X)) := by ring
      _ ≤ 625000000 * N := Nat.mul_le_mul_left _ (base 2 (by norm_num))
  have gev : ∀ o, o + 1 ≤ M → 8 * (o + 1) * AE.opC Z * cB (Zi + 12) ≤ 320000 * N := by
    intro o ho'
    have a : (Kz + 4) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left hKz 3
    calc 8 * (o + 1) * AE.opC Z * cB (Zi + 12) ≤ 8 * M * (64 * (M ^ 3 * Q ^ 3)) * (625 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ho')
            (kA.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ a)))) k12
      _ = 320000 * (M ^ 4 * (Q ^ 3 * X)) := by ring
      _ ≤ 320000 * N := Nat.mul_le_mul_left _ (base 4 (by norm_num))
  have g2 := gev o1 (by omega)
  have g3 := gev o2 (by omega)
  have g4 := gev o3 (by omega)
  have g5 := gev o4 (by omega)
  have gR : KR * ((bb + pr + 1) ^ 3 * (Nat.log 2 (bb + pr + 1) + 1)) * cB (Zi + 12) ≤ 625 * KR * N := by
    have a : (bb + pr + 1) ^ 3 ≤ (M * Q) ^ 3 := Nat.pow_le_pow_left hx 3
    calc KR * ((bb + pr + 1) ^ 3 * (Nat.log 2 (bb + pr + 1) + 1)) * cB (Zi + 12) ≤
          KR * ((M * Q) ^ 3 * (M * v)) * (625 * X) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul a hlog)) k12
      _ = 625 * KR * (M ^ 4 * (Q ^ 3 * v) * X) := by ring
      _ ≤ 625 * KR * N := by
        refine Nat.mul_le_mul_left _ ?_
        rw [hN]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hMp 4 (by norm_num)) (Nat.mul_le_mul_left _ hvv))
  have grw : 24 * ((Zi + 12) + Z + 1) ≤ 400 * N := by
    have a : Z + 1 ≤ M * Q := by
      have : (Kz + 4) * Q ≤ M * Q := Nat.mul_le_mul_right _ hKz
      omega
    have b : M * Q ≤ M * (Q ^ 3 * X) := Nat.mul_le_mul_left _ (by
      calc Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
        _ ≤ Q ^ 3 * X := Nat.le_mul_of_pos_right _ (by omega))
    have c : M * (Q ^ 3 * X) ≤ N := by simpa using base 1 (by norm_num)
    have d : X ≤ N := by
      have := base 0 (by norm_num)
      calc X = 1 * (1 * X) := by ring
        _ ≤ 1 * (Q ^ 3 * X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ3)
        _ ≤ N := by simpa using this
    omega
  have gcl : 5000 * (M ^ 3 * Q ^ 3 * X) ≤ 5000 * N := by
    have := base 3 (by norm_num)
    rw [show M ^ 3 * Q ^ 3 * X = M ^ 3 * (Q ^ 3 * X) by ring]
    exact Nat.mul_le_mul_left _ this
  have hfin : 10 ^ 12 * (KR + 1) * M ^ 7 * B * X ≥ 10 ^ 12 * (KR + 1) * N := by
    rw [hN]
    calc 10 ^ 12 * (KR + 1) * (M ^ 7 * (Q ^ 3 * v ^ 2) * X) = 10 ^ 12 * (KR + 1) * M ^ 7 * (Q ^ 3 * v ^ 2) * X := by
          ring
      _ ≤ 10 ^ 12 * (KR + 1) * M ^ 7 * B * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
  have e10 : (10 : ℕ) ^ 12 = 1000000000000 := by norm_num
  rw [e10] at hfin ⊢
  have e1 : 1000000000000 * (KR + 1) * N = 1000000000000 * N + 1000000000000 * (KR * N) := by ring
  have e2 : 625 * KR * N = 625 * (KR * N) := by ring
  rw [e2] at gR
  omega

/-! ### The program -/

ae_def ezPr (n p : ℕ) : ([n, p, Prm.J n]) ↦ (CfB.bP (RS.rCh n p) (Prm.bB n p))
ae_def ezBb (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Prm.bB n p - 1)
ae_def ezIx (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Prm.bB n p - 3)
ae_def ezCt (n p : ℕ) : ([n, p, Prm.J n]) ↦ (Prm.bB n p - 2)

theorem ezPr_wf : ezPr.wf 1 ca0 = true := by decide
theorem ezPr_mx : ezPr.mx ca0 ≤ 98612 := by decide
theorem ezPr_st : ezPr.st ca0 = (98612, 1, 49157, 1) := by decide
theorem ezBb_wf : ezBb.wf 1 ca0 = true := by decide
theorem ezBb_mx : ezBb.mx ca0 ≤ 98612 := by decide
theorem ezBb_st : ezBb.st ca0 = (100, 1, 9, 1) := by decide
theorem ezIx_wf : ezIx.wf 1 ca0 = true := by decide
theorem ezIx_mx : ezIx.mx ca0 ≤ 98612 := by decide
theorem ezCt_wf : ezCt.wf 1 ca0 = true := by decide
theorem ezCt_mx : ezCt.mx ca0 ≤ 98612 := by decide
theorem ezCt_st : ezCt.st ca0 = (100, 1, 9, 1) := by decide
theorem ez_ops : ezPr.ops + ezBb.ops + ezIx.ops + ezCt.ops + 4 ≤ 100 := by decide
theorem ez_scr : W1ga.scr ezPr ≤ 4000 ∧ W1ga.scr ezBb ≤ 4000 ∧ W1ga.scr ezIx ≤ 4000 ∧ W1ga.scr ezCt ≤ 4000 := by
  decide

/-- The program of the integers. -/
def ezP (Kz : ℕ) (PR : ℕ → ℕ → ℕ → Prog) (A A₁ A₂ b : ℕ) : Prog :=
  .seq (setupP b Kz)
    (.seq (W1ga.evP b 3 (b + 7) (b + 40) (b + 20) ezPr)
      (.seq (W1ga.evP b 3 (b + 7) (b + 40) (b + 21) ezBb)
        (.seq (W1ga.evP b 3 (b + 7) (b + 40) (b + 8) ezIx)
          (.seq (W1ga.evP b 3 (b + 7) (b + 40) (b + 12) ezCt)
            (.seq (PR (b + 20) A₁ A₂) (.seq (rwP A A₁ A₂ b) (clrP A₁ A₂ (b + 13) (b + 12))))))))

theorem atoms3 {s : St} {b Z : ℕ} {n p : ℕ} (h0 : s.reg b = n) (h1 : s.reg (b + 1) = p)
    (h2 : s.reg (b + 2) = (Prm.J n : ℤ)) (h7 : s.reg (b + 7) = (Z : ℤ)) :
    W1ga.AtomsAt s b [n, p, Prm.J n] (b + 7) Z := by
  refine ⟨fun i hi => ?_, h7⟩
  simp only [List.length_cons, List.length_nil] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · simpa using h0
  · simpa using h1
  · simpa using h2

/--  **The integers of `envWRb`** (`wrR`, `wiR`), from the target `RootTabW`. -/
theorem tab_ez (hRoot : RootTabW) : TabWS (fun n p i => (EWR n p).ez i) := by
  obtain ⟨PR, KR, hPR⟩ := hRoot
  refine ⟨fun A A₁ A₂ b _ => ezP (2000 * 98612) PR A A₁ A₂ b, 10 ^ 12 * (KR + 1) * (2 ^ 30) ^ 7,
    fun A A₁ A₂ b a Zi hb hA hA₁ hA₂ h01 h02 h12 hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hA0, hA10, hA20⟩ := hs
  set Kz := 2000 * 98612 with hKz
  set Q := n + p + 1 with hQ
  set Z := Kz * Q + 2 with hZdef
  set bP := CfB.bP (RS.rCh n p) (Prm.bB n p) with hbP
  set bB := Prm.bB n p with hbB
  have hbB3 : 3 ≤ bB := by rw [hbB]; unfold Prm.bB; omega
  have hbP7 : 7 ≤ bP := by rw [hbP]; unfold CfB.bP CoefR.phPrec; omega
  have hbig : 4096 * 2 ^ Zi = 2 ^ (Zi + 12) := by rw [pow_add]; ring
  have hb12 : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12) := fun j hj => by omega
  have hLt : ∀ e : AE, e.wf 1 ca0 = true → e.mx ca0 ≤ 98612 → e.Lt [n, p, Prm.J n] Z := fun e hw hm =>
    lt_of_static0 e hw hm n p
  -- the setup
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := setupP_spec n p b Kz (Zi + 12) hb (hb12 _ (by omega)) s h0 h1
  set s1 := ((setupP b Kz).run s).val with hs1
  -- the four numbers
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 40) (b + 20) ezPr [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLt _ ezPr_wf ezPr_mx) (hb12 _ (by omega))
    (hb12 _ (by have := ez_scr.1; omega)) s1 (atoms3 u1 u2 u3 u4)
  set s2 := ((W1ga.evP b 3 (b + 7) (b + 40) (b + 20) ezPr).run s1).val with hs2
  have k2 : ∀ j, j < b + 20 → s2.reg j = s1.reg j := fun j hj => v2 j (by omega) (Or.inl (by omega))
  obtain ⟨⟨w1, w2, w3, w4⟩, wc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 40) (b + 21) ezBb [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLt _ ezBb_wf ezBb_mx) (hb12 _ (by omega))
    (hb12 _ (by have := ez_scr.2.1; omega)) s2
    (atoms3 (by rw [k2 _ (by omega), u1]) (by rw [k2 _ (by omega), u2]) (by rw [k2 _ (by omega), u3])
      (by rw [k2 _ (by omega), u4]))
  set s3 := ((W1ga.evP b 3 (b + 7) (b + 40) (b + 21) ezBb).run s2).val with hs3
  have k3 : ∀ j, j < b + 21 → s3.reg j = s2.reg j := fun j hj => w2 j (by omega) (Or.inl (by omega))
  obtain ⟨⟨x1, x2, x3, x4⟩, xc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 40) (b + 8) ezIx [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLt _ ezIx_wf ezIx_mx) (hb12 _ (by omega))
    (hb12 _ (by have := ez_scr.2.2.1; omega)) s3
    (atoms3 (by rw [k3 _ (by omega), k2 _ (by omega), u1]) (by rw [k3 _ (by omega), k2 _ (by omega), u2])
      (by rw [k3 _ (by omega), k2 _ (by omega), u3]) (by rw [k3 _ (by omega), k2 _ (by omega), u4]))
  set s4 := ((W1ga.evP b 3 (b + 7) (b + 40) (b + 8) ezIx).run s3).val with hs4
  have k4 : ∀ j, j ≠ b + 8 → j < b + 40 → s4.reg j = s3.reg j := fun j h1 h2 => x2 j h1 (Or.inl h2)
  obtain ⟨⟨y1, y2, y3, y4⟩, yc⟩ := W1ga.evP_spec b 3 (b + 7) (b + 40) (b + 12) ezCt [n, p, Prm.J n] Z (Zi + 12)
    rfl (by omega) (by omega) (by omega) (hLt _ ezCt_wf ezCt_mx) (hb12 _ (by omega))
    (hb12 _ (by have := ez_scr.2.2.2; omega)) s4
    (atoms3 (by rw [k4 _ (by omega) (by omega), k3 _ (by omega), k2 _ (by omega), u1])
      (by rw [k4 _ (by omega) (by omega), k3 _ (by omega), k2 _ (by omega), u2])
      (by rw [k4 _ (by omega) (by omega), k3 _ (by omega), k2 _ (by omega), u3])
      (by rw [k4 _ (by omega) (by omega), k3 _ (by omega), k2 _ (by omega), u4]))
  set s5 := ((W1ga.evP b 3 (b + 7) (b + 40) (b + 12) ezCt).run s4).val with hs5
  have k5 : ∀ j, j ≠ b + 12 → j < b + 40 → s5.reg j = s4.reg j := fun j h1 h2 => y2 j h1 (Or.inl h2)
  have s5_20 : s5.reg (b + 20) = (bP : ℤ) := by
    rw [k5 _ (by omega) (by omega), k4 _ (by omega) (by omega), w2 _ (by omega) (Or.inl (by omega)), v1, ezPr_val]
  have s5_21 : s5.reg (b + 21) = ((bB - 1 : ℕ) : ℤ) := by
    rw [k5 _ (by omega) (by omega), k4 _ (by omega) (by omega), w1, ezBb_val]
  have s5_8 : s5.reg (b + 8) = ((bB - 3 : ℕ) : ℤ) := by rw [k5 _ (by omega) (by omega), x1, ezIx_val]
  have s5_12 : s5.reg (b + 12) = ((bB - 2 : ℕ) : ℤ) := by rw [y1, ezCt_val]
  have s5r : ∀ j, j < b → s5.reg j = s.reg j := fun j hj => by
    rw [k5 _ (by omega) (by omega), k4 _ (by omega) (by omega), k3 _ (by omega), k2 _ (by omega),
      u5 j (Or.inl hj)]
  have s5a : s5.arr = s.arr := by rw [y3, x3, w3, v3, u6]
  have s5o : s5.out = s.out := by rw [y4, x4, w4, v4, u7]
  -- the root tables
  obtain ⟨⟨r1, r2, r3, r4, r5⟩, rc⟩ := hPR (b + 20) A₁ A₂ (Zi + 12) h12 (by omega) bP (bB - 1) s5
    ⟨s5_20, s5_21, fun i => by rw [s5a]; exact hA10 i, fun i => by rw [s5a]; exact hA20 i⟩
  set s6 := ((PR (b + 20) A₁ A₂).run s5).val with hs6
  have s6_8 : s6.reg (b + 8) = ((bB - 3 : ℕ) : ℤ) := by rw [r3 _ (Or.inl (by omega)), s5_8]
  have s6_12 : s6.reg (b + 12) = ((bB - 2 : ℕ) : ℤ) := by rw [r3 _ (Or.inl (by omega)), s5_12]
  have hnS : AngC.nS (bB - 1) = bB - 2 := by unfold AngC.nS; omega
  have hx6 : s6.arr A₁ (bB - 3) = WireT.wrR n p (RS.rCh n p) := by
    rw [r1, AsmT.rreL_get (by omega)]
    show AngC.rre bP (bB - 3 + 3) = _
    rw [show bB - 3 + 3 = bB by omega]; rfl
  have hy6 : s6.arr A₂ (bB - 3) = WireT.wiR n p (RS.rCh n p) := by
    rw [r2, AsmT.rimL_get (by omega)]
    show AngC.rim bP (bB - 3 + 3) = _
    rw [show bB - 3 + 3 = bB by omega]; rfl
  have hKzQ : 200000 * Q ≤ Kz * Q := Nat.mul_le_mul_right Q (by rw [hKz]; norm_num)
  have hZbP : bP + 2 ≤ Z := by
    have := le_of_static0 ezPr ezPr_st n p
    rw [ezPr_val, ← hbP, show 2000 * 98612 = Kz from hKz.symm, ← hQ] at this
    omega
  have hpow : 2 ^ (bP + 1) < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hbBZ : bB < 2 ^ Z := by
    have := le_of_static0 ezBb ezBb_st n p
    rw [ezBb_val, ← hbB, ← hQ] at this
    have h2 : Z < 2 ^ Z := Nat.lt_two_pow_self
    omega
  -- reads and writes
  obtain ⟨q1, q2, q3, q4, qc⟩ := rwP_spec A A₁ A₂ b (bB - 3) (Zi + 12) Z
    (lt_of_lt_of_le (show A < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (lt_of_lt_of_le (show A₁ < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (lt_of_lt_of_le (show A₂ < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (hb12 _ (by omega)) (by omega) (by omega) s6 s6_8
    (by rw [hx6]; exact lt_of_le_of_lt (AngC.rre_bd _ hbP7) hpow)
    (by rw [hy6]; exact lt_of_le_of_lt (AngC.rim_bd _ hbP7) hpow)
  set s7 := ((rwP A A₁ A₂ b).run s6).val with hs7
  have s7_12 : s7.reg (b + 12) = ((bB - 2 : ℕ) : ℤ) := by rw [q3 _ (by omega) (by omega) (by omega), s6_12]
  -- clearing
  have hZw : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12 + (bB - 2)) := fun j hj =>
    lt_of_lt_of_le (hb12 j hj) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmZ : bB - 2 + 1 < 2 ^ (Zi + 12 + (bB - 2)) := by
    have : bB - 2 + 1 < 2 ^ (bB - 2 + 1) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨l1, l2, l3, l4, l5, lc⟩ := clrP_spec A₁ A₂ (b + 13) (b + 12) (bB - 2) (Zi + 12 + (bB - 2)) h12 (by omega)
    (lt_of_lt_of_le (show A₁ < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (lt_of_lt_of_le (show A₂ < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (hZw _ (by omega)) (hZw _ (by omega)) hmZ s7 s7_12
  have hrun : ((ezP (2000 * 98612) PR A A₁ A₂ b).run s).val = ((clrP A₁ A₂ (b + 13) (b + 12)).run s7).val := by
    simp only [ezP, run_seq_val]
    try rfl
  refine ⟨⟨fun i => ?_, fun i => ?_, fun i => ?_, fun j hj => ?_, fun B hB hBA hB1 hB2 => ?_, ?_⟩, ?_⟩
  · rw [hrun, l3 A h01 h02, q1 i, hx6, hy6]
    show _ = ([WireT.wrR n p (RS.rCh n p), WireT.wiR n p (RS.rCh n p)].getD i 0)
    rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | hi
    · rfl
    · rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), r4 A h01 h02, s5a, hA0 i,
        List.getD_eq_default _ _ (by simp; omega)]
  · rw [hrun, l1 i]
    split_ifs with hi
    · rfl
    · rw [q2 A₁ (Ne.symm h01), r1, List.getD_eq_default _ _ (by simp [AsmT.rreL, hnS]; omega)]
  · rw [hrun, l2 i]
    split_ifs with hi
    · rfl
    · rw [q2 A₂ (Ne.symm h02), r2, List.getD_eq_default _ _ (by simp [AsmT.rimL, hnS]; omega)]
  · rw [hrun, l4 j (by omega), q3 j (by omega) (by omega) (by omega), r3 j (Or.inl (by omega)), s5r j hj]
  · rw [hrun, l3 B hB1 hB2, q2 B hBA, r4 B hB1 hB2, s5a]
  · rw [hrun, l5, q4, r5, s5o]
  · -- the time
    simp only [ezP, run_seq_cost, ← hs1, ← hs2, ← hs3, ← hs4, ← hs5, ← hs6, ← hs7]
    have hQ1 : 1 ≤ Q := by omega
    have hbx : bB - 1 + bP + 1 ≤ 2 ^ 30 * Q := by
      have a := le_of_static0 ezPr ezPr_st n p
      have b' := le_of_static0 ezBb ezBb_st n p
      rw [ezPr_val] at a; rw [ezBb_val] at b'
      rw [← hQ] at a b'
      have : (2 : ℕ) ^ 30 = 1073741824 := by norm_num
      rw [this]; omega
    have hlog := log_le_v (x := bB - 1 + bP + 1) (n := n) (p := p) (M := 30) (by rw [← hQ]; exact hbx)
    have hv1 : 1 ≤ vA2 n p := by unfold vA2; omega
    have hlog' : Nat.log 2 (bB - 1 + bP + 1) + 1 ≤ 2 ^ 30 * vA2 n p :=
      hlog.trans (Nat.mul_le_mul_right _ (by norm_num))
    have hm : bB - 2 + 1 ≤ 2 ^ 30 * Q := by omega
    have hZ2 : Z + 2 ≤ (Kz + 4) * Q := by rw [hZdef, add_mul]; omega
    have hK : Kz + 4 ≤ 2 ^ 30 := by rw [hKz]; norm_num
    have ho := ez_ops
    have := ez_arith (M := 2 ^ 30) (v := vA2 n p) (KR := KR) hQ1 hv1 hK hZ2 hbx hlog' hm (by omega)
      (Q3v2_le_BdG n p) u8 vc wc xc yc rc qc lc
    simpa [Nat.mul_assoc] using this

end W1gd

end IBC

end LinearQuerySynthesis

