import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.MgTab

set_option autoImplicit false

/-!
* `wrR A jr d m j`: cells `j, …, j + m - 1` of array `A` from registers `d + j, …` (index in register `jr`);
  `wrR_spec`;
* `setupP_d0`: the setup also leaves `d₀ n` in register `b + 3`;
* `sB_eq`: the bound of the level sizes is `sB n = 2^n - d₀ n` (the schedule removes `⌊d/128⌋` per round);
* **`numTab`**: a list of package expressions over `[n, p, J n, d₀ n]` has a writer of its values;
* Downstream in `W1gd/TabsC.lean`: `tab_en` (`envWRb`'s numbers `prmsR`, with strides `S6, S7, S8`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen Gen.AE Gen.PrmC Refined W1jB

/-! ### Writing registers into an array -/

/-- Cells `j, …, j + m - 1` of array `A` from registers `d + j, …`. -/
def wrR (A jr d : ℕ) : ℕ → ℕ → Prog
  | 0, _ => .skip
  | m + 1, j => .seq (.ins (.mov (.reg jr) (.imm (j : ℤ))))
      (.seq (.ins (.mov (.idx A jr) (.reg (d + j)))) (wrR A jr d m (j + 1)))

theorem wrR_spec (A jr d Zi Z : ℕ) (hA : A < 2 ^ Zi) (hjr : jr < d) :
    ∀ (m j : ℕ) (s : St), d + j + m < 2 ^ Zi → (∀ i < m, (s.reg (d + j + i)).natAbs < 2 ^ Z) →
      (∀ i, ((wrR A jr d m j).run s).val.arr A i = if j ≤ i ∧ i < j + m then s.reg (d + i) else s.arr A i) ∧
      (∀ B, B ≠ A → ((wrR A jr d m j).run s).val.arr B = s.arr B) ∧
      (∀ r, r ≠ jr → ((wrR A jr d m j).run s).val.reg r = s.reg r) ∧
      ((wrR A jr d m j).run s).val.out = s.out ∧
      ((wrR A jr d m j).run s).cost ≤ m * (8 * (Zi + Z + 1))
  | 0, j, s, _, _ => ⟨fun i => by simp [wrR], fun _ _ => rfl, fun _ _ => rfl, rfl, by simp [wrR]⟩
  | m + 1, j, s, hb, hv => by
    set s1 := s.setReg jr (j : ℤ) with hs1
    have r1 : ∀ r, r ≠ jr → s1.reg r = s.reg r := fun r hr => by rw [hs1, reg_set, ite_eq_right hr]
    have r1j : s1.reg jr = (j : ℤ) := by rw [hs1, reg_set, ite_eq_left rfl]
    set s2 := s1.setArr A j (s.reg (d + j)) with hs2
    have e1 : ((Prog.ins (.mov (.reg jr) (.imm (j : ℤ)))).run s).val = s1 := rfl
    have e2 : ((Prog.ins (.mov (.idx A jr) (.reg (d + j)))).run s1).val = s2 := by
      show s1.setArr A (s1.reg jr).toNat (s1.reg (d + j)) = s2
      rw [r1j, r1 (d + j) (by omega)]; rfl
    have hv2 : ∀ i < m, (s2.reg (d + (j + 1) + i)).natAbs < 2 ^ Z := fun i hi => by
      show (s1.reg _).natAbs < _
      rw [r1 _ (by omega), show d + (j + 1) + i = d + j + (i + 1) by omega]; exact hv (i + 1) (by omega)
    obtain ⟨i1, i2, i3, i4, i5⟩ := wrR_spec A jr d Zi Z hA hjr m (j + 1) s2 (by omega) hv2
    have hval : ((wrR A jr d (m + 1) j).run s).val = ((wrR A jr d m (j + 1)).run s2).val := by
      simp only [wrR, run_seq_val, e1, e2]
    refine ⟨fun i => ?_, fun B hB => ?_, fun r hr => ?_, ?_, ?_⟩
    · rw [hval, i1 i]
      by_cases h1 : j + 1 ≤ i ∧ i < j + 1 + m
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
        show s1.reg (d + i) = _; rw [r1 _ (by omega)]
      · rw [ite_eq_right h1]
        show (Function.update s1.arr A (Function.update (s1.arr A) j (s.reg (d + j)))) A i = _
        rw [Function.update_self]
        by_cases hij : i = j
        · subst hij; rw [Function.update_self, ite_eq_left (by omega)]
        · rw [Function.update_of_ne hij, ite_eq_right (by omega)]; rfl
    · rw [hval, i2 B hB]
      show (Function.update s1.arr A _) B = _
      rw [Function.update_of_ne hB]; rfl
    · rw [hval, i3 r hr]; show s1.reg r = _; exact r1 r hr
    · rw [hval, i4]; rfl
    · simp only [wrR, run_seq_cost, e1, e2]
      have hj : j < 2 ^ Zi := by omega
      have c1 : ((Prog.ins (.mov (.reg jr) (.imm (j : ℤ)))).run s).cost ≤ 3 * Zi + 2 := by
        show ((j : ℤ)).natAbs.size + 1 + acc jr (j : ℤ) ≤ _
        have := acc_le (show jr < 2 ^ Zi by omega) (show ((j : ℤ)).natAbs < 2 ^ Zi by simpa using hj)
        have : ((j : ℤ)).natAbs.size ≤ Zi := Nat.size_le.2 (by simpa using hj)
        omega
      have c2 : ((Prog.ins (.mov (.idx A jr) (.reg (d + j)))).run s1).cost ≤ 5 * Zi + 2 * Z + 3 := by
        show acc (d + j) (s1.reg (d + j)) + (acc jr (s1.reg jr) + (A.size + acc (s1.reg jr).toNat (s1.reg (d + j))))
          ≤ _
        rw [r1j, r1 _ (by omega)]
        have hvj : (s.reg (d + j)).natAbs < 2 ^ Z := by simpa using hv 0 (by omega)
        have := acc_le (show d + j < 2 ^ Zi by omega) hvj
        have := acc_le (show jr < 2 ^ Zi by omega) (show ((j : ℤ)).natAbs < 2 ^ Zi by simpa using hj)
        have := Nat.size_le.2 hA
        have := acc_le (a := ((j : ℤ)).toNat) (show ((j : ℤ)).toNat < 2 ^ Zi by simpa using hj) hvj
        omega
      have : (m + 1) * (8 * (Zi + Z + 1)) = m * (8 * (Zi + Z + 1)) + 8 * (Zi + Z + 1) := by ring
      omega

/-! ### The schedule's last dimension -/

theorem setupP_d0 (n p b Kz Zi : ℕ) (hb : 8 ≤ b) (hZ : b + 8 < 2 ^ Zi) (s : St) (h0 : s.reg 0 = n)
    (h1 : s.reg 1 = p) : ((setupP b Kz).run s).val.reg (b + 3) = (Prm.d₀ n : ℤ) := by
  have hb' : ∀ j, j ≤ b + 7 → j < 2 ^ Zi := fun j hj => by omega
  set s1 := s.setReg b (n : ℤ) with hs1
  set s2 := s1.setReg (b + 1) (p : ℤ) with hs2
  have e1 : ((Prog.ins (.mov (.reg b) (.reg 0))).run s).val = s1 := by rw [(run_movRR b 0 s).1, h0]
  have e2 : ((Prog.ins (.mov (.reg (b + 1)) (.reg 1))).run s1).val = s2 := by
    rw [(run_movRR (b + 1) 1 s1).1, hs1, reg_set, ite_eq_right (by omega), h1]
  have s2_0 : s2.reg 0 = n := by
    rw [hs2, reg_set, ite_eq_right (by omega), hs1, reg_set, ite_eq_right (by omega), h0]
  obtain ⟨_, k2, _, _, _, _, _⟩ := schedP_spec n (b + 3) (b + 2) (b + 4) (b + 5) (b + 6) Zi
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (hb' _ (by omega)) (hb' _ (by omega)) (hb' _ (by omega)) (hb' _ (by omega))
    (hb' _ (by omega)) s2 s2_0
  set s3 := ((schedP (b + 3) (b + 2) (b + 4) (b + 5) (b + 6)).run s2).val with hs3
  have hval : ((setupP b Kz).run s).val.reg (b + 3) = s3.reg (b + 3) := by
    simp only [setupP, run_seq_val, e1, e2, ← hs3]
    simp only [run_op_val, reg_set]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [hval, k2]

/-- **`sB n = 2^n - d₀ n`**: the schedule removes `⌊d/128⌋` in each of its `J n` rounds. -/
theorem sB_eq (n : ℕ) : WRowT.sB n = 2 ^ n - Prm.d₀ n := by
  have hstep : ∀ u, u < Prm.J n → itS n u / 128 + itS n (u + 1) = itS n u := fun u hu => by
    have h := (ge256_iff n u).2 hu
    show itS n u / 128 + scheduleNext^[u + 1] (2 ^ n) = _
    rw [Function.iterate_succ_apply']
    show itS n u / 128 + scheduleNext (itS n u) = _
    unfold scheduleNext; rw [ite_eq_left h]
    have := Nat.div_le_self (itS n u) 128
    omega
  have htel : ∀ k, k ≤ Prm.J n → (∑ u ∈ Finset.range k, itS n u / 128) + itS n k = 2 ^ n := by
    intro k
    induction k with
    | zero => intro _; simp [itS]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ]
      have := hstep k (by omega)
      have := ih (by omega)
      omega
  have hd0 : itS n (Prm.J n) = Prm.d₀ n := by
    show scheduleNext^[Prm.J n] (2 ^ n) = scheduleNext^[Prm.J n - 0] (2 ^ n); rw [Nat.sub_zero]
  have hrefl : WRowT.sB n = ∑ u ∈ Finset.range (Prm.J n), itS n u / 128 := by
    unfold WRowT.sB
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    show Prm.dim n (Prm.J n - 1 - i + 1) / 128 = _
    unfold Prm.dim
    rw [show Prm.J n - (Prm.J n - 1 - i + 1) = i by omega]
  have := htel (Prm.J n) le_rfl
  rw [hrefl, ← hd0]; omega

/-! ### A list of numbers -/

/--  The program: setup, the list by the evaluator into registers `b + 16, …`, then the writes. -/
def numP (Kz : ℕ) (es : List AE) (A b : ℕ) : Prog :=
  .seq (setupP b Kz) (.seq (W1ga.evPL b 4 (b + 7) (b + 60) (b + 16) es) (wrR A (b + 8) (b + 16) es.length 0))

/-- The time of a list of numbers. -/
theorem numTab_arith {Kz opsL m Q Zi Z c1 c2 c3 B : ℕ} (hQ1 : 1 ≤ Q) (hm : m ≤ 40)
    (hZ : Z + 2 ≤ (Kz + 4) * Q) (hB : Q ^ 3 ≤ B)
    (h1 : c1 ≤ 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12))
    (h2 : c2 ≤ 8 * (opsL + m) * AE.opC Z * cB (Zi + 12))
    (h3 : c3 ≤ m * (8 * (Zi + 12 + Z + 1))) :
    c1 + (c2 + c3) ≤ 10 ^ 12 * ((Kz + 4) ^ 3 * (opsL + 41)) * B * cB Zi := by
  obtain ⟨hZc, h4c⟩ := le_cB Zi
  have k12 : cB (Zi + 12) ≤ 625 * cB Zi := cB_12 Zi
  have kA := opC_le (Z := Z) (Kz := Kz) (Q := Q) hZ
  set W := (Kz + 4) * Q with hW
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hW3 : (Kz + 4) ^ 3 * Q ^ 3 = W ^ 3 := by rw [hW]; ring
  have hKQ2 : (Kz + 4) ^ 2 * Q ^ 3 ≤ W ^ 3 := by
    rw [← hW3]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hWW3 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  generalize hX : cB Zi = X at *
  have hX1 : 1 ≤ X := by omega
  have g1 : 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 625000000 * (W ^ 3 * X) := by
    calc 1000000 * (Kz + 4) ^ 2 * Q ^ 3 * cB (Zi + 12) ≤ 1000000 * ((Kz + 4) ^ 2 * Q ^ 3) * (625 * X) := by
          rw [← Nat.mul_assoc 1000000]; exact Nat.mul_le_mul_left _ k12
      _ ≤ 1000000 * W ^ 3 * (625 * X) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hKQ2)
      _ = 625000000 * (W ^ 3 * X) := by ring
  have g2 : 8 * (opsL + m) * AE.opC Z * cB (Zi + 12) ≤ 320000 * (opsL + 41) * (W ^ 3 * X) := by
    calc 8 * (opsL + m) * AE.opC Z * cB (Zi + 12) ≤ 8 * (opsL + 41) * (64 * W ^ 3) * (625 * X) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) ?_) k12
          rw [← hW3]; exact kA
      _ = 320000 * (opsL + 41) * (W ^ 3 * X) := by ring
  have g3 : m * (8 * (Zi + 12 + Z + 1)) ≤ 6000 * (W ^ 3 * X) := by
    have a : Zi + 12 + Z + 1 ≤ 15 * (W * X) := by
      have : X ≤ W * X := Nat.le_mul_of_pos_left _ (by omega)
      have : W ≤ W * X := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have b : W * X ≤ W ^ 3 * X := Nat.mul_le_mul_right _ hWW3
    calc m * (8 * (Zi + 12 + Z + 1)) ≤ 40 * (8 * (15 * (W * X))) := Nat.mul_le_mul hm (by omega)
      _ ≤ 6000 * (W ^ 3 * X) := by omega
  have hfin : 10 ^ 12 * ((Kz + 4) ^ 3 * (opsL + 41)) * B * X ≥ 10 ^ 12 * (opsL + 41) * (W ^ 3 * X) := by
    rw [← hW3]
    have := Nat.mul_le_mul_left ((Kz + 4) ^ 3) hB
    calc 10 ^ 12 * (opsL + 41) * ((Kz + 4) ^ 3 * Q ^ 3 * X) =
          10 ^ 12 * (opsL + 41) * ((Kz + 4) ^ 3 * Q ^ 3) * X := by ring
      _ ≤ 10 ^ 12 * (opsL + 41) * ((Kz + 4) ^ 3 * B) * X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = _ := by ring
  have e10 : (10 : ℕ) ^ 12 = 1000000000000 := by norm_num
  rw [e10] at hfin ⊢
  have e3 : 625000000 * (W ^ 3 * X) + 6000 * (W ^ 3 * X) ≤ 625006000 * (opsL + 41) * (W ^ 3 * X) := by
    calc 625000000 * (W ^ 3 * X) + 6000 * (W ^ 3 * X) = 625006000 * 1 * (W ^ 3 * X) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have e4 : 320000 * (opsL + 41) * (W ^ 3 * X) + 625006000 * (opsL + 41) * (W ^ 3 * X) ≤
      1000000000000 * (opsL + 41) * (W ^ 3 * X) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  omega

/-- **A list of package expressions over `[n, p, J n, d₀ n]` has a writer of its values.** -/
theorem numTab (es : List AE) (vals : ℕ → ℕ → List ℕ) (Kz : ℕ) (hm : es.length ≤ 40)
    (hv : ∀ n p, es.map (AE.eval [n, p, Prm.J n, Prm.d₀ n]) = vals n p)
    (hL : ∀ n p, ∀ e ∈ es, e.Lt [n, p, Prm.J n, Prm.d₀ n] (Kz * (n + p + 1) + 2))
    (hscr : W1ga.scrL es ≤ 4000) :
    TabW (fun n p i => (((vals n p).getD i 0 : ℕ) : ℤ)) := by
  refine ⟨fun A b _ => numP Kz es A b, 10 ^ 12 * ((Kz + 4) ^ 3 * (AE.opsL es + 41)),
    fun A b a Zi hb hA hZ n p s hs => ?_⟩
  obtain ⟨h0, h1, hA0⟩ := hs
  set Q := n + p + 1 with hQ
  set Z := Kz * Q + 2 with hZdef
  have hbig : 4096 * 2 ^ Zi = 2 ^ (Zi + 12) := by rw [pow_add]; ring
  have hb12 : ∀ j, j ≤ b + 5000 → j < 2 ^ (Zi + 12) := fun j hj => by omega
  obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ := setupP_spec n p b Kz (Zi + 12) hb (hb12 _ (by omega)) s h0 h1
  have u9 := setupP_d0 n p b Kz (Zi + 12) hb (hb12 _ (by omega)) s h0 h1
  set s1 := ((setupP b Kz).run s).val with hs1
  have hAt1 : W1ga.AtomsAt s1 b [n, p, Prm.J n, Prm.d₀ n] (b + 7) Z := by
    refine ⟨fun i hi => ?_, by rw [u4]⟩
    simp only [List.length_cons, List.length_nil] at hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa using u1
    · simpa using u2
    · simpa using u3
    · simpa using u9
  obtain ⟨⟨v1, v2, v3, v4⟩, vc⟩ := W1ga.evPL_spec b 4 (b + 7) (b + 60) [n, p, Prm.J n, Prm.d₀ n] Z (Zi + 12) rfl (by omega) (by omega)
    (by omega) es (b + 16) (by omega) (Or.inr (by omega)) (Or.inl (by omega)) (hL n p) (hb12 _ (by omega)) s1 hAt1
  set s2 := ((W1ga.evPL b 4 (b + 7) (b + 60) (b + 16) es).run s1).val with hs2
  have hvl : (vals n p).length = es.length := by rw [← hv n p, List.length_map]
  have hv2 : ∀ i < es.length, (s2.reg (b + 16 + 0 + i)).natAbs < 2 ^ Z := fun i hi => by
    rw [Nat.add_zero, v1 i hi, Int.natAbs_natCast]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
    exact lt_of_Lt (by omega) _ (hL n p _ (List.getElem_mem _))
  obtain ⟨w1, w2, w3, w4, w5⟩ := wrR_spec A (b + 8) (b + 16) (Zi + 12) Z
    (lt_of_lt_of_le (show A < 2 ^ Zi by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega)
    es.length 0 s2 (hb12 _ (by omega)) hv2
  have hrun : ((numP Kz es A b).run s).val = ((wrR A (b + 8) (b + 16) es.length 0).run s2).val := by
    simp only [numP, run_seq_val, ← hs1, ← hs2]
  refine ⟨⟨fun i => ?_, fun j hj => ?_, fun B _ hB => ?_, ?_⟩, ?_⟩
  · rw [hrun, w1 i]
    by_cases hi : i < es.length
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, v1 i hi]
      show _ = (((vals n p).getD i 0 : ℕ) : ℤ)
      rw [← hv n p]
    · rw [ite_eq_right (by omega), v3, u6, hA0 i]
      show _ = (((vals n p).getD i 0 : ℕ) : ℤ)
      rw [List.getD_eq_default _ _ (by omega)]; rfl
  · rw [hrun, w3 j (by omega), v2 j (Or.inl (by omega)) (Or.inl (by omega)), u5 j (Or.inl hj)]
  · rw [hrun, w2 B hB, v3, u6]
  · rw [hrun, w4, v4, u7]
  · simp only [numP, run_seq_cost, ← hs1, ← hs2]
    have hZ2 : Z + 2 ≤ (Kz + 4) * Q := by rw [hZdef, add_mul]; omega
    exact numTab_arith (by omega) hm hZ2 (Q3_le_BdG n p) u8 vc w5

end W1gd

end IBC

end LinearQuerySynthesis

