import LinearQuerySynthesis.Consistency.Generation.W1vB.Prelim

set_option autoImplicit false

/-!
* `fillTabP`, **`fillTabP_spec`**: array `0` on `[0, n_in W)` gets `tab1 W n_in` (counter `46`, scratch `47`);
* Downstream in `W1vB/Init2.lean`: `pow2P`, `pow2P_spec`, `initP_spec`, and `constP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1v

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin
open W1k

/-! ### The table of the first stage -/

/-- The body: `47 := c mod W`; `A[c] := (47 ≠ 0 ? n_in : c / W)`; `c := c + 1`. -/
def fillTabBody : Prog :=
  .seq (.ins (.op .mod (.reg 47) (.reg 46) (.reg 18)))
    (.seq (.ite (.reg 47) (.ins (.mov (.idx 0 46) (.reg 19))) (.ins (.op .div (.idx 0 46) (.reg 46) (.reg 18))))
      (.ins (.op .add (.reg 46) (.reg 46) (.imm 1))))

/-- **The table fill**: `A[t] := tab1 W n_in t` for `t < reg 1`. -/
def fillTabP : Prog := .seq (.ins (.mov (.reg 46) (.imm 0))) (.rep (.reg 1) fillTabBody)

theorem fillTabBody_run (s : St) (i W K : ℕ) (hi : s.reg 46 = i) (hW : s.reg 18 = W) (hK : s.reg 19 = K) :
    (fillTabBody.run s).val =
      ((s.setReg 47 ((i % W : ℕ) : ℤ)).setArr 0 i ((tab1 W K i : ℕ) : ℤ)).setReg 46 ((i + 1 : ℕ) : ℤ) := by
  have e1 : ((Prog.ins (.op .mod (.reg 47) (.reg 46) (.reg 18))).run s).val = s.setReg 47 ((i % W : ℕ) : ℤ) := by
    show s.setReg 47 (s.reg 46 % s.reg 18) = _
    rw [hi, hW]; push_cast; rfl
  set s1 := s.setReg 47 ((i % W : ℕ) : ℤ) with hs1
  have r46 : s1.reg 46 = i := by rw [hs1, setReg_ne _ _ (by omega)]; exact hi
  have r47 : s1.reg 47 = ((i % W : ℕ) : ℤ) := by rw [hs1, setReg_eq]
  have r18 : s1.reg 18 = W := by rw [hs1, setReg_ne _ _ (by omega)]; exact hW
  have r19 : s1.reg 19 = K := by rw [hs1, setReg_ne _ _ (by omega)]; exact hK
  have e2 : ((Prog.ite (.reg 47) (.ins (.mov (.idx 0 46) (.reg 19)))
      (.ins (.op .div (.idx 0 46) (.reg 46) (.reg 18)))).run s1).val = s1.setArr 0 i ((tab1 W K i : ℕ) : ℤ) := by
    by_cases h : i % W = 0
    · have hv : ¬ (Arg.reg 47).val s1 ≠ 0 := by simp only [Arg.val, r47, h]; simp
      rw [run_ite_neg _ _ _ _ hv]
      show s1.setArr 0 (s1.reg 46).toNat (s1.reg 46 / s1.reg 18) = _
      rw [r46, r18]
      simp only [tab1, h, ite_true, Int.toNat_natCast]
      push_cast; rfl
    · have hv : (Arg.reg 47).val s1 ≠ 0 := by simp only [Arg.val, r47]; omega
      rw [run_ite_pos _ _ _ _ hv]
      show s1.setArr 0 (s1.reg 46).toNat (s1.reg 19) = _
      rw [r46, r19]
      simp only [tab1, h, ite_false, Int.toNat_natCast]
  set s2 := s1.setArr 0 i ((tab1 W K i : ℕ) : ℤ) with hs2
  have r46' : s2.reg 46 = i := r46
  rw [fillTabBody, run_seq_val, e1, run_seq_val, e2]
  show s2.setReg 46 (s2.reg 46 + 1) = _
  rw [r46']; push_cast; rfl

theorem fillTabBody_cost (s : St) (i W K Z : ℕ) (hi : s.reg 46 = i) (hW : s.reg 18 = W) (hK : s.reg 19 = K)
    (hiZ : i + 1 < 2 ^ Z) (hWZ : W < 2 ^ Z) (hKZ : K < 2 ^ Z) (h64 : 64 < 2 ^ Z) :
    (fillTabBody.run s).cost ≤ 10 * cB Z := by
  have hB := cB_ge Z
  have hmodZ : i % W < 2 ^ Z := lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hdivZ : i / W < 2 ^ Z := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have htab : tab1 W K i < 2 ^ Z := by unfold tab1; split_ifs <;> omega
  -- the three parts
  have c1 : ((Prog.ins (.op .mod (.reg 47) (.reg 46) (.reg 18))).run s).cost ≤ 2 * cB Z := by
    have := (tr_opR .mod 47 46 18 Z (by omega) (by omega) (by omega) s
      ⟨by rw [hi]; exact natAbs_lt (by omega), by rw [hW]; exact natAbs_lt hWZ, by
        rw [hi, hW]; show ((i : ℤ) % (W : ℤ)).natAbs < _
        rw [← Int.natCast_mod]; exact natAbs_lt hmodZ⟩).2
    exact this
  set s1 := ((Prog.ins (.op .mod (.reg 47) (.reg 46) (.reg 18))).run s).val with hs1
  have e1 : s1 = s.setReg 47 ((i % W : ℕ) : ℤ) := by
    rw [hs1]; show s.setReg 47 (s.reg 46 % s.reg 18) = _
    rw [hi, hW]; push_cast; rfl
  have r46 : s1.reg 46 = i := by rw [e1, setReg_ne _ _ (by omega)]; exact hi
  have r47 : s1.reg 47 = ((i % W : ℕ) : ℤ) := by rw [e1, setReg_eq]
  have r18 : s1.reg 18 = W := by rw [e1, setReg_ne _ _ (by omega)]; exact hW
  have r19 : s1.reg 19 = K := by rw [e1, setReg_ne _ _ (by omega)]; exact hK
  have a46 := acc_le' (a := 46) (x := (i : ℤ)) (Z := Z) (by omega) (natAbs_lt (by omega))
  have a19 := acc_le' (a := 19) (x := (K : ℤ)) (Z := Z) (by omega) (natAbs_lt hKZ)
  have a47 := acc_le' (a := 47) (x := ((i % W : ℕ) : ℤ)) (Z := Z) (by omega) (natAbs_lt hmodZ)
  have a18 := acc_le' (a := 18) (x := (W : ℤ)) (Z := Z) (by omega) (natAbs_lt hWZ)
  have aiK := acc_le' (a := i) (x := (K : ℤ)) (Z := Z) (by omega) (natAbs_lt hKZ)
  have aid := acc_le' (a := i) (x := ((i / W : ℕ) : ℤ)) (Z := Z) (by omega) (natAbs_lt hdivZ)
  have cdiv : cI (i : ℤ) (W : ℤ) ≤ cB Z := cN_le_cB (natAbs_lt (by omega)) (natAbs_lt hWZ)
  have c2 : ((Prog.ite (.reg 47) (.ins (.mov (.idx 0 46) (.reg 19)))
      (.ins (.op .div (.idx 0 46) (.reg 46) (.reg 18)))).run s1).cost ≤ 5 * cB Z := by
    by_cases h : i % W = 0
    · have hv : ¬ (Arg.reg 47).val s1 ≠ 0 := by simp only [Arg.val, r47, h]; simp
      rw [run_ite_neg _ _ _ _ hv]
      show acc 47 (s1.reg 47) + 1 + (acc 46 (s1.reg 46) + acc 18 (s1.reg 18) + cI (s1.reg 46) (s1.reg 18) +
        (acc 46 (s1.reg 46) + ((0 : ℕ).size + acc (s1.reg 46).toNat (s1.reg 46 / s1.reg 18)))) ≤ _
      rw [r46, r47, r18, Int.toNat_natCast, ← Int.natCast_div]
      simp only [Nat.size_zero]
      omega
    · have hv : (Arg.reg 47).val s1 ≠ 0 := by simp only [Arg.val, r47]; omega
      rw [run_ite_pos _ _ _ _ hv]
      show acc 47 (s1.reg 47) + 1 + (acc 19 (s1.reg 19) +
        (acc 46 (s1.reg 46) + ((0 : ℕ).size + acc (s1.reg 46).toNat (s1.reg 19)))) ≤ _
      rw [r46, r47, r19, Int.toNat_natCast]
      simp only [Nat.size_zero]
      omega
  set s2 := ((Prog.ite (.reg 47) (.ins (.mov (.idx 0 46) (.reg 19)))
      (.ins (.op .div (.idx 0 46) (.reg 46) (.reg 18)))).run s1).val with hs2
  have r46' : s2.reg 46 = i := by
    rw [hs2]
    by_cases h : (Arg.reg 47).val s1 ≠ 0
    · rw [run_ite_pos _ _ _ _ h]; exact r46
    · rw [run_ite_neg _ _ _ _ h]; exact r46
  have c3 : ((Prog.ins (.op .add (.reg 46) (.reg 46) (.imm 1))).run s2).cost ≤ 2 * cB Z := by
    have := (tr_opI .add 46 46 Z 1 (by omega) (by omega) (natAbs_lt (x := 1) (by omega)) s2
      ⟨by rw [r46']; exact natAbs_lt (by omega), by
        rw [r46']; show ((i : ℤ) + 1).natAbs < _; omega⟩).2
    exact this
  rw [fillTabBody, run_seq_cost, run_seq_cost, ← hs1, ← hs2]
  omega

/-- **The table fill is correct; its cost is linear in the length.** -/
theorem fillTabP_spec {Z L W K : ℕ} (hLZ : L + 1 < 2 ^ Z) (hWZ : W < 2 ^ Z) (hKZ : K < 2 ^ Z)
    (h64 : 64 < 2 ^ Z) :
    Triple (fun s => s.reg 1 = L ∧ s.reg 18 = W ∧ s.reg 19 = K) fillTabP
      (fun s s' => (∀ t < L, s'.arr 0 t = ((tab1 W K t : ℕ) : ℤ)) ∧ (∀ A, A ≠ 0 → s'.arr A = s.arr A) ∧
        (∀ j, j ≠ 46 → j ≠ 47 → s'.reg j = s.reg j) ∧ s'.out = s.out)
      (2 * cB Z + (acc 1 L + 1 + L * (cN L 1 + 10 * cB Z))) := by
  rintro s ⟨hL, hW, hK⟩
  set s₀ := ((Prog.ins (.mov (.reg 46) (.imm 0))).run s).val with hs₀
  have e₀ : s₀ = s.setReg 46 0 := rfl
  have c₀ := (tr_movI 46 Z 0 (by omega) (natAbs_lt (x := 0) (by omega)) s trivial).2
  let I : ℕ → St → Prop := fun m t => m ≤ L ∧ t.reg 46 = ((L - m : ℕ) : ℤ) ∧
    (∀ i < L - m, t.arr 0 i = ((tab1 W K i : ℕ) : ℤ)) ∧ (∀ A, A ≠ 0 → t.arr A = s.arr A) ∧
    (∀ j, j ≠ 46 → j ≠ 47 → t.reg j = s.reg j) ∧ t.out = s.out
  have hI0 : I L s₀ := by
    refine ⟨le_rfl, ?_, fun i hi => by omega, fun A _ => by rw [e₀]; rfl, fun j hj _ => ?_, by rw [e₀]; rfl⟩
    · rw [e₀, setReg_eq]; simp
    · rw [e₀, setReg_ne _ _ hj]
  have hstep : ∀ i t, i < L → I (i + 1) t → I i (fillTabBody.run t).val ∧ (fillTabBody.run t).cost ≤ 10 * cB Z := by
    intro i t hi ⟨hm, hrc, ha, hB, hr, ho⟩
    have hrW : t.reg 18 = W := by rw [hr 18 (by omega) (by omega)]; exact hW
    have hrK : t.reg 19 = K := by rw [hr 19 (by omega) (by omega)]; exact hK
    have hv := fillTabBody_run t (L - (i + 1)) W K hrc hrW hrK
    refine ⟨?_, fillTabBody_cost t (L - (i + 1)) W K Z hrc hrW hrK (by omega) hWZ hKZ h64⟩
    rw [hv]
    refine ⟨by omega, ?_, fun i' hi' => ?_, fun A hA => ?_, fun j h1 h2 => ?_, ho⟩
    · rw [setReg_eq]; congr 1; omega
    · simp only [setReg_arr, St.setArr]
      rw [Function.update_self]
      rcases Nat.lt_or_ge i' (L - (i + 1)) with h | h
      · rw [Function.update_of_ne (by omega)]; exact ha i' h
      · obtain rfl : i' = L - (i + 1) := by omega
        rw [Function.update_self]
    · simp only [setReg_arr, St.setArr]
      rw [Function.update_of_ne hA]; exact hB A hA
    · rw [setReg_ne _ _ h1]
      show (t.setReg 47 _).reg j = _
      rw [setReg_ne _ _ h2]; exact hr j h1 h2
  obtain ⟨⟨-, -, hfa, hfB, hfr, hfo⟩, hcost⟩ := rep_sum (x := 1) (body := fillTabBody) (I := I)
    (B := fun _ => 10 * cB Z) (m := L) hstep s₀ ⟨hI0, by rw [e₀, setReg_ne _ _ (by omega)]; exact hL⟩
  refine ⟨⟨fun t ht => hfa t (by omega), hfB, fun j h1 h2 => hfr j h1 h2, hfo⟩, ?_⟩
  rw [fillTabP, run_seq_cost, ← hs₀]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hcost
  omega

end W1v

end IBC

end LinearQuerySynthesis
