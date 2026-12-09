import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.A1Skel

set_option autoImplicit false

/-!
Before each stage A1 writes the input rows `inWords W i` (`i < n_in`) into the word store (array `1`)
and clears the variable map (array `2`, by differences). Both are one loop `fillP A c d x`: with the
counter in register `c` and the bound in register `d`, cell `i < L` of array `A` gets the value `x` at
counter `i`.

* **`fillP_spec`**: the cells `< L` hold `f i`, every other cell, array, register (but `c`) and the tape are
  kept; cost at most `2 cB Z + L · 6 cB Z` when the indices, `L`, `A`, `c`, `d` and the values are below
  `2^Z`;
* `fillId_rows`: the identity on `[0, n_in W)` of array `1` is `Rows s W n_in (inWords W)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- **The fill loop**: `A[i] := x` for `i < reg d`, counter in register `c`. -/
def fillP (A c d : ℕ) (x : Arg) : Prog :=
  .seq (.ins (.mov (.reg c) (.imm 0)))
    (.rep (.reg d) (.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))))

theorem acc_le' {a : ℕ} {x : ℤ} {Z : ℕ} (ha : a < 2 ^ Z) (hx : x.natAbs < 2 ^ Z) : acc a x ≤ 2 * Z + 1 := by
  have := acc_le ha hx; omega

theorem cB_ge (Z : ℕ) : 4 * (2 * Z + 1) ≤ cB Z := by
  unfold cB
  have := Nat.le_self_pow (n := 2) (by norm_num) (2 * Z + 1)
  omega

/-- **The fill loop is correct and its cost is linear in the length.** -/
theorem fillP_spec {A c d Z L : ℕ} {x : Arg} {f : ℕ → ℤ} (hcd : c ≠ d) (hZ : 1 ≤ Z)
    (hA : A < 2 ^ Z) (hc : c < 2 ^ Z) (hd : d < 2 ^ Z) (hL : L + 1 < 2 ^ Z)
    (hx : ∀ (s : St) (i : ℕ), s.reg c = i → x.val s = f i)
    (hxc : ∀ (s : St) (i : ℕ), s.reg c = i → i < L → x.cost s ≤ 2 * Z + 1)
    (hf : ∀ i < L, (f i).natAbs < 2 ^ Z) :
    Triple (fun s => s.reg d = L) (fillP A c d x)
      (fun s s' => (∀ i < L, s'.arr A i = f i) ∧ (∀ i, L ≤ i → s'.arr A i = s.arr A i) ∧
        (∀ B, B ≠ A → s'.arr B = s.arr B) ∧ (∀ j, j ≠ c → s'.reg j = s.reg j) ∧ s'.out = s.out)
      (2 * cB Z + L * (6 * cB Z)) := by
  intro s hs
  have hB1 := cB_ge Z
  have h1 : (1 : ℕ) < 2 ^ Z := Nat.one_lt_two_pow (by omega)
  set s₀ := ((Prog.ins (.mov (.reg c) (.imm 0))).run s).val with hs₀
  have e₀ : s₀ = s.setReg c 0 := rfl
  have hc₀ : ((Prog.ins (.mov (.reg c) (.imm 0))).run s).cost = 1 + acc c 0 := by
    show (0 : ℤ).natAbs.size + 1 + acc c 0 = 1 + acc c 0
    rw [Int.natAbs_zero, Nat.size_zero, Nat.zero_add]
  have hd₀ : s₀.reg d = L := by
    rw [e₀]; simp only [St.setReg, Function.update_of_ne hcd.symm, hs]
  -- the invariant, `m` iterations left
  let I : ℕ → St → Prop := fun m t => m ≤ L ∧ t.reg c = ((L - m : ℕ) : ℤ) ∧
    (∀ i < L - m, t.arr A i = f i) ∧ (∀ i, L - m ≤ i → t.arr A i = s.arr A i) ∧
    (∀ B, B ≠ A → t.arr B = s.arr B) ∧ (∀ j, j ≠ c → t.reg j = s.reg j) ∧ t.out = s.out
  have hI0 : I L s₀ := by
    refine ⟨le_rfl, ?_, fun i hi => by omega, fun i _ => ?_, fun B _ => ?_, fun j hj => ?_, ?_⟩
    · rw [e₀]; simp [St.setReg]
    · rw [e₀]; rfl
    · rw [e₀]; rfl
    · rw [e₀]; simp only [St.setReg, Function.update_of_ne hj]
    · rw [e₀]; rfl
  have hstep : ∀ m t, I (m + 1) t →
      I m ((Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run t).val ∧
      ((Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run t).cost ≤
        5 * cB Z := by
    intro m t ⟨hm, hrc, ha, hb, hB, hr, ho⟩
    set i := L - (m + 1) with hi
    have hiL : i < L := by omega
    have hxv := hx t i hrc
    have hxcost := hxc t i hrc hiL
    have hti : (t.reg c).toNat = i := by rw [hrc]; simp
    set t₁ := t.setArr A i (f i) with ht₁
    have hrun1 : (Prog.ins (.mov (.idx A c) x)).run t = ⟨t₁, x.cost t + (acc c (t.reg c) + (A.size + acc i (f i)))⟩ := by
      simp only [Prog.run, Ins.run, Dst.put, Dst.cost, hxv, hti, ht₁]
    have hr1 : t₁.reg c = (i : ℤ) := by rw [ht₁]; exact hrc
    have hrun2 : (Prog.ins (.op .add (.reg c) (.reg c) (.imm 1))).run t₁ =
        ⟨t₁.setReg c ((i : ℤ) + 1), acc c i + ((1 : ℤ).natAbs.size + 1) + cI i 1 + acc c ((i : ℤ) + 1)⟩ := by
      simp only [Prog.run, Ins.run, Dst.put, Dst.cost, Arg.val, Arg.cost, Op.app, hr1]
    have e1 : ((Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run t) =
        ⟨t₁.setReg c ((i : ℤ) + 1), (x.cost t + (acc c (t.reg c) + (A.size + acc i (f i)))) +
          (acc c i + ((1 : ℤ).natAbs.size + 1) + cI i 1 + acc c ((i : ℤ) + 1))⟩ := by
      show (⟨_, _⟩ : Cnt St) = _
      rw [hrun1]
      simp only
      rw [hrun2]
    rw [e1]
    refine ⟨⟨by omega, ?_, fun i' hi' => ?_, fun i' hi' => ?_, fun B hB' => ?_, fun j hj => ?_, ?_⟩, ?_⟩
    · simp only [St.setReg, Function.update_self]; omega
    · simp only [St.setReg, ht₁, St.setArr, Function.update_self]
      rcases Nat.lt_or_ge i' i with h | h
      · rw [Function.update_of_ne (by omega)]; exact ha i' h
      · obtain rfl : i' = i := by omega
        rw [Function.update_self]
    · simp only [St.setReg, ht₁, St.setArr, Function.update_self]
      rw [Function.update_of_ne (by omega)]; exact hb i' (by omega)
    · simp only [St.setReg, ht₁, St.setArr, Function.update_of_ne hB']; exact hB B hB'
    · simp only [St.setReg, ht₁, St.setArr, Function.update_of_ne hj]; exact hr j hj
    · simp only [St.setReg, ht₁, St.setArr]; exact ho
    · have a1 : acc c (t.reg c) ≤ 2 * Z + 1 := acc_le' hc (by rw [hrc]; simp; omega)
      have a2 : acc i (f i) ≤ 2 * Z + 1 := acc_le' (by omega) (hf i hiL)
      have a3 : acc c (i : ℤ) ≤ 2 * Z + 1 := acc_le' hc (by simp; omega)
      have a4 : acc c ((i : ℤ) + 1) ≤ 2 * Z + 1 := acc_le' hc (by omega)
      have a5 : A.size ≤ Z := Nat.size_le.2 hA
      have a6 : cI (i : ℤ) 1 ≤ cB Z := by
        unfold cI; exact cN_le_cB (by simp; omega) (by simp; omega)
      have a7 : ((1 : ℤ).natAbs.size + 1) = 2 := by decide
      dsimp only
      omega
  obtain ⟨⟨_, hc', hfa, hfb, hfB, hfr, hfo⟩, hcost⟩ := iter_rule _ (cN L 1) (5 * cB Z) I hstep L s₀ hI0
  have hk : (Arg.reg d).val s₀ = (L : ℤ) := hd₀
  have hval : ((fillP A c d x).run s).val =
      (iter (Prog.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))).run
        (cN L 1) L s₀).val := by
    show ((Prog.rep (.reg d) _).run s₀).val = _
    rw [run_rep_val, hk, Int.toNat_natCast]
  rw [hval]
  refine ⟨⟨fun i hi => hfa i (by omega), fun i hi => hfb i (by omega), hfB, hfr, hfo⟩, ?_⟩
  · have hrep := run_rep_cost (.reg d) (.seq (.ins (.mov (.idx A c) x)) (.ins (.op .add (.reg c) (.reg c) (.imm 1)))) s₀
    rw [hk] at hrep
    simp only [Int.toNat_natCast] at hrep hcost
    have hN : cN L 1 ≤ cB Z := cN_le_cB (by omega) h1
    have hkc : (Arg.reg d).cost s₀ ≤ 2 * Z + 1 := by
      show acc d (s₀.reg d) ≤ _; rw [hd₀]; exact acc_le' hd (by simp; omega)
    have hc0 : acc c 0 ≤ 2 * Z + 1 := acc_le' hc (by simp)
    have hm : L * (cN L 1 + 5 * cB Z) ≤ L * (6 * cB Z) := Nat.mul_le_mul_left _ (by omega)
    show ((Prog.ins _).run s).cost + ((Prog.rep _ _).run s₀).cost ≤ _
    rw [hc₀, hrep]
    omega

/-- **The identity fill of array `1` is the table of input rows.** -/
theorem fillId_rows {s : St} {W nIn : ℕ} (h : ∀ i < nIn * W, s.arr 1 i = (i : ℤ)) :
    Rows s W nIn (inWords W) := by
  intro i hi
  refine ⟨by simp [inWords], fun j hj => ?_⟩
  simp only [inWords, List.length_range'] at hj
  have hlt : i * W + j < nIn * W := by
    have : (i + 1) * W ≤ nIn * W := Nat.mul_le_mul_right W hi
    rw [Nat.add_mul, one_mul] at this; omega
  rw [h _ hlt]
  congr 1
  rw [inWords, List.getD_eq_getElem (List.range' (i * W) W) 0 (by rw [List.length_range']; exact hj),
    List.getElem_range']
  omega

end W1k

end IBC

end LinearQuerySynthesis

