import LinearQuerySynthesis.Consistency.Generation.Camp.W1gd.TabsC

set_option autoImplicit false

/-!
`clrP A₁ A₂ jr cnt`: `jr:= 0`, then as many times as register `cnt` says, `A₁[jr]:= 0; A₂[jr]:= 0;
jr:= jr + 1`. **`clrP_spec`**: the first `m` cells of `A₁` and `A₂` become zero, every other cell, every
other array, every register other than `jr` and the tape are kept; time
`(3 Zw + 4) + m (3 cB Zw + 12 Zw + 10)` when `A₁, A₂, jr, cnt, m < 2^Zw`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1gd

open Exec Gen W1jB

/-- One round: clear `A₁[jr]`, `A₂[jr]`, increment `jr`. -/
def clrS (A₁ A₂ jr : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A₁ jr) (.imm 0)))
    (.seq (.ins (.mov (.idx A₂ jr) (.imm 0))) (.ins (.op .add (.reg jr) (.reg jr) (.imm 1))))

/-- **The clearing loop.** -/
def clrP (A₁ A₂ jr cnt : ℕ) : Prog := .seq (.ins (.mov (.reg jr) (.imm 0))) (.rep (.reg cnt) (clrS A₁ A₂ jr))

theorem clrS_run (A₁ A₂ jr k : ℕ) (s : St) (hk : s.reg jr = (k : ℤ)) :
    ((clrS A₁ A₂ jr).run s).val = ((s.setArr A₁ k 0).setArr A₂ k 0).setReg jr ((k : ℤ) + 1) := by
  have h1 : (s.reg jr).toNat = k := by rw [hk]; simp
  show ((s.setArr A₁ (s.reg jr).toNat 0).setArr A₂ ((s.setArr A₁ (s.reg jr).toNat 0).reg jr).toNat 0).setReg jr
    (((s.setArr A₁ (s.reg jr).toNat 0).setArr A₂ ((s.setArr A₁ (s.reg jr).toNat 0).reg jr).toNat 0).reg jr + 1) = _
  have h2 : (s.setArr A₁ (s.reg jr).toNat 0).reg jr = s.reg jr := rfl
  have h3 : ((s.setArr A₁ (s.reg jr).toNat 0).setArr A₂ ((s.setArr A₁ (s.reg jr).toNat 0).reg jr).toNat 0).reg jr =
      s.reg jr := rfl
  rw [h3, h2, h1, hk]

theorem clrS_cost (A₁ A₂ jr k Zw : ℕ) (s : St) (hk : s.reg jr = (k : ℤ)) (hA₁ : A₁ < 2 ^ Zw)
    (hA₂ : A₂ < 2 ^ Zw) (hjr : jr < 2 ^ Zw) (hkZ : k + 1 < 2 ^ Zw) :
    ((clrS A₁ A₂ jr).run s).cost ≤ 2 * cB Zw + 12 * Zw + 10 := by
  have h1 : (s.reg jr).toNat = k := by rw [hk]; simp
  have hkz : ((k : ℤ)).natAbs < 2 ^ Zw := by simpa using (show k < 2 ^ Zw by omega)
  have a1 := acc_le hjr hkz
  have a2 := acc_le (x := (0 : ℤ)) (show k < 2 ^ Zw by omega) (show (0 : ℤ).natAbs < 2 ^ 0 by simp)
  have a3 := acc_le hjr (show ((k : ℤ) + 1).natAbs < 2 ^ Zw by
    rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; exact hkZ)
  have s1 := Nat.size_le.2 hA₁
  have s2 := Nat.size_le.2 hA₂
  have c1 : cI (k : ℤ) 1 ≤ cB Zw := cI_le_cB hkz (by simpa using (Nat.one_lt_two_pow_iff.2 (by
    intro h; subst h; simp at hkZ)))
  have e0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  have e1 : (1 : ℤ).natAbs.size + 1 = 2 := by decide
  have hkn : ((k : ℤ)).toNat = k := by simp
  set s1 := s.setArr A₁ k 0 with hs1
  have r1 : s1.reg jr = (k : ℤ) := hk
  have e1 : ((Prog.ins (.mov (.idx A₁ jr) (.imm 0))).run s).val = s1 := by
    show s.setArr A₁ (s.reg jr).toNat 0 = s1; rw [h1]
  set s2 := s1.setArr A₂ k 0 with hs2
  have r2 : s2.reg jr = (k : ℤ) := hk
  have e2 : ((Prog.ins (.mov (.idx A₂ jr) (.imm 0))).run s1).val = s2 := by
    show s1.setArr A₂ (s1.reg jr).toNat 0 = s2; rw [r1, hkn]
  have k1 : ((Prog.ins (.mov (.idx A₁ jr) (.imm 0))).run s).cost =
      ((0 : ℤ).natAbs.size + 1) + (acc jr (s.reg jr) + (A₁.size + acc (s.reg jr).toNat 0)) := rfl
  have k2 : ((Prog.ins (.mov (.idx A₂ jr) (.imm 0))).run s1).cost =
      ((0 : ℤ).natAbs.size + 1) + (acc jr (s1.reg jr) + (A₂.size + acc (s1.reg jr).toNat 0)) := rfl
  have k3 : ((Prog.ins (.op .add (.reg jr) (.reg jr) (.imm 1))).run s2).cost =
      acc jr (s2.reg jr) + ((1 : ℤ).natAbs.size + 1) + cI (s2.reg jr) 1 + acc jr (s2.reg jr + 1) := rfl
  simp only [clrS, run_seq_cost, e1, e2]
  rw [k1, k2, k3, r1, r2, hk, hkn]
  omega

theorem clrP_spec (A₁ A₂ jr cnt m Zw : ℕ) (h12 : A₁ ≠ A₂) (hcj : cnt ≠ jr) (hA₁ : A₁ < 2 ^ Zw)
    (hA₂ : A₂ < 2 ^ Zw) (hjr : jr < 2 ^ Zw) (hcnt : cnt < 2 ^ Zw) (hm : m + 1 < 2 ^ Zw)
    (s : St) (hc : s.reg cnt = (m : ℤ)) :
    (∀ i, ((clrP A₁ A₂ jr cnt).run s).val.arr A₁ i = if i < m then 0 else s.arr A₁ i) ∧
    (∀ i, ((clrP A₁ A₂ jr cnt).run s).val.arr A₂ i = if i < m then 0 else s.arr A₂ i) ∧
    (∀ B, B ≠ A₁ → B ≠ A₂ → ((clrP A₁ A₂ jr cnt).run s).val.arr B = s.arr B) ∧
    (∀ r, r ≠ jr → ((clrP A₁ A₂ jr cnt).run s).val.reg r = s.reg r) ∧
    ((clrP A₁ A₂ jr cnt).run s).val.out = s.out ∧
    ((clrP A₁ A₂ jr cnt).run s).cost ≤ (3 * Zw + 4) + m * (3 * cB Zw + 12 * Zw + 10) := by
  set s0 := s.setReg jr 0 with hs0
  let I : ℕ → St → Prop := fun l t => l ≤ m ∧ t.reg jr = ((m - l : ℕ) : ℤ) ∧
    (∀ i, t.arr A₁ i = if i < m - l then 0 else s.arr A₁ i) ∧
    (∀ i, t.arr A₂ i = if i < m - l then 0 else s.arr A₂ i) ∧
    (∀ B, B ≠ A₁ → B ≠ A₂ → t.arr B = s.arr B) ∧ (∀ r, r ≠ jr → t.reg r = s.reg r) ∧ t.out = s.out
  have hstep : ∀ l t, I (l + 1) t → I l ((clrS A₁ A₂ jr).run t).val ∧
      ((clrS A₁ A₂ jr).run t).cost ≤ 2 * cB Zw + 12 * Zw + 10 := by
    intro l t ⟨hl, hj, ha1, ha2, hb, hr, ho⟩
    set k := m - (l + 1) with hkdef
    rw [clrS_run A₁ A₂ jr k t hj]
    refine ⟨⟨by omega, ?_, fun i => ?_, fun i => ?_, fun B h1 h2 => ?_, fun r hr' => ?_, ho⟩,
      clrS_cost A₁ A₂ jr k Zw t hj hA₁ hA₂ hjr (by omega)⟩
    · show Function.update _ jr _ jr = _
      rw [Function.update_self]; omega
    · show (Function.update (Function.update t.arr A₁ (Function.update (t.arr A₁) k 0)) A₂ _) A₁ i = _
      rw [Function.update_of_ne h12, Function.update_self]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, ite_eq_left (by omega)]
      · rw [Function.update_of_ne hik, ha1 i]
        by_cases h : i < m - (l + 1)
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    · show (Function.update (Function.update t.arr A₁ (Function.update (t.arr A₁) k 0)) A₂
        (Function.update ((Function.update t.arr A₁ (Function.update (t.arr A₁) k 0)) A₂) k 0)) A₂ i = _
      rw [Function.update_self]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self, ite_eq_left (by omega)]
      · rw [Function.update_of_ne hik, Function.update_of_ne (Ne.symm h12), ha2 i]
        by_cases h : i < m - (l + 1)
        · rw [ite_eq_left h, ite_eq_left (by omega)]
        · rw [ite_eq_right h, ite_eq_right (by omega)]
    · show (Function.update (Function.update t.arr A₁ _) A₂ _) B = _
      rw [Function.update_of_ne h2, Function.update_of_ne h1]; exact hb B h1 h2
    · show Function.update _ jr _ r = _
      rw [Function.update_of_ne hr']; exact hr r hr'
  have hI : I m s0 := by
    refine ⟨le_rfl, ?_, fun i => ?_, fun i => ?_, fun _ _ _ => rfl, fun r hr => ?_, rfl⟩
    · rw [hs0, reg_set, ite_eq_left rfl, Nat.sub_self]; rfl
    · rw [Nat.sub_self, ite_eq_right (Nat.not_lt_zero i)]; rfl
    · rw [Nat.sub_self, ite_eq_right (Nat.not_lt_zero i)]; rfl
    · rw [hs0, reg_set, ite_eq_right hr]
  have hit := iter_rule (clrS A₁ A₂ jr).run (cN m 1) (2 * cB Zw + 12 * Zw + 10) I hstep m s0 hI
  have hcv : (Arg.val s0 (.reg cnt)).toNat = m := by
    show (s0.reg cnt).toNat = m; rw [hs0, reg_set, ite_eq_right hcj, hc]; simp
  have hval : ((clrP A₁ A₂ jr cnt).run s).val = (iter (clrS A₁ A₂ jr).run (cN m 1) m s0).val := by
    show ((Prog.rep (.reg cnt) (clrS A₁ A₂ jr)).run s0).val = _
    rw [run_rep_val, hcv]
  have hcost : ((clrP A₁ A₂ jr cnt).run s).cost =
      ((0 : ℤ).natAbs.size + 1 + acc jr 0) + (acc cnt (s0.reg cnt) + 1 +
        (iter (clrS A₁ A₂ jr).run (cN m 1) m s0).cost) := by
    show ((0 : ℤ).natAbs.size + 1 + acc jr 0) + ((Prog.rep (.reg cnt) (clrS A₁ A₂ jr)).run s0).cost = _
    rw [run_rep_cost, hcv]; rfl
  obtain ⟨⟨_, _, f1, f2, f3, f4, f5⟩, fc⟩ := hit
  rw [Nat.sub_zero] at f1 f2
  refine ⟨fun i => by rw [hval, f1 i], fun i => by rw [hval, f2 i], fun B h1 h2 => by rw [hval]; exact f3 B h1 h2,
    fun r hr => by rw [hval, f4 r hr], by rw [hval]; exact f5, ?_⟩
  rw [hcost]
  have hs0c : s0.reg cnt = (m : ℤ) := by rw [hs0, reg_set, ite_eq_right hcj, hc]
  rw [hs0c]
  have a1 : acc jr (0 : ℤ) ≤ Zw + 0 + 1 := acc_le (x := 0) (Z := 0) hjr (by norm_num)
  have a2 : acc cnt (m : ℤ) ≤ Zw + Zw + 1 := acc_le hcnt (by simpa using (show m < 2 ^ Zw by omega))
  have a3 : cN m 1 ≤ cB Zw := cN_le_cB (by omega) (Nat.one_lt_two_pow_iff.2 (by intro h; subst h; simp at hm))
  have e0 : (0 : ℤ).natAbs.size + 1 = 1 := by decide
  have a4 : m * (cN m 1 + (2 * cB Zw + 12 * Zw + 10)) ≤ m * (3 * cB Zw + 12 * Zw + 10) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end W1gd

end IBC

end LinearQuerySynthesis

