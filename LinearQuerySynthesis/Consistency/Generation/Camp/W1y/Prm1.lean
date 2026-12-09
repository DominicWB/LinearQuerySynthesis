import LinearQuerySynthesis.Consistency.Generation.Camp.W1gb.Vals
import LinearQuerySynthesis.Consistency.SubcubicCounts.TermCountM
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Irr
import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith5

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `clogP x k c`: `c:= ⌈log₂ X⌉` (`Nat.clog 2 X`) in `K ≥ clog X` rounds; `clogP_spec`.
* `schBody x t q`: one schedule step `x:= scheduleNext x`; `schBody_spec`.
* `sBP nn jj c`: `c:= sB n = ∑_{i < J} s_{i+1}` from `2^n` and `J`; `sBP_spec`.
* `siP ii jj nn c`: `c:= s_{I+1} = dim (I+1) / 128`; `siP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined

/-! ### `⌈log₂ X⌉` -/

/-- `c := Nat.clog 2 X`. -/
def clogP (x k c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.imm 1)])
    (.rep (.reg k) (Prog.block [.op .lt (.reg (c + 2)) (.reg (c + 1)) (.reg x),
      .op .add (.reg c) (.reg c) (.reg (c + 2)), .op .mul (.reg (c + 2)) (.reg (c + 1)) (.reg (c + 2)),
      .op .add (.reg (c + 1)) (.reg (c + 1)) (.reg (c + 2))]))


theorem le_ite' (a b : ℕ) : (if (a : ℤ) ≤ (b : ℤ) then (1 : ℤ) else 0) = ((if a ≤ b then 1 else 0 : ℕ) : ℤ) := by
  by_cases h : a ≤ b <;> simp [h]

theorem two_pow_clog_le {X : ℕ} : 2 ^ Nat.clog 2 X ≤ 2 * X + 1  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.SubcubicFile.TermCount.pow_clog_le, *]

theorem clog_le_self (X : ℕ) : Nat.clog 2 X ≤ X  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1gb.clog_le_self, *]

theorem clogP_spec {Z x k c X K : ℕ} (s : St) (hZ : 2 ≤ Z) (hx : x < 2 ^ Z) (hk : k < 2 ^ Z)
    (hc : c + 3 < 2 ^ Z) (hxw : x < c ∨ c + 3 ≤ x) (hkw : k < c ∨ c + 3 ≤ k) (hX : s.reg x = (X : ℤ))
    (hK : s.reg k = (K : ℤ)) (hKc : Nat.clog 2 X ≤ K) (hXZ : 2 * X + 1 < 2 ^ Z) (hKZ : K < 2 ^ Z) :
    ((clogP x k c).run s).val.reg c = (Nat.clog 2 X : ℤ) ∧ Frm c (c + 3) s ((clogP x k c).run s).val ∧
      ((clogP x k c).run s).cost ≤ (5 * K + 3) * uC Z := by
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hcl := @two_pow_clog_le X
  have E1 : Ev s (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.imm 1)])
      ((s.setReg c ((0 : ℕ) : ℤ)).setReg (c + 1) ((1 : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (movZ Z rfl (by omega) (aok_lit 0 (by simp))).seq
      ((movZ Z rfl (by omega) (aok_lit 1 (by simp; omega))).seq (Ev.skip _))
  let I : ℕ → St → Prop := fun m t => Frm c (c + 3) s t ∧
    t.reg c = ((min (K - m) (Nat.clog 2 X) : ℕ) : ℤ) ∧ t.reg (c + 1) = ((2 ^ min (K - m) (Nat.clog 2 X) : ℕ) : ℤ)
  let body : Prog := Prog.block [.op .lt (.reg (c + 2)) (.reg (c + 1)) (.reg x),
      .op .add (.reg c) (.reg c) (.reg (c + 2)), .op .mul (.reg (c + 2)) (.reg (c + 1)) (.reg (c + 2)),
      .op .add (.reg (c + 1)) (.reg (c + 1)) (.reg (c + 2))]
  have hst : ∀ m t, m < K → I (m + 1) t → I m (body.run t).val ∧ (body.run t).cost ≤ 4 * uC Z := by
    intro m t hm ⟨hfr, h0, h1⟩
    obtain ⟨e, he⟩ : ∃ e, e = min (K - (m + 1)) (Nat.clog 2 X) := ⟨_, rfl⟩
    rw [← he] at h0 h1
    have hpe : 2 ^ e ≤ 2 ^ Nat.clog 2 X := two_pow_le (by omega)
    obtain ⟨tt, htt⟩ : ∃ tt, tt = if 2 ^ e < X then 1 else 0 := ⟨_, rfl⟩
    have htt1 : tt ≤ 1 := by rw [htt]; split_ifs <;> omega
    have tx : t.reg x = X := by rw [hfr.1 x (by omega)]; exact hX
    have hnext : min (K - m) (Nat.clog 2 X) = e + tt := by
      rw [htt, he]
      by_cases hlt : 2 ^ min (K - (m + 1)) (Nat.clog 2 X) < X
      · rw [ite_eq_left hlt]
        have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).2 hlt
        omega
      · rw [ite_eq_right hlt]
        have : ¬ min (K - (m + 1)) (Nat.clog 2 X) < Nat.clog 2 X := fun h =>
          hlt ((Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).1 h)
        omega
    have hpt : 2 ^ e * tt ≤ 2 ^ e := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htt1 with h | h
      · rw [h, Nat.mul_zero]; exact Nat.zero_le _
      · rw [h, Nat.mul_one]
    have hpow : 2 ^ (e + tt) = 2 ^ e + 2 ^ e * tt := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htt1 with h | h
      · rw [h]; simp
      · rw [h, pow_succ]; ring
    have hv1 : 2 ^ e < 2 ^ Z := by omega
    have hvX : X < 2 ^ Z := by omega
    have hv5 : 2 ^ e + 2 ^ e * tt < 2 ^ Z := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htt1 with h | h
      · rw [h, Nat.mul_zero]; omega
      · have hlt : 2 ^ e < X := by
          by_contra hc; rw [htt, ite_eq_right hc] at h; exact absurd h (by norm_num)
        rw [h, Nat.mul_one]; omega
    have hv3 : e + tt < 2 ^ Z := by
      have := lt_two_pow_self' e
      omega
    have e1 : Ev t body ((((t.setReg (c + 2) (tt : ℤ)).setReg c ((e + tt : ℕ) : ℤ)).setReg (c + 2)
        ((2 ^ e * tt : ℕ) : ℤ)).setReg (c + 1) ((2 ^ e + 2 ^ e * tt : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
      (opZ Z (x := (tt : ℤ)) (by regs; simp only [h1, tx]; rw [htt]; exact _root_.LinearQuerySynthesis.IBC.W1y.lt_ite _ _) (by omega)
        (aok_reg (by omega) h1 hv1) (aok_reg hx tx hvX) (natAbs_cast_lt (by omega))).seq
      ((opZ Z (x := ((e + tt : ℕ) : ℤ)) (by regs; rw [h0]; push_cast; ring) (by omega)
        (aok_reg (by omega) (by regs; exact h0) (by omega)) (aok_reg (X := tt) (by omega) (by regs) (by omega))
        (natAbs_cast_lt hv3)).seq
      ((opZ Z (x := ((2 ^ e * tt : ℕ) : ℤ)) (by regs; rw [h1]; push_cast; ring) (by omega)
        (aok_reg (by omega) (by regs; exact h1) hv1) (aok_reg (X := tt) (by omega) (by regs) (by omega))
        (natAbs_cast_lt (by omega))).seq
      ((opZ Z (x := ((2 ^ e + 2 ^ e * tt : ℕ) : ℤ)) (by regs; rw [h1]; push_cast; ring) (by omega)
        (aok_reg (by omega) (by regs; exact h1) hv1) (aok_reg (X := 2 ^ e * tt) (by omega) (by regs) (by omega))
        (natAbs_cast_lt hv5)).seq (Ev.skip _))))
    rw [e1.1]
    refine ⟨⟨(((hfr.set' (by omega) (by omega)).set' (le_refl c) (by omega)).set' (by omega) (by omega)).set'
      (by omega) (by omega), by rw [hnext]; regs, ?_⟩, e1.2.trans (by omega)⟩
    rw [hnext, hpow]; regs
  have hI : I K ((s.setReg c ((0 : ℕ) : ℤ)).setReg (c + 1) ((1 : ℕ) : ℤ)) :=
    ⟨(Frm.set (le_refl c) (by omega)).set' (by omega) (by omega), by rw [Nat.sub_self]; regs; simp,
      by rw [Nat.sub_self]; regs; simp⟩
  obtain ⟨⟨hfr, h0, -⟩, hcost⟩ := rep_spec (k := k) I _ (by omega) hk (by regs; exact hK) hKZ hst hI
  rw [Nat.sub_zero, Nat.min_eq_right hKc] at h0
  have E : Ev s (clogP x k c) _ _ := E1.seq (Ev.of hcost)
  rw [E.1]
  exact ⟨h0, hfr, E.2.trans (le_of_eq (by ring))⟩

/-! ### The schedule step -/

/-- `x := scheduleNext x` (scratch `t`, `q`). -/
def schBody (x t q : ℕ) : Prog :=
  Prog.block [.op .le (.reg t) (.imm 256) (.reg x), .op .div (.reg q) (.reg x) (.imm 128),
    .op .mul (.reg q) (.reg q) (.reg t), .op .sub (.reg x) (.reg x) (.reg q)]

theorem sched_eq (X : ℕ) : scheduleNext X = X - X / 128 * (if 256 ≤ X then 1 else 0) := by
  unfold scheduleNext; split_ifs <;> omega

theorem schBody_spec {Z x t q X : ℕ} (s : St) (hZ : 9 ≤ Z) (hx : x < 2 ^ Z) (ht : t < 2 ^ Z) (hq : q < 2 ^ Z)
    (hxt : x ≠ t) (hxq : x ≠ q) (htq : t ≠ q) (hX : s.reg x = (X : ℤ)) (hXZ : X < 2 ^ Z) :
    ((schBody x t q).run s).val.reg x = (scheduleNext X : ℤ) ∧
      (∀ j, j ≠ x → j ≠ t → j ≠ q → ((schBody x t q).run s).val.reg j = s.reg j) ∧
      ((schBody x t q).run s).val.arr = s.arr ∧ ((schBody x t q).run s).val.out = s.out ∧
      ((schBody x t q).run s).cost ≤ 4 * uC Z := by
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  obtain ⟨tt, htt⟩ : ∃ tt, tt = if 256 ≤ X then 1 else 0 := ⟨_, rfl⟩
  have htt1 : tt ≤ 1 := by rw [htt]; split_ifs <;> omega
  have hq1 : X / 128 * tt ≤ X := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 htt1 with h | h <;> rw [h] <;> omega
  have E : Ev s (schBody x t q) ((((s.setReg t (tt : ℤ)).setReg q ((X / 128 : ℕ) : ℤ)).setReg q
      ((X / 128 * tt : ℕ) : ℤ)).setReg x ((X - X / 128 * tt : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + (uC Z + 0)))) :=
    (opZ Z (x := (tt : ℤ)) (by regs; simp only [hX]; rw [htt]; exact_mod_cast le_ite' 256 X) ht (aok_lit 256 (by simp; omega))
      (aok_reg hx hX hXZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (x := ((X / 128 : ℕ) : ℤ)) (by regs; rw [hX]; push_cast; omega) hq
      (aok_reg hx (by regs; exact hX) hXZ) (aok_lit 128 (by simp; omega))
      (natAbs_cast_lt (by have := Nat.div_le_self X 128; omega))).seq
    ((opZ Z (x := ((X / 128 * tt : ℕ) : ℤ)) (by regs; push_cast; ring) hq
      (aok_reg (X := X / 128) hq (by regs) (by have := Nat.div_le_self X 128; omega))
      (aok_reg (X := tt) ht (by regs) (by omega)) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (x := ((X - X / 128 * tt : ℕ) : ℤ)) (by regs; rw [hX]; push_cast [hq1]; ring) hx
      (aok_reg hx (by regs; exact hX) hXZ) (aok_reg (X := X / 128 * tt) hq (by regs) (by omega))
      (natAbs_cast_lt (by omega))).seq (Ev.skip _))))
  rw [E.1]
  refine ⟨by regs; rw [sched_eq, htt], fun j h1 h2 h3 => by regs, rfl, rfl, E.2.trans (by omega)⟩

/-! ### The sum `sB` -/

theorem sB_eq (n : ℕ) : WRowT.sB n = ∑ u ∈ Finset.range (Prm.J n), itS n u / 128 := by
  unfold WRowT.sB
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  show Prm.dim n (Prm.J n - 1 - i + 1) / 128 = _
  unfold Prm.dim
  congr 2
  omega


/-- `c := ∑_{u < J} itS n u / 128`. -/
def sBP (nn jj c : ℕ) : Prog :=
  .seq (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.reg nn)])
    (.rep (.reg jj) (.seq (Prog.block [.op .div (.reg (c + 3)) (.reg (c + 1)) (.imm 128),
      .op .add (.reg c) (.reg c) (.reg (c + 3))]) (schBody (c + 1) (c + 2) (c + 3))))

theorem sBP_spec {Z nn jj c n : ℕ} (s : St) (hZ : 9 ≤ Z) (hnn : nn < 2 ^ Z) (hjj : jj < 2 ^ Z)
    (hc : c + 4 < 2 ^ Z) (hnw : nn < c ∨ c + 4 ≤ nn) (hjw : jj < c ∨ c + 4 ≤ jj)
    (hN : s.reg nn = ((2 ^ n : ℕ) : ℤ)) (hJ : s.reg jj = (Prm.J n : ℤ)) (hNZ : (Prm.J n + 1) * 2 ^ n < 2 ^ Z)
    (hJZ : Prm.J n < 2 ^ Z) :
    ((sBP nn jj c).run s).val.reg c = (WRowT.sB n : ℤ) ∧ Frm c (c + 4) s ((sBP nn jj c).run s).val ∧
      ((sBP nn jj c).run s).cost ≤ (7 * Prm.J n + 3) * uC Z := by
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hNZ' : 2 ^ n < 2 ^ Z := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hNZ
  have E1 : Ev s (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.reg nn)])
      ((s.setReg c ((0 : ℕ) : ℤ)).setReg (c + 1) ((2 ^ n : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
    (movZ Z rfl (by omega) (aok_lit 0 (by simp))).seq
      ((movZ Z (by regs; exact hN) (by omega) (aok_reg hnn (by regs; exact hN) hNZ')).seq (Ev.skip _))
  let body : Prog := .seq (Prog.block [.op .div (.reg (c + 3)) (.reg (c + 1)) (.imm 128),
      .op .add (.reg c) (.reg c) (.reg (c + 3))]) (schBody (c + 1) (c + 2) (c + 3))
  set J := Prm.J n with hJdef
  let I : ℕ → St → Prop := fun m t => Frm c (c + 4) s t ∧ t.reg (c + 1) = (itS n (J - m) : ℤ) ∧
    t.reg c = ((∑ u ∈ Finset.range (J - m), itS n u / 128 : ℕ) : ℤ)
  have hsum : ∀ i, ∑ u ∈ Finset.range i, itS n u / 128 ≤ i * 2 ^ n := by
    intro i
    calc ∑ u ∈ Finset.range i, itS n u / 128 ≤ ∑ _u ∈ Finset.range i, 2 ^ n :=
          Finset.sum_le_sum fun u _ => le_trans (Nat.div_le_self _ _) (itS_le n u)
      _ = i * 2 ^ n := by simp
  have hst : ∀ m t, m < J → I (m + 1) t → I m (body.run t).val ∧ (body.run t).cost ≤ 6 * uC Z := by
    intro m t hm ⟨hfr, h1, h0⟩
    obtain ⟨i, hi⟩ : ∃ i, i = J - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h1 h0
    have hX := itS_le n i
    have hS := hsum i
    have hS1 : (i + 1) * 2 ^ n ≤ (J + 1) * 2 ^ n := Nat.mul_le_mul_right _ (by omega)
    have hS2 : (i + 1) * 2 ^ n = i * 2 ^ n + 2 ^ n := Nat.succ_mul i (2 ^ n)
    have e1 : Ev t (Prog.block [.op .div (.reg (c + 3)) (.reg (c + 1)) (.imm 128),
        .op .add (.reg c) (.reg c) (.reg (c + 3))])
        ((t.setReg (c + 3) ((itS n i / 128 : ℕ) : ℤ)).setReg c
          ((∑ u ∈ Finset.range i, itS n u / 128 + itS n i / 128 : ℕ) : ℤ)) (uC Z + (uC Z + 0)) :=
      (opZ Z (x := ((itS n i / 128 : ℕ) : ℤ)) (by regs; rw [h1]; push_cast; omega) (by omega)
        (aok_reg (by omega) h1 (by omega)) (aok_lit 128 (by simp; omega))
        (natAbs_cast_lt (by have := Nat.div_le_self (itS n i) 128; omega))).seq
      ((opZ Z (x := ((∑ u ∈ Finset.range i, itS n u / 128 + itS n i / 128 : ℕ) : ℤ))
        (by regs; rw [h0]; push_cast; ring) (by omega) (aok_reg (by omega) (by regs; exact h0) (by omega))
        (aok_reg (X := itS n i / 128) (by omega) (by regs) (by have := Nat.div_le_self (itS n i) 128; omega))
        (natAbs_cast_lt (by have := Nat.div_le_self (itS n i) 128; omega))).seq (Ev.skip _))
    set t1 := (t.setReg (c + 3) ((itS n i / 128 : ℕ) : ℤ)).setReg c
          ((∑ u ∈ Finset.range i, itS n u / 128 + itS n i / 128 : ℕ) : ℤ) with ht1
    obtain ⟨b1, b2, b3, b4, b5⟩ := schBody_spec (Z := Z) (x := c + 1) (t := c + 2) (q := c + 3) (X := itS n i) t1 hZ
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [ht1]; regs; exact h1) (by omega)
    have E : Ev t body ((schBody (c + 1) (c + 2) (c + 3)).run t1).val (uC Z + (uC Z + 0) + 4 * uC Z) :=
      e1.seq (Ev.of b5)
    rw [E.1]
    refine ⟨⟨⟨fun j hj => by rw [b2 j (by omega) (by omega) (by omega), ht1]; regs; exact hfr.1 j hj,
      by rw [b3]; exact hfr.2.1, by rw [b4]; exact hfr.2.2⟩, ?_, ?_⟩, E.2.trans (by omega)⟩
    · rw [b1, show J - m = i + 1 by omega]
      show _ = ((scheduleNext^[i + 1] (2 ^ n) : ℕ) : ℤ)
      rw [Function.iterate_succ_apply']
    · rw [b2 c (by omega) (by omega) (by omega), ht1, show J - m = i + 1 by omega, Finset.sum_range_succ]; regs
  have hI : I J ((s.setReg c ((0 : ℕ) : ℤ)).setReg (c + 1) ((2 ^ n : ℕ) : ℤ)) :=
    ⟨(Frm.set (le_refl c) (by omega)).set' (by omega) (by omega), by rw [Nat.sub_self]; regs; rfl,
      by rw [Nat.sub_self]; regs; simp⟩
  obtain ⟨⟨hfr, -, h0⟩, hcost⟩ := rep_spec (k := jj) I _ (by omega) hjj (by regs; exact hJ) hJZ hst hI
  rw [Nat.sub_zero, ← sB_eq] at h0
  have E : Ev s (sBP nn jj c) _ _ := E1.seq (Ev.of hcost)
  rw [E.1]
  exact ⟨h0, hfr, E.2.trans (le_of_eq (by ring))⟩

/-! ### The number `s` of a level -/

/-- `c := itS n (J - I - 1) / 128 = s_{I+1}`. -/
def siP (ii jj nn c : ℕ) : Prog :=
  .seq (Prog.block [.op .monus (.reg (c + 1)) (.reg jj) (.reg ii), .op .monus (.reg (c + 1)) (.reg (c + 1)) (.imm 1),
    .mov (.reg (c + 2)) (.reg nn)])
    (.seq (.rep (.reg (c + 1)) (schBody (c + 2) (c + 3) (c + 4)))
      (.ins (.op .div (.reg c) (.reg (c + 2)) (.imm 128))))

theorem s_eq (n i : ℕ) : Prm.s n (i + 1) = itS n (Prm.J n - (i + 1)) / 128 := rfl

theorem siP_spec {Z ii jj nn c n I : ℕ} (s : St) (hZ : 9 ≤ Z) (hii : ii < 2 ^ Z) (hjj : jj < 2 ^ Z)
    (hnn : nn < 2 ^ Z) (hc : c + 5 < 2 ^ Z) (_hiw : ii < c ∨ c + 5 ≤ ii) (_hjw : jj < c ∨ c + 5 ≤ jj)
    (hnw : nn < c ∨ c + 5 ≤ nn) (hI : s.reg ii = (I : ℤ)) (hJ : s.reg jj = (Prm.J n : ℤ))
    (hN : s.reg nn = ((2 ^ n : ℕ) : ℤ)) (hIZ : I < 2 ^ Z) (hJZ : Prm.J n < 2 ^ Z) (hNZ : 2 ^ n < 2 ^ Z) :
    ((siP ii jj nn c).run s).val.reg c = (Prm.s n (I + 1) : ℤ) ∧ Frm c (c + 5) s ((siP ii jj nn c).run s).val ∧
      ((siP ii jj nn c).run s).cost ≤ (5 * Prm.J n + 5) * uC Z := by
  have h512 : 512 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  set J := Prm.J n with hJdef
  have E1 : Ev s (Prog.block [.op .monus (.reg (c + 1)) (.reg jj) (.reg ii),
      .op .monus (.reg (c + 1)) (.reg (c + 1)) (.imm 1), .mov (.reg (c + 2)) (.reg nn)])
      (((s.setReg (c + 1) ((J - I : ℕ) : ℤ)).setReg (c + 1) ((J - (I + 1) : ℕ) : ℤ)).setReg (c + 2)
        ((2 ^ n : ℕ) : ℤ)) (uC Z + (uC Z + (uC Z + 0))) :=
    (opZ Z (x := ((J - I : ℕ) : ℤ)) (by regs; rw [hJ, hI]; omega) (by omega)
      (aok_reg hjj hJ hJZ) (aok_reg hii hI hIZ) (natAbs_cast_lt (by omega))).seq
    ((opZ Z (x := ((J - (I + 1) : ℕ) : ℤ)) (by regs; omega) (by omega)
      (aok_reg (X := J - I) (by omega) (by regs) (by omega)) (aok_lit 1 (by simp; omega))
      (natAbs_cast_lt (by omega))).seq
    ((movZ Z (by regs; exact hN) (by omega) (aok_reg hnn (by regs; exact hN) hNZ)).seq (Ev.skip _)))
  set s1 := ((s.setReg (c + 1) ((J - I : ℕ) : ℤ)).setReg (c + 1) ((J - (I + 1) : ℕ) : ℤ)).setReg (c + 2)
        ((2 ^ n : ℕ) : ℤ) with hs1
  let I' : ℕ → St → Prop := fun m t => Frm c (c + 5) s t ∧ t.reg (c + 2) = (itS n (J - (I + 1) - m) : ℤ)
  have hst : ∀ m t, m < J - (I + 1) → I' (m + 1) t →
      I' m ((schBody (c + 2) (c + 3) (c + 4)).run t).val ∧ ((schBody (c + 2) (c + 3) (c + 4)).run t).cost ≤ 4 * uC Z := by
    intro m t hm ⟨hfr, h2⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := schBody_spec (Z := Z) (x := c + 2) (t := c + 3) (q := c + 4)
      (X := itS n (J - (I + 1) - (m + 1))) t hZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2
      (lt_of_le_of_lt (itS_le n _) hNZ)
    refine ⟨⟨⟨fun j hj => by rw [b2 j (by omega) (by omega) (by omega)]; exact hfr.1 j hj, by rw [b3]; exact hfr.2.1,
      by rw [b4]; exact hfr.2.2⟩, ?_⟩, b5⟩
    rw [b1, show J - (I + 1) - m = J - (I + 1) - (m + 1) + 1 by omega]
    show _ = ((scheduleNext^[J - (I + 1) - (m + 1) + 1] (2 ^ n) : ℕ) : ℤ)
    rw [Function.iterate_succ_apply']
  have hI0 : I' (J - (I + 1)) s1 :=
    ⟨((Frm.set (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega),
      by rw [Nat.sub_self, hs1]; regs; rfl⟩
  have hKZ : J - (I + 1) < 2 ^ Z := by omega
  obtain ⟨⟨hfr, h2⟩, hcost⟩ := rep_spec (k := c + 1) (K := J - (I + 1)) I' s1 (by omega) (by omega)
    (by rw [hs1]; regs) hKZ hst hI0
  rw [Nat.sub_zero] at h2
  set t2 := ((Prog.rep (.reg (c + 1)) (schBody (c + 2) (c + 3) (c + 4))).run s1).val with ht2
  have hle := itS_le n (J - (I + 1))
  have e3 : Ev t2 (.ins (.op .div (.reg c) (.reg (c + 2)) (.imm 128)))
      (t2.setReg c ((itS n (J - (I + 1)) / 128 : ℕ) : ℤ)) (uC Z) :=
    opZ Z (by regs; rw [h2]; push_cast; omega) (by omega) (aok_reg (by omega) h2 (by omega))
      (aok_lit 128 (by simp; omega)) (natAbs_cast_lt (by have := Nat.div_le_self (itS n (J - (I + 1))) 128; omega))
  have E : Ev s (siP ii jj nn c) (t2.setReg c ((itS n (J - (I + 1)) / 128 : ℕ) : ℤ))
      (uC Z + (uC Z + (uC Z + 0)) + ((uC Z + (J - (I + 1)) * (uC Z + 4 * uC Z)) + uC Z)) :=
    E1.seq ((Ev.of hcost).seq e3)
  rw [E.1]
  refine ⟨by regs; rfl, hfr.set' (le_refl c) (by omega), E.2.trans ?_⟩
  have : (J - (I + 1)) * (uC Z + 4 * uC Z) ≤ J * (5 * uC Z) := Nat.mul_le_mul (by omega) (by omega)
  have e : (5 * J + 5) * uC Z = J * (5 * uC Z) + 5 * uC Z := by ring
  rw [e]; omega

end W1y

end IBC

end LinearQuerySynthesis
