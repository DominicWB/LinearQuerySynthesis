import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
--

set_option autoImplicit false

/-!
* `apW A p x n d`: for `i < reg n`, `A[p + i]:= x + d i` (a progression: `rangeC`, `repC`, `addSumC`,
  `subOutC`, the fill of `sarWC`).
* `cpW p q n`: for `i < reg n`, `1[p + i]:= 1[q + i]` (the copy of `sarWC`).
* The budget bounds `U_le`, `cB_succ_le`, and `Step.setR` (a register write as an opaque state with its facts).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

theorem cB_succ_le {Z : ℕ} (hZ : 1 ≤ Z) : cB (Z + 1) ≤ 4 * cB Z := by
  unfold cB; nlinarith

theorem U_le {Z : ℕ} (v : ℕ) (hZ : 1 ≤ Z) : U (Z + 1) v ≤ 5 * (v + cB Z) := by
  unfold U cB; nlinarith

theorem Z_le_cB (Z : ℕ) : 2 * Z + 4 ≤ cB Z := by
  unfold cB; nlinarith

/-- A register write as an opaque state with its facts. -/
theorem Step.setR {P : Prog} {s : St} {d : ℕ} {x : ℤ} {T : ℕ} (h : Step P s (s.setReg d x) T) :
    ∃ s', Step P s s' T ∧ s'.reg d = x ∧ s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r :=
  ⟨_, h, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same _ _ _, rfl, rfl, fun _ hr => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr⟩

/-- `d := x + k` on natural values. -/
theorem Step.addI {Z W d x k x0 : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hxn : x < 2 ^ (Z + 1)) (hx : s.reg x = x0)
    (hv : x0 + k < 2 ^ (Z + 1)) :
    ∃ s', Step (.ins (.op .add (.reg d) (.reg x) (.imm k))) s s' (U (Z + 1) W) ∧ s'.reg d = ((x0 + k : ℕ) : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r := by
  have hP := pow_succ' Z
  have := Step.op (W := W) (d := d) .add (x := .reg x) (y := .imm k) (s := s) hd
    (cost_reg hxn (by rw [hx]; simp; omega)) (cost_imm (natAbs_lit k (by omega)))
    (by simp only [Arg.val, hx]; simp; omega) (natAbs_lit k (by omega))
    (by simp only [Arg.val, hx, Op.app]; omega)
  simp only [Arg.val, hx, Op.app] at this
  push_cast
  exact this.setR

/-- `d := reg x` on a natural value. -/
theorem Step.movR {Z W d x x0 : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hxn : x < 2 ^ (Z + 1)) (hx : s.reg x = x0)
    (hv : x0 < 2 ^ (Z + 1)) :
    ∃ s', Step (.ins (.mov (.reg d) (.reg x))) s s' (U (Z + 1) W) ∧ s'.reg d = (x0 : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r := by
  have := Step.mov (W := W) (d := d) (x := .reg x) (s := s) hd
    ((cost_reg hxn (by rw [hx]; simp; omega)).trans (by omega)) (by simp only [Arg.val, hx]; simp; omega)
  simp only [Arg.val, hx] at this
  exact this.setR

/-- `d := A[reg p]` on natural values. -/
theorem Step.load {Z W d A p p0 a0 : ℕ} {s : St} (hd : d < 2 ^ (Z + 1)) (hA : A < 2 ^ (Z + 1))
    (hpn : p < 2 ^ (Z + 1)) (hp : s.reg p = p0) (hp0 : p0 < 2 ^ Z) (ha : s.arr A p0 = a0) (ha0 : a0 < 2 ^ Z) :
    ∃ s', Step (.ins (.mov (.reg d) (.idx A p))) s s' (U (Z + 1) W) ∧ s'.reg d = (a0 : ℤ) ∧
      s'.arr = s.arr ∧ s'.out = s.out ∧ ∀ r, r ≠ d → s'.reg r = s.reg r := by
  have hP := pow_succ' Z
  have hc : s.arr A (s.reg p).toNat = a0 := by rw [hp, Int.toNat_natCast, ha]
  have := Step.mov (W := W) (d := d) (x := .idx A p) (s := s) hd
    (cost_idx hA hpn (by rw [hp]; simp; omega) (by rw [hc]; simp; omega))
    (by simp only [Arg.val]; rw [hc]; simp; omega)
  simp only [Arg.val] at this
  rw [hc] at this
  exact this.setR

/-! ### A progression -/

/-- One step of the progression writer. -/
def apBody (A p x d : ℕ) : Prog :=
  .seq (.ins (.mov (.idx A p) (.reg x)))
    (.seq (.ins (.op .add (.reg x) (.reg x) (.imm d))) (.ins (.op .add (.reg p) (.reg p) (.imm 1))))

/-- **The progression writer**: `A[p + i] := x + d i` for `i < reg n`. -/
def apW (A p x n d : ℕ) : Prog := .rep (.reg n) (apBody A p x d)

theorem apBody_step {Z W A p x d p0 x0 : ℕ} {t : St} (hp : t.reg p = p0) (hx : t.reg x = x0) (hpx : p ≠ x)
    (hA : A < 2 ^ (Z + 1)) (hpn : p < 2 ^ (Z + 1)) (hxn : x < 2 ^ (Z + 1))
    (hp0 : p0 + 1 < 2 ^ Z) (hx0 : x0 + d < 2 ^ (Z + 1)) :
    Step (apBody A p x d) t (((t.setArr A p0 x0).setReg x (x0 + d : ℕ)).setReg p (p0 + 1 : ℕ)) (3 * U (Z + 1) W) := by
  have hP := pow_succ' Z
  have s1 := Step.store (W := W) (A := A) (r := p) (x := .reg x) (s := t) hA hpn (by rw [hp]; simp; omega)
    (cost_reg hxn (by rw [hx]; simp; omega)) (by simp only [Arg.val, hx]; simp; omega)
  simp only [Arg.val, hx, hp, Int.toNat_natCast] at s1
  have hx1 : (t.setArr A p0 x0).reg x = x0 := by simp [hx]
  have s2 := Step.op (W := W) (d := x) .add (x := .reg x) (y := .imm d) (s := t.setArr A p0 x0) hxn
    (cost_reg hxn (by rw [hx1]; simp; omega)) (cost_imm (natAbs_lit d (by omega)))
    (by simp only [Arg.val, hx1]; simp; omega) (natAbs_lit d (by omega)) (by simp only [Arg.val, hx1, Op.app]; omega)
  simp only [Arg.val, hx1, Op.app] at s2
  have hp2 : ((t.setArr A p0 x0).setReg x ((x0 : ℤ) + d)).reg p = p0 := by
    rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hpx]; simp [hp]
  have s3 := Step.op (W := W) (d := p) .add (x := .reg p) (y := .imm 1)
    (s := (t.setArr A p0 x0).setReg x ((x0 : ℤ) + d)) hpn
    (cost_reg hpn (by rw [hp2]; simp; omega)) (cost_imm (natAbs_lit 1 (by omega)))
    (by simp only [Arg.val, hp2]; simp; omega) (natAbs_lit 1 (by omega)) (by simp only [Arg.val, hp2, Op.app]; omega)
  simp only [Arg.val, hp2, Op.app] at s3
  have := s1.seq (s2.seq s3)
  push_cast
  exact this.mono (by omega)

/-- What the progression writer leaves after `i` steps. -/
def ApInv (A p x d p0 x0 : ℕ) (s : St) (i : ℕ) (t : St) : Prop :=
  t.reg p = (p0 + i : ℕ) ∧ t.reg x = (x0 + d * i : ℕ) ∧ t.out = s.out ∧ (∀ r, r ≠ p → r ≠ x → t.reg r = s.reg r) ∧
    (∀ B, B ≠ A → t.arr B = s.arr B) ∧
    ∀ j, t.arr A j = if p0 ≤ j ∧ j < p0 + i then ((x0 + d * (j - p0) : ℕ) : ℤ) else s.arr A j

theorem apW_spec {Z W A p x n d p0 x0 m : ℕ} {s : St} (hp : s.reg p = p0) (hx : s.reg x = x0) (hn : s.reg n = m)
    (hpx : p ≠ x) (hA : A < 2 ^ (Z + 1)) (hpn : p < 2 ^ (Z + 1)) (hxn : x < 2 ^ (Z + 1)) (hnn : n < 2 ^ (Z + 1))
    (hp0 : p0 + m < 2 ^ Z) (hx0 : x0 + d * m + d < 2 ^ (Z + 1)) :
    ApInv A p x d p0 x0 s m ((apW A p x n d).run s).val ∧
      ((apW A p x n d).run s).cost ≤ 2 * (Z + 1) + 2 + m * (cB (Z + 1) + 3 * U (Z + 1) W) := by
  have hP := pow_succ' Z
  refine rep_inv (Y := Z + 1) (ApInv A p x d p0 x0 s) (by omega) hnn hn (by omega)
    ⟨by rw [hp]; simp, by rw [hx]; simp, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun j => by simp⟩ ?_
  intro i t hi ⟨i1, i2, i3, i4, i5, i6⟩
  have hdi : d * i + d ≤ d * m + d := by
    have := Nat.mul_le_mul_left d (le_of_lt hi); omega
  have st := apBody_step (W := W) (A := A) (d := d) i1 i2 hpx hA hpn hxn (by omega) (by omega)
  rw [st.1]
  refine ⟨⟨by rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; push_cast; ring, ?_, by simp [i3], fun r h1 h2 => ?_, fun B hB => ?_,
    fun j => ?_⟩, st.2⟩
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ (Ne.symm hpx), _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; congr 1; ring
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ h2]; simpa using i4 r h1 h2
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [arr_setArr_other _ _ _ hB, i5 B hB]
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
    by_cases hj : j = p0 + i
    · subst hj; rw [arr_setArr_self, ite_eq_left (by omega)]; congr 1; simp
    · rw [arr_setArr_ne _ _ (Or.inr hj), i6 j]
      by_cases h : p0 ≤ j ∧ j < p0 + i
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

/-! ### A copy -/

/-- One step of the copy: `1[p] := 1[q]` through the scratch `t`. -/
def cpBody (p q t : ℕ) : Prog :=
  .seq (.ins (.mov (.reg t) (.idx 1 q)))
    (.seq (.ins (.mov (.idx 1 p) (.reg t)))
      (.seq (.ins (.op .add (.reg q) (.reg q) (.imm 1))) (.ins (.op .add (.reg p) (.reg p) (.imm 1)))))

/-- **The copy**: `1[p + i] := 1[q + i]` for `i < reg n`. -/
def cpW (p q t n : ℕ) : Prog := .rep (.reg n) (cpBody p q t)

/-- What the copy leaves after `i` steps. -/
def CpInv (p q t p0 q0 : ℕ) (s : St) (i : ℕ) (u : St) : Prop :=
  u.reg p = (p0 + i : ℕ) ∧ u.reg q = (q0 + i : ℕ) ∧ u.out = s.out ∧
    (∀ r, r ≠ p → r ≠ q → r ≠ t → u.reg r = s.reg r) ∧ (∀ B, B ≠ 1 → u.arr B = s.arr B) ∧
    ∀ j, u.arr 1 j = if p0 ≤ j ∧ j < p0 + i then s.arr 1 (q0 + (j - p0)) else s.arr 1 j

theorem cpW_spec {Z W p q t n p0 q0 m : ℕ} {s : St} (hp : s.reg p = p0) (hq : s.reg q = q0) (hn : s.reg n = m)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) (hpn : p < 2 ^ (Z + 1)) (hqn : q < 2 ^ (Z + 1))
    (htn : t < 2 ^ (Z + 1)) (hnn : n < 2 ^ (Z + 1)) (hp0 : p0 + m < 2 ^ Z) (hq0 : q0 + m ≤ p0)
    (hv : ∀ i < m, ∃ a : ℕ, s.arr 1 (q0 + i) = a ∧ a < 2 ^ Z) :
    CpInv p q t p0 q0 s m ((cpW p q t n).run s).val ∧
      ((cpW p q t n).run s).cost ≤ 2 * (Z + 1) + 2 + m * (cB (Z + 1) + 4 * U (Z + 1) W) := by
  have hP := pow_succ' Z
  refine rep_inv (Y := Z + 1) (CpInv p q t p0 q0 s) (by omega) hnn hn (by omega)
    ⟨by rw [hp]; simp, by rw [hq]; simp, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun j => by simp⟩ ?_
  intro i u hi ⟨i1, i2, i3, i4, i5, i6⟩
  obtain ⟨a, ha, haZ⟩ := hv i hi
  have hua : u.arr 1 (q0 + i) = a := by rw [i6, ite_eq_right (by omega), ha]
  obtain ⟨u1, s1, v1, a1, o1, f1⟩ := Step.load (W := W) (d := t) (A := 1) (p := q) (s := u) htn (by omega) hqn i2
    (by omega) hua haZ
  have hp1 : u1.reg p = (p0 + i : ℕ) := by rw [f1 p hpt, i1]
  have s2 := Step.store (W := W) (A := 1) (r := p) (x := .reg t) (s := u1) (by omega) hpn
    (by rw [hp1]; simp; omega) (cost_reg htn (by rw [v1]; simp; omega)) (by simp only [Arg.val, v1]; simp; omega)
  simp only [Arg.val, v1, hp1, Int.toNat_natCast] at s2
  have hq2 : (u1.setArr 1 (p0 + i) a).reg q = (q0 + i : ℕ) := by simp only [reg_setArr]; rw [f1 q hqt, i2]
  obtain ⟨u3, s3, v3, a3, o3, f3⟩ := Step.addI (W := W) (d := q) (x := q) (k := 1) (s := u1.setArr 1 (p0 + i) a)
    hqn hqn hq2 (by omega)
  have hp3 : u3.reg p = (p0 + i : ℕ) := by rw [f3 p hpq]; simp only [reg_setArr]; exact hp1
  obtain ⟨u4, s4, v4, a4, o4, f4⟩ := Step.addI (W := W) (d := p) (x := p) (k := 1) (s := u3)
    hpn hpn hp3 (by omega)
  have st : Step (cpBody p q t) u u4 _ := s1.seq (s2.seq (s3.seq s4))
  rw [st.1]
  refine ⟨⟨v4, by rw [f4 q (Ne.symm hpq), v3]; push_cast; ring, by rw [o4, o3]; simp [o1, i3], fun r h1 h2 h3 => ?_, fun B hB => ?_,
    fun j => ?_⟩, st.2.trans (by omega)⟩
  · rw [f4 r h1, f3 r h2]; simp only [reg_setArr]; rw [f1 r h3, i4 r h1 h2 h3]
  · rw [a4, a3, arr_setArr_other _ _ _ hB, a1, i5 B hB]
  · rw [a4, a3]
    by_cases hj : j = p0 + i
    · subst hj; rw [arr_setArr_self, ite_eq_left (by omega), Nat.add_sub_cancel_left, ha]
    · rw [arr_setArr_ne _ _ (Or.inr hj), a1, i6 j]
      by_cases h : p0 ≤ j ∧ j < p0 + i
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

end B1a

end IBC

end LinearQuerySynthesis
