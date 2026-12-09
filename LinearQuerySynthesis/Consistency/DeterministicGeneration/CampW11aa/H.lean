import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Prm1

set_option autoImplicit false

/-! # One-instruction rules at a uniform width -/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y

/-- An evaluation from its two halves (for states named by an opaque variable). -/
theorem Ev.mk' {s s' : St} {P : Prog} {c : ℕ} (h1 : (P.run s).val = s') (h2 : (P.run s).cost ≤ c) :
    Ev s P s' c := ⟨h1, h2⟩

/-- A small number is below `2^Z`. -/
theorem small_lt {n Z : ℕ} (h : n ≤ Z) : n < 2 ^ Z := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) h)

/-- **An operand of known natural value** `X < 2^Z`, cheap at width `Z`. -/
def AV (Z : ℕ) (s : St) (a : Arg) (X : ℕ) : Prop := a.val s = (X : ℤ) ∧ ArgOK Z Z s a

theorem AV.reg {Z : ℕ} {s : St} {r X : ℕ} (hr : r < 2 ^ Z) (h : s.reg r = (X : ℤ)) (hX : X < 2 ^ Z) :
    AV Z s (.reg r) X := ⟨h, aok_reg hr h hX⟩

theorem AV.imm {Z : ℕ} {s : St} {X : ℕ} (hX : X < 2 ^ Z) : AV Z s (.imm (X : ℤ)) X :=
  ⟨rfl, aok_imm X hX⟩

theorem AV.lt {Z : ℕ} {s : St} {a : Arg} {X : ℕ} (h : AV Z s a X) : X < 2 ^ Z := by
  have := h.2.val_lt
  rw [h.1] at this
  simpa using this

theorem evOpN {Z : ℕ} {s : St} (o : Op) {d : ℕ} {a b : Arg} {X Y v : ℕ} (hd : d < 2 ^ Z)
    (ha : AV Z s a X) (hb : AV Z s b Y) (hv : o.app (X : ℤ) (Y : ℤ) = (v : ℤ)) (hvZ : v < 2 ^ Z) :
    Ev s (.ins (.op o (.reg d) a b)) (s.setReg d (v : ℤ)) (uC Z) :=
  Ev.op (by rw [ha.1, hb.1]; exact hv) hd ha.2 hb.2 (natAbs_cast_lt hvZ)

theorem evAdd {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hd : d < 2 ^ Z) (ha : AV Z s a X)
    (hb : AV Z s b Y) (hv : X + Y < 2 ^ Z) :
    Ev s (.ins (.op .add (.reg d) a b)) (s.setReg d ((X + Y : ℕ) : ℤ)) (uC Z) :=
  evOpN .add hd ha hb (by simp [Op.app]) hv

theorem evMul {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hd : d < 2 ^ Z) (ha : AV Z s a X)
    (hb : AV Z s b Y) (hv : X * Y < 2 ^ Z) :
    Ev s (.ins (.op .mul (.reg d) a b)) (s.setReg d ((X * Y : ℕ) : ℤ)) (uC Z) :=
  evOpN .mul hd ha hb (by simp [Op.app]) hv

theorem evDiv {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hd : d < 2 ^ Z) (ha : AV Z s a X)
    (hb : AV Z s b Y) :
    Ev s (.ins (.op .div (.reg d) a b)) (s.setReg d ((X / Y : ℕ) : ℤ)) (uC Z) :=
  evOpN .div hd ha hb (by simp [Op.app]) (lt_of_le_of_lt (Nat.div_le_self _ _) ha.lt)

theorem evMod {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hd : d < 2 ^ Z) (ha : AV Z s a X)
    (hb : AV Z s b Y) :
    Ev s (.ins (.op .mod (.reg d) a b)) (s.setReg d ((X % Y : ℕ) : ℤ)) (uC Z) :=
  evOpN .mod hd ha hb (by simp [Op.app]) (lt_of_le_of_lt (Nat.mod_le _ _) ha.lt)

theorem evSub {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hd : d < 2 ^ Z) (ha : AV Z s a X)
    (hb : AV Z s b Y) (hYX : Y ≤ X) :
    Ev s (.ins (.op .sub (.reg d) a b)) (s.setReg d ((X - Y : ℕ) : ℤ)) (uC Z) :=
  evOpN .sub hd ha hb (by simp [Op.app, Nat.cast_sub hYX]) (lt_of_le_of_lt (Nat.sub_le _ _) ha.lt)

theorem one_lt_two_pow_Z {Z : ℕ} (hZ : 1 ≤ Z) : 1 < 2 ^ Z := Nat.one_lt_two_pow (by omega)

theorem evLt {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hZ : 1 ≤ Z) (hd : d < 2 ^ Z)
    (ha : AV Z s a X) (hb : AV Z s b Y) :
    Ev s (.ins (.op .lt (.reg d) a b)) (s.setReg d ((if X < Y then 1 else 0 : ℕ) : ℤ)) (uC Z) :=
  evOpN .lt hd ha hb (by by_cases h : X < Y <;> simp [Op.app, h])
    (by have := one_lt_two_pow_Z hZ; split_ifs <;> omega)

theorem evEq {Z : ℕ} {s : St} {d : ℕ} {a b : Arg} {X Y : ℕ} (hZ : 1 ≤ Z) (hd : d < 2 ^ Z)
    (ha : AV Z s a X) (hb : AV Z s b Y) :
    Ev s (.ins (.op .eq (.reg d) a b)) (s.setReg d ((if X = Y then 1 else 0 : ℕ) : ℤ)) (uC Z) :=
  evOpN .eq hd ha hb (by by_cases h : X = Y <;> simp [Op.app, h])
    (by have := one_lt_two_pow_Z hZ; split_ifs <;> omega)

theorem evMov {Z : ℕ} {s : St} {d : ℕ} {a : Arg} {X : ℕ} (hd : d < 2 ^ Z) (ha : AV Z s a X) :
    Ev s (.ins (.mov (.reg d) a)) (s.setReg d (X : ℤ)) (uC Z) :=
  Ev.mov ha.1 hd ha.2

theorem acc_small {Z a : ℕ} {x : ℤ} (ha : a < 2 ^ Z) (hx : x.natAbs < 2 ^ Z) : acc a x ≤ 2 * Z + 1 := by
  have := acc_le ha hx; omega

theorem uC_ge (Z : ℕ) : 7 * Z + 3 ≤ uC Z := by
  unfold uC cB; nlinarith

/-- **An array read** `d := A[r]`. -/
theorem evRd {Z : ℕ} {s : St} {d A r i X : ℕ} (hd : d < 2 ^ Z) (hA : A < 2 ^ Z) (hr : r < 2 ^ Z)
    (hR : s.reg r = (i : ℤ)) (hi : i < 2 ^ Z) (hv : s.arr A i = (X : ℤ)) (hX : X < 2 ^ Z) :
    Ev s (.ins (.mov (.reg d) (.idx A r))) (s.setReg d (X : ℤ)) (uC Z) := by
  have hti : (s.reg r).toNat = i := by rw [hR]; simp
  refine ⟨?_, ?_⟩
  · show s.setReg d (s.arr A (s.reg r).toNat) = _
    rw [hti, hv]
  · show Arg.cost s (.idx A r) + acc d (Arg.val s (.idx A r)) ≤ _
    simp only [Arg.cost, Arg.val, hti, hv]
    have h1 : acc r (s.reg r) ≤ 2 * Z + 1 := acc_small hr (by rw [hR]; simpa using hi)
    have h2 : A.size ≤ Z := Nat.size_le.2 hA
    have h3 : acc i (X : ℤ) ≤ 2 * Z + 1 := acc_small hi (by simpa using hX)
    have h4 : acc d (X : ℤ) ≤ 2 * Z + 1 := acc_small hd (by simpa using hX)
    have := uC_ge Z
    omega

/-- **An array write** `A[r] := a`. -/
theorem evWr {Z : ℕ} {s : St} {A r i X : ℕ} {a : Arg} (hA : A < 2 ^ Z) (hr : r < 2 ^ Z)
    (hR : s.reg r = (i : ℤ)) (hi : i < 2 ^ Z) (ha : AV Z s a X) :
    Ev s (.ins (.mov (.idx A r) a)) (s.setArr A i (X : ℤ)) (uC Z) := by
  have hti : (s.reg r).toNat = i := by rw [hR]; simp
  have hX := ha.lt
  refine ⟨?_, ?_⟩
  · show s.setArr A (s.reg r).toNat (a.val s) = _
    rw [hti, ha.1]
  · show a.cost s + Dst.cost s (a.val s) (.idx A r) ≤ _
    simp only [Dst.cost, hti, ha.1]
    have h0 : a.cost s ≤ 2 * Z + 1 := by have := ha.2.cost_le; omega
    have h1 : acc r (s.reg r) ≤ 2 * Z + 1 := acc_small hr (by rw [hR]; simpa using hi)
    have h2 : A.size ≤ Z := Nat.size_le.2 hA
    have h3 : acc i (X : ℤ) ≤ 2 * Z + 1 := acc_small hi (by simpa using hX)
    have := uC_ge Z
    omega

/-! ### Registers and arrays of updated states -/

@[simp] theorem reg_setArr (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).reg = s.reg := rfl
@[simp] theorem out_setArr (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).out = s.out := rfl

theorem arr_setArr_same (s : St) (A i j : ℕ) (x : ℤ) :
    (s.setArr A i x).arr A j = if j = i then x else s.arr A j := by
  show Function.update s.arr A (Function.update (s.arr A) i x) A j = _
  rw [Function.update_self]
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [h]

theorem arr_setArr_ne (s : St) {A B : ℕ} (i : ℕ) (x : ℤ) (h : B ≠ A) : (s.setArr A i x).arr B = s.arr B := by
  show Function.update s.arr A (Function.update (s.arr A) i x) B = _
  rw [Function.update_of_ne h]

theorem arr_setReg (s : St) (r : ℕ) (x : ℤ) (A : ℕ) : (s.setReg r x).arr A = s.arr A := rfl

/-- Register values through register and array updates. -/
macro "rg" : tactic => `(tactic| simp -failIfUnchanged (disch := omega) only
  [LinearQuerySynthesis.IBC.W1y.reg_set_eq, LinearQuerySynthesis.IBC.W1y.reg_set_ne,
    LinearQuerySynthesis.IBC.W11aa.reg_setArr, LinearQuerySynthesis.IBC.Arg.val,
    LinearQuerySynthesis.IBC.Op.app])

/-- Array cells through register updates. -/
macro "ar" : tactic => `(tactic| simp -failIfUnchanged only
  [LinearQuerySynthesis.IBC.W11aa.arr_setReg, LinearQuerySynthesis.IBC.W1y.arr_set])

/-- The frame of a writing program: registers outside `[lo, hi)` and the tape kept; arrays may change. -/
def FrmR (lo hi : ℕ) (s s' : St) : Prop := (∀ j, (j < lo ∨ hi ≤ j) → s'.reg j = s.reg j) ∧ s'.out = s.out

theorem Frm.toR {lo hi : ℕ} {s s' : St} (h : Frm lo hi s s') : FrmR lo hi s s' := ⟨h.1, h.2.2⟩

theorem FrmR.trans {lo hi : ℕ} {s s1 s2 : St} (h1 : FrmR lo hi s s1) (h2 : FrmR lo hi s1 s2) :
    FrmR lo hi s s2 := ⟨fun j hj => (h2.1 j hj).trans (h1.1 j hj), h2.2.trans h1.2⟩

theorem FrmR.mono {lo hi lo' hi' : ℕ} {s s' : St} (h : FrmR lo hi s s') (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    FrmR lo' hi' s s' := ⟨fun j hj => h.1 j (by omega), h.2⟩

theorem FrmR.refl (lo hi : ℕ) (s : St) : FrmR lo hi s s := ⟨fun _ _ => rfl, rfl⟩

theorem FrmR.setArr {lo hi : ℕ} {s s' : St} (h : FrmR lo hi s s') (A i : ℕ) (x : ℤ) :
    FrmR lo hi s (s'.setArr A i x) := ⟨fun j hj => h.1 j hj, h.2⟩

theorem FrmR.setReg {lo hi : ℕ} {s s' : St} (h : FrmR lo hi s s') {r : ℕ} (x : ℤ) (h1 : lo ≤ r) (h2 : r < hi) :
    FrmR lo hi s (s'.setReg r x) := ⟨fun j hj => by rw [reg_set_ne (by omega)]; exact h.1 j hj, h.2⟩

end W11aa

end IBC

end LinearQuerySynthesis
