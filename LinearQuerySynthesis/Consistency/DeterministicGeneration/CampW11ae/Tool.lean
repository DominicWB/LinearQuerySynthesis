import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.B1aStep
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.Loop
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.KillAddW
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine

-- Exact machine-step combinators, wire relocation, and gate-emission macro `emitG`
-- in namespace `W11aeT` for Boolean-block instruction compilation.

set_option autoImplicit false

/-!
* `B1a.Step P s s' T`: the run of `P` from `s` ends in `s'` at a cost of at most `T`; rules for sequencing,
  conditionals, and one rule per instruction form, each at the budget `U Y W = cB Y + 7 Y + W + 4` when every
  name and value met is below `2^Y` and an `emit` writes at most `W` bits.
* `relM x d t`: `d:= relocS tab kr B (reg x)` (the table in array `0`, `kr`, `B` in registers `1`, `2`).
* `gate2M`, `gate1M`, `gate0M`: one gate (two inputs, `not`, constant) on wires held in registers: both
  modes relocate, only emit mode (register `3` = 1) writes, both advance the gate counter in register `b`.
  Scratch registers `b + 6`, `b + 7`, `b + 8`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aeT

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-!  ### The gate macro ( `A/Emit.lean`, `A/Loop.lean`) -/

theorem Cnt.ext' : type_of% @_root_.LinearQuerySynthesis.IBC.Cnt.ext' :=
  @_root_.LinearQuerySynthesis.IBC.Cnt.ext'

/-- **The gate-writing macro**: the three-bit tag `t` and the two `v`-bit fields `x`, `y` of a gate. -/
def emitG (t x y v : Arg) : Prog := Prog.block [.emit (.imm 3) t, .emit v x, .emit v y]

theorem size_three : Nat.size 3 = 2 := by decide

/-- **One gate, exactly**: the bits written and the cost. -/
theorem emitG_run (t x y v : Arg) (s : St) :
    (emitG t x y v).run s = ⟨{ s with out := s.out ++ (bitsN 3 (t.val s).toNat ++
      (bitsN (v.val s).toNat (x.val s).toNat ++ bitsN (v.val s).toNat (y.val s).toNat)) },
      t.cost s + x.cost s + y.cost s + 2 * v.cost s + 2 * (v.val s).toNat + 9⟩ := by
  have t3 : Int.toNat 3 = 3 := rfl
  have n3 : Int.natAbs 3 = 3 := rfl
  refine Cnt.ext' ?_ ?_
  · simp only [emitG, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val, run_skip, val_pure, t3,
      List.append_assoc]
  · simp only [emitG, Prog.block, run_seq_cost, run_ins, Ins.run, Arg.val, Arg.cost, run_skip, cost_pure, t3,
      n3, size_three]
    omega

/-! ### States -/

theorem reg_set_self (s : St) (d : ℕ) (x : ℤ) : (s.setReg d x).reg d = x := by
  simp [St.setReg]

theorem reg_set_ne (s : St) {d r : ℕ} (x : ℤ) (h : r ≠ d) : (s.setReg d x).reg r = s.reg r := by
  simp [St.setReg, Function.update_of_ne h]

@[simp] theorem arr_set (s : St) (d : ℕ) (x : ℤ) : (s.setReg d x).arr = s.arr := rfl
@[simp] theorem out_set (s : St) (d : ℕ) (x : ℤ) : (s.setReg d x).out = s.out := rfl
@[simp] theorem reg_setArr (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).reg = s.reg := rfl
@[simp] theorem out_setArr (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).out = s.out := rfl


theorem arr_setArr_self (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).arr A i = x := by
  simp [St.setArr]

export _root_.LinearQuerySynthesis.IBC.B1a (arr_setArr_ne)

export _root_.LinearQuerySynthesis.IBC.B1a (arr_setArr_other)

theorem out_eq_self (s : St) : { s with out := s.out ++ ([] : List Bool) } = s := by
  cases s; simp

/-! ### Exact steps -/

/-- The budget of one step at width `Y` and emit length `W`. -/
def U (Y W : ℕ) : ℕ := cB Y + 7 * Y + W + 4

theorem cB_ge (Y : ℕ) : 4 ≤ cB Y := by
  unfold cB
  have : 1 ≤ (2 * Y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

theorem natAbs_lit {Y : ℕ} (k : ℕ) (hk : k < 2 ^ Y) : (k : ℤ).natAbs < 2 ^ Y := by simpa using hk

/-- **`P` takes `s` to `s'` at a cost of at most `T`.** -/
def Step (P : Prog) (s s' : St) (T : ℕ) : Prop := (P.run s).val = s' ∧ (P.run s).cost ≤ T

theorem Step.seq {p q : Prog} {s s₁ s₂ : St} {T₁ T₂ : ℕ} (h₁ : Step p s s₁ T₁) (h₂ : Step q s₁ s₂ T₂) :
    Step (.seq p q) s s₂ (T₁ + T₂) := by
  obtain ⟨a1, a2⟩ := h₁
  obtain ⟨b1, b2⟩ := h₂
  subst a1
  exact ⟨b1, by rw [run_seq_cost]; omega⟩

theorem Step.mono {P : Prog} {s s' : St} {T T' : ℕ} (h : Step P s s' T) (hT : T ≤ T') : Step P s s' T' :=
  ⟨h.1, h.2.trans hT⟩

theorem Step.skip (s : St) : Step .skip s s 0 := ⟨rfl, by simp⟩

theorem Step.ite_pos {c : Arg} {p q : Prog} {s s' : St} {T Tc : ℕ} (hc : c.val s ≠ 0) (hcc : c.cost s ≤ Tc)
    (h : Step p s s' T) : Step (.ite c p q) s s' (Tc + 1 + T) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [run_ite_pos c p q s hc]; exact h1
  · rw [run_ite_pos c p q s hc]; show c.cost s + 1 + _ ≤ _; omega

theorem Step.ite_neg {c : Arg} {p q : Prog} {s s' : St} {T Tc : ℕ} (hc : ¬ c.val s ≠ 0) (hcc : c.cost s ≤ Tc)
    (h : Step q s s' T) : Step (.ite c p q) s s' (Tc + 1 + T) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · rw [run_ite_neg c p q s hc]; exact h1
  · rw [run_ite_neg c p q s hc]; show c.cost s + 1 + _ ≤ _; omega

/-! ### Operands and instructions -/

section Ins

variable {Y W : ℕ}

export _root_.LinearQuerySynthesis.IBC.B1a (cost_reg)

export _root_.LinearQuerySynthesis.IBC.B1a (cost_imm)

export _root_.LinearQuerySynthesis.IBC.B1a (cost_idx)

theorem Step.mov {d : ℕ} {x : Arg} {s : St} (hd : d < 2 ^ Y) (hx : x.cost s ≤ 5 * Y + 2)
    (hv : (x.val s).natAbs < 2 ^ Y) : Step (.ins (.mov (.reg d) x)) s (s.setReg d (x.val s)) (U Y W) := by
  have := acc_le hd hv
  refine ⟨rfl, ?_⟩
  simp only [run_ins, Ins.run, Dst.cost, U]
  omega

theorem Step.op {d : ℕ} (o : Op) {x y : Arg} {s : St} (hd : d < 2 ^ Y) (hx : x.cost s ≤ 2 * Y + 1)
    (hy : y.cost s ≤ 2 * Y + 1) (hxv : (x.val s).natAbs < 2 ^ Y) (hyv : (y.val s).natAbs < 2 ^ Y)
    (hv : (o.app (x.val s) (y.val s)).natAbs < 2 ^ Y) :
    Step (.ins (.op o (.reg d) x y)) s (s.setReg d (o.app (x.val s) (y.val s))) (U Y W) := by
  have h1 := acc_le hd hv
  have h2 := cI_le_cB hxv hyv
  refine ⟨rfl, ?_⟩
  simp only [run_ins, Ins.run, Dst.cost, U]
  omega

theorem Step.store {A r : ℕ} {x : Arg} {s : St} (hA : A < 2 ^ Y) (hr : r < 2 ^ Y)
    (hrv : (s.reg r).natAbs < 2 ^ Y) (hx : x.cost s ≤ 2 * Y + 1) (hv : (x.val s).natAbs < 2 ^ Y) :
    Step (.ins (.mov (.idx A r) x)) s (s.setArr A (s.reg r).toNat (x.val s)) (U Y W) := by
  have h1 := acc_le hr hrv
  have h2 := Nat.size_le.2 hA
  have h3 : (s.reg r).toNat < 2 ^ Y := lt_of_le_of_lt (by omega) hrv
  have h4 := acc_le h3 hv
  refine ⟨rfl, ?_⟩
  simp only [run_ins, Ins.run, Dst.cost, U]
  omega

/-- The three emits of one gate. -/
theorem Step.emit3 {t x y w : Arg} {s : St} (ht : t.cost s ≤ 2 * Y + 1) (hx : x.cost s ≤ 2 * Y + 1)
    (hy : y.cost s ≤ 2 * Y + 1) (hw : w.cost s ≤ 2 * Y + 1) (hW : (w.val s).toNat ≤ W) :
    Step (emitG t x y w) s { s with out := s.out ++ (bitsN 3 (t.val s).toNat ++
      (bitsN (w.val s).toNat (x.val s).toNat ++ bitsN (w.val s).toNat (y.val s).toNat)) } (3 * U Y W) := by
  have := cB_ge Y
  refine ⟨by rw [emitG_run], ?_⟩
  rw [emitG_run]
  simp only [U]
  omega

/-- **The mode test**: `p` in emit mode (register `3` = 1), nothing in count mode. -/
theorem Step.mode {p : Prog} {s : St} {e : Bool} {w : List Bool} {T : ℕ} (hY : 2 ≤ Y)
    (h3 : s.reg 3 = if e then 1 else 0) (hp : e = true → Step p s { s with out := s.out ++ w } T) :
    Step (.ite (.reg 3) p .skip) s { s with out := s.out ++ (if e then w else []) } (U Y W + T) := by
  have hY4 : (4 : ℕ) ≤ 2 ^ Y := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hY
  have hc : (Arg.reg 3).cost s ≤ 2 * Y + 1 := cost_reg (by omega) (by rw [h3]; split <;> simp only [Int.natAbs_one, Int.natAbs_zero] <;> omega)
  cases e with
  | true =>
    have := Step.ite_pos (q := .skip) (by simp only [Arg.val, h3]; simp) hc (hp rfl)
    show Step _ s { s with out := s.out ++ w } _
    exact this.mono (by simp only [U]; omega)
  | false =>
    have := Step.ite_neg (p := p) (by simp only [Arg.val, h3]; simp) hc (Step.skip s)
    show Step _ s { s with out := s.out ++ [] } _
    rw [out_eq_self]
    exact this.mono (by simp only [U]; omega)

end Ins

/-! ### The tape of a list of gates -/

theorem tapeOf_nil (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) : tapeOf e v kr B tab [] = [] := by
  unfold tapeOf; split <;> rfl

export _root_.LinearQuerySynthesis.IBC.B1a (tapeOf_append)


export _root_.LinearQuerySynthesis.IBC.B1a (tapeOf_one)

/-! ### The context -/

theorem ECtx.frame : type_of% @_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame :=
  @_root_.LinearQuerySynthesis.IBC.B1a.ECtx.frame

theorem pow_succ' (Z : ℕ) : (2 : ℕ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring

/-! ### Relocation -/

/-- **Relocation**: `d := relocS tab kr B (reg x)`, scratch `t`. -/
def relM (x d t : ℕ) : Prog :=
  .seq (.ins (.op .lt (.reg t) (.reg x) (.reg 1)))
    (.ite (.reg t) (.ins (.mov (.reg d) (.idx 0 x)))
      (.seq (.ins (.op .sub (.reg d) (.reg x) (.reg 1))) (.ins (.op .add (.reg d) (.reg d) (.reg 2)))))

export _root_.LinearQuerySynthesis.IBC.B1a (relocS_lt')

theorem relM_spec {Z W x d t kr B tx : ℕ} {tab : ℕ → ℕ} {s : St}
    (hx : s.reg x = tx) (h1 : s.reg 1 = kr) (h2 : s.reg 2 = B)
    (htab : ∀ t' < kr, s.arr 0 t' = tab t' ∧ tab t' < 2 ^ Z)
    (htx : tx < 2 ^ Z) (hkr : kr < 2 ^ Z) (hB : B < 2 ^ Z)
    (hxn : x < 2 ^ (Z + 1)) (hdn : d < 2 ^ (Z + 1)) (htn : t < 2 ^ (Z + 1))
    (hxt : x ≠ t) (hdt : d ≠ t) (ht1 : t ≠ 1) (hd1 : 1 ≠ d) (hd2 : 2 ≠ d) (ht2 : 2 ≠ t) :
    ∃ s', Step (relM x d t) s s' (4 * U (Z + 1) W) ∧ s'.reg d = (relocS tab kr B tx : ℕ) ∧ s'.arr = s.arr ∧
      s'.out = s.out ∧ ∀ r, r ≠ d → r ≠ t → s'.reg r = s.reg r := by
  have hP := pow_succ' Z
  have hU : 2 * (Z + 1) + 2 ≤ U (Z + 1) W := by simp only [U]; omega
  have c1 : (Arg.reg 1).cost s ≤ 2 * (Z + 1) + 1 := cost_reg (by omega) (by rw [h1]; simp; omega)
  have cx : (Arg.reg x).cost s ≤ 2 * (Z + 1) + 1 := cost_reg hxn (by rw [hx]; simp; omega)
  have st1 := Step.op (W := W) (d := t) .lt (x := .reg x) (y := .reg 1) (s := s) htn cx c1
    (by simp only [Arg.val, hx]; simp; omega) (by simp only [Arg.val, h1]; simp; omega)
    (by simp only [Arg.val, hx, h1, Op.app]; split <;> simp)
  set s1 := s.setReg t (Op.app .lt ((Arg.reg x).val s) ((Arg.reg 1).val s)) with hs1
  have q1 : ∀ r, r ≠ t → s1.reg r = s.reg r := fun r hr => reg_set_ne _ _ hr
  have ct : ∀ u : ℤ, u.natAbs ≤ 1 → s1.reg t = u → (Arg.reg t).cost s1 ≤ 2 * (Z + 1) + 1 :=
    fun u hu he => cost_reg htn (by rw [he]; omega)
  by_cases hlt : tx < kr
  · have hv1 : s1.reg t = 1 := by
      rw [hs1, reg_set_self]; simp only [Arg.val, hx, h1, Op.app]; simp [hlt]
    have ha : (s1.arr 0 (s1.reg x).toNat) = tab tx := by
      rw [arr_set, q1 x hxt, hx, Int.toNat_natCast]; exact (htab tx hlt).1
    have st2 := Step.mov (W := W) (d := d) (x := .idx 0 x) (s := s1) hdn
      (cost_idx (by omega) hxn (by rw [q1 x hxt, hx]; simp; omega)
        (by rw [ha]; have := (htab tx hlt).2; simp; omega))
      (by simp only [Arg.val]; rw [ha]; have := (htab tx hlt).2; simp; omega)
    have st := st1.seq (Step.ite_pos (q := .seq (.ins (.op .sub (.reg d) (.reg x) (.reg 1)))
      (.ins (.op .add (.reg d) (.reg d) (.reg 2)))) (by simp only [Arg.val]; rw [hv1]; simp)
      (ct 1 (by simp) hv1) st2)
    refine ⟨_, st.mono (by omega), ?_, by simp [hs1], by simp [hs1], fun r hr ht => ?_⟩
    · rw [reg_set_self]; simp only [Arg.val]; rw [ha, relocS_lt hlt]
    · rw [reg_set_ne _ _ hr, q1 r ht]
  · have hv1 : s1.reg t = 0 := by
      rw [hs1, reg_set_self]; simp only [Arg.val, hx, h1, Op.app]; simp [hlt]
    have hx1 : s1.reg x = tx := by rw [q1 x hxt, hx]
    have h11 : s1.reg 1 = kr := by rw [q1 1 (by omega), h1]
    have h21 : s1.reg 2 = B := by rw [q1 2 (by omega), h2]
    have st2 := Step.op (W := W) (d := d) .sub (x := .reg x) (y := .reg 1) (s := s1) hdn
      (cost_reg hxn (by rw [hx1]; simp; omega)) (cost_reg (by omega) (by rw [h11]; simp; omega))
      (by simp only [Arg.val, hx1]; simp; omega) (by simp only [Arg.val, h11]; simp; omega)
      (by simp only [Arg.val, hx1, h11, Op.app]; omega)
    set s2 := s1.setReg d (Op.app .sub ((Arg.reg x).val s1) ((Arg.reg 1).val s1)) with hs2
    have hd2v : s2.reg d = (tx : ℤ) - kr := by rw [hs2, reg_set_self]; simp only [Arg.val, hx1, h11, Op.app]
    have h22 : s2.reg 2 = B := by rw [hs2, reg_set_ne _ _ hd2, h21]
    have st3 := Step.op (W := W) (d := d) .add (x := .reg d) (y := .reg 2) (s := s2) hdn
      (cost_reg hdn (by rw [hd2v]; omega)) (cost_reg (by omega) (by rw [h22]; simp; omega))
      (by simp only [Arg.val, hd2v]; omega) (by simp only [Arg.val, h22]; simp; omega)
      (by simp only [Arg.val, hd2v, h22, Op.app]; omega)
    have st := st1.seq (Step.ite_neg (p := .ins (.mov (.reg d) (.idx 0 x))) (by simp only [Arg.val]; rw [hv1]; simp)
      (ct 0 (by simp) hv1) (st2.seq st3))
    refine ⟨_, st.mono (by omega), ?_, by simp [hs1, hs2], by simp [hs1, hs2], fun r hr ht => ?_⟩
    · rw [reg_set_self]; simp only [Arg.val, hd2v, h22, Op.app]
      have hle : kr ≤ tx := Nat.le_of_not_lt hlt
      unfold relocS; simp only [hlt, ↓reduceIte]; push_cast [Nat.cast_sub hle]; ring
    · rw [reg_set_ne _ _ hr, reg_set_ne _ _ hr, q1 r ht]

/-! ### Gates -/

/-- The increment of the gate counter. -/
def incM (b : ℕ) : Prog := .ins (.op .add (.reg b) (.reg b) (.imm 1))

theorem incM_spec {Z W b k : ℕ} {s : St} (hb : b < 2 ^ (Z + 1)) (hk : s.reg b = k) (hk1 : k + 1 < 2 ^ Z) :
    Step (incM b) s (s.setReg b (k + 1 : ℕ)) (U (Z + 1) W) := by
  have hP := pow_succ' Z
  have := Step.op (W := W) (d := b) .add (x := .reg b) (y := .imm 1) (s := s) hb
    (cost_reg hb (by rw [hk]; simp; omega)) (cost_imm (natAbs_lit 1 (by omega)))
    (by simp only [Arg.val, hk]; simp; omega) (natAbs_lit 1 (by omega)) (by simp only [Arg.val, hk, Op.app]; omega)
  simp only [Arg.val, hk, Op.app] at this
  push_cast
  exact this


/-! ### Loops -/

export _root_.LinearQuerySynthesis.IBC.B1a (iter_inv)

export _root_.LinearQuerySynthesis.IBC.B1a (rep_inv)

end W11aeT

end IBC

end LinearQuerySynthesis
