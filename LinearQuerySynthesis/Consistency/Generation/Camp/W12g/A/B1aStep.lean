import LinearQuerySynthesis.Consistency.Generation.Camp.W1ga.AEv
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.Emit
--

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

namespace B1a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### States -/

theorem reg_set_self : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same

theorem reg_set_ne : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne

@[simp] theorem arr_set : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr
@[simp] theorem out_set : type_of% @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out :=
  @_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out
@[simp] theorem reg_setArr (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).reg = s.reg := rfl
@[simp] theorem out_setArr (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).out = s.out := rfl

theorem set_set (s : St) (d : ℕ) (x y : ℤ) : (s.setReg d x).setReg d y = s.setReg d y := by
  simp [St.setReg]

theorem arr_setArr_self (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).arr A i = x := by
  simp [St.setArr]

theorem arr_setArr_ne (s : St) {A i B j : ℕ} (x : ℤ) (h : B ≠ A ∨ j ≠ i) :
    (s.setArr A i x).arr B j = s.arr B j := by
  rcases h with h | h
  · simp [St.setArr, Function.update_of_ne h]
  · by_cases hB : B = A
    · subst hB; simp [St.setArr, Function.update_of_ne h]
    · simp [St.setArr, Function.update_of_ne hB]

theorem arr_setArr_other (s : St) {A B : ℕ} (i : ℕ) (x : ℤ) (h : B ≠ A) : (s.setArr A i x).arr B = s.arr B := by
  simp [St.setArr, Function.update_of_ne h]

theorem out_eq_self (s : St) : { s with out := s.out ++ ([] : List Bool) } = s := by
  cases s; simp

/-! ### Exact steps -/

/-- The budget of one step at width `Y` and emit length `W`. -/
def U (Y W : ℕ) : ℕ := cB Y + 7 * Y + W + 4

theorem cB_ge (Y : ℕ) : 4 ≤ cB Y  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.W1ga.cB_ge, *]

theorem natAbs_lit {Y : ℕ} (k : ℕ) (hk : k < 2 ^ Y) : (k : ℤ).natAbs < 2 ^ Y  := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.AEMz.natAbs_lt, *]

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

theorem cost_reg {r : ℕ} {s : St} (hr : r < 2 ^ Y) (hv : (s.reg r).natAbs < 2 ^ Y) :
    (Arg.reg r).cost s ≤ 2 * Y + 1 := by
  have := acc_le hr hv; simp only [Arg.cost]; omega

theorem cost_imm {k : ℤ} {s : St} (hk : k.natAbs < 2 ^ Y) : (Arg.imm k).cost s ≤ 2 * Y + 1 := by
  have := Nat.size_le.2 hk; simp only [Arg.cost]; omega

theorem cost_idx {A r : ℕ} {s : St} (hA : A < 2 ^ Y) (hr : r < 2 ^ Y) (hv : (s.reg r).natAbs < 2 ^ Y)
    (hc : (s.arr A (s.reg r).toNat).natAbs < 2 ^ Y) : (Arg.idx A r).cost s ≤ 5 * Y + 2 := by
  have h1 := acc_le hr hv
  have h2 := Nat.size_le.2 hA
  have h3 : (s.reg r).toNat < 2 ^ Y := lt_of_le_of_lt (by omega) hv
  have h4 := acc_le h3 hc
  simp only [Arg.cost]; omega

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


theorem tapeOf_append (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (gs hs : List Gt) :
    tapeOf e v kr B tab (gs ++ hs) = tapeOf e v kr B tab gs ++ tapeOf e v kr B tab hs := by
  unfold tapeOf; split <;> simp [List.map_append, List.flatMap_append]

theorem tapeOf_cons (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (g : Gt) (gs : List Gt) :
    tapeOf e v kr B tab (g :: gs) = tapeOf e v kr B tab [g] ++ tapeOf e v kr B tab gs := by
  rw [← tapeOf_append]; rfl

theorem tapeOf_one (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) (g : Gt) :
    tapeOf e v kr B tab [g] = if e then Kill.gateBits v (g.reloc (relocS tab kr B)) else [] := by
  unfold tapeOf; split <;> simp

/-! ### The context -/

theorem ECtx.frame {Z v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s s' : St} (h : ECtx Z s v kr B tab e)
    (hr : ∀ r < 4, s'.reg r = s.reg r) (ha : s'.arr 0 = s.arr 0) : ECtx Z s' v kr B tab e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [hr 0 (by omega)]; exact h0, by rw [hr 1 (by omega)]; exact h1, by rw [hr 2 (by omega)]; exact h2,
    by rw [hr 3 (by omega)]; exact h3, fun t ht => by rw [ha]; exact h4 t ht, h5, h6, h7⟩

theorem pow_succ' (Z : ℕ) : (2 : ℕ) ^ (Z + 1) = 2 * 2 ^ Z := by rw [pow_succ]; ring

/-! ### Relocation -/

/-- **Relocation**: `d := relocS tab kr B (reg x)`, scratch `t`. -/
def relM (x d t : ℕ) : Prog :=
  .seq (.ins (.op .lt (.reg t) (.reg x) (.reg 1)))
    (.ite (.reg t) (.ins (.mov (.reg d) (.idx 0 x)))
      (.seq (.ins (.op .sub (.reg d) (.reg x) (.reg 1))) (.ins (.op .add (.reg d) (.reg d) (.reg 2)))))

theorem relocS_lt' {tab : ℕ → ℕ} {kr B t Z : ℕ} (hB : B < 2 ^ Z) (ht : t < 2 ^ Z)
    (htab : ∀ t' < kr, tab t' < 2 ^ Z) : relocS tab kr B t < 2 ^ (Z + 1) := by
  rw [pow_succ']
  unfold relocS
  split
  · have := htab t (by assumption); omega
  · omega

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
  have q1 : ∀ r, r ≠ t → s1.reg r = s.reg r := fun r hr => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr
  have ct : ∀ u : ℤ, u.natAbs ≤ 1 → s1.reg t = u → (Arg.reg t).cost s1 ≤ 2 * (Z + 1) + 1 :=
    fun u hu he => cost_reg htn (by rw [he]; omega)
  by_cases hlt : tx < kr
  · have hv1 : s1.reg t = 1 := by
      rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; simp only [Arg.val, hx, h1, Op.app]; simp [hlt]
    have ha : (s1.arr 0 (s1.reg x).toNat) = tab tx := by
      rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr, q1 x hxt, hx, Int.toNat_natCast]; exact (htab tx hlt).1
    have st2 := Step.mov (W := W) (d := d) (x := .idx 0 x) (s := s1) hdn
      (cost_idx (by omega) hxn (by rw [q1 x hxt, hx]; simp; omega)
        (by rw [ha]; have := (htab tx hlt).2; simp; omega))
      (by simp only [Arg.val]; rw [ha]; have := (htab tx hlt).2; simp; omega)
    have st := st1.seq (Step.ite_pos (q := .seq (.ins (.op .sub (.reg d) (.reg x) (.reg 1)))
      (.ins (.op .add (.reg d) (.reg d) (.reg 2)))) (by simp only [Arg.val]; rw [hv1]; simp)
      (ct 1 (by simp) hv1) st2)
    refine ⟨_, st.mono (by omega), ?_, by simp [hs1], by simp [hs1], fun r hr ht => ?_⟩
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; simp only [Arg.val]; rw [ha, relocS_lt hlt]
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr, q1 r ht]
  · have hv1 : s1.reg t = 0 := by
      rw [hs1, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; simp only [Arg.val, hx, h1, Op.app]; simp [hlt]
    have hx1 : s1.reg x = tx := by rw [q1 x hxt, hx]
    have h11 : s1.reg 1 = kr := by rw [q1 1 (by omega), h1]
    have h21 : s1.reg 2 = B := by rw [q1 2 (by omega), h2]
    have st2 := Step.op (W := W) (d := d) .sub (x := .reg x) (y := .reg 1) (s := s1) hdn
      (cost_reg hxn (by rw [hx1]; simp; omega)) (cost_reg (by omega) (by rw [h11]; simp; omega))
      (by simp only [Arg.val, hx1]; simp; omega) (by simp only [Arg.val, h11]; simp; omega)
      (by simp only [Arg.val, hx1, h11, Op.app]; omega)
    set s2 := s1.setReg d (Op.app .sub ((Arg.reg x).val s1) ((Arg.reg 1).val s1)) with hs2
    have hd2v : s2.reg d = (tx : ℤ) - kr := by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; simp only [Arg.val, hx1, h11, Op.app]
    have h22 : s2.reg 2 = B := by rw [hs2, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hd2, h21]
    have st3 := Step.op (W := W) (d := d) .add (x := .reg d) (y := .reg 2) (s := s2) hdn
      (cost_reg hdn (by rw [hd2v]; omega)) (cost_reg (by omega) (by rw [h22]; simp; omega))
      (by simp only [Arg.val, hd2v]; omega) (by simp only [Arg.val, h22]; simp; omega)
      (by simp only [Arg.val, hd2v, h22, Op.app]; omega)
    have st := st1.seq (Step.ite_neg (p := .ins (.mov (.reg d) (.idx 0 x))) (by simp only [Arg.val]; rw [hv1]; simp)
      (ct 0 (by simp) hv1) (st2.seq st3))
    refine ⟨_, st.mono (by omega), ?_, by simp [hs1, hs2], by simp [hs1, hs2], fun r hr ht => ?_⟩
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]; simp only [Arg.val, hd2v, h22, Op.app]
      have hle : kr ≤ tx := Nat.le_of_not_lt hlt
      unfold relocS; simp only [hlt, ↓reduceIte]; push_cast [Nat.cast_sub hle]; ring
    · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hr, q1 r ht]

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

/-- **A gate on two wires** (registers `x`, `y`), tag `tg`. -/
def gate2M (b tg x y : ℕ) : Prog :=
  .seq (relM x (b + 7) (b + 6)) (.seq (relM y (b + 8) (b + 6))
    (.seq (.ite (.reg 3) (emitG (.imm tg) (.reg (b + 7)) (.reg (b + 8)) (.reg 0)) .skip) (incM b)))

/-- **A `not` gate** on the wire in register `x`. -/
def gate1M (b x : ℕ) : Prog :=
  .seq (relM x (b + 7) (b + 6))
    (.seq (.ite (.reg 3) (emitG (.imm 2) (.reg (b + 7)) (.imm 0) (.reg 0)) .skip) (incM b))

/-- **A constant gate**, its bit in register `x`. -/
def gate0M (b x : ℕ) : Prog :=
  .seq (.ite (.reg 3) (emitG (.reg x) (.imm 0) (.imm 0) (.reg 0)) .skip) (incM b)

/-- What a gate macro leaves: the tape of the gate appended, the arrays kept, the counter advanced, the
registers outside the counter and the scratch kept. -/
def GateOut (v kr B : ℕ) (tab : ℕ → ℕ) (e : Bool) (b k : ℕ) (g : Gt) (s s' : St) : Prop :=
  s'.out = s.out ++ tapeOf e v kr B tab [g] ∧ s'.arr = s.arr ∧ s'.reg b = ((k + 1 : ℕ) : ℤ) ∧
    ∀ r, r ≠ b → r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s'.reg r = s.reg r

theorem gate2M_spec {Z b tg x y v kr B k tx ty : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St} (g : Gt)
    (hg : ∀ σ : ℕ → ℕ, Kill.gateBits v (g.reloc σ) = bitsN 3 tg ++ (bitsN v (σ tx) ++ bitsN v (σ ty)))
    (hc : ECtx Z s v kr B tab e) (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1)) (htg : tg < 8) (hZ : 3 ≤ Z)
    (hx : s.reg x = tx) (hy : s.reg y = ty) (htx : tx < 2 ^ Z) (hty : ty < 2 ^ Z)
    (hxn : x < 2 ^ (Z + 1)) (hyn : y < 2 ^ (Z + 1)) (hx6 : x ≠ b + 6) (hy6 : y ≠ b + 6) (hy7 : y ≠ b + 7)
    (hk : s.reg b = k) (hk1 : k + 1 < 2 ^ Z) :
    ∃ s', Step (gate2M b tg x y) s s' (13 * U (Z + 1) v) ∧ GateOut v kr B tab e b k g s s' := by
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have hP := pow_succ' Z
  have hZ8 : (8 : ℕ) ≤ 2 ^ Z := by
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) hZ
  obtain ⟨s1, st1, r1, a1, o1, f1⟩ := relM_spec (W := v) (x := x) (d := b + 7) (t := b + 6) hx h1 h2 htab htx hkr
    hB hxn (by omega) (by omega) hx6 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hy1 : s1.reg y = ty := by rw [f1 y hy7 hy6, hy]
  obtain ⟨s2, st2, r2, a2, o2, f2⟩ := relM_spec (W := v) (x := y) (d := b + 8) (t := b + 6) hy1
    (by rw [f1 1 (by omega) (by omega), h1]) (by rw [f1 2 (by omega) (by omega), h2]) (by rw [a1]; exact htab)
    hty hkr hB hyn (by omega) (by omega) hy6 (by omega) (by omega) (by omega) (by omega) (by omega)
  have g2 : ∀ r, r ≠ b + 6 → r ≠ b + 7 → r ≠ b + 8 → s2.reg r = s.reg r := fun r a b' c =>
    by rw [f2 r c a, f1 r b' a]
  have htab' : ∀ t' < kr, tab t' < 2 ^ Z := fun t' ht => (htab t' ht).2
  have r27 : s2.reg (b + 7) = (relocS tab kr B tx : ℕ) := by rw [f2 _ (by omega) (by omega), r1]
  have hσx := relocS_lt' hB htx htab'
  have hσy := relocS_lt' hB hty htab'
  have g20 : s2.reg 0 = v := by rw [g2 0 (by omega) (by omega) (by omega), h0]
  have g23 : s2.reg 3 = if e then 1 else 0 := by rw [g2 3 (by omega) (by omega) (by omega), h3]
  have g2b : s2.reg b = k := by rw [g2 b (by omega) (by omega) (by omega), hk]
  have e3 := Step.emit3 (Y := Z + 1) (W := v) (t := .imm tg) (x := .reg (b + 7)) (y := .reg (b + 8))
    (w := .reg 0) (s := s2) (cost_imm (natAbs_lit tg (by omega))) (cost_reg (by omega) (by rw [r27]; simp; omega))
    (cost_reg (by omega) (by rw [r2]; simp; omega)) (cost_reg (by omega) (by rw [g20]; simp; omega))
    (by simp only [Arg.val]; rw [g20]; simp)
  have eb : bitsN 3 ((Arg.imm (tg : ℤ)).val s2).toNat ++ (bitsN ((Arg.reg 0).val s2).toNat
      ((Arg.reg (b + 7)).val s2).toNat ++ bitsN ((Arg.reg 0).val s2).toNat ((Arg.reg (b + 8)).val s2).toNat) =
      Kill.gateBits v (g.reloc (relocS tab kr B)) := by
    rw [hg]; simp only [Arg.val]; rw [g20, r27, r2]; simp
  rw [eb] at e3
  have stm := Step.mode (Y := Z + 1) (W := v) (p := emitG (.imm tg) (.reg (b + 7)) (.reg (b + 8)) (.reg 0))
    (e := e) (by omega) g23 (fun _ => e3)
  have st4 := incM_spec (W := v) (s := { s2 with out := s2.out ++ (if e then Kill.gateBits v
    (g.reloc (relocS tab kr B)) else []) }) (b := b) (k := k) (by omega)
    (by show s2.reg b = _; exact g2b) hk1
  refine ⟨_, (st1.seq (st2.seq (stm.seq st4))).mono (by omega), ?_, ?_, ?_, fun r hb h6 h7 h8 => ?_⟩
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o2, o1, tapeOf_one]
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a2, a1]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hb]; exact g2 r h6 h7 h8

theorem gate1M_spec {Z b x v kr B k tx : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    (hc : ECtx Z s v kr B tab e) (hb8 : 8 ≤ b) (hbn : b + 16 < 2 ^ (Z + 1)) (hZ : 3 ≤ Z)
    (hx : s.reg x = tx) (htx : tx < 2 ^ Z) (hxn : x < 2 ^ (Z + 1)) (hx6 : x ≠ b + 6)
    (hk : s.reg b = k) (hk1 : k + 1 < 2 ^ Z) :
    ∃ s', Step (gate1M b x) s s' (9 * U (Z + 1) v) ∧ GateOut v kr B tab e b k (.not tx) s s' := by
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have hP := pow_succ' Z
  obtain ⟨s1, st1, r1, a1, o1, f1⟩ := relM_spec (W := v) (x := x) (d := b + 7) (t := b + 6) hx h1 h2 htab htx hkr
    hB hxn (by omega) (by omega) hx6 (by omega) (by omega) (by omega) (by omega) (by omega)
  have htab' : ∀ t' < kr, tab t' < 2 ^ Z := fun t' ht => (htab t' ht).2
  have hσx := relocS_lt' hB htx htab'
  have g1 : ∀ r, r ≠ b + 6 → r ≠ b + 7 → s1.reg r = s.reg r := fun r a b' => f1 r b' a
  have g10 : s1.reg 0 = v := by rw [g1 0 (by omega) (by omega), h0]
  have g13 : s1.reg 3 = if e then 1 else 0 := by rw [g1 3 (by omega) (by omega), h3]
  have g1b : s1.reg b = k := by rw [g1 b (by omega) (by omega), hk]
  have e3 := Step.emit3 (Y := Z + 1) (W := v) (t := .imm 2) (x := .reg (b + 7)) (y := .imm 0)
    (w := .reg 0) (s := s1) (cost_imm (natAbs_lit 2 (by omega))) (cost_reg (by omega) (by rw [r1]; simp; omega))
    (cost_imm (natAbs_lit 0 (by omega))) (cost_reg (by omega) (by rw [g10]; simp; omega))
    (by simp only [Arg.val]; rw [g10]; simp)
  have eb : bitsN 3 ((Arg.imm (2 : ℤ)).val s1).toNat ++ (bitsN ((Arg.reg 0).val s1).toNat
      ((Arg.reg (b + 7)).val s1).toNat ++ bitsN ((Arg.reg 0).val s1).toNat ((Arg.imm 0).val s1).toNat) =
      Kill.gateBits v ((Gt.not tx).reloc (relocS tab kr B)) := by
    simp only [Arg.val]; rw [g10, r1]; simp [Kill.gateBits, Gt.reloc, ProductSerial.fields]
  rw [eb] at e3
  have stm := Step.mode (Y := Z + 1) (W := v) (p := emitG (.imm 2) (.reg (b + 7)) (.imm 0) (.reg 0))
    (e := e) (by omega) g13 (fun _ => e3)
  have st4 := incM_spec (W := v) (s := { s1 with out := s1.out ++ (if e then Kill.gateBits v
    ((Gt.not tx).reloc (relocS tab kr B)) else []) }) (b := b) (k := k) (by omega)
    (by show s1.reg b = _; exact g1b) hk1
  refine ⟨_, (st1.seq (stm.seq st4)).mono (by omega), ?_, ?_, ?_, fun r hb h6 h7 _ => ?_⟩
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [o1, tapeOf_one]
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]; rw [a1]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hb]; exact g1 r h6 h7

theorem gate0M_spec {Z b x v kr B k c : ℕ} {tab : ℕ → ℕ} {e : Bool} {s : St}
    (hc : ECtx Z s v kr B tab e) (hbn : b + 16 < 2 ^ (Z + 1)) (hZ : 3 ≤ Z)
    (hx : s.reg x = c) (hc2 : c < 2) (hxn : x < 2 ^ (Z + 1))
    (hk : s.reg b = k) (hk1 : k + 1 < 2 ^ Z) :
    ∃ s', Step (gate0M b x) s s' (5 * U (Z + 1) v) ∧ GateOut v kr B tab e b k (.const (c : ZMod 2)) s s' := by
  obtain ⟨h0, h1, h2, h3, htab, hv, hkr, hB⟩ := hc
  have hP := pow_succ' Z
  have e3 := Step.emit3 (Y := Z + 1) (W := v) (t := .reg x) (x := .imm 0) (y := .imm 0)
    (w := .reg 0) (s := s) (cost_reg hxn (by rw [hx]; simp; omega)) (cost_imm (natAbs_lit 0 (by omega)))
    (cost_imm (natAbs_lit 0 (by omega))) (cost_reg (by omega) (by rw [h0]; simp; omega)) (by simp only [Arg.val]; rw [h0]; simp)
  have eb : bitsN 3 ((Arg.reg x).val s).toNat ++ (bitsN ((Arg.reg 0).val s).toNat
      ((Arg.imm 0).val s).toNat ++ bitsN ((Arg.reg 0).val s).toNat ((Arg.imm 0).val s).toNat) =
      Kill.gateBits v ((Gt.const (c : ZMod 2)).reloc (relocS tab kr B)) := by
    simp only [Arg.val]; rw [h0, hx]
    simp only [Kill.gateBits, Gt.reloc, ProductSerial.fields, ZMod.val_natCast, Nat.mod_eq_of_lt hc2]
    simp
  rw [eb] at e3
  have stm := Step.mode (Y := Z + 1) (W := v) (p := emitG (.reg x) (.imm 0) (.imm 0) (.reg 0))
    (e := e) (by omega) h3 (fun _ => e3)
  have st4 := incM_spec (W := v) (s := { s with out := s.out ++ (if e then Kill.gateBits v
    ((Gt.const (c : ZMod 2)).reloc (relocS tab kr B)) else []) }) (b := b) (k := k) (by omega) hk hk1
  refine ⟨_, (stm.seq st4).mono (by omega), ?_, ?_, ?_, fun r hb _ _ _ => ?_⟩
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_out]; rw [tapeOf_one]
  · simp only [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_same]
  · rw [_root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne _ _ hb]

/-! ### Loops -/

/-- **The loop rule** with an indexed invariant and a bound per iteration. -/
theorem iter_inv (f : St → Cnt St) (c T m : ℕ) (I : ℕ → St → Prop)
    (hstep : ∀ i t, i < m → I i t → I (i + 1) (f t).val ∧ (f t).cost ≤ T) :
    ∀ j s, j ≤ m → I (m - j) s → I m (iter f c j s).val ∧ (iter f c j s).cost ≤ j * (c + T)
  | 0, s, _, h => ⟨by rw [Nat.sub_zero] at h; exact h, by simp [iter]⟩
  | j + 1, s, hj, h => by
    obtain ⟨a1, a2⟩ := hstep (m - (j + 1)) s (by omega) h
    have e : m - (j + 1) + 1 = m - j := by omega
    rw [e] at a1
    obtain ⟨b1, b2⟩ := iter_inv f c T m I hstep j _ (by omega) a1
    refine ⟨by rw [iter_succ_val]; exact b1, ?_⟩
    rw [iter_succ_cost, Nat.succ_mul]
    omega

theorem rep_inv {Y r m T : ℕ} {p : Prog} {s : St} (I : ℕ → St → Prop) (hY : 1 ≤ Y) (hr : r < 2 ^ Y) (hm : s.reg r = m)
    (hmY : m < 2 ^ Y) (h0 : I 0 s) (hstep : ∀ i t, i < m → I i t → I (i + 1) (p.run t).val ∧ (p.run t).cost ≤ T) :
    I m ((Prog.rep (.reg r) p).run s).val ∧ ((Prog.rep (.reg r) p).run s).cost ≤ 2 * Y + 2 + m * (cB Y + T) := by
  have hmv : ((Arg.reg r).val s).toNat = m := by simp only [Arg.val, hm]; simp
  have hc := cost_reg (s := s) hr (by rw [hm]; simp; omega)
  have h1 : (1 : ℕ) < 2 ^ Y :=
    calc (1 : ℕ) < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) hY
  have hcN : cN m 1 ≤ cB Y := cN_le_cB hmY h1
  obtain ⟨a1, a2⟩ := iter_inv p.run (cN m 1) T m I hstep m s le_rfl (by simpa using h0)
  refine ⟨by rw [run_rep_val, hmv]; exact a1, ?_⟩
  rw [run_rep_cost, hmv]
  have : m * (cN m 1 + T) ≤ m * (cB Y + T) := Nat.mul_le_mul_left _ (by omega)
  omega

end B1a

end IBC

end LinearQuerySynthesis
