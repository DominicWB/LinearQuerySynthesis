import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.AEMz
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces

set_option autoImplicit false

/-! # Unit, register blocks of the instruction layer at the small width -/

namespace LinearQuerySynthesis

namespace IBC

namespace B2V

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-! ### Register instructions -/





/-- **A register instruction**: a move, an operation on two registers, an operation on a register and a
literal. -/
inductive RI where
  | mv (d x : ℕ)
  | op (o : Op) (d x y : ℕ)
  | opi (o : Op) (d x : ℕ) (k : ℤ)

/-- The machine instruction. -/
def RI.ins : RI → Ins
  | .mv d x => .mov (.reg d) (.reg x)
  | .op o d x y => .op o (.reg d) (.reg x) (.reg y)
  | .opi o d x k => .op o (.reg d) (.reg x) (.imm k)

/-- The state after the instruction. -/
def RI.st : RI → St → St
  | .mv d x, s => s.setReg d (s.reg x)
  | .op o d x y, s => s.setReg d (o.app (s.reg x) (s.reg y))
  | .opi o d x k, s => s.setReg d (o.app (s.reg x) k)

theorem RI.run_val (r : RI) (s : St) : (r.ins.run s).val = r.st s := by
  cases r <;> rfl

/-- Names, operands and the result below `2^Z`. -/
def RI.ok (Z : ℕ) (s : St) : RI → Prop
  | .mv d x => d < 2 ^ Z ∧ x < 2 ^ Z ∧ (s.reg x).natAbs < 2 ^ Z
  | .op o d x y => d < 2 ^ Z ∧ x < 2 ^ Z ∧ y < 2 ^ Z ∧ (s.reg x).natAbs < 2 ^ Z ∧
      (s.reg y).natAbs < 2 ^ Z ∧ (o.app (s.reg x) (s.reg y)).natAbs < 2 ^ Z
  | .opi o d x k => d < 2 ^ Z ∧ x < 2 ^ Z ∧ k.natAbs < 2 ^ Z ∧ (s.reg x).natAbs < 2 ^ Z ∧
      (o.app (s.reg x) k).natAbs < 2 ^ Z

theorem acc_le_cB {a : ℕ} {x : ℤ} {Z : ℕ} (ha : a < 2 ^ Z) (hx : x.natAbs < 2 ^ Z) : acc a x ≤ cB Z := by
  have h1 := Nat.size_le.2 ha
  have h2 := Nat.size_le.2 hx
  unfold acc cB
  nlinarith

theorem RI.cost_le {Z : ℕ} {s : St} : ∀ {r : RI}, r.ok Z s → (r.ins.run s).cost ≤ 4 * cB Z
  | .mv d x, ⟨hd, hx, hv⟩ => by
    have := acc_le_cB hx hv
    have := acc_le_cB hd hv
    simp only [RI.ins, Ins.run, Arg.cost, Arg.val, Dst.cost]
    omega
  | .op o d x y, ⟨hd, hx, hy, hvx, hvy, hr⟩ => by
    have := acc_le_cB hx hvx
    have := acc_le_cB hy hvy
    have := acc_le_cB hd hr
    have := cI_le_cB hvx hvy
    simp only [RI.ins, Ins.run, Arg.cost, Arg.val, Dst.cost]
    omega
  | .opi o d x k, ⟨hd, hx, hk, hvx, hr⟩ => by
    have := acc_le_cB hx hvx
    have := acc_le_cB hd hr
    have := cI_le_cB hvx hk
    have h0 : (0 : ℕ) < 2 ^ Z := Nat.two_pow_pos Z
    have := acc_le_cB h0 hk
    simp only [acc, Nat.size_zero] at this
    simp only [RI.ins, Ins.run, Arg.cost, Arg.val, Dst.cost]
    omega

/-- **A block of register instructions.** -/
def rblock (rs : List RI) : Prog := Prog.block (rs.map RI.ins)

theorem rblock_val_cons (r : RI) (rs : List RI) (s : St) :
    ((rblock (r :: rs)).run s).val = ((rblock rs).run (r.st s)).val := by
  show ((rblock rs).run (r.ins.run s).val).val = _
  rw [RI.run_val]

theorem rblock_val_nil (s : St) : ((rblock []).run s).val = s := rfl

/-- Every instruction of the block is small at the state where it runs. -/
def RI.okAll (Z : ℕ) : St → List RI → Prop
  | _, [] => True
  | s, r :: rs => r.ok Z s ∧ RI.okAll Z (r.st s) rs

theorem rblock_cost_le {Z : ℕ} : ∀ (rs : List RI) (s : St), RI.okAll Z s rs →
    ((rblock rs).run s).cost ≤ rs.length * (4 * cB Z)
  | [], _, _ => by simp [rblock, Prog.block]
  | r :: rs, s, ⟨h1, h2⟩ => by
    have c1 := RI.cost_le h1
    have c2 := rblock_cost_le rs (r.st s) h2
    show (r.ins.run s).cost + ((rblock rs).run (r.ins.run s).val).cost ≤ _
    rw [RI.run_val, List.length_cons, add_one_mul]
    omega

/-! ### Frames, words and tapes -/

theorem tapeOf_nil (e : Bool) (v kr B : ℕ) (tab : ℕ → ℕ) : tapeOf e v kr B tab [] = [] := by
  cases e <;> rfl

theorem ECtx.mono {Z Z' : ℕ} {s : St} {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} (h : ECtx Z s v kr B tab e)
    (hZ : Z ≤ Z') : ECtx Z' s v kr B tab e := by
  have hp : 2 ^ Z ≤ 2 ^ Z' := Nat.pow_le_pow_right (by norm_num) hZ
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h0, h1, h2, h3, fun t ht => ⟨(h4 t ht).1, by have := (h4 t ht).2; omega⟩, by omega, by omega,
    by omega⟩

theorem ECtx.frame {Z : ℕ} {s t : St} {v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} (h : ECtx Z s v kr B tab e)
    (hr : ∀ r < 4, t.reg r = s.reg r) (ha : t.arr 0 = s.arr 0) : ECtx Z t v kr B tab e := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun u hu => ?_, h5, h6, h7⟩
  · rw [hr 0 (by norm_num)]; exact h0
  · rw [hr 1 (by norm_num)]; exact h1
  · rw [hr 2 (by norm_num)]; exact h2
  · rw [hr 3 (by norm_num)]; exact h3
  · rw [ha]; exact h4 u hu

theorem Word.frame {s t : St} {o : ℕ} {ws : List ℕ} (h : Word s o ws)
    (ha : ∀ x, o ≤ x → x < o + ws.length → t.arr 1 x = s.arr 1 x) : Word t o ws := by
  intro j hj
  rw [ha (o + j) (by omega) (by omega)]
  exact h j hj

theorem Word.append {s : St} {o : ℕ} {l₁ l₂ : List ℕ} (h₁ : Word s o l₁) (h₂ : Word s (o + l₁.length) l₂) :
    Word s o (l₁ ++ l₂) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases hj1 : j < l₁.length
  · rw [List.getD_append _ _ _ _ hj1]
    exact h₁ j hj1
  · have := h₂ (j - l₁.length) (by omega)
    rw [show o + l₁.length + (j - l₁.length) = o + j by omega] at this
    rw [List.getD_append_right _ _ _ _ (by omega)]
    exact this

theorem Rows.word {s : St} {W m : ℕ} {R : ℕ → List ℕ} (h : Rows s W m R) {i : ℕ} (hi : i < m) :
    (R i).length = W ∧ Word s (i * W) (R i) := h i hi

theorem Rows.frame {s t : St} {W m : ℕ} {R : ℕ → List ℕ} (h : Rows s W m R)
    (ha : ∀ x, x < m * W → t.arr 1 x = s.arr 1 x) : Rows t W m R := by
  intro i hi
  refine ⟨(h i hi).1, Word.frame (h i hi).2 fun x h1 h2 => ha x ?_⟩
  have := (h i hi).1
  have : (i + 1) * W ≤ m * W := Nat.mul_le_mul_right _ hi
  rw [add_one_mul] at this
  omega

/-! ### The precondition and the numeric hypotheses of the instruction layer -/

/-- **The precondition of `B2V`**: the parameters in the registers `b, …, b + 8` (no register `b + 4`) and
the first `m` rows of the word table in array `1`. -/
def PreB2 (b k W z0 z1 m i j : ℕ) (c : ℤ) (R : ℕ → List ℕ) (s : St) : Prop :=
  s.reg b = k ∧ s.reg (b + 1) = W ∧ s.reg (b + 2) = z0 ∧
    s.reg (b + 3) = z1 ∧ s.reg (b + 5) = m ∧ s.reg (b + 6) = i ∧
    s.reg (b + 7) = j ∧ s.reg (b + 8) = c ∧ Rows s W m R

theorem PreB2.frame {b k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s t : St}
    (h : PreB2 b k W z0 z1 m i j c R s) (hr : ∀ r < b + 9, t.reg r = s.reg r)
    (ha : ∀ x, x < m * W → t.arr 1 x = s.arr 1 x) : PreB2 b k W z0 z1 m i j c R t := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Rows.frame h9 ha⟩
  · rw [hr b (by omega)]; exact h0
  · rw [hr (b + 1) (by omega)]; exact h1
  · rw [hr (b + 2) (by omega)]; exact h2
  · rw [hr (b + 3) (by omega)]; exact h3
  · rw [hr (b + 5) (by omega)]; exact h5
  · rw [hr (b + 6) (by omega)]; exact h6
  · rw [hr (b + 7) (by omega)]; exact h7
  · rw [hr (b + 8) (by omega)]; exact h8

/--  The numeric hypotheses the blocks use (inherited, without `c.natAbs < 2^Z` and `W < Z`). -/
structure Hyp (Z b W z0 z1 k m i j : ℕ) (c : ℤ) : Prop where
  hbZ : b < 2 ^ Z
  hmW : (m + 2) * (W + 1) < 2 ^ Z
  hz0 : z0 < 2 ^ Z
  hz1 : z1 < 2 ^ Z
  hk : k < 2 ^ Z

theorem pow6 (Z : ℕ) : 2 ^ (Z + 6) = 64 * 2 ^ Z := by rw [pow_add]; ring

/-- **The bounds used by every block.** -/
theorem Hyp.facts {Z b W z0 z1 k m i j : ℕ} {c : ℤ} (H : Hyp Z b W z0 z1 k m i j c) :
    2 ^ (Z + 6) = 64 * 2 ^ Z ∧ b + 32 < 2 ^ (Z + 6) ∧ W < 2 ^ Z ∧ m < 2 ^ Z ∧
    m * W + W + 1 < 2 ^ Z ∧ 1 ≤ 2 ^ Z := by
  have h6 := pow6 Z
  have e : (m + 2) * (W + 1) = m * W + m + 2 * W + 2 := by ring
  have hmW := H.hmW
  have hbZ := H.hbZ
  have h1 : 1 ≤ 2 ^ Z := Nat.one_le_two_pow
  refine ⟨h6, by omega, by omega, by omega, by omega, h1⟩

/-- Row `i < m` of width `W` lies below `m W`. -/
theorem row_le {i m : ℕ} (W : ℕ) (hi : i < m) : i * W + W ≤ m * W := by
  have h : (i + 1) * W ≤ m * W := Nat.mul_le_mul_right _ hi
  rwa [add_one_mul] at h

/-! ### Frames -/

/-- `t` agrees with `s` on the arrays, the tape and the registers below `b + 16`. -/
def Same (b : ℕ) (s t : St) : Prop := t.arr = s.arr ∧ t.out = s.out ∧ ∀ r < b + 16, t.reg r = s.reg r

theorem Keeps.trans {b a o l o' l' O L : ℕ} {s t u : St} (h₁ : Keeps b a o l s t) (h₂ : Keeps b a o' l' t u)
    (hw₁ : ∀ x, (x < O ∨ O + L ≤ x) → (x < o ∨ o + l ≤ x))
    (hw₂ : ∀ x, (x < O ∨ O + L ≤ x) → (x < o' ∨ o' + l' ≤ x)) : Keeps b a O L s u :=
  ⟨fun j hj => (h₂.1 j hj).trans (h₁.1 j hj), fun A hA h1 => (h₂.2.1 A hA h1).trans (h₁.2.1 A hA h1),
    fun x hx => (h₂.2.2 x (hw₂ x hx)).trans (h₁.2.2 x (hw₁ x hx))⟩

theorem Keeps.mono {b b' a o l : ℕ} {s t : St} (h : Keeps b' a o l s t) (hb : b ≤ b') : Keeps b a o l s t :=
  ⟨fun j hj => h.1 j (by omega), h.2.1, h.2.2⟩

theorem Same.keeps {b a : ℕ} {s t : St} (h : Same b s t) : Keeps b a 0 0 s t :=
  ⟨fun j hj => h.2.2 j (by omega), fun A _ _ => by rw [h.1], fun x _ => by rw [h.1]⟩

theorem keeps_setReg {b a d : ℕ} (s : St) (x : ℤ) (hd : b ≤ d) : Keeps b a 0 0 s (s.setReg d x) :=
  ⟨fun j hj => _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne s x (by omega), fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem Same.preB2 {b k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s t : St} (h : Same b s t)
    (hP : PreB2 b k W z0 z1 m i j c R s) : PreB2 b k W z0 z1 m i j c R t :=
  hP.frame (fun r hr => h.2.2 r (by omega)) (fun x _ => by rw [h.1])

theorem Same.ectx {Z b v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s t : St} (h : Same b s t)
    (hE : ECtx Z s v kr B tab e) : ECtx Z t v kr B tab e :=
  ECtx.frame hE (fun r hr => h.2.2 r (by omega)) (by rw [h.1])

theorem Keeps.preB2 {b a o l k W z0 z1 m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s t : St}
    (h : Keeps (b + 16) a o l s t) (hw : ∀ x, x < m * W → x < o ∨ o + l ≤ x)
    (hP : PreB2 b k W z0 z1 m i j c R s) : PreB2 b k W z0 z1 m i j c R t :=
  hP.frame (fun r hr => h.1 r (by omega)) (fun x hx => h.2.2 x (hw x hx))

theorem Keeps.ectx {Z b a o l v kr B : ℕ} {tab : ℕ → ℕ} {e : Bool} {s t : St} (h : Keeps b a o l s t)
    (hb : 4 ≤ b) (ha : 2 ≤ a) (hE : ECtx Z s v kr B tab e) : ECtx Z t v kr B tab e :=
  ECtx.frame hE (fun r hr => h.1 r (by omega)) (h.2.1 0 (by omega) (by norm_num))

theorem Keeps.word {b a o l o' : ℕ} {ws : List ℕ} {s t : St} (h : Keeps b a o l s t) (hw : Word s o' ws)
    (hd : o' + ws.length ≤ o ∨ o + l ≤ o') : Word t o' ws :=
  Word.frame hw fun x h1 h2 => h.2.2 x (by omega)

/-! ### One move -/

theorem mv1_spec {Z d x : ℕ} (s : St) (hd : d < 2 ^ Z) (hx : x < 2 ^ Z) (hv : (s.reg x).natAbs < 2 ^ Z) :
    ((rblock [.mv d x]).run s).val = s.setReg d (s.reg x) ∧
      ((rblock [.mv d x]).run s).cost ≤ 4 * cB Z := by
  refine ⟨by simp only [rblock_val_cons, rblock_val_nil, RI.st], ?_⟩
  have hok : RI.okAll Z s [.mv d x] := by
    simp only [RI.okAll, RI.ok, and_true]
    exact ⟨hd, hx, hv⟩
  refine (rblock_cost_le _ s hok).trans ?_
  simp

/-! ### The operand blocks of the twins (base register `b + 16`) -/

/-- The adder and subtractor twins: `k`, the carry wire (register `b + q`), `W`, `i W`, `j W`, `m W`. -/
def setAS (b q : ℕ) : Prog := rblock [
  .mv (b + 16) b, .mv (b + 16 + 1) (b + q), .mv (b + 16 + 2) (b + 1),
  .op .mul (b + 16 + 3) (b + 6) (b + 1), .op .mul (b + 16 + 4) (b + 7) (b + 1),
  .op .mul (b + 16 + 5) (b + 5) (b + 1)]

theorem setAS_spec {Z b W z0 z1 k m i j q cv : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s : St}
    (H : Hyp Z b W z0 z1 k m i j c) (hi : i < m) (hj : j < m) (hP : PreB2 b k W z0 z1 m i j c R s) (hq : q < 9)
    (hqv : s.reg (b + q) = cv) (hcv : cv < 2 ^ Z) :
    Same b s ((setAS b q).run s).val ∧ ((setAS b q).run s).val.reg (b + 16) = k ∧
    ((setAS b q).run s).val.reg (b + 16 + 1) = cv ∧ ((setAS b q).run s).val.reg (b + 16 + 2) = W ∧
    ((setAS b q).run s).val.reg (b + 16 + 3) = ((i * W : ℕ) : ℤ) ∧
    ((setAS b q).run s).val.reg (b + 16 + 4) = ((j * W : ℕ) : ℤ) ∧
    ((setAS b q).run s).val.reg (b + 16 + 5) = ((m * W : ℕ) : ℤ) ∧
    ((setAS b q).run s).cost ≤ 24 * cB (Z + 6) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  have := H.hk; have fi := row_le W hi; have fj := row_le W hj
  refine ⟨⟨?_, ?_, fun r hr => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := omega) only [setAS, rblock_val_cons, rblock_val_nil, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, hqv, h5, h6, h7, Nat.cast_mul]
  refine (rblock_cost_le (Z := Z + 6) _ s ?_).trans (by simp only [List.length_cons, List.length_nil]; omega)
  simp (disch := omega) only [RI.okAll, RI.ok, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, hqv, h5,
    h6, h7, Int.natAbs_natCast, Int.natAbs_mul, and_true]
  omega

/-- The multiplier twin: `k`, `W`, `z0`, `i W`, `j W`, `m W`. -/
def setM (b : ℕ) : Prog := rblock [
  .mv (b + 16) b, .mv (b + 16 + 1) (b + 1), .mv (b + 16 + 2) (b + 2),
  .op .mul (b + 16 + 3) (b + 6) (b + 1), .op .mul (b + 16 + 4) (b + 7) (b + 1),
  .op .mul (b + 16 + 5) (b + 5) (b + 1)]

theorem setM_spec {Z b W z0 z1 k m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s : St}
    (H : Hyp Z b W z0 z1 k m i j c) (hi : i < m) (hj : j < m) (hP : PreB2 b k W z0 z1 m i j c R s) :
    Same b s ((setM b).run s).val ∧ ((setM b).run s).val.reg (b + 16) = k ∧
    ((setM b).run s).val.reg (b + 16 + 1) = W ∧ ((setM b).run s).val.reg (b + 16 + 2) = z0 ∧
    ((setM b).run s).val.reg (b + 16 + 3) = ((i * W : ℕ) : ℤ) ∧
    ((setM b).run s).val.reg (b + 16 + 4) = ((j * W : ℕ) : ℤ) ∧
    ((setM b).run s).val.reg (b + 16 + 5) = ((m * W : ℕ) : ℤ) ∧
    ((setM b).run s).cost ≤ 24 * cB (Z + 6) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  have := H.hk; have := H.hz0; have fi := row_le W hi; have fj := row_le W hj
  refine ⟨⟨?_, ?_, fun r hr => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := omega) only [setM, rblock_val_cons, rblock_val_nil, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, h2, h5, h6, h7, Nat.cast_mul]
  refine (rblock_cost_le (Z := Z + 6) _ s ?_).trans (by simp only [List.length_cons, List.length_nil]; omega)
  simp (disch := omega) only [RI.okAll, RI.ok, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, h2, h5,
    h6, h7, Int.natAbs_natCast, Int.natAbs_mul, and_true]
  omega

/-- The division twin: `k`, `W`, `i W`, `j W`, `m W`. -/
def setD (b : ℕ) : Prog := rblock [
  .mv (b + 16) b, .mv (b + 16 + 1) (b + 1),
  .op .mul (b + 16 + 2) (b + 6) (b + 1), .op .mul (b + 16 + 3) (b + 7) (b + 1),
  .op .mul (b + 16 + 4) (b + 5) (b + 1)]

theorem setD_spec {Z b W z0 z1 k m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s : St}
    (H : Hyp Z b W z0 z1 k m i j c) (hi : i < m) (hj : j < m) (hP : PreB2 b k W z0 z1 m i j c R s) :
    Same b s ((setD b).run s).val ∧ ((setD b).run s).val.reg (b + 16) = k ∧
    ((setD b).run s).val.reg (b + 16 + 1) = W ∧
    ((setD b).run s).val.reg (b + 16 + 2) = ((i * W : ℕ) : ℤ) ∧
    ((setD b).run s).val.reg (b + 16 + 3) = ((j * W : ℕ) : ℤ) ∧
    ((setD b).run s).val.reg (b + 16 + 4) = ((m * W : ℕ) : ℤ) ∧
    ((setD b).run s).cost ≤ 20 * cB (Z + 6) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  have := H.hk; have fi := row_le W hi; have fj := row_le W hj
  refine ⟨⟨?_, ?_, fun r hr => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := omega) only [setD, rblock_val_cons, rblock_val_nil, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, h5, h6, h7, Nat.cast_mul]
  refine (rblock_cost_le (Z := Z + 6) _ s ?_).trans (by simp only [List.length_cons, List.length_nil]; omega)
  simp (disch := omega) only [RI.okAll, RI.ok, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, h5,
    h6, h7, Int.natAbs_natCast, Int.natAbs_mul, and_true]
  omega

/-- The shift twin: the shift `j`, `W`, `i W`, `m W`. -/
def setS (b : ℕ) : Prog := rblock [
  .mv (b + 16 + 1) (b + 7), .mv (b + 16 + 2) (b + 1),
  .op .mul (b + 16 + 3) (b + 6) (b + 1), .op .mul (b + 16 + 4) (b + 5) (b + 1)]

theorem setS_spec {Z b W z0 z1 k m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s : St}
    (H : Hyp Z b W z0 z1 k m i j c) (hi : i < m) (hj : j < 2 ^ Z) (hP : PreB2 b k W z0 z1 m i j c R s) :
    Same b s ((setS b).run s).val ∧ ((setS b).run s).val.reg (b + 16 + 1) = j ∧
    ((setS b).run s).val.reg (b + 16 + 2) = W ∧
    ((setS b).run s).val.reg (b + 16 + 3) = ((i * W : ℕ) : ℤ) ∧
    ((setS b).run s).val.reg (b + 16 + 4) = ((m * W : ℕ) : ℤ) ∧
    ((setS b).run s).cost ≤ 16 * cB (Z + 6) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  have := H.hk; have fi := row_le W hi
  refine ⟨⟨?_, ?_, fun r hr => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := omega) only [setS, rblock_val_cons, rblock_val_nil, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h1, h5, h6, h7, Nat.cast_mul]
  refine (rblock_cost_le (Z := Z + 6) _ s ?_).trans (by simp only [List.length_cons, List.length_nil]; omega)
  simp (disch := omega) only [RI.okAll, RI.ok, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h1, h5,
    h6, h7, Int.natAbs_natCast, Int.natAbs_mul, and_true]
  omega

/-- The square-root twin: `k`, `W`, `i W`, `m W`. -/
def setQ (b : ℕ) : Prog := rblock [
  .mv (b + 16) b, .mv (b + 16 + 1) (b + 1),
  .op .mul (b + 16 + 2) (b + 6) (b + 1), .op .mul (b + 16 + 3) (b + 5) (b + 1)]

theorem setQ_spec {Z b W z0 z1 k m i j : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s : St}
    (H : Hyp Z b W z0 z1 k m i j c) (hi : i < m) (hP : PreB2 b k W z0 z1 m i j c R s) :
    Same b s ((setQ b).run s).val ∧ ((setQ b).run s).val.reg (b + 16) = k ∧
    ((setQ b).run s).val.reg (b + 16 + 1) = W ∧
    ((setQ b).run s).val.reg (b + 16 + 2) = ((i * W : ℕ) : ℤ) ∧
    ((setQ b).run s).val.reg (b + 16 + 3) = ((m * W : ℕ) : ℤ) ∧
    ((setQ b).run s).cost ≤ 16 * cB (Z + 6) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  have := H.hk; have fi := row_le W hi
  refine ⟨⟨?_, ?_, fun r hr => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := omega) only [setQ, rblock_val_cons, rblock_val_nil, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, h5, h6, Nat.cast_mul]
  refine (rblock_cost_le (Z := Z + 6) _ s ?_).trans (by simp only [List.length_cons, List.length_nil]; omega)
  simp (disch := omega) only [RI.okAll, RI.ok, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h0, h1, h5,
    h6, Int.natAbs_natCast, Int.natAbs_mul, and_true]
  omega

/-- After the square-root twin: save the gate counter, compute `h = (W + 1) / 2`, `t = W - h`, and the
operands of the padding twin: `t`, `z0`, `m W + h`. -/
def midQ (b : ℕ) : Prog := rblock [
  .mv (b + 9) (b + 16), .mv (b + 10) (b + 1), .opi .add (b + 11) (b + 10) 1, .opi .div (b + 12) (b + 11) 2,
  .op .monus (b + 13) (b + 1) (b + 12), .mv (b + 16 + 1) (b + 13), .mv (b + 16 + 2) (b + 2),
  .op .mul (b + 14) (b + 5) (b + 1), .op .add (b + 16 + 3) (b + 14) (b + 12)]

theorem div2_cast (W : ℕ) : ((W : ℤ) + 1) / 2 = (((W + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.natCast_div]; push_cast; rfl

theorem monus_cast {W h : ℕ} (hh : h ≤ W) : max ((W : ℤ) - (h : ℤ)) 0 = ((W - h : ℕ) : ℤ) := by
  rw [Nat.cast_sub hh, max_eq_left (by omega)]

theorem midQ_spec {Z b W z0 z1 k m i j g0 : ℕ} {c : ℤ} {R : ℕ → List ℕ} {s : St}
    (H : Hyp Z b W z0 z1 k m i j c) (hP : PreB2 b k W z0 z1 m i j c R s) (hg : s.reg (b + 16) = g0)
    (hg0 : g0 < 2 ^ (Z + 6)) :
    ((midQ b).run s).val.arr = s.arr ∧ ((midQ b).run s).val.out = s.out ∧
    (∀ r < b + 9, ((midQ b).run s).val.reg r = s.reg r) ∧
    (∀ r, b + 16 + 3 < r → ((midQ b).run s).val.reg r = s.reg r) ∧
    ((midQ b).run s).val.reg (b + 9) = g0 ∧
    ((midQ b).run s).val.reg (b + 16 + 1) = ((W - (W + 1) / 2 : ℕ) : ℤ) ∧
    ((midQ b).run s).val.reg (b + 16 + 2) = z0 ∧
    ((midQ b).run s).val.reg (b + 16 + 3) = ((m * W + (W + 1) / 2 : ℕ) : ℤ) ∧
    ((midQ b).run s).cost ≤ 36 * cB (Z + 6) := by
  obtain ⟨h0, h1, h2, h3, h5, h6, h7, h8, h9⟩ := hP
  obtain ⟨f4, fb, fW, fm, fmW, f32⟩ := H.facts
  have := H.hk; have := H.hz0
  have hh : (W + 1) / 2 ≤ W := by omega
  have hd := div2_cast W
  have hmo := monus_cast hh
  refine ⟨?_, ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (disch := omega) only [midQ, rblock_val_cons, rblock_val_nil, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_arr,
    _root_.LinearQuerySynthesis.IBC.AEMz.setReg_out, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, Op.app, h1, h2, h5, hg, hd, hmo, Nat.cast_mul, Nat.cast_add]
  refine (rblock_cost_le (Z := Z + 6) _ s ?_).trans (by simp only [List.length_cons, List.length_nil]; omega)
  simp (disch := omega) only [RI.okAll, RI.ok, RI.st, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_ne, _root_.LinearQuerySynthesis.IBC.AEMz.setReg_same, Op.app, h1, h2, h5, hg,
    hd, hmo, Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_add_of_nonneg, and_true]
  omega

end B2V

end IBC

end LinearQuerySynthesis
