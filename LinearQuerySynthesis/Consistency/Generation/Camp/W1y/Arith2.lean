import LinearQuerySynthesis.Consistency.Generation.Camp.W1y.Arith1

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-!
* `xorP x y c B`: `c:= X ^^^ Y` (`X, Y < 2^{Bv}`), bit by bit, scratch `c + 1 … c + 5`; `xorP_spec`.
* `pmulP x y c B`: `c:= pmul X Y` (`size X + size Y ≤ Bv`), scratch `c + 1 … c + 9`; `pmulP_spec`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1y

open Exec Gen W1jB Refined

theorem Ev.blk_cons {s s1 s2 : St} {i : Ins} {is : List Ins} {c1 c2 : ℕ} (h1 : Ev s (.ins i) s1 c1)
    (h2 : Ev s1 (Prog.block is) s2 c2) : Ev s (Prog.block (i :: is)) s2 (c1 + c2) := Ev.seq h1 h2

theorem Ev.blk_nil (s : St) : Ev s (Prog.block []) s 0 := Ev.skip s

/-- `Ev.op` at an explicit width. -/
theorem opZ (Z : ℕ) {s : St} {o : Op} {d : ℕ} {a b : Arg} {x : ℤ}
    (hx : o.app (a.val s) (b.val s) = x) (hd : d < 2 ^ Z) (ha : ArgOK Z Z s a) (hb : ArgOK Z Z s b)
    (hxZ : x.natAbs < 2 ^ Z) : Ev s (.ins (.op o (.reg d) a b)) (s.setReg d x) (uC Z) := Ev.op hx hd ha hb hxZ

/-- `Ev.mov` at an explicit width. -/
theorem movZ (Z : ℕ) {s : St} {d : ℕ} {a : Arg} {x : ℤ} (hx : a.val s = x) (hd : d < 2 ^ Z)
    (ha : ArgOK Z Z s a) : Ev s (.ins (.mov (.reg d) a)) (s.setReg d x) (uC Z) := Ev.mov hx hd ha

/-- `k` unit costs, nested as a block of `k` steps charges them. -/
def uN (Z : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => uC Z + uN Z k

theorem uN_eq (Z : ℕ) : ∀ k, uN Z k = k * uC Z
  | 0 => by simp [uN]
  | k + 1 => by rw [uN, uN_eq Z k]; ring


/-- The side conditions of one step: values, names, operands, results. -/
macro "sidec" : tactic => `(tactic| first
  | omega
  | (regs; done)
  | (regs; omega)
  | (regs; push_cast; ring1)
  | (exact natAbs_cast_lt (by omega))
  | (refine ⟨by omega, ?_⟩; regs; simp; omega)
  | (show Int.natAbs _ < _; simp; omega))

/-! ### Exclusive or -/

theorem xor_bit (X Y i : ℕ) : (X ^^^ Y) / 2 ^ i % 2 = (X / 2 ^ i % 2 + Y / 2 ^ i % 2) % 2 := by
  have h := Nat.testBit_xor X Y i
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq] at h
  rcases Nat.mod_two_eq_zero_or_one (X / 2 ^ i) with hx | hx <;>
  rcases Nat.mod_two_eq_zero_or_one (Y / 2 ^ i) with hy | hy <;>
  rcases Nat.mod_two_eq_zero_or_one ((X ^^^ Y) / 2 ^ i) with hz | hz <;>
  simp_all

theorem xor_mod_succ (X Y i : ℕ) : (X ^^^ Y) % 2 ^ (i + 1) =
    (X ^^^ Y) % 2 ^ i + (X / 2 ^ i % 2 + Y / 2 ^ i % 2) % 2 * 2 ^ i := by
  rw [Nat.mod_pow_succ, xor_bit, Nat.mul_comm]

/-- The body of the exclusive or: one bit. -/
def xorBody (c : ℕ) : Prog := Prog.block [
  .op .mod (.reg (c + 4)) (.reg (c + 1)) (.imm 2),
  .op .mod (.reg (c + 5)) (.reg (c + 2)) (.imm 2),
  .op .add (.reg (c + 4)) (.reg (c + 4)) (.reg (c + 5)),
  .op .mod (.reg (c + 4)) (.reg (c + 4)) (.imm 2),
  .op .mul (.reg (c + 4)) (.reg (c + 4)) (.reg (c + 3)),
  .op .add (.reg c) (.reg c) (.reg (c + 4)),
  .op .add (.reg (c + 3)) (.reg (c + 3)) (.reg (c + 3)),
  .op .div (.reg (c + 1)) (.reg (c + 1)) (.imm 2),
  .op .div (.reg (c + 2)) (.reg (c + 2)) (.imm 2)]

/-- `c := X ^^^ Y`. -/
def xorP (x y c B : ℕ) : Prog :=
  Prog.seq (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y),
    .mov (.reg (c + 3)) (.imm 1)]) (.rep (.reg B) (xorBody c))

theorem xorP_spec {Z x y c B X Y Bv : ℕ} (s : St) (hZ : 2 ≤ Z) (hx : x < 2 ^ Z) (hy : y < 2 ^ Z)
    (hc : c + 6 < 2 ^ Z) (hB : B < 2 ^ Z) (hxw : x < c ∨ c + 6 ≤ x) (hyw : y < c ∨ c + 6 ≤ y)
    (hBw : B < c ∨ c + 6 ≤ B) (hX : s.reg x = (X : ℤ)) (hY : s.reg y = (Y : ℤ)) (hBv : s.reg B = (Bv : ℤ))
    (hXB : X < 2 ^ Bv) (hYB : Y < 2 ^ Bv) (hBZ : Bv + 1 ≤ Z) :
    ((xorP x y c B).run s).val.reg c = ((X ^^^ Y : ℕ) : ℤ) ∧ Frm c (c + 6) s ((xorP x y c B).run s).val ∧
      ((xorP x y c B).run s).cost ≤ (10 * Bv + 5) * uC Z := by
  have hBz : 2 ^ Bv < 2 ^ Z := two_pow_lt (by omega)
  have hBv2 : Bv < 2 ^ Z := lt_of_lt_of_le (lt_two_pow_self' Bv) hBz.le
  have h4 : 4 ≤ 2 ^ Z := by have := two_pow_le hZ; simpa using this
  have hXZ : X < 2 ^ Z := by omega
  have hYZ : Y < 2 ^ Z := by omega
  -- the prefix
  have E1 : Ev s (Prog.block [.mov (.reg c) (.imm 0), .mov (.reg (c + 1)) (.reg x), .mov (.reg (c + 2)) (.reg y),
      .mov (.reg (c + 3)) (.imm 1)])
      ((((s.setReg c 0).setReg (c + 1) X).setReg (c + 2) Y).setReg (c + 3) ((1 : ℕ) : ℤ)) (uN Z 4) := by
    refine Ev.blk_cons (movZ Z ?_ ?_ ?_) <| Ev.blk_cons (movZ Z ?_ ?_ ?_) <| Ev.blk_cons (movZ Z ?_ ?_ ?_) <|
      Ev.blk_cons (movZ Z ?_ ?_ ?_) <| Ev.blk_nil _
    all_goals first
      | rfl
      | omega
      | (regs; first | exact hX | exact hY)
      | exact aok_reg hx (by regs; exact hX) hXZ
      | exact aok_reg hy (by regs; exact hY) hYZ
      | (show Int.natAbs _ < _; simp; done)
      | (show Int.natAbs _ < _; simp; omega)
  -- the loop
  let I : ℕ → St → Prop := fun m t => Frm c (c + 6) s t ∧ t.reg (c + 1) = ((X / 2 ^ (Bv - m) : ℕ) : ℤ) ∧
    t.reg (c + 2) = ((Y / 2 ^ (Bv - m) : ℕ) : ℤ) ∧ t.reg (c + 3) = ((2 ^ (Bv - m) : ℕ) : ℤ) ∧
    t.reg c = (((X ^^^ Y) % 2 ^ (Bv - m) : ℕ) : ℤ)
  have hst : ∀ m t, m < Bv → I (m + 1) t → I m ((xorBody c).run t).val ∧ ((xorBody c).run t).cost ≤ 9 * uC Z := by
    intro m t hm ⟨hf, h1, h2, h3, h0⟩
    obtain ⟨i, hi⟩ : ∃ i, i = Bv - (m + 1) := ⟨_, rfl⟩
    rw [← hi] at h1 h2 h3 h0
    have hi' : Bv - m = i + 1 := by omega
    obtain ⟨A, hA⟩ : ∃ A, A = X / 2 ^ i := ⟨_, rfl⟩
    obtain ⟨Bq, hBq⟩ : ∃ Bq, Bq = Y / 2 ^ i := ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P, P = 2 ^ i := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = (X ^^^ Y) % 2 ^ i := ⟨_, rfl⟩
    obtain ⟨bt, hbt⟩ : ∃ bt, bt = (A % 2 + Bq % 2) % 2 := ⟨_, rfl⟩
    rw [← hA] at h1; rw [← hBq] at h2; rw [← hP] at h3; rw [← hR] at h0
    have hAX : A ≤ X := hA ▸ Nat.div_le_self _ _
    have hBY : Bq ≤ Y := hBq ▸ Nat.div_le_self _ _
    have hPi : 2 * P ≤ 2 ^ Bv := by rw [hP, ← pow_succ']; exact two_pow_le (by omega)
    have hRP : R < P := by rw [hR, hP]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hbt1 : bt ≤ 1 := by omega
    have hbtP : bt * P ≤ P := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hbt1 with e | e <;> rw [e] <;> omega
    have e : Ev t (xorBody c) (((((((((t.setReg (c + 4) ((A % 2 : ℕ) : ℤ)).setReg (c + 5) ((Bq % 2 : ℕ) : ℤ)).setReg
        (c + 4) ((A % 2 + Bq % 2 : ℕ) : ℤ)).setReg (c + 4) ((bt : ℕ) : ℤ)).setReg (c + 4) ((bt * P : ℕ) : ℤ)).setReg
        c ((R + bt * P : ℕ) : ℤ)).setReg (c + 3) ((P + P : ℕ) : ℤ)).setReg (c + 1) ((A / 2 : ℕ) : ℤ)).setReg
        (c + 2) ((Bq / 2 : ℕ) : ℤ)) (uN Z 9) := by
      refine Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <| Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <|
        Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <| Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <|
        Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <| Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <|
        Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <| Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <|
        Ev.blk_cons (opZ Z ?_ ?_ ?_ ?_ ?_) <| Ev.blk_nil _
      all_goals first
        | omega
        | (regs; rw [h1]; push_cast; omega)
        | (regs; rw [h2]; push_cast; omega)
        | (regs; rw [h3]; push_cast; ring1)
        | (regs; rw [h0]; push_cast; ring1)
        | (regs; rw [hbt]; push_cast; omega)
        | (regs; push_cast; ring1)
        | (regs; push_cast; omega)
        | exact natAbs_cast_lt (by omega)
        | exact aok_reg (by omega) (by regs; exact h1) (by omega)
        | exact aok_reg (by omega) (by regs; exact h2) (by omega)
        | exact aok_reg (by omega) (by regs; exact h3) (by omega)
        | exact aok_reg (by omega) (by regs; exact h0) (by omega)
        | (refine ⟨by omega, ?_⟩; regs; simp; omega)
        | (show Int.natAbs _ < _; simp; done)
        | (show Int.natAbs _ < _; simp; omega)
    rw [e.1]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, e.2.trans (le_of_eq (uN_eq Z 9))⟩
    · exact ((((((((((hf.set' (by omega) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set'
        (by omega) (by omega)).set' (by omega) (by omega)).set' (le_refl c) (by omega)).set' (by omega) (by omega)).set'
        (by omega) (by omega)).set' (by omega) (by omega)))
    · regs; rw [hi', hA, size_div_pow]
    · regs; rw [hi', hBq, size_div_pow]
    · regs; rw [hi', hP, pow_succ]; push_cast; ring
    · regs; rw [hi', xor_mod_succ, ← hA, ← hBq, ← hR, ← hP, ← hbt]
  have hI : I Bv ((((s.setReg c 0).setReg (c + 1) X).setReg (c + 2) Y).setReg (c + 3) ((1 : ℕ) : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (((Frm.set (le_refl c) (by omega)).set' (by omega) (by omega)).set' (by omega) (by omega)).set'
        (by omega) (by omega)
    all_goals rw [Nat.sub_self, pow_zero]
    all_goals regs
    all_goals simp
  obtain ⟨⟨hf, -, -, -, hv⟩, hcost⟩ := rep_spec I _ (by omega) hB (by regs; exact hBv) hBv2 hst hI
  rw [Nat.sub_zero, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hXB hYB)] at hv
  have E : Ev s (xorP x y c B) _ _ := (E1.mono (le_of_eq (uN_eq Z 4))).seq (Ev.of hcost)
  rw [E.1]
  exact ⟨hv, hf, E.2.trans (le_of_eq (by ring))⟩

end W1y

end IBC

end LinearQuerySynthesis
