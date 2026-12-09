import LinearQuerySynthesis.Elem.Rev
import LinearQuerySynthesis.Consistency.Candidates.W3i.TwinDefs
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aRead
import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aPure
set_option autoImplicit false

/-!
`GateRows.row (GateRows.layout m h) g i` (`row_layout`) as the four numbers `rowP` (type: copy `0`,
phase `1`, butterfly `2`; the two source rows; the sign), computed from the gate code `gcode g`, the
powers `2^m`, `2^a`, `2^b` and `i` by `rowN` (what the list program computes).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open Elem WordNumerics

/-- The numbers of a row: type, first source row, second source row, sign. -/
def rowP {d : ℕ} : Row d → ℕ × ℕ × ℕ × ℕ
  | .copy x => (0, x, x, 0)
  | .phase x adj => (1, x, x, adj.toNat)
  | .butterfly x y sub => (2, x, y, sub.toNat)

/-- The copied row of a CNOT row. -/
def xcN (a b pa pb i : ℕ) : ℕ :=
  if a ≠ b ∧ i / pa % 2 = 1 then (if i / pb % 2 = 1 then i - pb else i + pb) else i

/-- **The row of the gate with code `(κ, a, b)` at index `i`**, from `P = 2^m`, `pa = 2^a`, `pb = 2^b`. -/
def rowN (κ a b P pa pb i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if i < P then
    if κ = 0 then (2, i - i / pa % 2 * pa, i - i / pa % 2 * pa + pa, i / pa % 2)
    else if κ = 3 then (0, xcN a b pa pb i, xcN a b pa pb i, 0)
    else (i / pa % 2, i, i, if κ = 2 then i / pa % 2 else 0)
  else (0, i, i, 0)

/--  The code of a gate (`encG` of its wire numbers). -/
def gcode {m : ℕ} : EG (Fin m) → ℕ × ℕ × ℕ
  | .H a => (0, a, 0)
  | .T a => (1, a, 0)
  | .Tdg a => (2, a, 0)
  | .CNOT a b => (3, a, b)

theorem encG_gcode {m : ℕ} (g : EG (Fin m)) :
    IBC.LP.encG (g.map Fin.val) = [((gcode g).1 : ℤ), ((gcode g).2.1 : ℤ), ((gcode g).2.2 : ℤ)] := by
  cases g <;> rfl

theorem gcode_lt {m : ℕ} (g : EG (Fin m)) : (gcode g).2.1 < m ∧ (gcode g).2.2 < m := by
  cases g with
  | H a => exact ⟨a.2, by simp [gcode]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩
  | T a => exact ⟨a.2, by simp [gcode]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩
  | Tdg a => exact ⟨a.2, by simp [gcode]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.2⟩
  | CNOT a b => exact ⟨a.2, b.2⟩

/-! ## Words and the layout -/

theorem bitsNat_update {m : ℕ} (x : Fin m → ZMod 2) (a : Fin m) (v : ZMod 2) :
    bitsNat (Function.update x a v) + (x a).val * 2 ^ (a : ℕ) = bitsNat x + v.val * 2 ^ (a : ℕ) := by
  rw [bitsNat_eq_sum, bitsNat_eq_sum]
  have h1 : ∀ w : Fin m, (Function.update x a v w).val * 2 ^ (w : ℕ) =
      Function.update (fun w : Fin m => (x w).val * 2 ^ (w : ℕ)) a (v.val * 2 ^ (a : ℕ)) w := by
    intro w
    by_cases hw : w = a
    · subst hw; simp
    · simp [Function.update_of_ne hw]
  simp only [h1]
  rw [Finset.sum_update_of_mem (Finset.mem_univ a)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  rw [Finset.sdiff_singleton_eq_erase]
  ring


theorem natBits_val {m i : ℕ} (hi : i < 2 ^ m) (a : Fin m) : (natBits m i a).val = i / 2 ^ (a : ℕ) % 2 := by
  rw [natBits_apply, Nat.mod_eq_of_lt hi]


section Layout

variable {d m : ℕ} (h : 2 ^ m ≤ d)

theorem layout_symm_inl (y : Fin m → ZMod 2) :
    (((GateRows.layout m h).symm (.inl y) : Fin d) : ℕ) = bitsNat y := by
  simp [GateRows.layout, bitsNat]

theorem layout_symm_inr (z : Fin (d - 2 ^ m)) :
    (((GateRows.layout m h).symm (.inr z) : Fin d) : ℕ) = 2 ^ m + z := by
  simp [GateRows.layout]

theorem layout_inl {i : ℕ} (hi : i < d) (hm : i < 2 ^ m) :
    (⟨i, hi⟩ : Fin d) = (GateRows.layout m h).symm (.inl (natBits m i)) := by
  apply Fin.ext
  rw [layout_symm_inl, bitsNat_natBits hm]

theorem layout_inr {i : ℕ} (hi : i < d) (hm : 2 ^ m ≤ i) :
    (⟨i, hi⟩ : Fin d) = (GateRows.layout m h).symm (.inr ⟨i - 2 ^ m, by omega⟩) := by
  apply Fin.ext
  rw [layout_symm_inr]
  simp only
  omega

end Layout

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Elem.zmod2_cases, *]


theorem split_symm_eq_update {m : ℕ} (a : Fin m) (x : Fin m → ZMod 2) (v : ZMod 2) :
    (split a).symm ((split a x).1, v) = Function.update x a v := by
  funext w
  rw [split_symm_apply]
  by_cases hw : w = a
  · rw [hw]; simp
  · simp only [hw, Function.update_of_ne hw]; rfl

theorem cnotPerm_symm {m : ℕ} {a b : Fin m} (hab : a ≠ b) (x : Fin m → ZMod 2) :
    (cnotPerm a b).symm x = Function.update x b (x b + x a) := by
  have hinv : cnotPerm a b (cnotPerm a b x) = x := by
    rw [cnotPerm_apply hab, cnotPerm_apply hab]
    funext w
    by_cases hw : w = b
    · rw [hw]
      simp only [Function.update_self, Function.update_of_ne hab]
      rcases zmod2_cases (x a) with h1 | h1 <;> rcases zmod2_cases (x b) with h2 | h2 <;>
        rw [h1, h2] <;> decide
    · simp [Function.update_of_ne hw]
  rw [← cnotPerm_apply hab]
  calc (cnotPerm a b).symm x = (cnotPerm a b).symm (cnotPerm a b (cnotPerm a b x)) := by rw [hinv]
    _ = cnotPerm a b x := by simp

theorem cnotPerm_self_symm {m : ℕ} (a : Fin m) (x : Fin m → ZMod 2) : (cnotPerm a a).symm x = x := by
  simp [cnotPerm]
  rfl

theorem bit_mul_le (i a : ℕ) : i / 2 ^ a % 2 * 2 ^ a ≤ i := by
  have h1 : i / 2 ^ a % 2 ≤ i / 2 ^ a := Nat.mod_le _ _
  calc i / 2 ^ a % 2 * 2 ^ a ≤ i / 2 ^ a * 2 ^ a := Nat.mul_le_mul_right _ h1
    _ ≤ i := Nat.div_mul_le_self _ _

theorem zval0 : (0 : ZMod 2).val = 0 := rfl
theorem zval1 : (1 : ZMod 2).val = 1 := rfl
theorem zval00 : ((0 : ZMod 2) + 0).val = 0 := rfl
theorem zval01 : ((0 : ZMod 2) + 1).val = 1 := rfl
theorem zval10 : ((1 : ZMod 2) + 0).val = 1 := rfl
theorem zval11 : ((1 : ZMod 2) + 1).val = 0 := rfl

/-- **The row of a gate at index `i`, in numbers.** -/
theorem row_layout {d m : ℕ} (h : 2 ^ m ≤ d) (g : EG (Fin m)) (i : ℕ) (hi : i < d) :
    rowP (GateRows.row (GateRows.layout m h) g ⟨i, hi⟩) =
      rowN (gcode g).1 (gcode g).2.1 (gcode g).2.2 (2 ^ m) (2 ^ (gcode g).2.1) (2 ^ (gcode g).2.2) i := by
  by_cases hm : i < 2 ^ m
  · rw [layout_inl h hi hm]
    have hidx : ∀ y : Fin m → ZMod 2,
        (((GateRows.layout m h).symm (.inl y) : Fin d) : ℕ) = bitsNat y := layout_symm_inl h
    have hbit : ∀ a : Fin m, (natBits m i a).val = i / 2 ^ (a : ℕ) % 2 := natBits_val hm
    have hupd : ∀ (a : Fin m) (v : ZMod 2), bitsNat (Function.update (natBits m i) a v) =
        i - i / 2 ^ (a : ℕ) % 2 * 2 ^ (a : ℕ) + v.val * 2 ^ (a : ℕ) := by
      intro a v
      have := bitsNat_update (natBits m i) a v
      rw [bitsNat_natBits hm, hbit a] at this
      have hle := bit_mul_le i a
      omega
    have hb0 : ∀ a : Fin m, natBits m i a = 0 → i / 2 ^ (a : ℕ) % 2 = 0 := fun a ha => by
      rw [← hbit a, ha]; rfl
    have hb1 : ∀ a : Fin m, natBits m i a = 1 → i / 2 ^ (a : ℕ) % 2 = 1 := fun a ha => by
      rw [← hbit a, ha]; rfl
    cases g with
    | H a =>
      simp only [GateRows.row, Equiv.apply_symm_apply, split_symm_eq_update, rowP, gcode, rowN, hm,
        ite_true, hidx, hupd, zval0, zval1]
      rcases zmod2_cases (natBits m i a) with ha | ha
      · simp [ha, hb0 a ha]
      · simp [ha, hb1 a ha]
    | T a =>
      simp only [GateRows.row, Equiv.apply_symm_apply, gcode, rowN, hm, ite_true]
      rcases zmod2_cases (natBits m i a) with ha | ha
      · simp [ha, hb0 a ha, rowP, hidx, bitsNat_natBits hm]
      · simp [ha, hb1 a ha, rowP, hidx, bitsNat_natBits hm]
    | Tdg a =>
      simp only [GateRows.row, Equiv.apply_symm_apply, gcode, rowN, hm, ite_true]
      rcases zmod2_cases (natBits m i a) with ha | ha
      · simp [ha, hb0 a ha, rowP, hidx, bitsNat_natBits hm]
      · simp [ha, hb1 a ha, rowP, hidx, bitsNat_natBits hm]
    | CNOT a b =>
      simp only [GateRows.row, Equiv.apply_symm_apply, gcode, rowN, hm, ite_true]
      simp only [show (3 : ℕ) ≠ 0 by decide, ite_false, rowP, hidx]
      by_cases hab : a = b
      · subst hab
        rw [cnotPerm_self_symm, bitsNat_natBits hm]
        simp [xcN]
      · rw [cnotPerm_symm hab, hupd]
        have hne : (a : ℕ) ≠ (b : ℕ) := fun e => hab (Fin.ext e)
        have hle := bit_mul_le i b
        simp only [xcN, ne_eq, hne, not_false_eq_true, true_and]
        rcases zmod2_cases (natBits m i a) with ha | ha <;>
          rcases zmod2_cases (natBits m i b) with hb | hb
        · rw [ha, hb, zval00]; simp [hb0 a ha, hb0 b hb]
        · rw [ha, hb, zval10]; simp [hb0 a ha, hb1 b hb]; rw [hb1 b hb] at hle; omega
        · rw [ha, hb, zval01]; simp [hb1 a ha, hb0 b hb]
        · rw [ha, hb, zval11]; simp [hb1 a ha, hb1 b hb]
  · rw [layout_inr h hi (by omega)]
    cases g <;> simp [GateRows.row, rowP, rowN, hm, layout_symm_inr] <;> omega

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
