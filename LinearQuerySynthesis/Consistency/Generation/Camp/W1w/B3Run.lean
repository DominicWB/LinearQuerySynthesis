import LinearQuerySynthesis.Consistency.Generation.Camp.W1z.RootM
import LinearQuerySynthesis.Consistency.Generation.Camp.W1u.F1aK
import LinearQuerySynthesis.Consistency.Generation.Camp.W1w.B5

set_option autoImplicit false

/-!
* **`wordP_spec`**: from the source variable `u` in `81`, the variable map (array `2`, by differences) and
 the word store (array `1`), `wordP` reads the word entry `R (vm u)` at `min (t % W) (W_h - 1)` into `6`;
* **`relocP_spec`**: `relocP` replaces it by `relocW W_h (n_in W_h) n_in` of it.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1k

namespace W1wB3

open Exec Gen SLC Refined Refined.XC RandomSubcubic W1wB5

/-- **The word entry**: `r6 := A2[r81] + r81` (the row `vm u`), `r7 := min (r4 % r11) (r65 - 1)`,
`r6 := A1[r6 · r65 + r7]`. -/
def wordP : Prog := Prog.block [
  .mov (.reg 6) (.idx 2 81),
  .op .add (.reg 6) (.reg 6) (.reg 81),
  .op .mul (.reg 6) (.reg 6) (.reg 65),
  .op .mod (.reg 7) (.reg 4) (.reg 11),
  .op .monus (.reg 8) (.reg 65) (.imm 1),
  .op .monus (.reg 9) (.reg 7) (.reg 8),
  .op .monus (.reg 7) (.reg 7) (.reg 9),
  .op .add (.reg 6) (.reg 6) (.reg 7),
  .mov (.reg 6) (.idx 1 6)]

/-- **The renumbering** `relocW r65 r66 r19` of `r6`. -/
def relocP : Prog :=
  .seq (.ins (.op .lt (.reg 9) (.reg 6) (.reg 66)))
    (.ite (.reg 9)
      (.seq (.ins (.op .mod (.reg 10) (.reg 6) (.reg 65)))
        (.ite (.reg 10) (.ins (.mov (.reg 6) (.reg 19))) (.ins (.op .div (.reg 6) (.reg 6) (.reg 65)))))
      (.seq (.ins (.op .monus (.reg 6) (.reg 6) (.reg 66))) (.ins (.op .add (.reg 6) (.reg 6) (.reg 19)))))





theorem mod_nat (a b : ℕ) : Op.app .mod (a : ℤ) (b : ℤ) = ((a % b : ℕ) : ℤ) := by
  simp only [Op.app]; push_cast; rfl

theorem lt_nat (a b : ℕ) : Op.app .lt (a : ℤ) (b : ℤ) = if a < b then 1 else 0 := by
  simp only [Op.app, Nat.cast_lt]

theorem cB_big {Z : ℕ} (hZ : 1 ≤ Z) : 16 * Z + 16 ≤ cB Z := by
  unfold cB; nlinarith

/-- **The word entry.** -/
theorem wordP_spec (s : St) (u i W Wh v w Z : ℕ) (a2 : ℤ)
    (h81 : s.reg 81 = u) (h4 : s.reg 4 = i) (h11 : s.reg 11 = W) (h65 : s.reg 65 = Wh)
    (ha2 : s.arr 2 u = a2) (hav : a2 + (u : ℤ) = v) (ha1 : s.arr 1 (v * Wh + min (i % W) (Wh - 1)) = w)
    (hZ : 9 ≤ Z) (hu : u < 2 ^ Z) (hi : i < 2 ^ Z) (hW : W < 2 ^ Z) (hWh : Wh < 2 ^ Z)
    (ha2Z : a2.natAbs < 2 ^ Z) (hv : v < 2 ^ Z) (hx : v * Wh + min (i % W) (Wh - 1) < 2 ^ Z)
    (hw : w < 2 ^ Z) :
    (wordP.run s).val.reg 6 = w ∧
    (∀ r, r ≠ 6 → r ≠ 7 → r ≠ 8 → r ≠ 9 → (wordP.run s).val.reg r = s.reg r) ∧
    (wordP.run s).val.arr = s.arr ∧ (wordP.run s).val.out = s.out ∧
    (wordP.run s).cost ≤ 30 * cB Z := by
  have e2 : Op.app .add a2 (u : ℤ) = (v : ℤ) := by simp only [Op.app]; exact hav
  have e5 : Op.app .monus (Wh : ℤ) 1 = ((Wh - 1 : ℕ) : ℤ) := _root_.LinearQuerySynthesis.IBC.W1z.monus_nat Wh 1
  have e7 : Op.app .monus ((i % W : ℕ) : ℤ) ((i % W - (Wh - 1) : ℕ) : ℤ) =
      ((min (i % W) (Wh - 1) : ℕ) : ℤ) := by rw [_root_.LinearQuerySynthesis.IBC.W1z.monus_nat, Nat.sub_sub_eq_min]
  have n1 : Int.natAbs 1 = 1 := rfl
  refine ⟨?_, fun r r6 r7 r8 r9 => ?_, ?_, ?_, ?_⟩
  · simp (config := { decide := true }) only [wordP, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val,
      Dst.put, St.setReg, Function.update_apply, ↓reduceIte, h81, h4, h11, h65, Int.toNat_natCast, ha2, e2,
      _root_.LinearQuerySynthesis.IBC.W1z.cast_mul, mod_nat, e5, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, e7, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ha1, run_skip, val_pure]
  · simp (config := { decide := true }) only [wordP, Prog.block, run_seq_val, run_ins, Ins.run, Arg.val,
      Dst.put, St.setReg, Function.update_apply, ↓reduceIte, r6, r7, r8, r9, run_skip, val_pure]
  · simp only [wordP, Prog.block, run_seq_val, run_ins, Ins.run, Dst.put, St.setReg, run_skip, val_pure]
  · simp only [wordP, Prog.block, run_seq_val, run_ins, Ins.run, Dst.put, St.setReg, run_skip, val_pure]
  · simp (config := { decide := true }) only [wordP, Prog.block, run_seq_cost, run_ins, Ins.run,
      Arg.val, Arg.cost, Dst.put, Dst.cost, St.setReg, Function.update_apply, ↓reduceIte, h81, h4, h11, h65,
      Int.toNat_natCast, ha2, e2, _root_.LinearQuerySynthesis.IBC.W1z.cast_mul, mod_nat, e5, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, e7, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ha1, run_skip, cost_pure, n1]
    have hbig := big hZ
    have hB := cB_big (Z := Z) (by omega)
    have hm : min (i % W) (Wh - 1) ≤ i % W := min_le_left _ _
    have hmod : i % W ≤ i := Nat.mod_le _ _
    have hvw : v * Wh < 2 ^ Z := by omega
    have b1 : acc 81 (u : ℤ) ≤ 2 * Z + 1 := accN (by omega) hu
    have b2 : acc u a2 ≤ 2 * Z + 1 := acc_le' hu ha2Z
    have b3 : acc 6 a2 ≤ 2 * Z + 1 := acc_le' (by omega) ha2Z
    have b4 : acc 6 (v : ℤ) ≤ 2 * Z + 1 := accN (by omega) hv
    have b5 : acc 65 (Wh : ℤ) ≤ 2 * Z + 1 := accN (by omega) hWh
    have b6 : acc 6 ((v * Wh : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) hvw
    have b7 : acc 4 (i : ℤ) ≤ 2 * Z + 1 := accN (by omega) hi
    have b8 : acc 11 (W : ℤ) ≤ 2 * Z + 1 := accN (by omega) hW
    have b9 : acc 7 ((i % W : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have b10 : acc 8 ((Wh - 1 : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have b11 : acc 9 ((i % W - (Wh - 1) : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have b12 : acc 7 ((min (i % W) (Wh - 1) : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
    have b13 : acc 6 ((v * Wh + min (i % W) (Wh - 1) : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) hx
    have b14 : acc (v * Wh + min (i % W) (Wh - 1)) (w : ℤ) ≤ 2 * Z + 1 := accN hx hw
    have b15 : acc 6 (w : ℤ) ≤ 2 * Z + 1 := accN (by omega) hw
    have c1 : cI a2 (u : ℤ) ≤ cB Z := cI_le_cB ha2Z (by rw [Int.natAbs_natCast]; exact hu)
    have c2 : cI (v : ℤ) (Wh : ℤ) ≤ cB Z := cIN hv hWh
    have c3 : cI (i : ℤ) (W : ℤ) ≤ cB Z := cIN hi hW
    have c4 : cI (Wh : ℤ) 1 ≤ cB Z := cI_le_cB (by rw [Int.natAbs_natCast]; exact hWh) (by rw [n1]; omega)
    have c5 : cI ((i % W : ℕ) : ℤ) ((Wh - 1 : ℕ) : ℤ) ≤ cB Z := cIN (by omega) (by omega)
    have c6 : cI ((i % W : ℕ) : ℤ) ((i % W - (Wh - 1) : ℕ) : ℤ) ≤ cB Z := cIN (by omega) (by omega)
    have c7 : cI ((v * Wh : ℕ) : ℤ) ((min (i % W) (Wh - 1) : ℕ) : ℤ) ≤ cB Z := cIN hvw (by omega)
    have s1 : Nat.size 1 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    have s2 : Nat.size 2 ≤ Z := _root_.LinearQuerySynthesis.IBC.Kill.lit_size (by omega) (by norm_num)
    omega

/-- **The renumbering** `relocW`. -/
theorem relocP_spec (s : St) (w kIn Wh K₁ Z : ℕ) (h6 : s.reg 6 = w) (h66 : s.reg 66 = kIn)
    (h65 : s.reg 65 = Wh) (h19 : s.reg 19 = K₁) (hZ : 9 ≤ Z) (hw : w + K₁ < 2 ^ Z) (hk : kIn < 2 ^ Z)
    (hWh : Wh < 2 ^ Z) :
    (relocP.run s).val.reg 6 = (relocW Wh kIn K₁ w : ℤ) ∧
    (∀ r, r ≠ 6 → r ≠ 9 → r ≠ 10 → (relocP.run s).val.reg r = s.reg r) ∧
    (relocP.run s).val.arr = s.arr ∧ (relocP.run s).val.out = s.out ∧
    (relocP.run s).cost ≤ 10 * cB Z := by
  have hbig := big hZ
  have hB := cB_big (Z := Z) (by omega)
  have b1 : acc 6 (w : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
  have b2 : acc 66 (kIn : ℤ) ≤ 2 * Z + 1 := accN (by omega) hk
  have b3 : acc 65 (Wh : ℤ) ≤ 2 * Z + 1 := accN (by omega) hWh
  have b4 : acc 19 (K₁ : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
  have b5 : acc 10 ((w % Wh : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (lt_of_le_of_lt (Nat.mod_le _ _) (by omega))
  have b6 : acc 6 ((w / Wh : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
  have b7 : acc 6 ((w - kIn : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
  have b8 : acc 6 ((w - kIn + K₁ : ℕ) : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
  have c1 : cI (w : ℤ) (kIn : ℤ) ≤ cB Z := cIN (by omega) hk
  have c2 : cI (w : ℤ) (Wh : ℤ) ≤ cB Z := cIN (by omega) hWh
  have c3 : cI (w : ℤ) (kIn : ℤ) ≤ cB Z := c1
  have c4 : cI ((w - kIn : ℕ) : ℤ) (K₁ : ℤ) ≤ cB Z := cIN (by omega) (by omega)
  have a0 : acc 9 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
  have a1 : acc 9 (1 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp; omega)
  have a10 : acc 10 (0 : ℤ) ≤ 2 * Z + 1 := acc_le' (by omega) (by simp)
  have a6 : acc 6 (K₁ : ℤ) ≤ 2 * Z + 1 := accN (by omega) (by omega)
  by_cases hlt : w < kIn
  · have el : Op.app .lt (w : ℤ) (kIn : ℤ) = 1 := by rw [lt_nat]; simp [hlt]
    by_cases hm : w % Wh = 0
    · have hm' : ((w % Wh : ℕ) : ℤ) = 0 := by rw [hm]; rfl
      have hr : relocW Wh kIn K₁ w = w / Wh := by simp [relocW, hlt, hm]
      rw [hr]
      refine ⟨?_, fun r r6 r9 r10 => ?_, ?_, ?_, ?_⟩
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, el, mod_nat, hm', _root_.LinearQuerySynthesis.IBC.W1z.cast_div, ne_eq]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, el, mod_nat, hm', _root_.LinearQuerySynthesis.IBC.W1z.cast_div, ne_eq,
          r6, r9, r10]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, el, mod_nat, hm', _root_.LinearQuerySynthesis.IBC.W1z.cast_div, ne_eq]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, el, mod_nat, hm', _root_.LinearQuerySynthesis.IBC.W1z.cast_div, ne_eq]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put,
          Dst.cost, St.setReg, Function.update_apply, ↓reduceIte, h6, h66, h65, el, mod_nat, hm', _root_.LinearQuerySynthesis.IBC.W1z.cast_div,
          ne_eq]
        omega
    · have hm' : ((w % Wh : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hm
      have hr : relocW Wh kIn K₁ w = K₁ := by simp [relocW, hlt, hm]
      rw [hr]
      refine ⟨?_, fun r r6 r9 r10 => ?_, ?_, ?_, ?_⟩
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, h19, el, mod_nat, hm', ne_eq,
          not_false_eq_true]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, h19, el, mod_nat, hm', ne_eq,
          not_false_eq_true, r6, r9, r10]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, h19, el, mod_nat, hm', ne_eq,
          not_false_eq_true]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
          Function.update_apply, ↓reduceIte, h6, h66, h65, h19, el, mod_nat, hm', ne_eq,
          not_false_eq_true]
      · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put,
          Dst.cost, St.setReg, Function.update_apply, ↓reduceIte, h6, h66, h65, h19, el, mod_nat, hm', ne_eq,
          not_false_eq_true]
        omega
  · have el : Op.app .lt (w : ℤ) (kIn : ℤ) = 0 := by rw [lt_nat]; simp [hlt]
    have hr : relocW Wh kIn K₁ w = w - kIn + K₁ := by simp [relocW, hlt]
    rw [hr]
    refine ⟨?_, fun r r6 r9 r10 => ?_, ?_, ?_, ?_⟩
    · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
        Function.update_apply, ↓reduceIte, h6, h66, h19, el, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ne_eq]
    · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
        Function.update_apply, ↓reduceIte, h6, h66, h19, el, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ne_eq,
        r6, r9]
    · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
        Function.update_apply, ↓reduceIte, h6, h66, h19, el, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ne_eq]
    · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Dst.put, St.setReg,
        Function.update_apply, ↓reduceIte, h6, h66, h19, el, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ne_eq]
    · simp (config := { decide := true }) only [relocP, Prog.run, Ins.run, Arg.val, Arg.cost, Dst.put,
        Dst.cost, St.setReg, Function.update_apply, ↓reduceIte, h6, h66, h19, el, _root_.LinearQuerySynthesis.IBC.W1z.monus_nat, _root_.LinearQuerySynthesis.IBC.W1z.cast_add, ne_eq]
      omega

end W1wB3

end W1k

end IBC

end LinearQuerySynthesis

