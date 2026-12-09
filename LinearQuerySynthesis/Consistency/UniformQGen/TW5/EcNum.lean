import LinearQuerySynthesis.Consistency.UniformQGen.W3h.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcLoop

set_option autoImplicit false

/-!
* `stN`, `tw5_trmN`: the numbers (in the enumeration of the stage wires `EWX ⊕ Wch`, of the terminal wires
  `TWrX`) of the local-field wires of a stage lookup of kind `c` and of a terminal lookup, as
  arithmetic in `K₁`, `q`, `KW`, `r` and the card `G` of the grid wires; `stLW_num`, `trmLW_num`.
* `lwE_num`: the local-field wires of the level-`i` lookups (`lwE`), numbered in `WRE n p i`: the
  level of the tag `j`, the shift `(i - j) · card EWX`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Elem Elem.GenQ

/-- **The number of a stage local-field wire** (kind `c`, position `u`) in `EWX ⊕ Wch`. -/
def stN (K q KW r G c u : ℕ) : ℕ :=
  if u < K then u
  else if u < 3 * K then G + u
  else if u < 3 * K + q then u + G + KW + 1 + 2 * K + (if c = 2 ∨ c = 3 then 2 * K + KW + q + r + 3 else 0)
  else u + G + 1 + (if c = 2 ∨ c = 3 then 2 * K + KW + q + r + 3 else 0) - q

/-- **The number of a terminal local-field wire** (position `u`) in `TWrX`, or none. -/
def tw5_trmN (K q KW u : ℕ) : Option ℕ :=
  if u < K then some u
  else if u < 3 * K then none
  else if u < 3 * K + q then some (u + K + KW + 2)
  else some (u + 2 - (K + q))

section Wires

variable {K₁ q Kh r β L nR : ℕ}

theorem stLW_num {Wch : Type} [Enum Wch] (c : Fin 8) (u : Fin (4 * K₁ + q)) :
    (stLW (K₁ := K₁) (q := q) (Kh := Kh) (r := r) (β := β) (L := L) (nR := nR) (Wch := Wch) c u).map num =
      some (stN K₁ q (CoefW.KW q Kh r β) r (Enum.card (GridQ.GW L nR)) c u) := by
  have hu := u.2
  unfold stLW stN
  by_cases h1 : (u : ℕ) < K₁
  · simp only [h1, dite_true, ite_true, Option.map_some, num_inl, num_fin]
  by_cases h2 : (u : ℕ) < 2 * K₁
  · simp only [h1, h2, dite_true, dite_false, ite_false, Option.map_some, num_inl, num_inr, num_fin,
      show (u : ℕ) < 3 * K₁ by omega, ite_true]
    simp only [Enum.card, Option.some.injEq]; omega
  by_cases h3 : (u : ℕ) < 3 * K₁
  · simp only [h1, h2, h3, dite_true, dite_false, ite_false, ite_true, Option.map_some, num_inl, num_inr,
      num_fin]
    simp only [Enum.card, Option.some.injEq]; omega
  by_cases h4 : (u : ℕ) < 3 * K₁ + q
  · simp only [h1, h2, h3, h4, dite_true, dite_false, ite_false, ite_true]
    split_ifs <;> simp only [Option.map_some, num_inl, num_inr, num_fin] <;> simp only [Enum.card, Option.some.injEq] <;> omega
  · simp only [h1, h2, h3, h4, dite_false, ite_false]
    split_ifs <;> simp only [Option.map_some, num_inl, num_inr, num_fin] <;> simp only [Enum.card, Option.some.injEq] <;> omega

theorem trmLW_num (u : Fin (4 * K₁ + q)) :
    (trmLW K₁ q Kh r β u).map num = tw5_trmN K₁ q (CoefW.KW q Kh r β) u := by
  have hu := u.2
  unfold trmLW tw5_trmN
  by_cases h1 : (u : ℕ) < K₁
  · simp only [h1, dite_true, ite_true, Option.map_some, num_inl, num_fin]
  by_cases h3 : (u : ℕ) < 3 * K₁
  · simp only [h1, h3, dite_true, dite_false, ite_true, ite_false, Option.map_none]
  by_cases h4 : (u : ℕ) < 3 * K₁ + q
  · simp only [h1, h3, h4, dite_true, dite_false, ite_true, ite_false, Option.map_some, num_inl, num_inr,
      num_fin]
    simp only [Enum.card]; congr 1; omega
  · simp only [h1, h3, h4, dite_false, ite_false, Option.map_some, num_inl, num_inr, num_fin]
    simp only [Enum.card]; congr 1; omega

end Wires

/-! ### The levels -/

section Lvl

variable (n p : ℕ)

theorem num_WRE_succ_inr (i : ℕ) (w : WRE n p i) :
    num (Sum.inr w : WRE n p (i + 1)) = Enum.card (EWXE n p) + num w := rfl

/-- The shift of the local-field wires of a level-`j` tag at level `i`. -/
def lwShift (t : Fin (Prm.J n + 1) × Fin 8) (u : ℕ) : Option ℕ :=
  if (t.1 : ℕ) = 0 then tw5_trmN (Prm.K₁ n p) (Prm.qQ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3)) u
  else some (stN (Prm.K₁ n p) (Prm.qQ n p) (CoefW.KW (Prm.qQ n p) (Prm.Kh n p) (rCh n p) (Prm.D n p + 3))
    (rCh n p) (Enum.card (GridQ.GW (Prm.L n p) (fieldDeg n))) t.2 u)

/-- **The numbered local-field wires of the level-`i` lookups.** -/
theorem lwE_num (t : Fin (Prm.J n + 1) × Fin 8) (u : Fin (4 * Prm.K₁ n p + Prm.qQ n p)) :
    ∀ i, (t.1 : ℕ) ≤ i → (lwE n p i t u).map (num : WRE n p i → ℕ) =
      (lwShift n p t u).map (· + (i - t.1) * Enum.card (EWXE n p))
  | 0, h => by
    have h0 : (t.1 : ℕ) = 0 := by omega
    have := trmLW_num (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := rCh n p)
      (β := Prm.D n p + 3) u
    simp only [lwShift, h0, ite_true, Nat.sub_self, Nat.zero_mul, Nat.add_zero, Option.map_id']
    exact this
  | i + 1, h => by
    by_cases hi : (t.1 : ℕ) = i + 1
    · have := stLW_num (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := rCh n p)
        (β := Prm.D n p + 3) (L := Prm.L n p) (nR := fieldDeg n) (Wch := WRE n p i) t.2 u
      have e1 : lwE n p (i + 1) t u = stLW (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p)
          (r := rCh n p) (β := Prm.D n p + 3) (L := Prm.L n p) (nR := fieldDeg n) (Wch := WRE n p i) t.2 u := by
        show (if (t.1 : ℕ) = i + 1 then _ else _) = _
        exact ite_eq_left_of_eq_true _ _ (eq_true hi)
      simp only [lwShift, hi, Nat.add_one_ne_zero, ite_false, Nat.sub_self, Nat.zero_mul, Nat.add_zero,
        Option.map_some]
      rw [e1]
      exact this
    · have ih := lwE_num t u i (by omega)
      have e1 : lwE n p (i + 1) t u = (lwE n p i t u).map Sum.inr := by
        show (if (t.1 : ℕ) = i + 1 then _ else _) = _
        exact ite_eq_right_of_eq_false _ _ (eq_false hi)
      have key : ∀ x : Option (WRE n p i), Option.map (num : WRE n p (i + 1) → ℕ) (Option.map Sum.inr x) =
          Option.map (fun y => Enum.card (EWXE n p) + y) (Option.map num x) := by
        intro x; cases x <;> rfl
      rw [e1]
      refine (key _).trans ?_
      rw [ih, Option.map_map]
      congr 1
      funext x
      simp only [Function.comp]
      rw [show i + 1 - (t.1 : ℕ) = (i - t.1) + 1 by omega, Nat.add_mul]
      ring

end Lvl

end GenA2

end RS

end Refined

end LinearQuerySynthesis

