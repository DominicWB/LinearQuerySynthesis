/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.PermSpec

/-!
# Decoding a register number by arithmetic

The enumerations of the registers are mixed-radix (`Enum`): the first component of a product is the
high digit. So the fields read by the evaluator from an encoder register number `q` are quotients
and remainders by public constants:

* `dec_reg`: decodes the padded index register `q / c_rest` (the index of `y.1`) and the grid
  register from an encoder register number `q`;
* `grid_digits`, `cGrid_eq`: with `G = (q / c_low) mod M^{L+1}`, the grid point is `z₀ = G / M^L`
  and `z_l = G / M^l mod M`.
-/

namespace LinearQuerySynthesis

namespace Enum

universe u v

variable {α : Type u} {β : Type v}

theorem equiv_symm_prod [Enum α] [Enum β] {q : ℕ} (h : q < card (α × β)) :
    ((equiv (equiv.symm ⟨q, h⟩ : α × β).1 : Fin (card α)) : ℕ) = q / card β ∧
      ((equiv (equiv.symm ⟨q, h⟩ : α × β).2 : Fin (card β)) : ℕ) = q % card β := by
  set y : α × β := equiv.symm ⟨q, h⟩ with hy
  have e : ((equiv (y.1, y.2) : Fin (card (α × β))) : ℕ) = q := by
    rw [show (y.1, y.2) = y from rfl, hy, Equiv.apply_symm_apply]
  rw [equiv_prod_val] at e
  have hb := (equiv y.2).2
  have hpos : 0 < card β := by omega
  constructor
  · rw [← e, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hb, zero_add]
  · rw [← e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

theorem equiv_zmod_val (M : ℕ) [NeZero M] (z : ZMod M) :
    ((equiv z : Fin (card (ZMod M))) : ℕ) = z.val := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by have := NeZero.pos M; omega⟩
  rfl

theorem equiv_symm_pi_val (M L : ℕ) [NeZero M] {q : ℕ} (h : q < card (Fin L → ZMod M))
    (l : Fin L) : ((equiv.symm ⟨q, h⟩ : Fin L → ZMod M) l).val = q / M ^ (l : ℕ) % M := by
  rw [← equiv_zmod_val]
  show ((equiv ((Equiv.arrowCongr (Equiv.refl _) equiv).symm
    (finFunctionFinEquiv.symm ⟨q, h⟩) l) : Fin M) : ℕ) = _
  simp only [Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.coe_refl,
    Function.comp_apply, id, Equiv.apply_symm_apply]
  rw [finFunctionFinEquiv_symm_apply_val]
  rfl

theorem equiv_prod_of [Enum α] [Enum β] {x : α × β} {r : ℕ}
    (h : ((equiv x : Fin (card (α × β))) : ℕ) = r) :
    ((equiv x.1 : Fin (card α)) : ℕ) = r / card β ∧ ((equiv x.2 : Fin (card β)) : ℕ) = r % card β := by
  have hr : r < card (α × β) := h ▸ (equiv x).2
  have hx : x = equiv.symm ⟨r, hr⟩ := by
    rw [Equiv.eq_symm_apply]; exact Fin.ext h
  rw [hx]
  exact equiv_symm_prod hr

/-- The digits of a grid point from its index. -/
theorem grid_digits (M L : ℕ) [NeZero M] {g : ZMod M × (Fin L → ZMod M)} {G : ℕ}
    (h : ((equiv g : Fin (card (ZMod M × (Fin L → ZMod M)))) : ℕ) = G) :
    g.1.val = G / M ^ L ∧ ∀ l : Fin L, (g.2 l).val = G / M ^ (l : ℕ) % M := by
  obtain ⟨h1, h2⟩ := equiv_prod_of h
  rw [equiv_zmod_val] at h1
  refine ⟨h1, fun l => ?_⟩
  have hG2 : (equiv g.2 : ℕ) < card (Fin L → ZMod M) := (equiv g.2).2
  have hx : g.2 = equiv.symm ⟨G % card (Fin L → ZMod M), h2 ▸ hG2⟩ := by
    rw [Equiv.eq_symm_apply]; exact Fin.ext h2
  rw [hx, equiv_symm_pi_val]
  show G % M ^ L / M ^ (l : ℕ) % M = G / M ^ (l : ℕ) % M
  have hl : (l : ℕ) < L := l.2
  rw [show M ^ L = M ^ (l : ℕ) * M ^ (L - l) by rw [← pow_add]; congr 1; omega,
    Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self M (by omega))

end Enum

namespace Prm

variable (n p : ℕ)

/-- The number of values of the low fields of the encoder registers (below the grid point). -/
abbrev cLow (i : ℕ) : ℕ :=
  Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool) * Enum.card (WcT (K₁ n p) (K₂ n p) (Q n p)) *
    Enum.card (Fin (L n p + 1) × Fin (dimL n i))

/-- The number of grid points. -/
abbrev cGrid : ℕ := Enum.card (Grid (M n p) (L n p))

theorem cGrid_eq : cGrid n p = M n p ^ (L n p + 1) := by
  show M n p * M n p ^ L n p = _
  rw [pow_succ]; ring

/-- **Decoding an encoder register**: the index of the padded index register is
`⌊q / (c_low c_grid)⌋`, and with `G = ⌊q / c_low⌋ mod c_grid` the grid point has `z₀ = ⌊G / M^L⌋`
and `z_l = ⌊G / M^l⌋ mod M`. -/
theorem dec_reg {i q : ℕ} (h : q < cE n p i) :
    ((Enum.equiv (Enum.equiv.symm ⟨q, h⟩ : ERg n p i).1 : Fin _) : ℕ) =
        q / cLow n p i / cGrid n p ∧
      ((Enum.equiv.symm ⟨q, h⟩ : ERg n p i).2.1.1.1).1.val =
        q / cLow n p i % cGrid n p / M n p ^ L n p ∧
      ∀ l : Fin (L n p), (((Enum.equiv.symm ⟨q, h⟩ : ERg n p i).2.1.1.1).2 l).val =
        q / cLow n p i % cGrid n p / M n p ^ (l : ℕ) % M n p := by
  set y : ERg n p i := Enum.equiv.symm ⟨q, h⟩ with hy
  have e0 : ((Enum.equiv y : Fin _) : ℕ) = q := by rw [hy, Equiv.apply_symm_apply]
  obtain ⟨e1, e2⟩ := Enum.equiv_prod_of e0
  obtain ⟨e3, -⟩ := Enum.equiv_prod_of e2
  obtain ⟨e4, -⟩ := Enum.equiv_prod_of e3
  obtain ⟨e5, -⟩ := Enum.equiv_prod_of e4
  have hR : Enum.card (((Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin (dimL n i))) ×
      WcT (K₁ n p) (K₂ n p) (Q n p)) × (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)) =
      cLow n p i * cGrid n p := by
    simp only [cLow, cGrid, Enum.card_prod]; ring
  have hG : q % Enum.card (((Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin (dimL n i))) ×
      WcT (K₁ n p) (K₂ n p) (Q n p)) × (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)) /
      Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool) / Enum.card (WcT (K₁ n p) (K₂ n p) (Q n p)) /
      Enum.card (Fin (L n p + 1) × Fin (dimL n i)) = q / cLow n p i % cGrid n p := by
    rw [hR, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
      show Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool) *
        (Enum.card (WcT (K₁ n p) (K₂ n p) (Q n p)) * Enum.card (Fin (L n p + 1) × Fin (dimL n i))) =
        cLow n p i by simp only [cLow]; ring, Nat.mod_mul_right_div_self]
  rw [hG] at e5
  obtain ⟨g1, g2⟩ := Enum.grid_digits (M n p) (L n p) e5
  refine ⟨?_, g1, g2⟩
  rw [e1, hR, Nat.div_div_eq_div_mul]

end Prm

end LinearQuerySynthesis
