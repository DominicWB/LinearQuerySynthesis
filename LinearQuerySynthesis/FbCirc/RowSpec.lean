/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.TermOracle

/-!
# The row records in closed form

The row records `rowRecsQ P Q t` of a phase point `t = (w, (m, a))` have phases `0` and lengths
from the rounded cumulative masses in the order of the enumeration of the labels
`(κ ⊕ Fin s) ⊕ Fin L` (`κ = Fin k`): the label `inl (inl a')` has index `a'`, `inl (inr i)` has
index `k + i` and `inr j` has index `k + s + j`.

* Generic (any enumerated label type, masses `≥ 0`): `lensQ_idx`, `ivLeft_idx` — the length of
  the label of index `x` is `F_{x+1} - F_x` and its left end is `F_x`, for the cumulative floors
  `F_x = ⌊Q Σ_{x' < x} m_{x'}⌋` (`flI`).
* `RowS.flI_good`: when the decoder accepts `μ` with `card μ = m ≠ 0`, `F_x = ⌊Q C_x / m⌋` with
  `C_x` the number of selected labels below `x` (`gI`: the elements of `μ` and the first `m - c`
  dummy labels, `c` the number of distinct elements).
* `RowS.flI_bad`: otherwise `F_x = Q [x > a]`.
* `RowS.codeRow_zero`, `RowS.decRow_zero`: the code of a label is the binary word of its index;
  the label word `N` decodes to the label of index `N` if `N < k + s + L`, else to index `0`.
-/

namespace LinearQuerySynthesis

namespace RowS

open Exec

/-! ### Cumulative floors over an enumeration -/

section Gen

variable {X : Type*} [DecidableEq X] [Enum X]

/-- The mass of the label of index `i` (zero beyond the labels). -/
def mI (m : X → ℚ) (i : ℕ) : ℚ := if h : i < Enum.card X then m (Enum.equiv.symm ⟨i, h⟩) else 0

/-- The mass of the first `k` labels. -/
def cumI (m : X → ℚ) (k : ℕ) : ℚ := ∑ i ∈ Finset.range k, mI m i

/-- **The cumulative floors** `F_k = ⌊Q Σ_{i<k} m_i⌋`. -/
def flI (Q : ℕ) (m : X → ℚ) (k : ℕ) : ℕ := ⌊(Q : ℚ) * cumI m k⌋₊

theorem length_labels : (Enum.labels X).length = Enum.card X := by simp [Enum.labels]

theorem labels_getElem (k : ℕ) (h : k < (Enum.labels X).length) :
    (Enum.labels X)[k] = Enum.equiv.symm ⟨k, by rw [length_labels] at h; exact h⟩ := by
  simp [Enum.labels]

theorem take_sum (m : X → ℚ) :
    ∀ k ≤ Enum.card X, (((Enum.labels X).take k).map m).sum = cumI m k := by
  intro k
  induction k with
  | zero => intro _; simp [cumI]
  | succ k ih =>
    intro hk
    have hk' : k < (Enum.labels X).length := by rw [length_labels]; omega
    rw [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append, ih (by omega),
      show cumI m (k + 1) = cumI m k + mI m k from Finset.sum_range_succ _ _]
    congr 1
    rw [labels_getElem k hk']
    simp [mI, show k < Enum.card X by omega]

theorem mI_equiv (m : X → ℚ) (x : X) : mI m (Enum.equiv x) = m x := by
  simp [mI, (Enum.equiv x).2]

/-- **The length of a label** is `F_{x+1} - F_x` at its index `x`. -/
theorem lensQ_idx (Q : ℕ) (m : X → ℚ) (x : X) :
    lensQ Q m (Enum.labels X) x = flI Q m ((Enum.equiv x : ℕ) + 1) - flI Q m (Enum.equiv x) := by
  have hk : ((Enum.equiv x : Fin _) : ℕ) < (Enum.labels X).length := by
    rw [length_labels]; exact (Enum.equiv x).2
  have e := TermS.lensAux_getElem Q m _ Enum.labels_nodup 0 _ hk
  rw [labels_getElem _ hk] at e
  simp only [Fin.eta, Equiv.symm_apply_apply] at e
  rw [lensQ, e, take_sum m _ (Enum.equiv x).2.le, zero_add]
  simp only [flI, cumI, Finset.sum_range_succ, mI_equiv]

theorem flI_zero (Q : ℕ) (m : X → ℚ) : flI Q m 0 = 0 := by simp [flI, cumI]

theorem flI_mono (Q : ℕ) {m : X → ℚ} (hm : ∀ x, 0 ≤ m x) : Monotone (flI Q m) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold flI cumI
  apply Nat.floor_le_floor
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Q)
  rw [Finset.sum_range_succ]
  have : 0 ≤ mI m k := by unfold mI; split_ifs <;> simp [hm]
  linarith

/-- **The left end of the label of index `i`** is `F_i`. -/
theorem ivLeft_idx (Q : ℕ) {m : X → ℚ} (hm : ∀ x, 0 ≤ m x) (i : Fin (Enum.card X)) :
    ivLeft Enum.equiv (lensQ Q m (Enum.labels X)) i = flI Q m i := by
  unfold ivLeft
  calc _ = ∑ j : Fin i, (flI Q m ((j : ℕ) + 1) - flI Q m j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [lensQ_idx, Equiv.apply_symm_apply]
        rfl
    _ = ∑ j ∈ Finset.range i, (flI Q m (j + 1) - flI Q m j) :=
        Fin.sum_univ_eq_sum_range (fun j => flI Q m (j + 1) - flI Q m j) i
    _ = flI Q m i - flI Q m 0 := Finset.sum_range_tsub (flI_mono Q hm) i
    _ = flI Q m i := by rw [flI_zero, Nat.sub_zero]

theorem cumI_card [Fintype X] (m : X → ℚ) : cumI m (Enum.card X) = ∑ x, m x := by
  rw [cumI, ← Fin.sum_univ_eq_sum_range (mI m) (Enum.card X),
    ← Equiv.sum_comp (Enum.equiv (α := X)).symm m]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mI, i.2]

/-- The lengths sum to `Q` when the masses sum to `1`. -/
theorem sum_lensQ (Q : ℕ) [Fintype X] {m : X → ℚ} (hm : ∀ x, 0 ≤ m x) (h1 : ∑ x, m x = 1) :
    ∑ x, lensQ Q m (Enum.labels X) x = Q := by
  rw [← Equiv.sum_comp (Enum.equiv (α := X)).symm]
  simp only [lensQ_idx, Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => flI Q m (j + 1) - flI Q m j) (Enum.card X),
    Finset.sum_range_tsub (flI_mono Q hm), flI_zero, Nat.sub_zero, flI, cumI_card, h1, mul_one,
    Nat.floor_natCast]

/-- The lengths sum to the last floor. -/
theorem sum_lensQ_fl (Q : ℕ) [Fintype X] {m : X → ℚ} (hm : ∀ x, 0 ≤ m x) :
    ∑ x, lensQ Q m (Enum.labels X) x = flI Q m (Enum.card X) := by
  rw [← Equiv.sum_comp (Enum.equiv (α := X)).symm]
  simp only [lensQ_idx, Equiv.apply_symm_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j => flI Q m (j + 1) - flI Q m j) (Enum.card X),
    Finset.sum_range_tsub (flI_mono Q hm), flI_zero, Nat.sub_zero]

end Gen

/-! ### The labels of the row records -/

section Labels

variable {L s k : ℕ}

theorem equiv_aa (a : Fin k) :
    ((Enum.equiv (Sum.inl (Sum.inl a) : TgR L s (Fin k)) : Fin (Enum.card (TgR L s (Fin k)))) : ℕ) =
      a := rfl

theorem equiv_ai (i : Fin s) :
    ((Enum.equiv (Sum.inl (Sum.inr i) : TgR L s (Fin k)) : Fin (Enum.card (TgR L s (Fin k)))) : ℕ) =
      k + i := rfl

theorem equiv_d (j : Fin L) :
    ((Enum.equiv (Sum.inr j : TgR L s (Fin k)) : Fin (Enum.card (TgR L s (Fin k)))) : ℕ) =
      k + s + j := rfl

theorem card_tgR : Enum.card (TgR L s (Fin k)) = k + s + L := rfl

theorem symm_aa {x : ℕ} (h : x < Enum.card (TgR L s (Fin k))) (hx : x < k) :
    (Enum.equiv.symm ⟨x, h⟩ : TgR L s (Fin k)) = Sum.inl (Sum.inl ⟨x, hx⟩) := by
  rw [Equiv.symm_apply_eq]; exact Fin.ext rfl

theorem symm_ai {x : ℕ} (h : x < Enum.card (TgR L s (Fin k))) (hx1 : k ≤ x) (hx2 : x < k + s) :
    (Enum.equiv.symm ⟨x, h⟩ : TgR L s (Fin k)) = Sum.inl (Sum.inr ⟨x - k, by omega⟩) := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [equiv_ai]; simp only; omega

theorem symm_d {x : ℕ} (h : x < Enum.card (TgR L s (Fin k))) (hx : k + s ≤ x) :
    (Enum.equiv.symm ⟨x, h⟩ : TgR L s (Fin k)) =
      Sum.inr ⟨x - (k + s), by rw [card_tgR] at h; omega⟩ := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [equiv_d]; simp only; omega

end Labels

/-! ### The masses of the row records -/

section Masses

variable {M L s k : ℕ} [NeZero M] (P : ℕ)

/-- The selected labels of an accepted history `μ` of degree `m`, by index: the elements of `μ`
and the first `m - c` dummy labels (`c` the number of distinct elements of `μ`). -/
def gI (μ : Multiset (Fin s)) (m : ℕ) (x : ℕ) : ℕ :=
  if hk : x < k then 0
  else if h : x < k + s then (if (⟨x - k, by omega⟩ : Fin s) ∈ μ then 1 else 0)
  else if x < k + s + L then (if x - (k + s) < m - μ.toFinset.card then 1 else 0)
  else 0

/-- The number of selected labels below the index `x`. -/
def CI (μ : Multiset (Fin s)) (m : ℕ) (x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range x, gI (L := L) (k := k) μ m i

theorem gI_le (μ : Multiset (Fin s)) (m x : ℕ) : gI (L := L) (k := k) μ m x ≤ 1 := by
  unfold gI; split_ifs <;> omega

/-- The row records accept the history `μ` of the phase point `t`. -/
def Good (t : Grid M L × (Fin (L + 1) × Fin k)) (μ : Multiset (Fin s)) : Prop :=
  decodeQ (s := s) P (-t.1) = some μ ∧ (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1

theorem rowMass_nonneg (t : Grid M L × (Fin (L + 1) × Fin k)) (y : TgR L s (Fin k)) :
    0 ≤ rowMassQ (s := s) P t y := by
  unfold rowMassQ
  cases decodeQ (s := s) P (-t.1) with
  | none => simp only; split_ifs <;> norm_num
  | some μ =>
    simp only
    split_ifs
    · rcases y with (a | i) | j
      · simp
      · simp only; split_ifs <;> positivity
      · simp only; split_ifs <;> positivity
    · norm_num
    · norm_num

/-- **The masses in the good case** are `gI / m`. -/
theorem mI_good {t : Grid M L × (Fin (L + 1) × Fin k)} {μ : Multiset (Fin s)} (h : Good P t μ)
    (x : ℕ) :
    mI (rowMassQ (s := s) P t) x = (gI (L := L) (k := k) μ t.2.1 x : ℚ) / ((t.2.1 : ℕ) : ℚ) := by
  obtain ⟨hd, hm, hc⟩ := h
  unfold mI
  split_ifs with hx
  · rw [rowMassQ, hd]
    simp only
    rw [ite_eq_left ⟨hm, hc⟩]
    by_cases c1 : x < k
    · rw [symm_aa hx c1]; simp [gI, c1]
    by_cases c2 : x < k + s
    · rw [symm_ai hx (by omega) c2]
      simp only [gI, c1, c2, dite_true]
      split_ifs <;> simp_all
    · rw [symm_d hx (by omega)]
      have c3 : x < k + s + L := by rw [card_tgR] at hx; exact hx
      simp only [gI, c1, c2, c3, dite_false, ite_true]
      split_ifs <;> simp_all
  · have : ¬ x < k + s + L := by rw [card_tgR] at hx; exact hx
    simp [gI, this, show ¬ x < k by omega, show ¬ x < k + s by omega]

theorem cumI_good {t : Grid M L × (Fin (L + 1) × Fin k)} {μ : Multiset (Fin s)} (h : Good P t μ)
    (x : ℕ) :
    cumI (rowMassQ (s := s) P t) x = (CI (L := L) (k := k) μ t.2.1 x : ℚ) / ((t.2.1 : ℕ) : ℚ) := by
  unfold cumI CI
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mI_good P h i

/-- **The floors in the good case**: `F_x = ⌊Q C_x / m⌋`. -/
theorem flI_good {t : Grid M L × (Fin (L + 1) × Fin k)} {μ : Multiset (Fin s)} (h : Good P t μ)
    (Q x : ℕ) :
    flI Q (rowMassQ (s := s) P t) x = Q * CI (L := L) (k := k) μ t.2.1 x / (t.2.1 : ℕ) := by
  unfold flI
  rw [cumI_good P h, ← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- The row records fall back to the basis vector of `a`. -/
def Bad (t : Grid M L × (Fin (L + 1) × Fin k)) : Prop :=
  ∀ μ, ¬ Good (s := s) P t μ

theorem mI_bad {t : Grid M L × (Fin (L + 1) × Fin k)} (h : Bad (s := s) P t) (x : ℕ) :
    mI (rowMassQ (s := s) P t) x = if x = (t.2.2 : ℕ) then 1 else 0 := by
  have hval : ∀ y : TgR L s (Fin k), rowMassQ (s := s) P t y =
      if y = Sum.inl (Sum.inl t.2.2) then 1 else 0 := by
    intro y
    unfold rowMassQ
    split
    · next μ hμ =>
      rw [ite_eq_right (fun h' => h μ ⟨hμ, h'.1, h'.2⟩)]
    · rfl
  unfold mI
  split_ifs with hx h1 h1
  · rw [hval, ite_eq_left]
    rw [Equiv.symm_apply_eq]; exact Fin.ext (by rw [equiv_aa]; exact h1)
  · rw [hval, ite_eq_right]
    intro h2
    rw [Equiv.symm_apply_eq] at h2
    have := congrArg Fin.val h2
    rw [equiv_aa] at this
    exact h1 this
  · exact absurd (h1 ▸ (show (t.2.2 : ℕ) < Enum.card (TgR L s (Fin k)) by
      rw [card_tgR]; have := t.2.2.2; omega)) hx
  · rfl

theorem cumI_bad {t : Grid M L × (Fin (L + 1) × Fin k)} (h : Bad (s := s) P t) (x : ℕ) :
    cumI (rowMassQ (s := s) P t) x = if (t.2.2 : ℕ) < x then 1 else 0 := by
  unfold cumI
  simp only [mI_bad P h, Finset.sum_ite_eq', Finset.mem_range]

/-- **The floors in the fallback**: `F_x = Q [x > a]`. -/
theorem flI_bad {t : Grid M L × (Fin (L + 1) × Fin k)} (h : Bad (s := s) P t) (Q x : ℕ) :
    flI Q (rowMassQ (s := s) P t) x = if (t.2.2 : ℕ) < x then Q else 0 := by
  unfold flI
  rw [cumI_bad P h]
  split_ifs <;> simp

/-- The number of selected labels of an accepted history is its degree. -/
theorem CI_card {μ : Multiset (Fin s)} {m : ℕ} (hc : Multiset.card μ = m) (hmL : m ≤ L) :
    CI (L := L) (k := k) μ m (k + s + L) = m := by
  have hcm : μ.toFinset.card ≤ m := hc ▸ Multiset.toFinset_card_le μ
  unfold CI
  rw [Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ Finset.range k, gI (L := L) (k := k) μ m x = 0 :=
    Finset.sum_eq_zero fun x hx => by
      have := Finset.mem_range.1 hx
      simp [gI, this]
  have h2 : ∑ x ∈ Finset.range s, gI (L := L) (k := k) μ m (k + x) = μ.toFinset.card := by
    rw [Finset.sum_range (fun x => gI (L := L) (k := k) μ m (k + x))]
    have e : ∀ i : Fin s, gI (L := L) (k := k) μ m (k + i) = if i ∈ μ then 1 else 0 := fun i => by
      have hi := i.2
      simp only [gI, show ¬ k + (i : ℕ) < k by omega, show k + (i : ℕ) < k + s by omega, dite_true,
        dite_false, Nat.add_sub_cancel_left, Fin.eta]
    simp only [e, Finset.sum_boole, Nat.cast_id]
    congr 1
    ext i; simp
  have h3 : ∑ x ∈ Finset.range L, gI (L := L) (k := k) μ m (k + s + x) = m - μ.toFinset.card := by
    have e : ∀ j < L, gI (L := L) (k := k) μ m (k + s + j) =
        if j < m - μ.toFinset.card then 1 else 0 := fun j hj => by
      simp only [gI, show ¬ k + s + j < k by omega, show ¬ k + s + j < k + s by omega,
        show k + s + j < k + s + L by omega, dite_false, ite_true, Nat.add_sub_cancel_left]
    rw [Finset.sum_congr rfl fun j hj => e j (Finset.mem_range.1 hj)]
    rw [show L = (m - μ.toFinset.card) + (L - (m - μ.toFinset.card)) by omega,
      Finset.sum_range_add]
    have e1 : ∑ x ∈ Finset.range (m - μ.toFinset.card),
        (if x < m - μ.toFinset.card then 1 else 0) = m - μ.toFinset.card := by
      rw [Finset.sum_congr rfl fun x hx => ite_eq_left (Finset.mem_range.1 hx)]; simp
    have e2 : ∑ x ∈ Finset.range (L - (m - μ.toFinset.card)),
        (if m - μ.toFinset.card + x < m - μ.toFinset.card then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => ite_eq_right (by omega)
    rw [e1, e2, add_zero]
  rw [h1, h2, h3]
  omega

/-- **The last floor is `Q`.** -/
theorem flI_card (t : Grid M L × (Fin (L + 1) × Fin k)) (Q : ℕ) :
    flI Q (rowMassQ (s := s) P t) (k + s + L) = Q := by
  by_cases h : ∃ μ, Good (s := s) P t μ
  · obtain ⟨μ, hμ⟩ := h
    rw [flI_good P hμ, CI_card hμ.2.2 (by have := t.2.1.2; omega),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hμ.2.1)]
  · rw [flI_bad P (fun μ hμ => h ⟨μ, hμ⟩), ite_eq_left (by have := t.2.2.2; omega)]

theorem flI_le (t : Grid M L × (Fin (L + 1) × Fin k)) (Q : ℕ) {x : ℕ} (hx : x ≤ k + s + L) :
    flI Q (rowMassQ (s := s) P t) x ≤ Q :=
  (flI_mono Q (rowMass_nonneg P t) hx).trans (flI_card P t Q).le

end Masses

/-! ### The codes of the row labels -/

section Codes

variable {L s k K₁ : ℕ} [NeZero k]

theorem codeRow_zero (x : TgR L s (Fin k)) :
    codeRow (K₁ := K₁) (0 : Fin k) x = natBits K₁ (Enum.equiv x : ℕ) := by
  have h0 : enumCode (TgR L s (Fin k)) K₁ (ix₀ (0 : Fin k)) = 0 := by
    rw [enumCode, show ((Enum.equiv (ix₀ (0 : Fin k) : TgR L s (Fin k)) :
      Fin (Enum.card (TgR L s (Fin k)))) : ℕ) = 0 from rfl, natBits_zero_word]
  show enumCode (TgR L s (Fin k)) K₁ x + enumCode (TgR L s (Fin k)) K₁ (ix₀ (0 : Fin k)) = _
  rw [h0, add_zero]
  rfl

/-- The label decoded from a label word: the label of index `N = bitsNat w` if `N < k + s + L`,
else the label of index `0`. -/
theorem decRow_zero (w : Fin K₁ → ZMod 2) :
    ((Enum.equiv (decRow (L := L) (s := s) (0 : Fin k) w) : Fin (Enum.card (TgR L s (Fin k)))) :
      ℕ) = if bitsNat w < k + s + L then bitsNat w else 0 := by
  have h0 : enumCode (TgR L s (Fin k)) K₁ (ix₀ (0 : Fin k)) = 0 := by
    rw [enumCode, show ((Enum.equiv (ix₀ (0 : Fin k) : TgR L s (Fin k)) :
      Fin (Enum.card (TgR L s (Fin k)))) : ℕ) = 0 from rfl, natBits_zero_word]
  unfold decRow zdec edec
  rw [h0, add_zero]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (by rw [card_tgR] at h1; exact h1) h2
  · exact absurd (by rw [card_tgR]; exact h2) h1
  · rfl

end Codes

/-! ### The record words of the row records -/

section Words

variable {M L s k K₁ K₂ Q B : ℕ} [NeZero M] [NeZero k] [NeZero B] (P : ℕ)

/-- The floors of the row records of `t`. -/
abbrev Fl (Q : ℕ) (t : Grid M L × (Fin (L + 1) × Fin k)) : ℕ → ℕ :=
  flI Q (rowMassQ (s := s) P t)

theorem row_len (t : Grid M L × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    (rowRecsQ (s := s) P Q t).len x =
      Fl (s := s) P Q t ((Enum.equiv x : ℕ) + 1) - Fl (s := s) P Q t (Enum.equiv x) :=
  lensQ_idx Q _ x

theorem row_left (t : Grid M L × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    ivLeft Enum.equiv (rowRecsQ (s := s) P Q t).len (Enum.equiv x) =
      Fl (s := s) P Q t (Enum.equiv x) :=
  ivLeft_idx Q (rowMass_nonneg P t) _

theorem row_sum (t : Grid M L × (Fin (L + 1) × Fin k)) :
    ∑ x, (rowRecsQ (s := s) P Q t).len x = Q := by
  show ∑ x, lensQ Q (rowMassQ (s := s) P t) (Enum.labels (TgR L s (Fin k))) x = Q
  rw [sum_lensQ_fl Q (rowMass_nonneg P t), card_tgR, flI_card]

theorem row_rec (t : Grid M L × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    recCode K₂ Q B (recOfR Q B (rowRecsQ (s := s) P Q t) x) =
      natBits K₂ (TermS.recIdx Q B (Fl (s := s) P Q t (Enum.equiv x))
        (Fl (s := s) P Q t ((Enum.equiv x : ℕ) + 1) - Fl (s := s) P Q t (Enum.equiv x)) 0) := by
  have hx : ((Enum.equiv x : Fin (Enum.card (TgR L s (Fin k)))) : ℕ) < k + s + L := (Enum.equiv x).2
  rw [TermS.recCode_recOfR _ _ (by rw [row_left]; exact flI_le P t Q hx.le)
    (by
      rw [row_len]
      have : Fl (s := s) P Q t ((Enum.equiv x : ℕ) + 1) ≤ Q := flI_le P t Q (by omega)
      omega) (NeZero.pos B), row_left, row_len]
  rfl

/-- **The first row word** at an offset in the interval of the label `x`. -/
theorem wordR₁_row (t : Grid M L × (Fin (L + 1) × Fin k)) (off : Fin Q) (x : TgR L s (Fin k))
    (h1 : Fl (s := s) P Q t (Enum.equiv x) ≤ off)
    (h2 : (off : ℕ) < Fl (s := s) P Q t ((Enum.equiv x : ℕ) + 1)) :
    wordR₁ K₁ K₂ Q B (codeRow (0 : Fin k)) (rowRecsQ (s := s) P Q t) id off =
      Fin.append (natBits K₁ (Enum.equiv x : ℕ))
        (natBits K₂ (TermS.recIdx Q B (Fl (s := s) P Q t (Enum.equiv x))
          (Fl (s := s) P Q t ((Enum.equiv x : ℕ) + 1) - Fl (s := s) P Q t (Enum.equiv x)) 0)) := by
  unfold wordR₁
  rw [dite_eq_left (row_sum P t)]
  have hl : ivLabel Enum.equiv (rowRecsQ (s := s) P Q t).len (row_sum P t) off = x :=
    TermS.ivLabel_eq _ _ _ off x (by rw [row_left]; exact h1)
      (by rw [row_left, row_len]; omega)
  rw [hl, codeRow_zero, row_rec]
  rfl

/-- **The second row word** at the label word `lb`. -/
theorem wordR₂_row (t : Grid M L × (Fin (L + 1) × Fin k)) (lb : Fin K₁ → ZMod 2) :
    wordR₂ K₁ K₂ Q B (decRow (L := L) (s := s) (0 : Fin k)) (rowRecsQ (s := s) P Q t) lb =
      Fin.append 0 (natBits K₂ (TermS.recIdx Q B
        (Fl (s := s) P Q t (if bitsNat lb < k + s + L then bitsNat lb else 0))
        (Fl (s := s) P Q t ((if bitsNat lb < k + s + L then bitsNat lb else 0) + 1) -
          Fl (s := s) P Q t (if bitsNat lb < k + s + L then bitsNat lb else 0)) 0)) := by
  unfold wordR₂
  rw [row_rec, decRow_zero]

end Words

end RowS

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The row fields of an encoder register -/

/-- The number of values of the row scratch and the degree flag. -/
abbrev cWB : ℕ := Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)

/-- The number of values of the column work. -/
abbrev cWc : ℕ := Enum.card (WcT (K₁ n p) (K₂ n p) (Q n p))

/-- The number of values of the degree and retained-index registers. -/
abbrev cMA (i : ℕ) : ℕ := Enum.card (Fin (L n p + 1) × Fin (dimL n i))

/-- **Decoding the row fields of an encoder register**: with `G = ⌊q / (c_WB c_Wc)⌋ mod c_MA`,
the degree is `⌊G / k⌋` and the retained index `G mod k`; with `R = ⌊(q mod c_WB) / 2⌋`, the
offset is `R mod Q` and the label word has value `⌊⌊R / Q⌋ / 2^{K₂ + K₁}⌋`. -/
theorem row_reg {i q : ℕ} (h : q < cE n p i) :
    (((Enum.equiv.symm ⟨q, h⟩ : ERg n p i).2.1.1.2.1 : Fin (L n p + 1)) : ℕ) =
        q / cWB n p / cWc n p % cMA n p i / dimL n i ∧
      (((Enum.equiv.symm ⟨q, h⟩ : ERg n p i).2.1.1.2.2 : Fin (dimL n i)) : ℕ) =
        q / cWB n p / cWc n p % cMA n p i % dimL n i ∧
      (((Enum.equiv.symm ⟨q, h⟩ : ERg n p i).2.2.1.2 : Fin (Q n p)) : ℕ) =
        q % cWB n p / 2 % Q n p ∧
      bitsNat (Enum.equiv.symm ⟨q, h⟩ : ERg n p i).2.2.1.1.1 =
        q % cWB n p / 2 / Q n p / (2 ^ K₂ n p * 2 ^ K₁ n p) := by
  set y : ERg n p i := Enum.equiv.symm ⟨q, h⟩ with hy
  have e0 : ((Enum.equiv y : Fin _) : ℕ) = q := by rw [hy, Equiv.apply_symm_apply]
  obtain ⟨-, e2⟩ := Enum.equiv_prod_of e0
  obtain ⟨e3, e4⟩ := Enum.equiv_prod_of e2
  obtain ⟨e5, -⟩ := Enum.equiv_prod_of e3
  obtain ⟨-, e7⟩ := Enum.equiv_prod_of e5
  obtain ⟨e8, e9⟩ := Enum.equiv_prod_of e7
  obtain ⟨e10, -⟩ := Enum.equiv_prod_of e4
  obtain ⟨e11, e12⟩ := Enum.equiv_prod_of e10
  obtain ⟨e13, -⟩ := Enum.equiv_prod_of e11
  have hC : Enum.card (((Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin (dimL n i))) ×
      WcT (K₁ n p) (K₂ n p) (Q n p)) × (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)) =
      (cGrid n p * cMA n p i * cWc n p) * cWB n p := rfl
  have m1 : q % Enum.card (((Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin (dimL n i))) ×
      WcT (K₁ n p) (K₂ n p) (Q n p)) × (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)) % cWB n p =
      q % cWB n p := by
    rw [hC]; exact Nat.mod_mul_left_mod _ _ _
  have m2 : q % Enum.card (((Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin (dimL n i))) ×
      WcT (K₁ n p) (K₂ n p) (Q n p)) × (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)) / cWB n p /
      cWc n p % cMA n p i = q / cWB n p / cWc n p % cMA n p i := by
    rw [hC, Nat.mod_mul_left_div_self, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := e8; rw [m2] at this; exact this
  · have := e9; rw [m2] at this; exact this
  · have := e12; rw [m1] at this; exact this
  · have := e13; rw [m1] at this; exact this

/-- The encoder register of the transition from level `i + 1`, decoded from the address. -/
def yOf (b : ℕ → ℕ) (i : ℕ) : ERg n p i :=
  Enum.equiv.symm ⟨qOf n p b i, Nat.mod_lt _ (cE_pos n p i)⟩

/-- The row word of the kind `k ∈ {2, 3}` at the encoder register `y` of level `i + 1`. -/
def rowW (i : ℕ) (k : Fin 8) (y : ERg n p i) : Fin (K₁ n p + K₂ n p) → ZMod 2 :=
  if k = 2 then
    wordR₁ (K₁ n p) (K₂ n p) (Q n p) (B n p) (codeRow (0 : Fin (dimL n i)))
      (rowRecsQ (s := s n (i + 1)) (P n p) (Q n p) y.2.1.1) id y.2.2.1.2
  else
    wordR₂ (K₁ n p) (K₂ n p) (Q n p) (B n p) (decRow (L := L n p) (s := s n (i + 1))
      (0 : Fin (dimL n i))) (rowRecsQ (s := s n (i + 1)) (P n p) (Q n p) y.2.1.1) y.2.2.1.1.1

/-- **The word of a row tag** of level `i + 1` is the row word of the encoder register of the
address at that level, whatever the matrices along the path. -/
theorem pathC_row (b : ℕ → ℕ) {i : ℕ} {t : Fin (J n + 1) × Fin 8}
    (hti : t.1 = Fin.ofNat (J n + 1) (i + 1)) (hiJ : i < J n) (ht : t.2 = 2 ∨ t.2 = 3) :
    ∀ j ≤ J n, i + 1 ≤ j → ∀ (Uq : Matrix (Fin (dimL n j)) (Fin (dimL n j)) QC),
      (pathC n p j Uq t (vN n p b % cRTop n p % cR n p j)).val = rowW n p i t.2 (yOf n p b i) := by
  intro j
  induction j with
  | zero => intro _ h; omega
  | succ j ih =>
    intro hj hij Uq
    have : NeZero (dimR (d₀ n) (s n) j) := ⟨by have := dimR_pos (s n) (ok n p).hd0 j; omega⟩
    have hlt : qOf n p b j < cE n p j := Nat.mod_lt _ (cE_pos n p j)
    have hq := qOf_eq n p b j
    have hv : vN n p b % cRTop n p % cR n p (j + 1) / cR n p j < cE n p j := by rw [hq]; exact hlt
    rw [pathC]
    dsimp only
    rw [dite_eq_left hv]
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left hti, Cnt.val_mk, recWordC_val n p _ _ t hti _ (fun _ _ _ => 0)]
      have hyeq : (Enum.equiv.symm ⟨vN n p b % cRTop n p % cR n p (j + 1) / cR n p j, hv⟩ :
          ERg n p j) = yOf n p b j := by
        unfold yOf; congr 1; exact Fin.ext hq
      rw [hyeq]
      rcases ht with h2 | h3
      · rw [show t = tgAt (J n) j 2 from Prod.ext hti h2]
        simp only [stageWordR, tgAt, rowW]
        simp only [Prod.mk.injEq, true_and, Fin.reduceEq, ite_false, ite_true]
        rfl
      · rw [show t = tgAt (J n) j 3 from Prod.ext hti h3]
        simp only [stageWordR, tgAt, rowW]
        simp only [Prod.mk.injEq, true_and, Fin.reduceEq, ite_false, ite_true]
        rfl
    · have hti' : t.1 ≠ Fin.ofNat (J n + 1) (j + 1) := by
        intro h
        rw [hti] at h
        have := congrArg Fin.val h
        rw [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this
        omega
      rw [ite_eq_right hti', Cnt.val_mk, Nat.mod_mod_of_dvd _ (cR_dvd n p j)]
      exact ih (by omega) (by omega) _

/-! ### The complete row words -/

/-- The floors of the row records at the encoder register `y`. -/
abbrev rF {i : ℕ} (y : ERg n p i) : ℕ → ℕ :=
  RowS.Fl (s := s n (i + 1)) (P n p) (Q n p) y.2.1.1

/-- **The complete first row word**, for the label `x` whose interval holds the offset. -/
theorem gword_row2 {i : ℕ} (y : ERg n p i) (x : TgR (L n p) (s n (i + 1)) (Fin (dimL n i)))
    (h1 : rF n p y (Enum.equiv x) ≤ y.2.2.1.2)
    (h2 : (y.2.2.1.2 : ℕ) < rF n p y ((Enum.equiv x : ℕ) + 1)) :
    gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p) (rowW n p i 2 y) =
      Fin.append (natBits (K₁ n p) (Enum.equiv x : ℕ))
        (Fin.append (natBits (K₂ n p) (TermS.recIdx (Q n p) (B n p) (rF n p y (Enum.equiv x))
            (rF n p y ((Enum.equiv x : ℕ) + 1) - rF n p y (Enum.equiv x)) 0))
          (Fin.append (natBits (Kh n p) (flagH (rF n p y ((Enum.equiv x : ℕ) + 1) -
              rF n p y (Enum.equiv x))))
            (natBits (bF n p) (flagRes (bF n p) (rF n p y ((Enum.equiv x : ℕ) + 1) -
              rF n p y (Enum.equiv x)))))) := by
  have hx : ((Enum.equiv x : Fin (Enum.card (TgR (L n p) (s n (i + 1)) (Fin (dimL n i))))) : ℕ) <
      dimL n i + s n (i + 1) + L n p := (Enum.equiv x).2
  have hl : rF n p y (Enum.equiv x) ≤ Q n p :=
    RowS.flI_le (s := s n (i + 1)) (P n p) y.2.1.1 (Q n p) (x := Enum.equiv x) hx.le
  have hr : rF n p y ((Enum.equiv x : ℕ) + 1) ≤ Q n p :=
    RowS.flI_le (s := s n (i + 1)) (P n p) y.2.1.1 (Q n p) (x := (Enum.equiv x : ℕ) + 1)
      (Nat.succ_le_of_lt hx)
  unfold rowW
  rw [ite_eq_left rfl, RowS.wordR₁_row _ _ _ x h1 h2]
  exact TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) (NeZero.pos _) (ok n p).hrec

/-- The label index decoded from the label word of value `N`. -/
def x₂ (i N : ℕ) : ℕ := if N < dimL n i + s n (i + 1) + L n p then N else 0

/-- **The complete second row word.** -/
theorem gword_row3 {i : ℕ} (y : ERg n p i) :
    gWord (K₁ n p) (K₂ n p) (Q n p) (B n p) (Kh n p) (bF n p) (rowW n p i 3 y) =
      Fin.append (natBits (K₁ n p) 0)
        (Fin.append (natBits (K₂ n p) (TermS.recIdx (Q n p) (B n p)
            (rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1)))
            (rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1) + 1) -
              rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1))) 0))
          (Fin.append (natBits (Kh n p) (flagH (rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1) + 1) -
              rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1)))))
            (natBits (bF n p) (flagRes (bF n p)
              (rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1) + 1) -
                rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1))))))) := by
  have hx : x₂ n p i (bitsNat y.2.2.1.1.1) < dimL n i + s n (i + 1) + L n p := by
    unfold x₂; split_ifs with h
    · exact h
    · have := dimR_pos (s n) (ok n p).hd0 i; simp only [dimL] at *; omega
  have hl : rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1)) ≤ Q n p :=
    RowS.flI_le (s := s n (i + 1)) (P n p) y.2.1.1 (Q n p) hx.le
  have hr : rF n p y (x₂ n p i (bitsNat y.2.2.1.1.1) + 1) ≤ Q n p :=
    RowS.flI_le (s := s n (i + 1)) (P n p) y.2.1.1 (Q n p)
      (x := x₂ n p i (bitsNat y.2.2.1.1.1) + 1) (Nat.succ_le_of_lt hx)
  unfold rowW
  rw [ite_eq_right (by decide), RowS.wordR₂_row, natBits_zero_word]
  exact TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) (NeZero.pos _) (ok n p).hrec

/-- **The interval of an offset**: for monotone floors from `0` to `Q`, every offset below `Q`
lies in exactly one interval `[F_x, F_{x+1})`, `x < N`. -/
theorem sel_exists {F : ℕ → ℕ} (h0 : F 0 = 0) {N Q : ℕ} (hN : F N = Q) {off : ℕ} (hoff : off < Q) :
    ∃ x < N, F x ≤ off ∧ off < F (x + 1) := by
  have hex : ∃ x, off < F (x + 1) ∧ x < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; rw [h0] at hN; omega
    · exact ⟨N - 1, by rw [Nat.sub_add_cancel h, hN]; exact hoff, by omega⟩
  classical
  let x := Nat.find hex
  have hx : off < F (x + 1) ∧ x < N := Nat.find_spec hex
  refine ⟨x, hx.2, ?_, hx.1⟩
  rcases Nat.eq_zero_or_pos x with h | h
  · rw [h, h0]; exact Nat.zero_le _
  · have hmin := Nat.find_min hex (show x - 1 < x by omega)
    rw [Nat.sub_add_cancel h] at hmin
    by_contra hc
    exact hmin ⟨by omega, by omega⟩

theorem sel_unique {F : ℕ → ℕ} (hF : Monotone F) {off x z : ℕ} (hx : F x ≤ off ∧ off < F (x + 1))
    (hz : F z ≤ off ∧ off < F (z + 1)) : x = z := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · have := hF (show x + 1 ≤ z by omega); omega
  · have := hF (show z + 1 ≤ x by omega); omega

end Prm

end LinearQuerySynthesis
