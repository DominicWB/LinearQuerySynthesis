/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.ColVal2

/-!
# The column records in closed form

The column records `colRecsQ` are `ampRecs` over the labels `(Fin (L + 1) × Fin k) ⊕ Unit` in the
order of their enumeration: the label `(m, a)` has index `m k + a` and the failure label `D =
(L + 1) k`.

* Generic (`ι ⊕ Unit` for any enumerated `ι`, masses `mass`, the failure label carrying
  `1 - Σ mass`): the floors are `F_x = ⌊Q Σ_{i < x} mass_i⌋` for `x ≤ D` and `F_{D+1} = Q`
  (`flI_le_card`, `flI_top`).
* `codeCol_lgC`: the code of a label is `2x` (`x < D`) or `1`; `decCol_idx`: the label word `N`
  decodes to the label of index `N/2` for `N < 2D` even, else to the failure label.
* `wordR₁_col`, `wordR₂_col`: the two column words, from the floors, the codes and the phases.
-/

namespace LinearQuerySynthesis

namespace ColS

open Exec

/-! ### Labels with a failure label -/

section Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Enum ι]

theorem idx_inl (y : ι) :
    ((Enum.equiv (Sum.inl y : ι ⊕ Unit) : Fin (Enum.card (ι ⊕ Unit))) : ℕ) = (Enum.equiv y : ℕ) :=
  rfl

theorem idx_inr :
    ((Enum.equiv (Sum.inr () : ι ⊕ Unit) : Fin (Enum.card (ι ⊕ Unit))) : ℕ) = Enum.card ι := rfl

theorem card_sumU : Enum.card (ι ⊕ Unit) = Enum.card ι + 1 := rfl

theorem symm_inl {i : ℕ} (h : i < Enum.card (ι ⊕ Unit)) (hi : i < Enum.card ι) :
    (Enum.equiv.symm ⟨i, h⟩ : ι ⊕ Unit) = Sum.inl (Enum.equiv.symm ⟨i, hi⟩) := by
  rw [Equiv.symm_apply_eq]; apply Fin.ext; rw [idx_inl, Equiv.apply_symm_apply]

/-- The masses extended by the failure label. -/
abbrev mX (mass : ι → ℚ) : ι ⊕ Unit → ℚ := Sum.elim mass fun _ => 1 - ∑ i, mass i

/-- The mass of the label of index `i` (zero beyond the labels). -/
def mOf (mass : ι → ℚ) (i : ℕ) : ℚ := if h : i < Enum.card ι then mass (Enum.equiv.symm ⟨i, h⟩) else 0

theorem mX_nonneg {mass : ι → ℚ} (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1) (x : ι ⊕ Unit) :
    0 ≤ mX mass x := by
  rcases x with y | u
  · exact hm y
  · show 0 ≤ 1 - ∑ i, mass i; linarith

theorem cumI_mX (mass : ι → ℚ) {x : ℕ} (hx : x ≤ Enum.card ι) :
    RowS.cumI (mX mass) x = ∑ i ∈ Finset.range x, mOf mass i := by
  unfold RowS.cumI
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < Enum.card ι := by have := Finset.mem_range.1 hi; omega
  unfold RowS.mI mOf
  rw [dite_eq_left (by rw [card_sumU]; omega), dite_eq_left hi', symm_inl _ hi']
  rfl

/-- **The floors below the failure label.** -/
theorem flI_le_card (Q : ℕ) (mass : ι → ℚ) {x : ℕ} (hx : x ≤ Enum.card ι) :
    RowS.flI Q (mX mass) x = ⌊(Q : ℚ) * ∑ i ∈ Finset.range x, mOf mass i⌋₊ := by
  unfold RowS.flI; rw [cumI_mX mass hx]

/-- **The last floor is `Q`.** -/
theorem flI_top (Q : ℕ) (mass : ι → ℚ) : RowS.flI Q (mX mass) (Enum.card ι + 1) = Q := by
  unfold RowS.flI
  rw [← card_sumU, RowS.cumI_card, Fintype.sum_sum_type]
  simp

end Gen

/-! ### The column labels -/

section Labels

variable {L k : ℕ}

theorem idx_pair (m : Fin (L + 1)) (a : Fin k) :
    ((Enum.equiv ((m, a) : Fin (L + 1) × Fin k) : Fin (Enum.card (Fin (L + 1) × Fin k))) : ℕ) =
      m * k + a := by
  rw [Enum.equiv_prod_val]; simp only [Enum.card_fin]; show (a : ℕ) + k * m = _; ring

theorem card_pair : Enum.card (Fin (L + 1) × Fin k) = (L + 1) * k := rfl

/-- The code value of the label of index `x`. -/
def codeV (D x : ℕ) : ℕ := if x < D then 2 * x else 1

variable {K₁ : ℕ} [NeZero k]

theorem enumCode_base :
    enumCode ((Fin (L + 1) × Fin k) × Bool) K₁ (((0 : Fin (L + 1)), (0 : Fin k)), false) = 0 := by
  rw [enumCode, show ((Enum.equiv ((((0 : Fin (L + 1)), (0 : Fin k)), false) :
    (Fin (L + 1) × Fin k) × Bool) : Fin (Enum.card ((Fin (L + 1) × Fin k) × Bool))) : ℕ) = 0 from by
      rw [Enum.equiv_prod_val, Enum.equiv_prod_val]; rfl, natBits_zero_word]

/-- **The code of a column label** is the binary word of `2x` (`x < D`) or `1`. -/
theorem codeCol_lgC (x : (Fin (L + 1) × Fin k) ⊕ Unit) :
    codeCol (L := L) (K₁ := K₁) (0 : Fin k) (lgC 0 x) =
      natBits K₁ (codeV ((L + 1) * k) (Enum.equiv x : ℕ)) := by
  rcases x with ma | u
  · show enumCode _ K₁ (ma, false) + enumCode _ K₁ (((0 : Fin (L + 1)), (0 : Fin k)), false) = _
    rw [enumCode_base, add_zero, enumCode, idx_inl, codeV,
      ite_eq_left (by have := (Enum.equiv ma).2; exact this)]
    congr 1
    rw [Enum.equiv_prod_val]
    show (0 : ℕ) + 2 * _ = _
    ring
  · show enumCode _ K₁ (((0 : Fin (L + 1)), (0 : Fin k)), true) +
      enumCode _ K₁ (((0 : Fin (L + 1)), (0 : Fin k)), false) = _
    rw [enumCode_base, add_zero, enumCode, idx_inr, card_pair, codeV, ite_eq_right (lt_irrefl _)]
    congr 1

/-- The label index decoded from a label word of value `N`. -/
def x2V (D N : ℕ) : ℕ := if N < 2 * D ∧ N % 2 = 0 then N / 2 else D

/-- **The decoded column label**: the label of index `N/2` for `N < 2D` even, else the failure
label. -/
theorem decCol_idx (w : Fin K₁ → ZMod 2) :
    ((Enum.equiv (decCol (L := L) (K₁ := K₁) (0 : Fin k) w) :
      Fin (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit))) : ℕ) = x2V ((L + 1) * k) (bitsNat w) := by
  have hz : zdec ((Fin (L + 1) × Fin k) × Bool) K₁ (((0 : Fin (L + 1)), (0 : Fin k)), false) w =
      edec ((Fin (L + 1) × Fin k) × Bool) K₁ w := by
    rw [zdec, enumCode_base, add_zero]
  unfold decCol
  rw [hz]
  unfold edec
  by_cases hc : bitsNat w < Enum.card ((Fin (L + 1) × Fin k) × Bool)
  · rw [dite_eq_left hc]
    obtain ⟨e1, e2⟩ := Enum.equiv_symm_prod (α := Fin (L + 1) × Fin k) (β := Bool) hc
    set y : (Fin (L + 1) × Fin k) × Bool := Enum.equiv.symm ⟨bitsNat w, hc⟩ with hy
    have hc' : bitsNat w < 2 * ((L + 1) * k) := by
      have : Enum.card ((Fin (L + 1) × Fin k) × Bool) = (L + 1) * k * 2 := rfl
      omega
    rcases hb : y.2 with _ | _
    · have hev : bitsNat w % 2 = 0 := by rw [hb] at e2; exact e2.symm
      have hy2 : y = (y.1, false) := Prod.ext rfl hb
      rw [hy2]
      show ((Enum.equiv (Sum.inl y.1 : (Fin (L + 1) × Fin k) ⊕ Unit) : Fin _) : ℕ) = _
      rw [idx_inl, e1, x2V, ite_eq_left ⟨hc', hev⟩]
      rfl
    · have hod : bitsNat w % 2 = 1 := by rw [hb] at e2; exact e2.symm
      have hy2 : y = (y.1, true) := Prod.ext rfl hb
      rw [hy2]
      show ((Enum.equiv (Sum.inr () : (Fin (L + 1) × Fin k) ⊕ Unit) : Fin _) : ℕ) = _
      rw [idx_inr, card_pair, x2V, ite_eq_right (by omega)]
  · rw [dite_eq_right hc]
    show ((Enum.equiv (Sum.inr () : (Fin (L + 1) × Fin k) ⊕ Unit) : Fin _) : ℕ) = _
    have : ¬ (bitsNat w < 2 * ((L + 1) * k)) := by
      have : Enum.card ((Fin (L + 1) × Fin k) × Bool) = (L + 1) * k * 2 := rfl
      omega
    rw [idx_inr, card_pair, x2V, ite_eq_right (by tauto)]

end Labels

/-! ### The column words -/

section Words

variable {L k K₁ K₂ Q B : ℕ} [NeZero B]

/-- The floors of the column records with the masses `mass`. -/
abbrev Fc (Q : ℕ) (mass : Fin (L + 1) × Fin k → ℚ) : ℕ → ℕ := RowS.flI Q (mX mass)

theorem col_len (mass : Fin (L + 1) × Fin k → ℚ) (ph : Fin (L + 1) × Fin k → ℕ)
    (x : (Fin (L + 1) × Fin k) ⊕ Unit) :
    (ampRecs Q (colLabels L k) mass ph).len x =
      Fc Q mass ((Enum.equiv x : ℕ) + 1) - Fc Q mass (Enum.equiv x) := by
  show lensQ Q (mX mass) (colLabels L k) x = _
  rw [colLabels_eq]
  exact RowS.lensQ_idx Q _ x

theorem col_left {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1)
    (ph : Fin (L + 1) × Fin k → ℕ) (x : (Fin (L + 1) × Fin k) ⊕ Unit) :
    ivLeft Enum.equiv (ampRecs Q (colLabels L k) mass ph).len (Enum.equiv x) =
      Fc Q mass (Enum.equiv x) := by
  show ivLeft Enum.equiv (lensQ Q (mX mass) (colLabels L k)) (Enum.equiv x) = _
  rw [colLabels_eq]
  exact RowS.ivLeft_idx Q (mX_nonneg hm hS) _

theorem col_sum {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1)
    (ph : Fin (L + 1) × Fin k → ℕ) : ∑ x, (ampRecs Q (colLabels L k) mass ph).len x = Q := by
  show ∑ x, lensQ Q (mX mass) (colLabels L k) x = Q
  rw [colLabels_eq, RowS.sum_lensQ_fl Q (mX_nonneg hm hS), card_sumU, card_pair, ← card_pair,
    flI_top]

theorem Fc_mono {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1) :
    Monotone (Fc Q mass) :=
  RowS.flI_mono Q (mX_nonneg hm hS)

theorem Fc_le {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1)
    {x : ℕ} (hx : x ≤ (L + 1) * k + 1) : Fc Q mass x ≤ Q := by
  have := Fc_mono (Q := Q) hm hS hx
  rwa [show (L + 1) * k + 1 = Enum.card (Fin (L + 1) × Fin k) + 1 from rfl, Fc, flI_top] at this

/-- The phase residue of a column label (`0` for the failure label). -/
abbrev phX (ph : Fin (L + 1) × Fin k → ℕ) : (Fin (L + 1) × Fin k) ⊕ Unit → ℕ :=
  Sum.elim ph fun _ => 0

theorem col_rec {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y) (hS : ∑ y, mass y ≤ 1)
    {ph : Fin (L + 1) × Fin k → ℕ} (hph : ∀ y, ph y < B) (x : (Fin (L + 1) × Fin k) ⊕ Unit) :
    recCode K₂ Q B (recOfR Q B (ampRecs Q (colLabels L k) mass ph) x) =
      natBits K₂ (TermS.recIdx Q B (Fc Q mass (Enum.equiv x))
        (Fc Q mass ((Enum.equiv x : ℕ) + 1) - Fc Q mass (Enum.equiv x)) (phX ph x)) := by
  have hx : ((Enum.equiv x : Fin (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit))) : ℕ) <
      (L + 1) * k + 1 := (Enum.equiv x).2
  have hpx : phX ph x < B := by
    rcases x with y | u
    · exact hph y
    · exact NeZero.pos B
  rw [TermS.recCode_recOfR _ _ (by rw [col_left hm hS]; exact Fc_le hm hS hx.le)
    (by rw [col_len]; exact (Nat.sub_le _ _).trans (Fc_le hm hS (by omega)))
    (by show phX ph x < B; exact hpx), col_left hm hS, col_len]
  rfl

variable [NeZero k]

/-- **The first column word** at an offset in the interval of the label `x`. -/
theorem wordR₁_col {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y)
    (hS : ∑ y, mass y ≤ 1) {ph : Fin (L + 1) × Fin k → ℕ} (hph : ∀ y, ph y < B) (t : Fin Q)
    (x : (Fin (L + 1) × Fin k) ⊕ Unit) (h1 : Fc Q mass (Enum.equiv x) ≤ t)
    (h2 : (t : ℕ) < Fc Q mass ((Enum.equiv x : ℕ) + 1)) :
    wordR₁ K₁ K₂ Q B (codeCol (L := L) (0 : Fin k)) (ampRecs Q (colLabels L k) mass ph) (lgC 0) t =
      Fin.append (natBits K₁ (codeV ((L + 1) * k) (Enum.equiv x : ℕ)))
        (natBits K₂ (TermS.recIdx Q B (Fc Q mass (Enum.equiv x))
          (Fc Q mass ((Enum.equiv x : ℕ) + 1) - Fc Q mass (Enum.equiv x)) (phX ph x))) := by
  unfold wordR₁
  rw [dite_eq_left (col_sum hm hS ph)]
  have hl : ivLabel Enum.equiv (ampRecs Q (colLabels L k) mass ph).len (col_sum hm hS ph) t = x :=
    TermS.ivLabel_eq _ _ _ t x (by rw [col_left hm hS]; exact h1)
      (by rw [col_left hm hS, col_len]; omega)
  rw [hl, codeCol_lgC, col_rec hm hS hph]

/-- **The second column word** at the label word `lb`. -/
theorem wordR₂_col {mass : Fin (L + 1) × Fin k → ℚ} (hm : ∀ y, 0 ≤ mass y)
    (hS : ∑ y, mass y ≤ 1) {ph : Fin (L + 1) × Fin k → ℕ} (hph : ∀ y, ph y < B)
    (lb : Fin K₁ → ZMod 2) :
    wordR₂ K₁ K₂ Q B (decCol (L := L) (K₁ := K₁) (0 : Fin k)) (ampRecs Q (colLabels L k) mass ph) lb =
      Fin.append 0 (natBits K₂ (TermS.recIdx Q B
        (Fc Q mass (x2V ((L + 1) * k) (bitsNat lb)))
        (Fc Q mass (x2V ((L + 1) * k) (bitsNat lb) + 1) - Fc Q mass (x2V ((L + 1) * k) (bitsNat lb)))
        (phX ph (decCol (L := L) (K₁ := K₁) (0 : Fin k) lb)))) := by
  unfold wordR₂
  rw [col_rec hm hS hph, decCol_idx]

end Words

end ColS

namespace Prm

open SLC SLC.WExp Exec SelC Matrix FbC

variable (n p : ℕ)

/-! ### The column words of an encoder register -/

/-- The scanned matrix of the stage of level `c + 1` for the matrix `Uq` of level `c + 1`. -/
abbrev scW {c : ℕ} (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) :
    Matrix (Fin (dimL n c) ⊕ Fin (s n (c + 1))) (Fin (dimL n c) ⊕ Fin (s n (c + 1))) QC :=
  permRowsQ (execPerm (stW n Uq) (dfltRow n p c)) (stW n Uq)

/-- The matrix of the column records of the kind `κ`: `W` for the kinds below `4`, `W†`. -/
def colV {c : ℕ} (κ : ℕ) (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) :
    Matrix (Fin (dimL n c) ⊕ Fin (s n (c + 1))) (Fin (dimL n c) ⊕ Fin (s n (c + 1))) QC :=
  if κ < 4 then scW n p Uq else (scW n p Uq)ᴴ

/-- The column records of the kind `κ` at the index `x` and the phase point `z`. -/
abbrev colR {c : ℕ} (κ : ℕ) (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC)
    (x : TgR (L n p) (s n (c + 1)) (Fin (dimL n c))) (z : Grid (M n p) (L n p)) :
    Recs ((Fin (L n p + 1) × Fin (dimL n c)) ⊕ Unit) :=
  colRecsQ (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p) (colV n p κ Uq) x z

/-- **The column word** of the kind `κ ∈ {0, 1, 4, 5}` at the encoder register `y` of level
`c + 1`, for the matrix `Uq` of level `c + 1`. -/
def colW (c : ℕ) (κ : Fin 8) (y : ERg n p c)
    (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) : Fin (K₁ n p + K₂ n p) → ZMod 2 :=
  if κ = 0 ∨ κ = 4 then
    wordR₁ (K₁ n p) (K₂ n p) (Q n p) (B n p) (codeCol (L := L n p) (0 : Fin (dimL n c)))
      (colR n p κ Uq y.1 y.2.1.1.1) (lgC 0) y.2.1.2.2.2
  else
    wordR₂ (K₁ n p) (K₂ n p) (Q n p) (B n p) (decCol (L := L n p) (K₁ := K₁ n p) (0 : Fin (dimL n c)))
      (colR n p κ Uq y.1 y.2.1.1.1) y.2.1.2.2.1.1

/-- **The word of a column tag at its own level** is the column word of the encoder register of
the address. -/
theorem pathC_col_top (b : ℕ → ℕ) {c : ℕ} {t : Fin (J n + 1) × Fin 8}
    (hti : t.1 = Fin.ofNat (J n + 1) (c + 1)) (ht : t.2 = 0 ∨ t.2 = 1 ∨ t.2 = 4 ∨ t.2 = 5)
    (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) :
    (pathC n p (c + 1) Uq t (vN n p b % cRTop n p % cR n p (c + 1))).val =
      colW n p c t.2 (yOf n p b c) Uq := by
  have : NeZero (dimR (d₀ n) (s n) c) := ⟨by have := dimR_pos (s n) (ok n p).hd0 c; omega⟩
  have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
  have hq := qOf_eq n p b c
  have hv : vN n p b % cRTop n p % cR n p (c + 1) / cR n p c < cE n p c := by rw [hq]; exact hlt
  have hπ : (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
      (dfltRow n p c)).val).val = execPerm (stW n Uq) (dfltRow n p c) := by
    rw [Exec.permC, Cnt.val_mk, execRowsC_val]; rfl
  rw [pathC]
  dsimp only
  rw [dite_eq_left hv, ite_eq_left hti, Cnt.val_mk, recWordC_val n p _ _ t hti _ (fun _ _ _ => 0)]
  have hyeq : (Enum.equiv.symm ⟨vN n p b % cRTop n p % cR n p (c + 1) / cR n p c, hv⟩ :
      ERg n p c) = yOf n p b c := by
    unfold yOf; congr 1; exact Fin.ext hq
  rw [hyeq, hπ]
  rcases ht with h | h | h | h
  · rw [show t = tgAt (J n) c 0 from Prod.ext hti h]
    simp only [stageWordR, tgAt, colW, colR, colV]
    simp only [Prod.mk.injEq, true_and, Fin.reduceEq, ite_false, ite_true, or_false]
    rfl
  · rw [show t = tgAt (J n) c 1 from Prod.ext hti h]
    simp only [stageWordR, tgAt, colW, colR, colV]
    simp only [Prod.mk.injEq, true_and, Fin.reduceEq, ite_false, ite_true, or_self]
    rfl
  · rw [show t = tgAt (J n) c 4 from Prod.ext hti h]
    simp only [stageWordR, tgAt, colW, colR, colV]
    simp only [Prod.mk.injEq, true_and, Fin.reduceEq, ite_false, ite_true, or_true]
    rfl
  · rw [show t = tgAt (J n) c 5 from Prod.ext hti h]
    simp only [stageWordR, tgAt, colW, colR, colV]
    simp only [Prod.mk.injEq, true_and, Fin.reduceEq, ite_false, ite_true, or_self]
    rfl

/-- **The word of a tag below a level** is the word of the child matrix at the grid point of the
address. -/
theorem pathC_desc (b : ℕ → ℕ) {c : ℕ} {t : Fin (J n + 1) × Fin 8}
    (hti : t.1 ≠ Fin.ofNat (J n + 1) (c + 1))
    (Uq : Matrix (Fin (dimL n (c + 1))) (Fin (dimL n (c + 1))) QC) :
    (pathC n p (c + 1) Uq t (vN n p b % cRTop n p % cR n p (c + 1))).val =
      (pathC n p c (chM n p Uq (gridOf n p b c)) t (vN n p b % cRTop n p % cR n p c)).val := by
  have : NeZero (dimR (d₀ n) (s n) c) := ⟨by have := dimR_pos (s n) (ok n p).hd0 c; omega⟩
  have hπ : (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
      (dfltRow n p c)).val).val = execPerm (stW n Uq) (dfltRow n p c) := by
    rw [Exec.permC, Cnt.val_mk, execRowsC_val]; rfl
  have hlt : qOf n p b c < cE n p c := Nat.mod_lt _ (cE_pos n p c)
  have hq := qOf_eq n p b c
  have hv : vN n p b % cRTop n p % cR n p (c + 1) / cR n p c < cE n p c := by rw [hq]; exact hlt
  rw [pathC]
  dsimp only
  rw [dite_eq_left hv, ite_eq_right hti, Cnt.val_mk, Nat.mod_mod_of_dvd _ (cR_dvd n p c)]
  have hC : ∀ z : Grid (M n p) (L n p), (childQC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
      (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p c)).val).val (KM n p) (P n p) (Dτ n p + 5 * (c + 1)) z).val.get =
        chM n p Uq z := fun z =>
    (congrArg QArr.get (childQC_val (Uq.submatrix finSumFinEquiv finSumFinEquiv)
      (Exec.permC (execRowsC (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (dfltRow n p c)).val).val (KM n p) (P n p) (Dτ n p + 5 * (c + 1)) z)).trans
      (congrArg (fun π : Equiv.Perm (Fin (dimL n c) ⊕ Fin (s n (c + 1))) =>
        (childQ (stW n Uq) π (KM n p) (P n p) (tLev n p c) z).get) hπ)
  rw [hC]
  have hyeq : (Enum.equiv.symm ⟨vN n p b % cRTop n p % cR n p (c + 1) / cR n p c, hv⟩ :
      ERg n p c) = Enum.equiv.symm ⟨qOf n p b c, hlt⟩ := by
    congr 1; exact Fin.ext hq
  rw [hyeq]
  rfl

/-! ### The column fields of an encoder register -/

/-- `log₂` of the number of values of the scratch. -/
abbrev eScr : ℕ := 2 * K₁ n p + K₂ n p + qQ n p

theorem cWB_pow : cWB n p = 2 ^ (eScr n p + 1) := by
  show Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p)) * 2 = _
  rw [cScr_eq (n := n) (p := p), pow_succ]

theorem cWc_pow : cWc n p = 2 * 2 ^ eScr n p := by
  show 2 * Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p)) = _
  rw [cScr_eq (n := n) (p := p)]

theorem Q_pow : Q n p = 2 ^ qQ n p := rfl

/-- **Decoding the column fields of an encoder register**: the offset of the first column word
is `⌊q / 2^{e+1}⌋ mod 2^e mod Q`, the label word of the second has value
`⌊(⌊q / 2^{e+1}⌋ mod 2^e) / 2^{q + K₂ + K₁}⌋` (`2^e` the number of scratch values). -/
theorem col_reg {c q : ℕ} (h : q < cE n p c) :
    (((Enum.equiv.symm ⟨q, h⟩ : ERg n p c).2.1.2.2.2 : Fin (Q n p)) : ℕ) =
        q / 2 ^ (eScr n p + 1) % 2 ^ eScr n p % 2 ^ qQ n p ∧
      bitsNat (Enum.equiv.symm ⟨q, h⟩ : ERg n p c).2.1.2.2.1.1 =
        q / 2 ^ (eScr n p + 1) % 2 ^ eScr n p / 2 ^ (qQ n p + K₂ n p + K₁ n p) := by
  set y : ERg n p c := Enum.equiv.symm ⟨q, h⟩ with hy
  have e0 : ((Enum.equiv y : Fin _) : ℕ) = q := by rw [hy, Equiv.apply_symm_apply]
  obtain ⟨-, e2⟩ := Enum.equiv_prod_of e0
  obtain ⟨e3, -⟩ := Enum.equiv_prod_of e2
  obtain ⟨-, e5⟩ := Enum.equiv_prod_of e3
  obtain ⟨-, e7⟩ := Enum.equiv_prod_of e5
  have hWB := cWB_pow n p
  have hWc := cWc_pow n p
  have hC : Enum.card (((Grid (M n p) (L n p) × (Fin (L n p + 1) × Fin (dimL n c))) ×
      WcT (K₁ n p) (K₂ n p) (Q n p)) × (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool)) =
      (cGrid n p * cMA n p c * cWc n p) * cWB n p := rfl
  have hS : Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p)) = 2 ^ eScr n p := cScr_eq (n := n) (p := p)
  have hcWB : Enum.card (Scr (K₁ n p) (K₂ n p) (Q n p) × Bool) = cWB n p := rfl
  have hcWc : Enum.card (WcT (K₁ n p) (K₂ n p) (Q n p)) = cWc n p := rfl
  -- the scratch index
  have hsc : ((Enum.equiv y.2.1.2.2 : Fin _) : ℕ) = q / 2 ^ (eScr n p + 1) % 2 ^ eScr n p := by
    rw [e7, hC, hcWB, hcWc, hS, hWB, hWc, Nat.mod_mul_left_div_self, Nat.mod_mul_left_mod,
      Nat.mod_mod_of_dvd _ ⟨cGrid n p * cMA n p c * 2, by ring⟩]
  obtain ⟨e8, e9⟩ := Enum.equiv_prod_of hsc
  obtain ⟨e10, -⟩ := Enum.equiv_prod_of e8
  have hQ : Enum.card (Fin (Q n p)) = 2 ^ qQ n p := rfl
  have hw2 : Enum.card ((Fin (K₂ n p) → ZMod 2) × (Fin (K₁ n p) → ZMod 2)) =
      2 ^ K₂ n p * 2 ^ K₁ n p := rfl
  refine ⟨?_, ?_⟩
  · rw [show ((y.2.1.2.2.2 : Fin (Q n p)) : ℕ) = ((Enum.equiv y.2.1.2.2.2 : Fin _) : ℕ) from rfl, e9,
      hQ]
  · show ((Enum.equiv y.2.1.2.2.1.1 : Fin _) : ℕ) = _
    rw [e10, hQ, hw2, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
      show qQ n p + K₂ n p + K₁ n p = qQ n p + (K₂ n p + K₁ n p) from Nat.add_assoc _ _ _]

end Prm

end LinearQuerySynthesis
