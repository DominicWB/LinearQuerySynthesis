/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.AddrSem
import LinearQuerySynthesis.FbCirc.RowRange

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The erasure records of the binary grid in closed form

The erasure records `rowRecsB K Q t` of a phase point `t = (z, (m, a))` of the binary grid have
phases `0` and lengths from the rounded cumulative masses `rowMassB`, decoded by
`Decoder.decodeB` (as `RowS` for the prime-field records).

* `RowSB.flI_good`, `RowSB.flI_bad`, `RowSB.flI_card`: the cumulative floors `F_x` in the
  accepted case (`⌊Q C_x / m⌋`) and in the fallback (`Q [x > a]`); `F_{k+s+L} = Q`;
* `RowSB.wordR₁_row`, `RowSB.wordR₂_row`: the two record words;
* **`RowSB.FN_eq_flI`**: the floors of the row-word block `RwC.RPar.Row` computed from the decoder
  outputs (acceptance, size, memberships) are the floors of the erasure records;
* `RowSB.valid_of`, **`RowSB.par1_gen`**, **`RowSB.par2_gen`**: the parities of the block are the
  parities of the complete record words of the erasure records with the mask;
* **`AddrS.WB_row`**: at the sites `(i + 1, 2)`, `(i + 1, 3)` the word of the level-`(i + 1)` tree
  is the first or second record word of the erasure records of the encoder register.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RowSB

open Exec Bin RowS

/-! ### The masses -/

section Masses

variable {L nR s k : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kc : Code 𝔽 s nR)

/-- The erasure records accept the history `μ` of the phase point `t`. -/
def Good (t : BGrid L nR × (Fin (L + 1) × Fin k)) (μ : Multiset (Fin s)) : Prop :=
  Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) = some μ ∧ (t.2.1 : ℕ) ≠ 0 ∧
    Multiset.card μ = t.2.1

theorem rowMass_nonneg (t : BGrid L nR × (Fin (L + 1) × Fin k)) (y : TgR L s (Fin k)) :
    0 ≤ rowMassB Kc t y := by
  unfold rowMassB
  cases Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) with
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
theorem mI_good {t : BGrid L nR × (Fin (L + 1) × Fin k)} {μ : Multiset (Fin s)}
    (h : Good Kc t μ) (x : ℕ) :
    mI (rowMassB Kc t) x = (gI (L := L) (k := k) μ t.2.1 x : ℚ) / ((t.2.1 : ℕ) : ℚ) := by
  obtain ⟨hd, hm, hc⟩ := h
  unfold mI
  split_ifs with hx
  · rw [rowMassB, hd]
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

theorem cumI_good {t : BGrid L nR × (Fin (L + 1) × Fin k)} {μ : Multiset (Fin s)}
    (h : Good Kc t μ) (x : ℕ) :
    cumI (rowMassB Kc t) x = (CI (L := L) (k := k) μ t.2.1 x : ℚ) / ((t.2.1 : ℕ) : ℚ) := by
  unfold cumI CI
  push_cast
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => mI_good Kc h i

/-- **The floors in the good case**: `F_x = ⌊Q C_x / m⌋`. -/
theorem flI_good {t : BGrid L nR × (Fin (L + 1) × Fin k)} {μ : Multiset (Fin s)}
    (h : Good Kc t μ) (Q x : ℕ) :
    flI Q (rowMassB Kc t) x = Q * CI (L := L) (k := k) μ t.2.1 x / (t.2.1 : ℕ) := by
  unfold flI
  rw [cumI_good Kc h, ← mul_div_assoc, ← Nat.cast_mul, Nat.floor_div_eq_div]

/-- The erasure records fall back to the basis vector of `a`. -/
def Bad (t : BGrid L nR × (Fin (L + 1) × Fin k)) : Prop :=
  ∀ μ, ¬ Good Kc t μ

theorem mI_bad {t : BGrid L nR × (Fin (L + 1) × Fin k)} (h : Bad Kc t) (x : ℕ) :
    mI (rowMassB Kc t) x = if x = (t.2.2 : ℕ) then 1 else 0 := by
  have hval : ∀ y : TgR L s (Fin k), rowMassB Kc t y =
      if y = Sum.inl (Sum.inl t.2.2) then 1 else 0 := by
    intro y
    unfold rowMassB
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

theorem cumI_bad {t : BGrid L nR × (Fin (L + 1) × Fin k)} (h : Bad Kc t) (x : ℕ) :
    cumI (rowMassB Kc t) x = if (t.2.2 : ℕ) < x then 1 else 0 := by
  unfold cumI
  simp only [mI_bad Kc h, Finset.sum_ite_eq', Finset.mem_range]

/-- **The floors in the fallback**: `F_x = Q [x > a]`. -/
theorem flI_bad {t : BGrid L nR × (Fin (L + 1) × Fin k)} (h : Bad Kc t) (Q x : ℕ) :
    flI Q (rowMassB Kc t) x = if (t.2.2 : ℕ) < x then Q else 0 := by
  unfold flI
  rw [cumI_bad Kc h]
  split_ifs <;> simp

/-- **The last floor is `Q`.** -/
theorem flI_card (t : BGrid L nR × (Fin (L + 1) × Fin k)) (Q : ℕ) :
    flI Q (rowMassB Kc t) (k + s + L) = Q := by
  by_cases h : ∃ μ, Good Kc t μ
  · obtain ⟨μ, hμ⟩ := h
    rw [flI_good Kc hμ, CI_card hμ.2.2 (by have := t.2.1.2; omega),
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hμ.2.1)]
  · rw [flI_bad Kc (fun μ hμ => h ⟨μ, hμ⟩), ite_eq_left (by have := t.2.2.2; omega)]

theorem flI_le (t : BGrid L nR × (Fin (L + 1) × Fin k)) (Q : ℕ) {x : ℕ} (hx : x ≤ k + s + L) :
    flI Q (rowMassB Kc t) x ≤ Q :=
  (flI_mono Q (rowMass_nonneg Kc t) hx).trans (flI_card Kc t Q).le

end Masses

/-! ### The record words -/

section Words

variable {L nR s k K₁ K₂ Q B : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kc : Code 𝔽 s nR)
  [NeZero k] [NeZero B]

/-- The floors of the erasure records of `t`. -/
abbrev Fl (Q : ℕ) (t : BGrid L nR × (Fin (L + 1) × Fin k)) : ℕ → ℕ :=
  flI Q (rowMassB Kc t)

theorem row_len (t : BGrid L nR × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    (rowRecsB Kc Q t).len x = Fl Kc Q t ((Enum.equiv x : ℕ) + 1) - Fl Kc Q t (Enum.equiv x) :=
  lensQ_idx Q _ x

theorem row_left (t : BGrid L nR × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    ivLeft Enum.equiv (rowRecsB Kc Q t).len (Enum.equiv x) = Fl Kc Q t (Enum.equiv x) :=
  ivLeft_idx Q (rowMass_nonneg Kc t) _

theorem row_sum (t : BGrid L nR × (Fin (L + 1) × Fin k)) :
    ∑ x, (rowRecsB Kc Q t).len x = Q := by
  show ∑ x, lensQ Q (rowMassB Kc t) (Enum.labels (TgR L s (Fin k))) x = Q
  rw [sum_lensQ_fl Q (rowMass_nonneg Kc t), card_tgR, flI_card]

theorem row_rec (t : BGrid L nR × (Fin (L + 1) × Fin k)) (x : TgR L s (Fin k)) :
    recCode K₂ Q B (recOfR Q B (rowRecsB Kc Q t) x) =
      natBits K₂ (TermS.recIdx Q B (Fl Kc Q t (Enum.equiv x))
        (Fl Kc Q t ((Enum.equiv x : ℕ) + 1) - Fl Kc Q t (Enum.equiv x)) 0) := by
  have hx : ((Enum.equiv x : Fin (Enum.card (TgR L s (Fin k)))) : ℕ) < k + s + L := (Enum.equiv x).2
  rw [TermS.recCode_recOfR _ _ (by rw [row_left]; exact flI_le Kc t Q hx.le)
    (by
      rw [row_len]
      have : Fl Kc Q t ((Enum.equiv x : ℕ) + 1) ≤ Q := flI_le Kc t Q (by omega)
      omega) (NeZero.pos B), row_left, row_len]
  rfl

/-- **The first record word** at an offset in the interval of the label `x`. -/
theorem wordR₁_row (t : BGrid L nR × (Fin (L + 1) × Fin k)) (off : Fin Q) (x : TgR L s (Fin k))
    (h1 : Fl Kc Q t (Enum.equiv x) ≤ off)
    (h2 : (off : ℕ) < Fl Kc Q t ((Enum.equiv x : ℕ) + 1)) :
    wordR₁ K₁ K₂ Q B (codeRow (0 : Fin k)) (rowRecsB Kc Q t) id off =
      Fin.append (natBits K₁ (Enum.equiv x : ℕ))
        (natBits K₂ (TermS.recIdx Q B (Fl Kc Q t (Enum.equiv x))
          (Fl Kc Q t ((Enum.equiv x : ℕ) + 1) - Fl Kc Q t (Enum.equiv x)) 0)) := by
  unfold wordR₁
  rw [dite_eq_left (row_sum Kc t)]
  have hl : ivLabel Enum.equiv (rowRecsB Kc Q t).len (row_sum Kc t) off = x :=
    TermS.ivLabel_eq _ _ _ off x (by rw [row_left]; exact h1)
      (by rw [row_left, row_len]; omega)
  rw [hl, codeRow_zero, row_rec]
  rfl

/-- **The second record word** at the label word `lb`. -/
theorem wordR₂_row (t : BGrid L nR × (Fin (L + 1) × Fin k)) (lb : Fin K₁ → ZMod 2) :
    wordR₂ K₁ K₂ Q B (decRow (L := L) (s := s) (0 : Fin k)) (rowRecsB Kc Q t) lb =
      Fin.append 0 (natBits K₂ (TermS.recIdx Q B
        (Fl Kc Q t (if bitsNat lb < k + s + L then bitsNat lb else 0))
        (Fl Kc Q t ((if bitsNat lb < k + s + L then bitsNat lb else 0) + 1) -
          Fl Kc Q t (if bitsNat lb < k + s + L then bitsNat lb else 0)) 0)) := by
  unfold wordR₂
  rw [row_rec, decRow_zero]

end Words

/-! ### The row-word block on the erasure records -/

section Block

variable {L nR s k : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kc : Code 𝔽 s nR)

theorem sum_mem_card (μ : Multiset (Fin s)) {u : ℕ → ℕ}
    (hu : ∀ j (hj : j < s), u j = if (⟨j, hj⟩ : Fin s) ∈ μ then 1 else 0) :
    ∑ j ∈ Finset.range s, u j = μ.toFinset.card := by
  rw [Finset.sum_range (fun j => u j)]
  have e : ∀ j : Fin s, u j = if j ∈ μ then 1 else 0 := fun j => by rw [hu j j.2]
  simp only [e, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext j; simp

/-- **The floors computed from the decoder outputs are the floors of the erasure records**: in
the accepted case `F_x = ⌊Q C_x / m⌋` (`flI_good`), else `F_x = Q [x > a]` (`flI_bad`). -/
theorem FN_eq_flI (R : RwC.RPar) {q m₀ okN : ℕ} {uN : ℕ → ℕ}
    (t : BGrid L nR × (Fin (L + 1) × Fin k)) (hk : R.k = k) (hs : R.s = s)
    (em : ((t.2.1 : Fin (L + 1)) : ℕ) = RwC.RPar.mN R q)
    (ea : ((t.2.2 : Fin k) : ℕ) = RwC.RPar.aN R q)
    (hok : okN = if (Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1)).isSome then 1 else 0)
    (hm0 : ∀ μ, Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) = some μ →
      m₀ = Multiset.card μ)
    (hu : ∀ μ, Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) = some μ →
      ∀ j (hj : j < s), uN j = if (⟨j, hj⟩ : Fin s) ∈ μ then 1 else 0)
    (x : ℕ) :
    RwC.RPar.FN R q m₀ okN uN x = flI R.Q (rowMassB Kc t) x := by
  have hmL : RwC.RPar.mN R q ≤ L := by rw [← em]; have := (t.2.1).2; omega
  -- the fallback
  have hbadv : Bad Kc t → RwC.RPar.gdN R q m₀ okN = 0 →
      RwC.RPar.FN R q m₀ okN uN x = flI R.Q (rowMassB Kc t) x := by
    intro hbad hg
    unfold RwC.RPar.FN
    rw [ite_eq_right (by omega), flI_bad Kc hbad, ← ea]
    by_cases hx : ((t.2.2 : Fin k) : ℕ) < x
    · rw [ite_eq_left (by omega), ite_eq_left hx]
    · rw [ite_eq_right (by omega), ite_eq_right hx]
  rcases hdec : Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) with _ | μ
  · have hok0 : okN = 0 := by simp [hok, hdec]
    refine hbadv (fun μ h => ?_) (by unfold RwC.RPar.gdN; rw [ite_eq_right (by omega)])
    have := h.1
    rw [hdec] at this
    cases this
  · have hok1 : okN = 1 := by simp [hok, hdec]
    have hcard : m₀ = Multiset.card μ := hm0 μ hdec
    by_cases hgd : 1 ≤ RwC.RPar.mN R q ∧ m₀ = RwC.RPar.mN R q
    · have hg : RwC.RPar.gdN R q m₀ okN = 1 := by
        unfold RwC.RPar.gdN; rw [ite_eq_left ⟨hok1, hgd⟩]
      have hgood : Good Kc t μ :=
        ⟨hdec, by rw [em]; omega, by rw [← hcard, em]; exact hgd.2⟩
      unfold RwC.RPar.FN
      rw [ite_eq_left hg, flI_good Kc hgood, em]
      congr 2
      -- the prefix counts are the counts of the selected labels
      have hc : RwC.RPar.cN R uN = μ.toFinset.card := by
        unfold RwC.RPar.cN; rw [hs]; exact sum_mem_card μ (hu μ hdec)
      have hcm : μ.toFinset.card ≤ RwC.RPar.mN R q := by
        have := Multiset.toFinset_card_le μ
        rw [← hcard, hgd.2] at this; exact this
      unfold RwC.RPar.CN RowS.CI
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold RwC.RPar.selN RowS.gI
      rw [hc]
      simp only [hk, hs]
      generalize RwC.RPar.mN R q = mv at hcm hmL ⊢
      by_cases c1 : j < k
      · rw [ite_eq_left c1, dite_eq_left c1]
      rw [ite_eq_right c1, dite_eq_right c1]
      by_cases c2 : j < k + s
      · rw [ite_eq_left c2, dite_eq_left c2, hu μ hdec (j - k) (by omega)]
      rw [ite_eq_right c2, dite_eq_right c2]
      by_cases c3 : j < k + s + L
      · rw [ite_eq_left c3]
        by_cases c4 : j - (k + s) < mv - μ.toFinset.card
        · rw [ite_eq_left c4, ite_eq_left (by push_cast; omega)]
        · rw [ite_eq_right c4, ite_eq_right (by push_cast; omega)]
      · rw [ite_eq_right c3, ite_eq_right (by push_cast; omega)]
    · have hg0 : RwC.RPar.gdN R q m₀ okN = 0 := by
        unfold RwC.RPar.gdN
        rw [ite_eq_right]
        intro h
        exact hgd h.2
      refine hbadv (fun μ' h => ?_) hg0
      obtain ⟨h1, h2, h3⟩ := h
      rw [hdec] at h1
      cases h1
      apply hgd
      rw [hcard, h3, em]
      exact ⟨by rw [← em]; omega, rfl⟩

/-- **The floors of the block meet the conditions of valid records** at the label whose interval
holds the offset. -/
theorem valid_of (R : RwC.RPar) {q m₀ okN Aq : ℕ} {uN : ℕ → ℕ}
    (t : BGrid L nR × (Fin (L + 1) × Fin k))
    (hF : ∀ x, RwC.RPar.FN R q m₀ okN uN x = flI R.Q (rowMassB Kc t) x)
    (hX : R.X = k + s + L) (hBQ : R.B * ((R.Q + 1) * (R.Q + 1)) ≤ 2 ^ Aq) :
    ∃ x₁, R.Valid q m₀ Aq uN okN x₁ := by
  have h0 : flI R.Q (rowMassB Kc t) 0 = 0 := flI_zero _ _
  have hXQ : flI R.Q (rowMassB Kc t) R.X = R.Q := by rw [hX]; exact flI_card Kc t R.Q
  have hmono : Monotone (flI R.Q (rowMassB Kc t)) := flI_mono R.Q (rowMass_nonneg Kc t)
  have hoff : RwC.RPar.offN R q < R.Q := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨x₁, hx₁, h1, h2⟩ := Prm.sel_exists h0 hXQ hoff
  refine ⟨x₁, hx₁, fun x hx => ?_, fun x hx => ?_, ?_, hBQ⟩
  · rw [hF, hF]
    constructor
    · intro h; exact Prm.sel_unique hmono h ⟨h1, h2⟩
    · rintro rfl; exact ⟨h1, h2⟩
  · rw [hF]; exact flI_le Kc t R.Q (by rw [← hX]; exact hx)
  · rw [hF, hF]; exact hmono (Nat.le_succ _)

variable {R : RwC.RPar} {pq pm pu pok o : ℕ} {G : ℕ → ℤ} {q m₀ Aq : ℕ} {uN : ℕ → ℕ} {okN : ℕ}

/-- **The parity of the first row word** is the parity of the complete first record word of the
erasure records at the offset of the register, with the mask. -/
theorem par1_gen [NeZero k] [NeZero R.B] (S : R.RIn pq pm pu pok o G q m₀ Aq uN okN) {x₁ : ℕ}
    (V : R.Valid q m₀ Aq uN okN x₁) (t : BGrid L nR × (Fin (L + 1) × Fin k))
    (hF : ∀ x, RwC.RPar.FN R q m₀ okN uN x = flI R.Q (rowMassB Kc t) x)
    (hX : R.X = k + s + L) (off : Fin R.Q) (hoff : (off : ℕ) = RwC.RPar.offN R q)
    (mk : Fin (R.K₁ + (R.K₂ + (R.Kh + R.bF))) → ZMod 2)
    (hmask : ∀ (m : ℕ) (hm : m < R.K₁ + (R.K₂ + (R.Kh + R.bF))), G m = ((mk ⟨m, hm⟩).val : ℤ))
    (hrec : (R.Q + 1) * (R.Q + 1) * R.B ≤ 2 ^ R.K₂) :
    G (R.oP o) % 2 =
      ((dot (gWord R.K₁ R.K₂ R.Q R.B R.Kh R.bF
        (wordR₁ R.K₁ R.K₂ R.Q R.B (codeRow (L := L) (s := s) (0 : Fin k)) (rowRecsB Kc R.Q t) id
          off)) mk).val : ℤ) := by
  have hP := S.row1_parity V.hx₁ V.hsel (V.hFQ _ V.hx₁)
  have hsel := (V.hsel x₁ V.hx₁).2 rfl
  simp only [hF] at hP hsel
  have hx₁ : x₁ < Enum.card (TgR L s (Fin k)) := by rw [card_tgR, ← hX]; exact V.hx₁
  have hxe : ((Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ : TgR L s (Fin k)) : Fin _) : ℕ) = x₁ := by
    rw [Equiv.apply_symm_apply]
  have h1 : Fl Kc R.Q t (Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ : TgR L s (Fin k))) ≤ off := by
    rw [hxe, hoff]; exact hsel.1
  have h2 : (off : ℕ) < Fl Kc R.Q t ((Enum.equiv (Enum.equiv.symm ⟨x₁, hx₁⟩ :
      TgR L s (Fin k)) : ℕ) + 1) := by
    rw [hxe, hoff]; exact hsel.2
  have hx1 : x₁ < k + s + L := by rw [← hX]; exact V.hx₁
  have hl : Fl Kc R.Q t x₁ ≤ R.Q := flI_le Kc t R.Q (by omega)
  have hr : Fl Kc R.Q t (x₁ + 1) ≤ R.Q := flI_le Kc t R.Q (by omega)
  rw [wordR₁_row Kc t off _ h1 h2, hxe,
    TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) (NeZero.pos _) hrec,
    Prm.dot_four _ _ _ _ mk G hmask, hP]

/-- **The parity of the second row word** is the parity of the complete second record word of
the erasure records at the label word of the register, with the mask. -/
theorem par2_gen [NeZero k] [NeZero R.B] (S : R.RIn pq pm pu pok o G q m₀ Aq uN okN) {x₁ : ℕ}
    (V : R.Valid q m₀ Aq uN okN x₁) (t : BGrid L nR × (Fin (L + 1) × Fin k))
    (hF : ∀ x, RwC.RPar.FN R q m₀ okN uN x = flI R.Q (rowMassB Kc t) x)
    (hX : R.X = k + s + L) (lb : Fin R.K₁ → ZMod 2) (hlb : bitsNat lb = RwC.RPar.NN R q)
    (mk : Fin (R.K₁ + (R.K₂ + (R.Kh + R.bF))) → ZMod 2)
    (hmask : ∀ (m : ℕ) (hm : m < R.K₁ + (R.K₂ + (R.Kh + R.bF))), G m = ((mk ⟨m, hm⟩).val : ℤ))
    (hrec : (R.Q + 1) * (R.Q + 1) * R.B ≤ 2 ^ R.K₂) :
    G (R.oP o + 1) % 2 =
      ((dot (gWord R.K₁ R.K₂ R.Q R.B R.Kh R.bF
        (wordR₂ R.K₁ R.K₂ R.Q R.B (decRow (L := L) (s := s) (0 : Fin k)) (rowRecsB Kc R.Q t)
          lb)) mk).val : ℤ) := by
  have hP := S.row2_parity V.hm2 (V.hFQ _ S.x2_lt)
  simp only [hF] at hP
  have hk0 : 0 < k := NeZero.pos k
  have hx2 : RwC.RPar.x2N R q = if bitsNat lb < k + s + L then bitsNat lb else 0 := by
    unfold RwC.RPar.x2N
    rw [hlb, hX]
    split_ifs <;> first | rfl | omega
  rw [hx2] at hP
  set x₂ := if bitsNat lb < k + s + L then bitsNat lb else 0 with hx₂
  have hxl : x₂ < k + s + L := by rw [hx₂]; split_ifs <;> omega
  have hl : Fl Kc R.Q t x₂ ≤ R.Q := flI_le Kc t R.Q hxl.le
  have hr : Fl Kc R.Q t (x₂ + 1) ≤ R.Q := flI_le Kc t R.Q (by omega)
  rw [wordR₂_row Kc t lb, ← hx₂, show (0 : Fin R.K₁ → ZMod 2) = natBits R.K₁ 0 from
      (natBits_zero_word R.K₁).symm,
    TermS.gWord_rec _ hl ((Nat.sub_le _ _).trans hr) (NeZero.pos _) hrec,
    Prm.dot_four _ _ _ _ mk G hmask, hP, Prm.bsum_zero, zero_add]

end Block

end RowSB

namespace AddrS

open SLC XC Exec CholE Matrix ChainC Bin

section Row

variable {J L nR K₁ KW Q B : ℕ} [NeZero Q] [NeZero B] (F : PrepFam KW Q B) {d₀ : ℕ}
  (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))
  {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] (Kf : (s : ℕ) → Code 𝔽 s nR)
  (Qr prec bB bR bZ Dτ : ℕ)

/-- **The words of the erasure sites** of the level `i + 1`. -/
theorem WB_row (v : ℕ) {i : ℕ} [NeZero (dimR d₀ s i)]
    (hpos : 0 < Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) (U : Mat d₀ s (i + 1)) (c : Fin 8) :
    Bin.WB J F L nR K₁ d₀ hd0 s RR (i + 1)
        (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U)
        (tgAt J i c) (v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) =
      if c = 2 then wordF₁ F (codeRow (K₁ := K₁) (L := L) (s := s (i + 1)) (0 : Fin (dimR d₀ s i)))
          (RR (s (i + 1)) (dimR d₀ s i)
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1) id
          (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.2.1.2.1
      else if c = 3 then wordF₂ F (decRow (K₁ := K₁) (L := L) (s := s (i + 1))
          (0 : Fin (dimR d₀ s i)))
          (RR (s (i + 1)) (dimR d₀ s i)
            (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.1.1)
          (Enum.equiv.symm ⟨_, enc_lt hpos v⟩ : ERg L nR K₁ KW Q d₀ s i).2.2.1.1.1
      else Bin.WB J F L nR K₁ d₀ hd0 s RR (i + 1)
        (Bin.qTreeB (L := L) RowSelector.onePass Qr prec bB bR bZ Dτ Kf d₀ hd0 s (i + 1) U)
        (tgAt J i c) (v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1)) := by
  have hlt' : v % Bin.cRB L nR K₁ KW Q d₀ s (i + 1) / Bin.cRB L nR K₁ KW Q d₀ s i <
      Enum.card (Bin.EncReg L nR (s (i + 1)) (Fin (dimR d₀ s i)) (WcTF K₁ KW Q)
        (ScrF K₁ KW Q)) := enc_lt hpos v
  split_ifs with h2 h3
  · subst h2
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · subst h3
    simp only [Bin.WB]
    unfold Bin.stageWordNF
    simp only [hlt', ↓reduceDIte]
    rw [Bin.stageWordRF_tg F (tgAt_injective J i)]
    rfl
  · rfl

end Row

end AddrS

end Refined

end LinearQuerySynthesis
