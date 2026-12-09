/-
Copyright (c) 2026. All rights reserved.
-/
import LinearQuerySynthesis.Exec.RowWordCount

/-!
# Bounds of the counted column and terminal words

The masses of a column record are `(m/4)|g|²` for path outputs `g` with denominators `2^{b_R}` and
moduli at most `M_o = s · rowMag · 2 + 2` (`pathOut_bd`); the masses of a terminal record are
`|U_ij|²/4` for entries with denominators `2^E` and moduli at most `2`. With these sizes, the
counted words cost `O(labels)` operations on numbers of `Z` bits plus one phase-residue search
(`colWord₁C_cost_le`, `colWord₂C_cost_le`, `termWordC_cost_le`).
-/

open Matrix

namespace LinearQuerySynthesis

namespace Exec

section MassFacts

theorem rat_abs_le_of {q : ℚ} {M : ℝ} {N : ℕ} (h : |(q : ℝ)| ≤ M) (hM : M ≤ N) : |q| ≤ N := by
  have : ((|q| : ℚ) : ℝ) ≤ ((N : ℚ) : ℝ) := by rw [Rat.cast_abs]; push_cast; linarith
  exact_mod_cast this

/-- The sizes of the parts of a Gaussian rational with denominators dividing `D` and modulus at
most `Mo`. -/
theorem qc_facts {e : QC} {D Mo : ℕ} (hD : DenC D e) (hM : ‖QC.toC e‖ ≤ Mo) :
    (e.re * e.re).den ∣ D * D ∧ (e.im * e.im).den ∣ D * D ∧ (QC.normSq e).den ∣ D * D ∧
      |e.re| ≤ Mo ∧ |e.im| ≤ Mo ∧ |e.re * e.re| ≤ ((Mo ^ 2 : ℕ) : ℚ) ∧
      |e.im * e.im| ≤ ((Mo ^ 2 : ℕ) : ℚ) ∧ |QC.normSq e| ≤ ((Mo ^ 2 : ℕ) : ℚ) := by
  have h1 := den_mul_dvd' hD.1 hD.1
  have h2 := den_mul_dvd' hD.2 hD.2
  have h3 : (QC.normSq e).den ∣ D * D := (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd h1 h2)
  have hre : |e.re| ≤ Mo := rat_abs_le_of (Complex.abs_re_le_norm (QC.toC e)) hM
  have him : |e.im| ≤ Mo := rat_abs_le_of (Complex.abs_im_le_norm (QC.toC e)) hM
  have hM0 : (0 : ℚ) ≤ Mo := Nat.cast_nonneg _
  have sq : ∀ q : ℚ, |q| ≤ Mo → |q * q| ≤ ((Mo ^ 2 : ℕ) : ℚ) := fun q hq => by
    rw [abs_mul]; push_cast
    nlinarith [abs_nonneg q]
  have hn : |QC.normSq e| ≤ ((Mo ^ 2 : ℕ) : ℚ) := by
    have hnn : 0 ≤ QC.normSq e := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rw [abs_of_nonneg hnn]
    have : ((QC.normSq e : ℚ) : ℝ) ≤ (((Mo ^ 2 : ℕ) : ℚ) : ℝ) := by
      rw [QC.normSq_eq]; push_cast
      exact pow_le_pow_left₀ (norm_nonneg _) hM 2
    exact_mod_cast this
  exact ⟨h1, h2, h3, hre, him, sq _ hre, sq _ him, hn⟩

theorem natCast_div_four_den (m : ℕ) : ((m : ℚ) / 4).den ∣ 4 := by
  have := den_intDiv_dvd (m : ℤ) 4
  push_cast at this
  exact this

theorem szQ_natCast (m : ℕ) : szQ (m : ℚ) = m.size + 1 := by
  unfold szQ
  simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  rfl

end MassFacts

/-! ### The column records -/

section Col

variable {k s L : ℕ}

/-- The modulus bound of the path outputs of a column record. -/
def colMo (s L : ℕ) : ℕ := s * rowMag s (2 * s) L * 2 + 2

/-- The facts on the counted masses and phase residues of a column record. -/
theorem colMassPh_facts {bR bZ K P E prec bB : ℕ} (hbZ : 9 ≤ bZ)
    (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ bZ) ≤ 1 / 8) (hprec : 7 ≤ prec)
    {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} (hV : ∀ x y, Bd (2 ^ E) (17 / 16) (Vq x y))
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) {Z : ℕ}
    (hZ : Zof (colMo s L ^ 2 + L + 4) (4 * (2 ^ bR * 2 ^ bR)) ≤ Z) (hL : (L + 1).size ≤ Z)
    (hk : k.size ≤ Z) :
    (∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).1 ma).val.den ∣ 4 * (2 ^ bR * 2 ^ bR)) ∧
    (∀ ma, |((colMassPh prec bB bR bZ K P Vq x z).1 ma).val| ≤
      ((L * colMo s L ^ 2 + 1 : ℕ) : ℚ)) ∧
    (∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).1 ma).cost ≤ 6 * uN Z) ∧
    (∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).2 ma).cost ≤
      angCost prec bB (2 ^ bR) (colMo s L) + uN Z) ∧
    (∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).2 ma).val < 2 ^ bB) := by
  have hcL : cIdx (L + 1) ≤ uN Z := cIdx_le_uN hL
  have hck : cIdx k ≤ uN Z := cIdx_le_uN hk
  have hD4 : (4 : ℕ) ∣ 4 * (2 ^ bR * 2 ^ bR) := Dvd.intro _ rfl
  have hu6 : uN Z ≤ 6 * uN Z := by omega
  have hA0 : (0 : ℚ) ≤ ((L * colMo s L ^ 2 + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  have hA1 : (1 / 4 : ℚ) ≤ ((L * colMo s L ^ 2 + 1 : ℕ) : ℚ) := by
    push_cast
    have : (0 : ℚ) ≤ L * colMo s L ^ 2 := by positivity
    linarith
  rcases x with (b | i) | l
  · -- a kept index
    refine ⟨fun ma => ?_, fun ma => ?_, fun ma => ?_, fun _ => ?_, fun _ => ?_⟩
    · simp only [colMassPh, keptMassC, keptMass]
      split_ifs
      · exact (by norm_num : ((1 / 4 : ℚ)).den = 4) ▸ hD4
      · simp
    · simp only [colMassPh, keptMassC, keptMass]
      split_ifs
      · rw [abs_of_nonneg (by norm_num)]; exact hA1
      · rw [abs_zero]; exact hA0
    · simp only [colMassPh, keptMassC]; omega
    · simp only [colMassPh]; exact Nat.zero_le _
    · simp only [colMassPh]; positivity
  swap
  · -- an index out of range
    refine ⟨fun _ => by simp [colMassPh], fun _ => by
      simp only [colMassPh, Cnt.val_mk, abs_zero]; exact hA0, fun _ => by
      simp [colMassPh], fun _ => by simp [colMassPh], fun _ => by simp only [colMassPh]; positivity⟩
  -- a selected index: the path outputs
  have hZb := phaseQ_entry_bd (s := s) (L := L) hbZ hK P z
  have hZt : ∀ a c, Bd (2 ^ bZ) 2 ((phaseQ (s := s) bZ K P z).get a c) := fun a c =>
    (hZb a c).mono dvd_rfl (by norm_num)
  have h22 : ∀ a c, Bd (2 ^ E) (17 / 16) (Vq.toBlocks₂₂ a c) := fun a c => hV _ _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hX : ∀ a c, Bd (2 ^ E * 2 ^ bZ) ((2 * s : ℕ) : ℝ)
      ((QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get)).get a c) := fun a c => by
    rw [QArr.get_ofMat]
    refine (Bd.rectMul h22 hZb a c).mono dvd_rfl ?_
    push_cast; nlinarith
  have hC : ∀ a c, Bd (2 ^ E) ((2 : ℕ) : ℝ) ((QArr.ofMat Vq.toBlocks₂₁).get a c) := fun a c => by
    rw [QArr.get_ofMat]; exact (hV _ _).mono dvd_rfl (by norm_num)
  have he : ∀ ma : Fin (L + 1) × Fin k, Bd (2 ^ bR) (colMo s L : ℝ)
      ((colRow bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get))
        (QArr.ofMat Vq.toBlocks₂₁) i ma.1).get 0 ma.2) := fun ma => by
    unfold colRow
    refine (pathOut_bd (b := bR) hZt hX hC i ma.2).mono dvd_rfl ?_
    have := rowMag_mono s (2 * s) (show (ma.1 : ℕ) - 1 ≤ L by omega)
    unfold colMo; push_cast
    have : (rowMag s (2 * s) ((ma.1 : ℕ) - 1) : ℝ) ≤ rowMag s (2 * s) L := by exact_mod_cast this
    nlinarith
  have hMo2 : 2 ≤ colMo s L := by unfold colMo; omega
  have hMoS : colMo s L ≤ colMo s L ^ 2 := Nat.le_self_pow (by norm_num) _
  have hDD : 2 ^ bR * 2 ^ bR ∣ 4 * (2 ^ bR * 2 ^ bR) := Dvd.intro_left _ rfl
  have hD1 : 2 ^ bR ∣ 4 * (2 ^ bR * 2 ^ bR) := (Dvd.intro _ rfl).trans hDD
  have hDm : 0 < 4 * (2 ^ bR * 2 ^ bR) := by positivity
  refine ⟨fun ma => ?_, fun ma => ?_, fun ma => ?_, fun ma => ?_, fun ma => ?_⟩
  · simp only [colMassPh, colMassC, colMassQ]
    split_ifs
    · simp
    · obtain ⟨-, -, h3, -⟩ := qc_facts (he ma).1 (he ma).2
      exact den_mul_dvd' (natCast_div_four_den _) h3
  · simp only [colMassPh, colMassC, colMassQ]
    split_ifs
    · rw [abs_zero]; exact hA0
    · obtain ⟨-, -, -, -, -, -, -, h8⟩ := qc_facts (he ma).1 (he ma).2
      have hm : ((ma.1 : ℕ) : ℚ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.1 ma.1.2
      have h4 : |((ma.1 : ℕ) : ℚ) / 4| ≤ L := by
        rw [abs_of_nonneg (by positivity)]; linarith
      rw [abs_mul]
      have := mul_le_mul h4 h8 (abs_nonneg _) (Nat.cast_nonneg L)
      push_cast at this ⊢; linarith
  · simp only [colMassPh, colMassC, colMassCost]
    split_ifs with hm0
    · omega
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := qc_facts (he ma).1 (he ma).2
      set e := (colRow bR (phaseQ (s := s) bZ K P z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQ (s := s) bZ K P z).get))
        (QArr.ofMat Vq.toBlocks₂₁) i ma.1).get 0 ma.2
      have hm : (ma.1 : ℕ) ≤ L := Nat.lt_succ_iff.1 ma.1.2
      have zz : ∀ q : ℚ, q.den ∣ 4 * (2 ^ bR * 2 ^ bR) →
          |q| ≤ ((colMo s L ^ 2 + L + 4 : ℕ) : ℚ) → szQ q ≤ Z := fun q hq ha =>
        (szQ_le_of hq hDm ha).trans hZ
      have hMoq : ((colMo s L : ℕ) : ℚ) ≤ ((colMo s L ^ 2 + L + 4 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : colMo s L ≤ colMo s L ^ 2 + L + 4)
      have hMoq2 : ((colMo s L ^ 2 : ℕ) : ℚ) ≤ ((colMo s L ^ 2 + L + 4 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : colMo s L ^ 2 ≤ colMo s L ^ 2 + L + 4)
      have z1 := zz e.re ((he ma).1.1.trans hD1) (h4.trans hMoq)
      have z2 := zz e.im ((he ma).1.2.trans hD1) (h5.trans hMoq)
      have z3 := zz _ (h1.trans hDD) (h6.trans hMoq2)
      have z4 := zz _ (h2.trans hDD) (h7.trans hMoq2)
      have z5 : szQ ((ma.1 : ℕ) : ℚ) ≤ Z := by
        rw [szQ_natCast]
        have h := Nat.size_le_size (show (ma.1 : ℕ) + 1 ≤ L + 1 by omega)
        have h' := Nat.size_le_size (Nat.le_succ (ma.1 : ℕ))
        have hs := (Nat.size_le_size (show (ma.1 : ℕ) ≤ (ma.1 : ℕ) + 1 by omega))
        have hsz : (ma.1 : ℕ).size + 1 ≤ ((ma.1 : ℕ) + 1).size + 1 := by omega
        have := zz ((ma.1 : ℕ) : ℚ) (by simp) (by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (by omega))
        rwa [szQ_natCast] at this
      have z6 : szQ (4 : ℚ) ≤ Z := zz 4 (by simp) (by
        rw [abs_of_nonneg (by norm_num)]; exact_mod_cast (by omega : 4 ≤ colMo s L ^ 2 + L + 4))
      have z7 : szQ (((ma.1 : ℕ) : ℚ) / 4) ≤ Z := zz _ ((natCast_div_four_den _).trans hD4) (by
        rw [abs_of_nonneg (by positivity)]
        have : ((ma.1 : ℕ) : ℚ) / 4 ≤ L := by
          have : ((ma.1 : ℕ) : ℚ) ≤ L := by exact_mod_cast hm
          linarith
        exact this.trans (by exact_mod_cast (by omega : L ≤ colMo s L ^ 2 + L + 4)))
      have z8 := zz _ (h3.trans hDD) (h8.trans hMoq2)
      have c1 := cQ_le_uN z1 z1
      have c2 := cQ_le_uN z2 z2
      have c3 := cQ_le_uN z3 z4
      have c4 := cQ_le_uN z5 z6
      have c5 := cQ_le_uN z7 z8
      omega
  · simp only [colMassPh, colPhC]
    split_ifs
    · rw [Cnt.cost_mk]; omega
    · rw [Cnt.cost_mk]
      have := angleIdxC_cost (b := bB) hprec (by positivity) hMo2 (he ma).star
      omega
  · simp only [colMassPh, colPhC]
    split_ifs
    · rw [Cnt.val_mk]; positivity
    · rw [Cnt.val_mk, angleIdxC_val]; exact Nat.mod_lt _ (by positivity)

variable [NeZero k]

/-- The number of operations of a column word (either kind). -/
def colWordOps (nι dI dR dC K₁ K₂ : ℕ) : ℕ :=
  6 * nι + 9 * nι + 18 + dI + dR + 2 * K₂ + 1 + (2 * dC + 5 * K₁ + 1)

theorem colWord₁C_cost_le {Q prec bB bR bZ K P K₁ K₂ E B : ℕ} [NeZero B] (hB : B = 2 ^ bB)
    (hbZ : 9 ≤ bZ)
    (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ bZ) ≤ 1 / 8) (hprec : 7 ≤ prec)
    {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} (hV : ∀ x y, Bd (2 ^ E) (17 / 16) (Vq x y))
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) (t : Fin Q) {Z : ℕ}
    (hZ : Zof (colMo s L ^ 2 + L + 4) (4 * (2 ^ bR * 2 ^ bR)) ≤ Z) (hL : (L + 1).size ≤ Z)
    (hk : k.size ≤ Z) (h2 : 2 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * colMo s L ^ 2 + 1) + 2))
      (4 * (2 ^ bR * 2 ^ bR)) ≤ Z)
    (hZ2 : ((Enum.card (Fin (L + 1) × Fin k) + 1) *
      (Q * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * colMo s L ^ 2 + 1) + 2)) + Q + B +
        Enum.card (Fin (L + 1) × Fin k) + 3).size ≤ Z)
    (hcX : (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit)).size ≤ Z)
    (hcR : (Enum.card (RecT Q B)).size ≤ Z) (hcC : (Enum.card (TgC L (Fin k))).size ≤ Z) :
    (colWord₁C Q prec bB bR bZ K P K₁ K₂ B Vq x z
        (codeColC (L := L) (K₁ := K₁) (0 : Fin k)) (lgC 0) t).cost ≤
      colWordOps (Enum.card (Fin (L + 1) × Fin k)) (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit))
        (CEnum.dsteps (RecT Q B)) (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z +
        angCost prec bB (2 ^ bR) (colMo s L) := by
  obtain ⟨hmd, hma, hmc, hph, hphv⟩ :=
    colMassPh_facts (P := P) hbZ hK hprec hV x z hZ hL hk (bB := bB)
  have hphv' : ∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).2 ma).val < B := fun ma => by
    rw [hB]; exact hphv ma
  have := ampWord₁C_cost_le K₁ K₂ Q B (lgC 0) t (by positivity) hmd hma hmc hph hphv'
    (fun g => codeColC_cost_le (K₁ := K₁) (0 : Fin k) g hcC h2) hZ1 hZ2 hcX hcR h2
  unfold colWord₁C
  have e : colWordOps (Enum.card (Fin (L + 1) × Fin k))
      (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit)) (CEnum.dsteps (RecT Q B))
      (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z =
      Enum.card (Fin (L + 1) × Fin k) * (6 * uN Z) +
        (9 * Enum.card (Fin (L + 1) × Fin k) + 18 + CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit) +
          CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + uN Z +
        (2 * CEnum.dsteps (TgC L (Fin k)) + 5 * K₁) * uN Z + uN Z := by
    unfold colWordOps; ring
  omega

theorem colWord₂C_cost_le {Q prec bB bR bZ K P K₁ K₂ E B : ℕ} [NeZero B] (hB : B = 2 ^ bB)
    (hbZ : 9 ≤ bZ)
    (hK : (4 : ℝ) ^ K * (30 * (1 / 2) ^ bZ) ≤ 1 / 8) (hprec : 7 ≤ prec)
    {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC} (hV : ∀ x y, Bd (2 ^ E) (17 / 16) (Vq x y))
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : Grid (2 ^ K) L) (lb : Fin K₁ → ZMod 2) {Z : ℕ}
    (hZ : Zof (colMo s L ^ 2 + L + 4) (4 * (2 ^ bR * 2 ^ bR)) ≤ Z) (hL : (L + 1).size ≤ Z)
    (hk : k.size ≤ Z) (h2 : 2 ≤ Z) (hKZ : K₁ + 1 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * colMo s L ^ 2 + 1) + 2))
      (4 * (2 ^ bR * 2 ^ bR)) ≤ Z)
    (hZ2 : ((Enum.card (Fin (L + 1) × Fin k) + 1) *
      (Q * (2 * Enum.card (Fin (L + 1) × Fin k) * (L * colMo s L ^ 2 + 1) + 2)) + Q + B +
        Enum.card (Fin (L + 1) × Fin k) + 3).size ≤ Z)
    (hcX : (Enum.card ((Fin (L + 1) × Fin k) ⊕ Unit)).size ≤ Z)
    (hcR : (Enum.card (RecT Q B)).size ≤ Z) (hcC : (Enum.card (TgC L (Fin k))).size ≤ Z) :
    (colWord₂C Q prec bB bR bZ K P K₁ K₂ B Vq x z
        (decColC (L := L) (K₁ := K₁) (0 : Fin k)) lb).cost ≤
      colWordOps (Enum.card (Fin (L + 1) × Fin k)) (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit))
        (CEnum.dsteps (RecT Q B)) (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z +
        angCost prec bB (2 ^ bR) (colMo s L) := by
  obtain ⟨hmd, hma, hmc, hph, hphv⟩ :=
    colMassPh_facts (P := P) hbZ hK hprec hV x z hZ hL hk (bB := bB)
  have hphv' : ∀ ma, ((colMassPh prec bB bR bZ K P Vq x z).2 ma).val < B := fun ma => by
    rw [hB]; exact hphv ma
  have := ampWord₂C_cost_le K₁ K₂ Q B lb (by positivity) hmd hma hmc hph hphv'
    (fun w => decColC_cost_le (L := L) (0 : Fin k) w hcC hKZ h2) hZ1 hZ2 hcX hcR h2
  unfold colWord₂C
  have e : colWordOps (Enum.card (Fin (L + 1) × Fin k))
      (CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit)) (CEnum.dsteps (RecT Q B))
      (CEnum.dsteps (TgC L (Fin k))) K₁ K₂ * uN Z =
      Enum.card (Fin (L + 1) × Fin k) * (6 * uN Z) +
        (9 * Enum.card (Fin (L + 1) × Fin k) + 18 + CEnum.dsteps ((Fin (L + 1) × Fin k) ⊕ Unit) +
          CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z + uN Z +
        (2 * CEnum.dsteps (TgC L (Fin k)) + 5 * K₁ + 1) * uN Z := by
    unfold colWordOps; ring
  omega

end Col

/-! ### The terminal records -/

section Term

variable {d L : ℕ}

theorem termMassPh_facts {prec bB E : ℕ} (hprec : 7 ≤ prec) {Uq : Matrix (Fin d) (Fin d) QC}
    (hU : ∀ a b, Bd (2 ^ E) 2 (Uq a b)) (c : Fin d ⊕ Fin L) {Z : ℕ}
    (hZ : Zof (2 ^ 2 + 4) (4 * (2 ^ E * 2 ^ E)) ≤ Z) :
    (∀ i, ((termMassPh prec bB Uq c).1 i).val.den ∣ 4 * (2 ^ E * 2 ^ E)) ∧
    (∀ i, |((termMassPh prec bB Uq c).1 i).val| ≤ ((2 ^ 2 : ℕ) : ℚ)) ∧
    (∀ i, ((termMassPh prec bB Uq c).1 i).cost ≤ 4 * uN Z) ∧
    (∀ i, ((termMassPh prec bB Uq c).2 i).cost ≤ angCost prec bB (2 ^ E) 2) ∧
    (∀ i, ((termMassPh prec bB Uq c).2 i).val < 2 ^ bB) := by
  rcases c with j | l
  swap
  · exact ⟨fun _ => by simp [termMassPh], fun _ => by simp [termMassPh],
      fun _ => by simp [termMassPh], fun _ => by simp [termMassPh],
      fun _ => by simp only [termMassPh]; positivity⟩
  have hDm : 0 < 4 * (2 ^ E * 2 ^ E) := by positivity
  have hDD : 2 ^ E * 2 ^ E ∣ 4 * (2 ^ E * 2 ^ E) := Dvd.intro_left _ rfl
  have hD1 : 2 ^ E ∣ 4 * (2 ^ E * 2 ^ E) := (Dvd.intro _ rfl).trans hDD
  have h4 : ((4 : ℚ)⁻¹).den = 4 := by
    simp
  have hb : ∀ i, Bd (2 ^ E) ((2 : ℕ) : ℝ) (Uq i j) := fun i => (hU i j).mono dvd_rfl (by norm_num)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · simp only [termMassPh, Cnt.val_mk]
    obtain ⟨-, -, h3, -⟩ := qc_facts (hb i).1 (hb i).2
    rw [div_eq_mul_inv, show 4 * (2 ^ E * 2 ^ E) = (2 ^ E * 2 ^ E) * 4 by ring]
    exact den_mul_dvd' h3 (by rw [h4])
  · simp only [termMassPh, Cnt.val_mk]
    obtain ⟨-, -, -, -, -, -, -, h8⟩ := qc_facts (hb i).1 (hb i).2
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 4)]
    have h0 := abs_nonneg (QC.normSq (Uq i j))
    have : |QC.normSq (Uq i j)| / 4 ≤ |QC.normSq (Uq i j)| := by linarith
    exact this.trans h8
  · simp only [termMassPh, Cnt.cost_mk, termMassCost]
    obtain ⟨h1, h2, h3, h4', h5, h6, h7, h8⟩ := qc_facts (hb i).1 (hb i).2
    have zz : ∀ q : ℚ, q.den ∣ 4 * (2 ^ E * 2 ^ E) → |q| ≤ ((2 ^ 2 + 4 : ℕ) : ℚ) → szQ q ≤ Z :=
      fun q hq ha => (szQ_le_of hq hDm ha).trans hZ
    have hq1 : (((2 : ℕ) : ℚ)) ≤ ((2 ^ 2 + 4 : ℕ) : ℚ) := by norm_num
    have hq2 : (((2 ^ 2 : ℕ) : ℚ)) ≤ ((2 ^ 2 + 4 : ℕ) : ℚ) := by norm_num
    have z1 := zz _ ((hb i).1.1.trans hD1) (h4'.trans hq1)
    have z2 := zz _ ((hb i).1.2.trans hD1) (h5.trans hq1)
    have z3 := zz _ (h1.trans hDD) (h6.trans hq2)
    have z4 := zz _ (h2.trans hDD) (h7.trans hq2)
    have z8 := zz _ (h3.trans hDD) (h8.trans hq2)
    have z6 : szQ (4 : ℚ) ≤ Z := zz 4 (by simp) (by norm_num)
    have c1 := cQ_le_uN z1 z1
    have c2 := cQ_le_uN z2 z2
    have c3 := cQ_le_uN z3 z4
    have c4 := cQ_le_uN z8 z6
    omega
  · simp only [termMassPh]
    exact angleIdxC_cost hprec (by positivity) le_rfl (hb i)
  · simp only [termMassPh]
    rw [angleIdxC_val]; exact Nat.mod_lt _ (by positivity)

/-- The number of operations of a terminal word (either kind). -/
def termWordOps (d dI dR dT K₁ K₂ : ℕ) : ℕ :=
  4 * d + 9 * d + 18 + dI + dR + 2 * K₂ + (2 * dT + 5 * K₁ + 1)

variable [NeZero d]

theorem termWordC_cost_le {T : Type*} [DecidableEq T] (K₁ K₂ Q B : ℕ) [NeZero Q] [NeZero B] (prec bB E : ℕ)
    (hB : B = 2 ^ bB) (hprec : 7 ≤ prec) {Uq : Matrix (Fin d) (Fin d) QC} (hU : ∀ a b, Bd (2 ^ E) 2 (Uq a b))
    (t₁ t₂ t : T) (y : TReg d L K₁ K₂ Q) {Z : ℕ}
    (hZ : Zof (2 ^ 2 + 4) (4 * (2 ^ E * 2 ^ E)) ≤ Z) (h2 : 2 ≤ Z) (hKZ : K₁ + 1 ≤ Z)
    (hZ1 : Zof ((Q + 1) * (2 * Enum.card (Fin d) * 2 ^ 2 + 2)) (4 * (2 ^ E * 2 ^ E)) ≤ Z)
    (hZ2 : ((Enum.card (Fin d) + 1) * (Q * (2 * Enum.card (Fin d) * 2 ^ 2 + 2)) + Q + B +
      Enum.card (Fin d) + 3).size ≤ Z)
    (hcX : (Enum.card (Fin d ⊕ Unit)).size ≤ Z) (hcR : (Enum.card (RecT Q B)).size ≤ Z)
    (hcT : (Enum.card (Fin d × Bool)).size ≤ Z) :
    (termWordC K₁ K₂ Q B prec bB Uq t₁ t₂ t y).cost ≤
      termWordOps d (CEnum.dsteps (Fin d ⊕ Unit)) (CEnum.dsteps (RecT Q B))
        (CEnum.dsteps (Fin d × Bool)) K₁ K₂ * uN Z + angCost prec bB (2 ^ E) 2 := by
  obtain ⟨hmd, hma, hmc, hph, hphv⟩ := termMassPh_facts (L := L) (bB := bB) hprec hU y.1 hZ
  have hphv' : ∀ i, ((termMassPh prec bB Uq y.1).2 i).val < B := fun i => by
    rw [hB]; exact hphv i
  have hcd : Enum.card (Fin d) = d := rfl
  unfold termWordC
  split_ifs
  · have := ampWord₁C_cost_le K₁ K₂ Q B lgT y.2.2.2 (by positivity) hmd hma hmc hph hphv'
      (codeC := codeTC (K₁ := K₁)) (Acd := (2 * CEnum.dsteps (Fin d × Bool) + 5 * K₁) * uN Z)
      (fun g => zcodeCost_le (Fin d × Bool) K₁ (0, false) g hcT h2) hZ1 hZ2 hcX hcR h2
    rw [hcd] at this
    have e : termWordOps d (CEnum.dsteps (Fin d ⊕ Unit)) (CEnum.dsteps (RecT Q B))
        (CEnum.dsteps (Fin d × Bool)) K₁ K₂ * uN Z =
        d * (4 * uN Z) + (9 * d + 18 + CEnum.dsteps (Fin d ⊕ Unit) +
          CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z +
          (2 * CEnum.dsteps (Fin d × Bool) + 5 * K₁) * uN Z + uN Z := by
      unfold termWordOps; ring
    omega
  · have := ampWord₂C_cost_le K₁ K₂ Q B y.2.2.1.1 (by positivity) hmd hma hmc hph hphv'
      (decC := decTC (K₁ := K₁)) (Adec := (2 * CEnum.dsteps (Fin d × Bool) + 5 * K₁ + 1) * uN Z)
      (fun w => zdecCost_le (Fin d × Bool) K₁ (0, false) w hcT hKZ h2) hZ1 hZ2 hcX hcR h2
    rw [hcd] at this
    have e : termWordOps d (CEnum.dsteps (Fin d ⊕ Unit)) (CEnum.dsteps (RecT Q B))
        (CEnum.dsteps (Fin d × Bool)) K₁ K₂ * uN Z =
        d * (4 * uN Z) + (9 * d + 18 + CEnum.dsteps (Fin d ⊕ Unit) +
          CEnum.dsteps (RecT Q B) + 2 * K₂) * uN Z +
          (2 * CEnum.dsteps (Fin d × Bool) + 5 * K₁ + 1) * uN Z := by
      unfold termWordOps; ring
    omega
  · exact Nat.zero_le _

end Term

end Exec

end LinearQuerySynthesis
