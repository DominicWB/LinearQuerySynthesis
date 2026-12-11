import LinearQuerySynthesis.Refined.IvBin

/-!
# Amplitude-coefficient record words and their preparation family

The manuscript takes the phase coefficients of a record from its amplitude
(Appendix H.4: "for the phase of a nonzero dyadic amplitude they are its real
and imaginary parts divided by its modulus"; Appendix H.5, “Roots of unity and state preparation data”: "For a nonzero dyadic amplitude, dividing its
real and imaginary parts by its modulus gives the two coefficients of its phase; a zero entry
receives the fixed default."). The package keeps the residue `k` and stores `cos`, `-sin` of
`2πk/B` (`CoefR.phCN`, `CoefRec.lean:142`), which forces the angle blocks of the classical circuit.

Main declarations:
* `numXY`, `phA`, `uA`: the integer numerators of a Gaussian rational, the phase coefficients
  `Coeffs.phaseCoeffs r X (-Y)` of the amplitude (cosine and minus sine, the layout of
  `CoefR.coefW`), and the unit phase `z/|z|` (`1` at `z = 0`, the manuscript's fixed default);
* `coefFieldsA`, `cwA`: the record word `l, d` (binary, `q + 1` bits each), a ZERO residue field
  (`β` bits, kept so that every width `CoefW.KW`, `OW.KWW`, `OW.width` is unchanged), then the gate
  fields with the amplitude coefficients;
* `PrepFamXA`: `PrepX.PrepFamX` with the word read from a record AND an amplitude, and the phase
  condition against `uA z`;
* **`phW_phA`**: the phase gate on the amplitude coefficients is within
  `8·2^{-r}` of `uA z` on clean inputs (Appendix H.4, after Eq. (H.28), error `8δ`);
* `famXA` (proved), `famXA_err` (proved): the family on the words `cwA`, errors `24·2^{-r}`, `8·2^{-r}`;
* `AmpOK`, `famΦ_bin` (proved): with records whose residues are within `θ` of the amplitude
  phases, the phase gates are within `8·2^{-r} + θ` of `e^{2πik/B}`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CoefA

open Matrix IvC Exec

/-! ### The amplitude coefficients -/

/-- The integer numerators of a Gaussian rational on the common denominator `den re · den im`. -/
def numXY (z : QC) : ℤ × ℤ := (z.re.num * z.im.den, z.im.num * z.re.den)

/-- **The phase coefficients of an amplitude** (Appendices H.4 and H.5): `Coeffs.phaseCoeffs` of the
numerators `(X, -Y)`, i.e. the numerators of `X/|z|` and `-Y/|z|` at scale `2^r` (the cosine and the
minus sine, as `CoefR.phCN`, `CoefR.phSN`); the default `(2^r, 0)` at `z = 0`. -/
def phA (r : ℕ) (z : QC) : ℤ × ℤ := Coeffs.phaseCoeffs r (numXY z).1 (-(numXY z).2)

/-- The unit phase of an amplitude, `z/|z|`, and the default `1` at `z = 0`. -/
noncomputable def uA (z : QC) : ℂ := if z = 0 then 1 else QC.toC z / ((‖QC.toC z‖ : ℝ) : ℂ)

/-- **The gate fields with amplitude coefficients**: the width `h_d`, the flag coefficients of `d`
(unchanged), the phase coefficients of the amplitude `z`. -/
def coefFieldsA (Kh r d : ℕ) (z : QC) : Fin (CoefR.KC Kh r) → ZMod 2 :=
  CoefR.coefW Kh r (flagH d) (CoefR.flagCN r d) (CoefR.flagSN r d) (phA r z).1 (phA r z).2

/-- The zero residue. -/
def k0 (β : ℕ) : Fin (2 ^ β) := ⟨0, Nat.two_pow_pos β⟩

/-- **The amplitude-coefficient record word** of a record `ρ = (l, d, k)` and an amplitude `z`: `l`
and `d` in binary, a zero residue field, the gate fields with the amplitude coefficients. The
residue `k` is not stored (it remains a proof-only index of the evaluator's records). -/
def cwA (q Kh r β : ℕ) (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) : Fin (CoefW.KW q Kh r β) → ZMod 2 :=
  Fin.append (CoefW.recW q β (ρ.1, ρ.2.1, k0 β)) (coefFieldsA Kh r ρ.2.1 z)

/-! ### Amplitude-phase gate accuracy (`2^{-r}` coefficient bound) -/

theorem numXY_zero : numXY 0 = (0, 0) := by simp [numXY]

theorem phA_zero (r : ℕ) : phA r 0 = (((2 ^ r : ℕ) : ℤ), 0) := by
  simp [phA, numXY_zero, Coeffs.phaseCoeffs]

theorem numXY_ne (z : QC) (hz : z ≠ 0) : (numXY z).1 ≠ 0 ∨ -(numXY z).2 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  apply hz
  have hd1 : (z.im.den : ℤ) ≠ 0 := by exact_mod_cast z.im.den_nz
  have hd2 : (z.re.den : ℤ) ≠ 0 := by exact_mod_cast z.re.den_nz
  have e1 : z.re.num = 0 := by
    have : z.re.num * z.im.den = 0 := h1
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hd1
  have e2 : z.im.num = 0 := by
    have : z.im.num * (z.re.den : ℤ) = 0 := neg_eq_zero.1 h2
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hd2
  exact QC.ext (Rat.num_eq_zero.1 e1) (Rat.num_eq_zero.1 e2)

/-- The numerators are a positive multiple of the coordinates. -/
theorem numXY_cast (z : QC) :
    ((numXY z).1 : ℝ) = ((z.re.den * z.im.den : ℕ) : ℝ) * (z.re : ℝ) ∧
      ((numXY z).2 : ℝ) = ((z.re.den * z.im.den : ℕ) : ℝ) * (z.im : ℝ) := by
  have h1 : ((z.re : ℝ)) * z.re.den = z.re.num := by exact_mod_cast Rat.mul_den_eq_num z.re
  have h2 : ((z.im : ℝ)) * z.im.den = z.im.num := by exact_mod_cast Rat.mul_den_eq_num z.im
  refine ⟨?_, ?_⟩
  · simp only [numXY]; push_cast; rw [← h1]; ring
  · simp only [numXY]; push_cast; rw [← h2]; ring

theorem phA_natAbs_le (r : ℕ) (z : QC) : (phA r z).1.natAbs ≤ 2 ^ r ∧ (phA r z).2.natAbs ≤ 2 ^ r := by
  by_cases hz : z = 0
  · subst hz; rw [phA_zero]; simp
  · obtain ⟨-, -, h3, h4⟩ := Coeffs.phaseCoeffs_spec r (numXY_ne z hz)
    exact ⟨h3, h4⟩

/-- **The phase gate on the amplitude coefficients** (Appendix H.4, after Eq. (H.28): the
gadget is within `8δ ≤ 8·2^{-r}` of the phase): on a clean flag register it is within `8·2^{-r}` of
`z/|z|` (and `1` at `z = 0`). -/
theorem phW_phA {Q : ℕ} (r : ℕ) (z : QC) (v : Fin Q) :
    ‖phW r (phA r z).1 (phA r z).2 * ket (v, fw₀ r) - uA z • ket (v, fw₀ r)‖ ≤ 8 * (1 / 2 ^ r) := by
  by_cases hz : z = 0
  · subst hz
    have h := phW_col (Q := Q) r (a := ((2 ^ r : ℕ) : ℤ)) (b := 0) (by simp) (by simp)
      (c := 1) (s := 0) (by norm_num) (by push_cast; rw [div_self (by positivity)]; simp)
      (by simp) v
    rw [phA_zero]
    have e : ((1 : ℝ) : ℂ) - Complex.I * ((0 : ℝ) : ℂ) = uA 0 := by simp [uA]
    rwa [e] at h
  · obtain ⟨cx, cy⟩ := numXY_cast z
    obtain ⟨h1, h2, h3, h4⟩ := Coeffs.phaseCoeffs_spec r (numXY_ne z hz)
    set S := Real.sqrt (((numXY z).1 : ℝ) ^ 2 + (((-(numXY z).2 : ℤ)) : ℝ) ^ 2) with hS
    have hXY0 : (0 : ℝ) < ((numXY z).1 : ℝ) ^ 2 + (((-(numXY z).2 : ℤ)) : ℝ) ^ 2 := by
      rcases numXY_ne z hz with h | h
      · have : ((numXY z).1 : ℝ) ≠ 0 := by exact_mod_cast h
        positivity
      · have : (((-(numXY z).2 : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast h
        positivity
    have hS0 : 0 < S := Real.sqrt_pos.2 hXY0
    have hS2 : S ^ 2 = ((numXY z).1 : ℝ) ^ 2 + (((-(numXY z).2 : ℤ)) : ℝ) ^ 2 := Real.sq_sqrt hXY0.le
    have hcs : (((numXY z).1 : ℝ) / S) ^ 2 + ((((-(numXY z).2 : ℤ)) : ℝ) / S) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, hS2, div_self hXY0.ne']
    have h := phW_col (Q := Q) r h3 h4 hcs h1 h2 v
    -- the target is `z/|z|`
    set D : ℝ := ((z.re.den * z.im.den : ℕ) : ℝ) with hD
    have hD0 : 0 < D := by
      rw [hD]; exact_mod_cast Nat.mul_pos z.re.den_pos z.im.den_pos
    set N : ℝ := ‖QC.toC z‖ with hN
    have hN2 : N = Real.sqrt ((z.re : ℝ) ^ 2 + (z.im : ℝ) ^ 2) := by
      rw [hN, Complex.norm_eq_sqrt_sq_add_sq]; rfl
    have hSD : S = D * N := by
      rw [hS, hN2, ← Real.sqrt_sq hD0.le, ← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      rw [cx, cy]; ring
    have hu : uA z = QC.toC z / ((N : ℝ) : ℂ) := by
      unfold uA
      split_ifs
      rfl
    have e : ((((numXY z).1 : ℝ) / S : ℝ) : ℂ) -
        Complex.I * (((((-(numXY z).2 : ℤ)) : ℝ) / S : ℝ) : ℂ) = uA z := by
      rw [hu]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero, Complex.div_ofReal_re,
          QC.toC_re]
        rw [cx, hSD, mul_div_mul_left _ _ hD0.ne']
      · simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
          Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.div_ofReal_im,
          QC.toC_im, Int.cast_neg, zero_sub, neg_div, neg_neg]
        rw [cy, hSD, mul_div_mul_left _ _ hD0.ne']
    have e2 : phA r z = Coeffs.phaseCoeffs r (numXY z).1 (-(numXY z).2) := rfl
    rw [e2, ← e]
    exact h

/-! ### The preparation family on the amplitude-coefficient words -/

section Fam

variable (KW Q B : ℕ) [NeZero Q] [NeZero B] (F : Type*) [Fintype F] [DecidableEq F]

/-- **`PrepX.PrepFamX` with amplitude-coefficient words**: the record word is read from a record
and an amplitude; the interval unitaries meet the same condition, and the phase gates are within
`ε_Φ` of the unit phase `uA z` of the amplitude (no residue). -/
structure PrepFamXA where
  cw : RecT Q B → QC → Fin KW → ZMod 2
  lF : (Fin KW → ZMod 2) → ℕ
  lF_cw : ∀ ρ z, lF (cw ρ z) = (ρ.1 : ℕ)
  f₀ : F
  had : Matrix (Fin Q × F) (Fin Q × F) ℂ
  had_mem : had ∈ unitaryGroup (Fin Q × F) ℂ
  had_ket : had * ket ((0 : Fin Q), f₀) =
    ((Real.sqrt Q : ℝ) : ℂ)⁻¹ • ∑ t : Fin Q, ket (t, f₀)
  famU : (Fin KW → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ
  famΦ : (Fin KW → ZMod 2) → Matrix (Fin Q × F) (Fin Q × F) ℂ
  famU_mem : ∀ w, famU w ∈ unitaryGroup (Fin Q × F) ℂ
  famΦ_mem : ∀ w, famΦ w ∈ unitaryGroup (Fin Q × F) ℂ
  εU : ℝ
  εΦ : ℝ
  εU_nonneg : 0 ≤ εU
  εΦ_nonneg : 0 ≤ εΦ
  famU_col : ∀ (ρ : RecT Q B) (z : QC), 0 < (ρ.2.1 : ℕ) → ∀ hdQ : (ρ.2.1 : ℕ) ≤ Q,
    ‖famU (cw ρ z) * ket ((0 : Fin Q), f₀) - PrepX.uStateX Q ρ.2.1 f₀ hdQ‖ ≤ εU
  famΦ_col : ∀ (ρ : RecT Q B) (z : QC), 0 < (ρ.2.1 : ℕ) →
    ‖famΦ (cw ρ z) * ket ((0 : Fin Q), f₀) - uA z • ket ((0 : Fin Q), f₀)‖ ≤ εΦ

variable {KW Q B F}

/-- **Records whose residues are within `θ` of the amplitude phases**: on every label of a
nonempty interval, `|e^{2πik_x/B} - uA(z_x)| ≤ θ`. -/
def AmpOK {X : Type*} (B : ℕ) (r : Recs X) (am : X → QC) (θ : ℝ) : Prop :=
  ∀ x, 0 < r.len x → ‖LinearQuerySynthesis.binPhase B ((r.ph x : ℕ) : ℤ) - uA (am x)‖ ≤ θ

/-- **The phase gates against the residues** (proved): for a record of a nonempty interval whose
residue is within `θ` of the amplitude phase, the phase gate is within `ε_Φ + θ` of
`e^{2πik/B}` on clean inputs; so a `PrepFamXA` with `AmpOK` records meets the phase condition of
`PrepX.PrepFamX` with `ε_Φ + θ` on the words it is given. -/
theorem famΦ_bin (P : PrepFamXA KW Q B F) (ρ : RecT Q B) (z : QC) (hd : 0 < (ρ.2.1 : ℕ)) {θ : ℝ}
    (hθ : ‖LinearQuerySynthesis.binPhase B ((ρ.2.2 : ℕ) : ℤ) - uA z‖ ≤ θ) :
    ‖P.famΦ (P.cw ρ z) * ket ((0 : Fin Q), P.f₀) -
      LinearQuerySynthesis.binPhase B ((ρ.2.2 : ℕ) : ℤ) • ket ((0 : Fin Q), P.f₀)‖ ≤ P.εΦ + θ := by
  have h1 := P.famΦ_col ρ z hd
  have e : P.famΦ (P.cw ρ z) * ket ((0 : Fin Q), P.f₀) -
      LinearQuerySynthesis.binPhase B ((ρ.2.2 : ℕ) : ℤ) • ket ((0 : Fin Q), P.f₀) =
      (P.famΦ (P.cw ρ z) * ket ((0 : Fin Q), P.f₀) - uA z • ket ((0 : Fin Q), P.f₀)) +
        (uA z - LinearQuerySynthesis.binPhase B ((ρ.2.2 : ℕ) : ℤ)) • ket ((0 : Fin Q), P.f₀) := by
    rw [sub_smul]; abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  refine (norm_smul_le _ _).trans ?_
  have hk : ‖ket ((0 : Fin Q), P.f₀)‖ ≤ 1 := norm_le_one_of_isometry (ket_isometry _)
  rw [norm_sub_rev] at hθ
  calc ‖uA z - LinearQuerySynthesis.binPhase B ((ρ.2.2 : ℕ) : ℤ)‖ * ‖ket ((0 : Fin Q), P.f₀)‖ ≤ θ * 1 :=
        mul_le_mul hθ hk (norm_nonneg _) ((norm_nonneg _).trans hθ)
    _ = θ := mul_one θ

end Fam

/-! ### The family on the words `cwA` -/

section Words

variable {q Kh r β : ℕ}

theorem lW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) : CoefW.lW (cwA q Kh r β ρ z) = (ρ.1 : ℕ) := by
  simp [CoefW.lW, cwA, CoefW.recW, bitsNat_natBits (CoefW.lt_pow_succ_of_fin ρ.1)]

theorem dW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) : CoefW.dW (cwA q Kh r β ρ z) = (ρ.2.1 : ℕ) := by
  simp [CoefW.dW, cwA, CoefW.recW, bitsNat_natBits (CoefW.lt_pow_succ_of_fin ρ.2.1)]

/-- The residue field of an amplitude-coefficient word is zero. -/
theorem kW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) : CoefW.kW (cwA q Kh r β ρ z) = 0 := by
  simp [CoefW.kW, cwA, CoefW.recW, k0, bitsNat_natBits (Nat.two_pow_pos β)]

theorem coef_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    splitR (cwA q Kh r β ρ z) = coefFieldsA Kh r ρ.2.1 z := by
  simp [cwA]

theorem hFW_cwA (hKh : flagH (2 ^ q) < 2 ^ Kh) (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    CoefR.hFW (splitR (cwA q Kh r β ρ z)) = flagH ρ.2.1 := by
  rw [coef_cwA, coefFieldsA, CoefR.hFW_coefW]
  have hle : (ρ.2.1 : ℕ) ≤ 2 ^ q := Nat.le_of_lt_succ ρ.2.1.2
  have hH : flagH (ρ.2.1 : ℕ) ≤ flagH (2 ^ q) := by
    unfold flagH; exact Nat.size_le_size (by omega)
  exact lt_of_le_of_lt hH hKh

theorem aFW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    CoefR.aFW (splitR (cwA q Kh r β ρ z)) = CoefR.flagCN r ρ.2.1 := by
  rw [coef_cwA, coefFieldsA, CoefR.aFW_coefW]
  simpa using CoefR.lt_two_pow_succ_of_le (CoefR.flagCN_le r ρ.2.1)

theorem bFW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    CoefR.bFW (splitR (cwA q Kh r β ρ z)) = CoefR.flagSN r ρ.2.1 := by
  rw [coef_cwA, coefFieldsA, CoefR.bFW_coefW]
  simpa using CoefR.lt_two_pow_succ_of_le (CoefR.flagSN_le r ρ.2.1)

theorem cFW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    CoefR.cFW (splitR (cwA q Kh r β ρ z)) = (phA r z).1 := by
  rw [coef_cwA, coefFieldsA, CoefR.cFW_coefW]
  exact CoefR.lt_two_pow_succ_of_le (phA_natAbs_le r z).1

theorem sFW_cwA (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    CoefR.sFW (splitR (cwA q Kh r β ρ z)) = (phA r z).2 := by
  rw [coef_cwA, coefFieldsA, CoefR.sFW_coefW]
  exact CoefR.lt_two_pow_succ_of_le (phA_natAbs_le r z).2

variable (q Kh r β)

/-- **The preparation family on the amplitude-coefficient words** (proved): the gates of
`IvB.famXW` (the same interval unitaries and phase gates, read from the same fields), on the words
`cwA`; clean-input errors `24·2^{-r}` and `8·2^{-r}`. -/
noncomputable def famXA (hKh : flagH (2 ^ q) < 2 ^ Kh) :
    PrepFamXA (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β) (FW r) where
  cw := cwA q Kh r β
  lF := CoefW.lW
  lF_cw ρ z := lW_cwA ρ z
  f₀ := fw₀ r
  had := hadW q r
  had_mem := kronecker_mem_unitary (hadAt_mem q q) (Submonoid.one_mem _)
  had_ket := hadW_ket q r
  famU := IvB.famWUW q Kh r β
  famΦ := IvB.famWΦW q Kh r β
  famU_mem w := ivW_mem r (adW_mem r q _ _ (wRot_mem r pyB_mem _ _) (wRot_mem r pyB_mem _ _))
  famΦ_mem w := phW_mem r _ _
  εU := 3 * (8 * (1 / 2 ^ r))
  εΦ := 8 * (1 / 2 ^ r)
  εU_nonneg := by positivity
  εΦ_nonneg := by positivity
  famU_col ρ z hd hdQ := by
    simp only [IvB.famWUW, dW_cwA, hFW_cwA hKh, aFW_cwA, bFW_cwA]
    have hd1 : 1 ≤ (ρ.2.1 : ℕ) := hd
    refine ivW_col r hd1 hdQ (wRot_mem r pyB_mem _ _) (wRot_mem r pyB_mem _ _) (by positivity) ?_
      (wRot_one_clean r)
    rw [← rotD_pyB]
    refine wRot_clean r pyB_mem pyB_conjTranspose
      (natAbs_natCast_le (CoefR.flagCN_le r _)) (natAbs_natCast_le (CoefR.flagSN_le r _))
      (by rw [add_comm]; exact Real.sin_sq_add_cos_sq _) ?_ ?_
    · have := CoefR.flagCN_err r hd1
      simpa using this
    · have := CoefR.flagSN_err r hd1
      simpa using this
  famΦ_col ρ z _ := by
    simp only [IvB.famWΦW, cFW_cwA, sFW_cwA]
    exact phW_phA r z 0

/-- **The errors of the family** (proved): `ε_U + ε_Φ = 32·2^{-r}`, as `IvB.famXW_err`. -/
theorem famXA_err (hKh : flagH (2 ^ q) < 2 ^ Kh) :
    (famXA q Kh r β hKh).εU + (famXA q Kh r β hKh).εΦ = 32 * (1 / 2 ^ r) := by
  show 3 * (8 * (1 / 2 ^ r)) + 8 * (1 / 2 ^ r) = _
  ring

/-- **The interval unitaries are those of `IvB.famXW`** on the record's word (proved): the two
words carry the same length, width and flag fields. -/
theorem famXA_famU (hKh : flagH (2 ^ q) < 2 ^ Kh) (ρ : RecT (2 ^ q) (2 ^ β)) (z : QC) :
    (famXA q Kh r β hKh).famU (cwA q Kh r β ρ z) =
      (IvB.famXW q Kh r β hKh).famU (CoefW.cwW q Kh r β ρ) := by
  show IvB.famWUW q Kh r β _ = IvB.famWUW q Kh r β _
  simp only [IvB.famWUW, dW_cwA, CoefW.dW_cwW, hFW_cwA hKh, IvB.hFW_cwW hKh, aFW_cwA,
    IvB.aFW_cwW, bFW_cwA, IvB.bFW_cwW]

end Words




end CoefA

end Refined

end LinearQuerySynthesis
