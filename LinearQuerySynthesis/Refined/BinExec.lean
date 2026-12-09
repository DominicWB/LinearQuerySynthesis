/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinEvaluator
import LinearQuerySynthesis.Exec.QEvalSel
import LinearQuerySynthesis.Refined.CholChild

/-!
# The dyadic evaluator on the binary grid

The mathematical dyadic evaluator specification for the refined recursion (`qTreeB`, defined below,
and instantiated by `PrmB.qEval` in `Refined/BinMain.lean`; both are `noncomputable` specifications whose
execution and bit-cost bounds belong to the generated Boolean circuits): from a Gaussian-rational matrix it defines the
whole evaluator output of `Refined.Bin.EvalTree`, with the row permutation of every stage supplied
by a selector (`Exec.RowSelector`, for instance the one-pass selector of Lemma H.1).

* `pairB`, `chiB_eq_pow`: every character of the binary grid is a power of
  `ζ = exp(2πi/2^{e_*})`, since `e_u ≤ e_*` (`eu_le_estar`); `phaseQB`, **`phaseQB_err`**: the
  phases from the half-angle root `rootQ` and rounded powering, within `s·4^{e_*}·30·2^{-b}`.
* `colRecsQB`, **`colRecsQB_good`**: the column records with these phases meet the stage
  tolerance, as `Exec.colRecsQ_good`.
* `rowRecsB`, **`rowRecsB_good`**: the erasure records from the decoder `Decoder.decodeB` (rational
  masses `1/m`, phases `0`) meet the stage tolerance.
* `childQB`, **`reduceStepB_of_blkD`**: the rounded child matrix at a point of the binary grid,
  with the feedback system solved by the fixed-point Cholesky decomposition of its normal
  equations (`CholE.feedbackC`, Appendix H.5).
* `qOutB`, `qTreeB`, **`qTreeB_good`**: the evaluator, and the tolerances `Good` for every unitary
  within `τ₀ 17^{-i}` of the supplied matrix along a valid stage schedule satisfying the phase-approximation,
  precision, and column/terminal record-budget hypotheses, at every phase point of every stage.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

section Phases

variable {L m : ℕ}

theorem eu_le_estar {L u : ℕ} (hu1 : 1 ≤ u) (huL : u ≤ L) : eu L u ≤ estar L := by
  unfold eu estar
  have hLu : L / u ≠ 0 := (Nat.div_pos huL (by omega)).ne'
  have h1 : 2 ^ (1 + Nat.log 2 (L / u)) ≤ 2 * L := by
    rw [pow_add, pow_one]
    have := Nat.pow_log_le_self 2 hLu
    have := Nat.div_le_self L u
    omega
  have h2 : 2 * L < 2 ^ Nat.clog 2 (2 * L + 1) :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by norm_num) _)
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h1 h2)).le

/-- The exponent of a character of the binary grid in powers of `exp(2πi/2^{e_*})`:
`w₀z₀ + ∑_{u,h} 2^{e_* - e_u} w_{u,h} z_{u,h}`. -/
def pairB (w z : BGrid L m) : ZMod (2 ^ estar L) :=
  w.1 * z.1 + ∑ u : Fin L, ∑ h : Fin m,
    (((w.2 u h * z.2 u h).val * 2 ^ (estar L - eu L (u + 1)) : ℕ) : ZMod (2 ^ estar L))

theorem rootE_pow (E : ℕ) : Complex.exp (2 * Real.pi * Complex.I / 2 ^ E) ^ (2 ^ E) = 1 := by
  rw [← Complex.exp_nat_mul]
  have : ((2 ^ E : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 2 ^ E) = 2 * Real.pi * Complex.I := by
    push_cast; field_simp
  rw [this, Complex.exp_two_pi_mul_I]

theorem rootE_pow_val (E N : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I / 2 ^ E) ^ ((N : ZMod (2 ^ E)).val) =
      Complex.exp (2 * Real.pi * Complex.I / 2 ^ E) ^ N := by
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.div_add_mod N (2 ^ E), pow_add, pow_mul, rootE_pow, one_pow, one_mul]

theorem stdAddChar_pow2 {e E : ℕ} (he : e ≤ E) (x : ZMod (2 ^ e)) :
    (ZMod.stdAddChar x : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 2 ^ E) ^ (x.val * 2 ^ (E - e)) := by
  obtain ⟨c, rfl⟩ : ∃ c, E = e + c := ⟨E - e, by omega⟩
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ← Complex.exp_nat_mul]
  congr 1
  rw [show e + c - e = c by omega]
  push_cast
  rw [pow_add]
  field_simp

/-- **Every character of the binary grid is a power of `exp(2πi/2^{e_*})`**. -/
theorem chiB_eq_pow (w z : BGrid L m) :
    chiB w z = Complex.exp (2 * Real.pi * Complex.I / 2 ^ estar L) ^ (pairB w z).val := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 2 ^ estar L) with hζ
  have hpair : pairB w z = (((w.1 * z.1).val + ∑ u : Fin L, ∑ h : Fin m,
      (w.2 u h * z.2 u h).val * 2 ^ (estar L - eu L (u + 1)) : ℕ) : ZMod (2 ^ estar L)) := by
    simp only [pairB, Nat.cast_add, Nat.cast_sum, ZMod.natCast_val, ZMod.cast_id', id]
  have hprod : ∀ u : Fin L, ∏ h : Fin m, (ZMod.stdAddChar (w.2 u h * z.2 u h) : ℂ) =
      ζ ^ (∑ h : Fin m, (w.2 u h * z.2 u h).val * 2 ^ (estar L - eu L (u + 1))) := by
    intro u
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun h _ =>
      stdAddChar_pow2 (eu_le_estar (by omega) (by omega)) _
  unfold chiB
  rw [stdAddChar_pow2 (le_refl (estar L)) (w.1 * z.1), Nat.sub_self, pow_zero, mul_one,
    Finset.prod_congr rfl fun u _ => hprod u, Finset.prod_pow_eq_pow_sum, ← pow_add, hpair,
    rootE_pow_val]

/-- **The approximate phase matrix** `Z̃(z)` of the binary grid: the powers
`ζ̃^{c_j(z)}` of the half-angle root `ζ̃ ≈ exp(2πi/2^{e_*})`, with the exponents of the
frequencies of the code. -/
def phaseQB {𝔽 : Type*} [Field 𝔽] {s : ℕ} (b : ℕ) (Kc : Code 𝔽 s m) (z : BGrid L m) : QArr s s :=
  QArr.ofMat (diagonal fun j => qpow b (rootQ b (estar L)) (pairB (freqB Kc.coord Kc.α j) z).val)

/-- **The approximate phases on the binary grid**: `‖Z̃(z) - Z(z)‖ ≤ s·4^{e_*}·30·2^{-b}` for
`b ≥ 9` and `4^{e_*}·30·2^{-b} ≤ 1/8`. -/
theorem phaseQB_err {𝔽 : Type*} [Field 𝔽] {s : ℕ} {b : ℕ} (hb : 9 ≤ b)
    (hK : (4 : ℝ) ^ estar L * (30 * (1 / 2) ^ b) ≤ 1 / 8) (Kc : Code 𝔽 s m) (z : BGrid L m) :
    ‖cm (phaseQB b Kc z).get - Refined.binPhase Kc.coord Kc.α z‖ ≤
      s * ((4 : ℝ) ^ estar L * (30 * (1 / 2) ^ b)) := by
  set K := estar L with hKdef
  have hζ : ‖Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / 2 ^ K : ℂ) = ((2 * Real.pi / 2 ^ K : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  set ζ := Complex.exp (2 * Real.pi * Complex.I / 2 ^ K)
  have hw := rootQ_err (b := b) (by omega) K
  have h28 : 28 * (1 / 2 : ℝ) ^ b ≤ 1 / 16 := by
    have : (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 9 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    norm_num at this ⊢
    linarith
  have hηe : 28 * (1 / 2 : ℝ) ^ b + 2 * (1 / 2) ^ b = 30 * (1 / 2) ^ b := by ring
  have hpow := qpow_err b hζ hw h28 K (by rw [hηe]; exact hK)
  have hentry : ∀ j j', ‖(cm (phaseQB b Kc z).get - Refined.binPhase Kc.coord Kc.α z :
      Matrix (Fin s) (Fin s) ℂ) j j'‖ ≤ (4 : ℝ) ^ K * (30 * (1 / 2) ^ b) := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      simp only [Matrix.sub_apply, cm_apply, phaseQB, QArr.get_ofMat, diagonal_apply_eq,
        Refined.binPhase]
      rw [chiB_eq_pow]
      have hlt : (pairB (freqB (L := L) Kc.coord Kc.α j) z).val < 2 ^ K := ZMod.val_lt _
      refine (hpow _ hlt).trans ?_
      rw [hηe]
      have : (0 : ℝ) ≤ 30 * (1 / 2) ^ b := by positivity
      nlinarith
    · simp only [Matrix.sub_apply, cm_apply, phaseQB, QArr.get_ofMat, Refined.binPhase,
        diagonal_apply_ne _ hjj, QC.toC_zero, sub_zero, norm_zero]
      positivity
  refine (frobenius_entry_bound (by positivity) hentry).trans ?_
  simp only [Fintype.card_fin]
  ring_nf
  rfl

end Phases

section ColRecs

variable {k s L : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {nR : ℕ}

/-- **The executable column records** of the index `x` at the phase point `z` for the supplied
matrix `Vq` (phases with `bZ` bits on the grid `2^K`, rows with `bR` bits, phase residues at
resolution `2^{bB}` with angle precision `prec`). -/
def colRecsQB (Q prec bB bR bZ : ℕ) (Kc : Code 𝔽 s nR) (Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (x : (Fin k ⊕ Fin s) ⊕ Fin L) (z : BGrid L nR) : Recs ((Fin (L + 1) × Fin k) ⊕ Unit) :=
  match x with
  | Sum.inl (Sum.inl b) => ampRecs Q (colLabels L k) (keptMass b) (fun _ => 0)
  | Sum.inl (Sum.inr i) =>
    ampRecs Q (colLabels L k)
      (colMassQ bR (phaseQB bZ Kc z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
      (colPhQ prec bB bR (phaseQB bZ Kc z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) (QArr.ofMat Vq.toBlocks₂₁) i)
  | Sum.inr _ => ampRecs Q (colLabels L k) (fun _ => 0) (fun _ => 0)

variable (Kc : Code 𝔽 s nR)

/-- **The computed column amplitudes are accurate** (exact phases and exact matrix data
excepted): within `(L+1)²(ε_Z + ρ')` of the column amplitudes of `W = cm Vq`. -/
theorem colAmpQB_err {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    (hD : ‖blkD (cm Vq)‖ ≤ 9 / 16) (hC : ‖blkC (cm Vq)‖ ≤ 2) (z : BGrid L nR) {bZ : ℕ}
    {εZ : ℝ} (hZt : ‖cm (phaseQB bZ Kc z).get - Refined.binPhase Kc.coord Kc.α z‖ ≤ εZ)
    (hεZ : εZ ≤ 1 / 2) (bR : ℕ) (i : Fin s) :
    ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR (phaseQB bZ Kc z)
        (QArr.ofMat (Vq.toBlocks₂₂ * (phaseQB bZ Kc z).get)) (QArr.ofMat Vq.toBlocks₂₁) i ma -
      colAmp Kc (cm Vq) (Sum.inr i) z ma‖ ^ 2 ≤
      (((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR)) ^ 2 := by
  set Zt := phaseQB bZ Kc z with hZtdef
  set X := QArr.ofMat (Vq.toBlocks₂₂ * Zt.get) with hXdef
  set Ct := QArr.ofMat Vq.toBlocks₂₁ with hCtdef
  set ρ := εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR with hρ
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans hZt
  have hρ0 : 0 ≤ ρ := by positivity
  have hZ1 : ‖Refined.binPhase Kc.coord Kc.α z‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (binPhase_mem_unitaryGroup Kc z)
  have hX : cm X.get = blkD (cm Vq) * cm Zt.get := by rw [hXdef, QArr.get_ofMat, cm_mul]; rfl
  have hCt : cm Ct.get = blkC (cm Vq) := by rw [hCtdef, QArr.get_ofMat]; rfl
  have hCt2 : ‖cm Ct.get‖ ≤ 2 := by rw [hCt]; exact hC
  have hterm : ∀ m : Fin (L + 1), ∑ a : Fin k, ‖colAmpQ bR Zt X Ct i (m, a) -
      colAmp Kc (cm Vq) (Sum.inr i) z (m, a)‖ ^ 2 ≤ (L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2 := by
    intro m
    by_cases hm : (m : ℕ) = 0
    · have h0 : ∀ a : Fin k, colAmpQ bR Zt X Ct i (m, a) - colAmp Kc (cm Vq) (Sum.inr i) z (m, a) =
          0 := fun a => by simp [colAmpQ, colAmp, inCol, hm]
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      positivity
    · have hmL : (m : ℕ) ≤ L := Nat.lt_succ_iff.1 m.2
      have hrow := pathOut_err hD hZ1 hZt hεZ hX hCt2 bR i ((m : ℕ) - 1)
      obtain ⟨R, hR⟩ : ∃ R : Matrix (Fin 1) (Fin k) ℂ,
          R = cm (pathOut bR (pathRow bR Zt X i ((m : ℕ) - 1)) Ct).get -
            (Refined.binPhase Kc.coord Kc.α z * (blkD (cm Vq) * Refined.binPhase Kc.coord Kc.α z) ^ ((m : ℕ) - 1) *
              cm Ct.get).submatrix (fun _ : Fin 1 => i) id := ⟨_, rfl⟩
      rw [← hR] at hrow
      have hRb : ‖R‖ ≤ (2 * L + 1) * ρ := by
        refine hrow.trans ?_
        have h1 : (((m : ℕ) - 1 : ℕ) : ℝ) + 1 ≤ L := by
          have : (m : ℕ) - 1 + 1 ≤ L := by omega
          exact_mod_cast this
        have : (2 * (((m : ℕ) - 1 : ℕ) : ℝ) + 3) ≤ 2 * L + 1 := by linarith
        exact mul_le_mul_of_nonneg_right this hρ0
      have e1 : ∀ a : Fin k, colAmpQ bR Zt X Ct i (m, a) - colAmp Kc (cm Vq) (Sum.inr i) z (m, a) =
          (1 / 2 : ℂ) * ((Real.sqrt (m : ℕ) : ℝ) : ℂ) * star (R 0 a) := fun a => by
        rw [hR, hCt]
        simp only [colAmpQ, colAmp, inCol, hm, ite_false, hdeg, Matrix.sub_apply,
          Matrix.submatrix_apply, id, star_sub, colRow, pathMatrix, cm, Matrix.map_apply]
        ring
      have hsq : ∀ a : Fin k, ‖(1 / 2 : ℂ) * ((Real.sqrt (m : ℕ) : ℝ) : ℂ) * star (R 0 a)‖ ^ 2 =
          1 / 4 * ((m : ℕ) : ℝ) * ‖R 0 a‖ ^ 2 := fun a => by
        rw [norm_mul, norm_mul, norm_star, mul_pow, mul_pow, norm_sq_ofReal_sqrt (Nat.cast_nonneg _)]
        norm_num
      have hsum := sum_row_normSq_le R 0
      have hmR : ((m : ℕ) : ℝ) ≤ L := by exact_mod_cast hmL
      calc ∑ a : Fin k, ‖colAmpQ bR Zt X Ct i (m, a) - colAmp Kc (cm Vq) (Sum.inr i) z (m, a)‖ ^ 2
          = ∑ a : Fin k, 1 / 4 * ((m : ℕ) : ℝ) * ‖R 0 a‖ ^ 2 :=
            Finset.sum_congr rfl fun a _ => by rw [e1 a, hsq a]
        _ = 1 / 4 * ((m : ℕ) : ℝ) * ∑ a : Fin k, ‖R 0 a‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ 1 / 4 * L * ((2 * L + 1) * ρ) ^ 2 := by
            gcongr
            exact hsum.trans (pow_le_pow_left₀ (norm_nonneg _) hRb 2)
        _ = (L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2 := by ring
  rw [Fintype.sum_prod_type]
  calc ∑ m : Fin (L + 1), ∑ a : Fin k, ‖colAmpQ bR Zt X Ct i (m, a) -
        colAmp Kc (cm Vq) (Sum.inr i) z (m, a)‖ ^ 2
      ≤ ∑ _m : Fin (L + 1), (L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2 :=
        Finset.sum_le_sum fun m _ => hterm m
    _ = ((L : ℝ) + 1) * ((L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ (((L : ℝ) + 1) ^ 2 * ρ) ^ 2 := by
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        have hρ2 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
        have key : ((L : ℝ) + 1) * ((L : ℝ) / 4 * (2 * L + 1) ^ 2) ≤ ((L : ℝ) + 1) ^ 4 := by
          nlinarith [sq_nonneg (L : ℝ), mul_nonneg hL0 (sq_nonneg (L : ℝ))]
        calc ((L : ℝ) + 1) * ((L : ℝ) / 4 * ((2 * L + 1) * ρ) ^ 2)
            = ((L : ℝ) + 1) * ((L : ℝ) / 4 * (2 * L + 1) ^ 2) * ρ ^ 2 := by ring
          _ ≤ ((L : ℝ) + 1) ^ 4 * ρ ^ 2 := by gcongr
          _ = (((L : ℝ) + 1) ^ 2 * ρ) ^ 2 := by ring

end ColRecs


section ColGood

variable {k s L : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {nR : ℕ} (Kc : Code 𝔽 s nR)

/-- **The executable column records meet the stage tolerance**: for the exact matrix
`V` with `‖D(V)‖ ≤ 1/2` and the supplied `Vq` with `‖Vq - V‖ ≤ e ≤ 1/16`, the records of a valid
index are valid and prepare the column state of `V` within
`θ + √(2D₀/Q) + ε`, where `θ = π/2^{bB} + 2(bB-1)π·28·2^{-prec}` is the phase error and
`ε ≥ 2(L+1)² e + (L+1)²(ε_Z + (1 + s + k)2^{-bR})` the amplitude error. -/
theorem colRecsQB_good {Q prec bB bR bZ : ℕ} [NeZero Q] {Vq : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {V : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hV : V ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    (hD : ‖blkD V‖ ≤ 1 / 2) {e : ℝ} (he : 0 ≤ e) (hVe : ‖cm Vq - V‖ ≤ e) (he16 : e ≤ 1 / 16)
    (hLe : (L : ℝ) * e < 1) {εZ : ℝ}
    (hZt : ∀ z : BGrid L nR, ‖cm (phaseQB bZ Kc z).get - Refined.binPhase Kc.coord Kc.α z‖ ≤ εZ)
    (hεZ : εZ ≤ 1 / 2) (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {ε : ℝ}
    (hε : 2 * ((L : ℝ) + 1) ^ 2 * e + ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) ≤ ε)
    (hε13 : ε ≤ 1 / 3) (x : Fin k ⊕ Fin s) (z : BGrid L nR) :
    (colRecsQB Q prec bB bR bZ Kc Vq (Sum.inl x) z).Valid Q (2 ^ bB) ∧
      ∑ ma : Fin (L + 1) × Fin k, ‖recAmp Q (2 ^ bB) (colRecsQB Q prec bB bR bZ Kc Vq (Sum.inl x) z)
        (Sum.inl ma) - colVec Kc V x z (Sum.inl ma)‖ ^ 2 ≤
      (Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
        Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin k) ⊕ Unit) / Q) + ε) ^ 2 := by
  have hpi := Real.pi_pos
  set θ := Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans (hZt z)
  have hA0 : 0 ≤ ((L : ℝ) + 1) ^ 2 * (εZ + (1 + s + k) * (1 / 2 : ℝ) ^ bR) :=
    mul_nonneg (by positivity) (add_nonneg hεZ0 (by positivity))
  have hB0 : 0 ≤ 2 * ((L : ℝ) + 1) ^ 2 * e := mul_nonneg (by positivity) he
  have hε0 : 0 ≤ ε := le_trans (add_nonneg hB0 hA0) hε
  have hB : 0 < 2 ^ bB := by positivity
  have h49 : ∀ x' : Fin k ⊕ Fin s, ∑ ma : Fin (L + 1) × Fin k, ‖colAmp Kc V x' z ma‖ ^ 2 ≤ 4 / 9 :=
    fun x' => by rw [Fintype.sum_prod_type]; exact prep_norm_sq_le_four_ninths Kc V hV hD x' z
  cases x with
  | inl b =>
    have hamp : ∀ ma : Fin (L + 1) × Fin k, colAmp Kc V (Sum.inl b) z ma =
        if (ma.1 : ℕ) = 0 ∧ ma.2 = b then (1 / 2 : ℂ) else 0 := by
      rintro ⟨m, a⟩
      by_cases hm : (m : ℕ) = 0 <;> by_cases hab : a = b <;>
        simp [colAmp, inCol, hdeg, hm, hab]
    have h := ampRecs_good (Q := Q) (B := 2 ^ bB) colLabels_nodup mem_colLabels
      (amp := fun ma => colAmp Kc V (Sum.inl b) z ma) (mass := keptMass b)
      (fun ma => by
        rw [hamp ma, keptMass]
        split_ifs <;> norm_num)
      ((h49 _).trans (by norm_num)) (ph := fun _ => 0) (fun _ => hB) hB hθ0
      (fun ma hma => by
        rw [hamp ma] at hma ⊢
        split_ifs at hma ⊢ with hc
        · norm_num [binPhase_zero]; exact hθ0
        · exact absurd rfl hma)
      (fun ma => colAmp Kc V (Sum.inl b) z ma) le_rfl (by simp)
    refine ⟨h.1, h.2.trans ?_⟩
    have : 0 ≤ θ + Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin k) ⊕ Unit) / Q) := by positivity
    gcongr
  | inr i =>
    set Zt := phaseQB bZ Kc z with hZtdef
    set X := QArr.ofMat (Vq.toBlocks₂₂ * Zt.get) with hXdef
    set Ct := QArr.ofMat Vq.toBlocks₂₁ with hCtdef
    have hDe : ‖blkD (cm Vq) - blkD V‖ ≤ e := by
      have : blkD (cm Vq) - blkD V = (cm Vq - V).toBlocks₂₂ := by ext a b; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hVe
    have hDq : ‖blkD (cm Vq)‖ ≤ 9 / 16 := by
      have := norm_sub_norm_le (blkD (cm Vq)) (blkD V); linarith
    have hCq : ‖blkC (cm Vq)‖ ≤ 2 := by
      have h1 := norm_toBlocks₂₁_le (cm Vq)
      have h2 := norm_sub_norm_le (cm Vq) V
      have h3 := norm_le_one_of_mem_unitaryGroup hV
      calc ‖blkC (cm Vq)‖ ≤ ‖cm Vq‖ := h1
        _ ≤ 2 := by linarith
    have hcomp := colAmpQB_err Kc hDq hCq z (hZt z) hεZ bR i (L := L)
    have hin := colAmp_perturb Kc hV hD he (by linarith) hLe hVe (Sum.inr i) z
    have htgt : ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR Zt X Ct i ma -
        colAmp Kc V (Sum.inr i) z ma‖ ^ 2 ≤ ε ^ 2 := by
      have h := sum_sq_tri hA0 hB0 hcomp hin
      refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun ma _ => ?_) h) ?_
      · congr 2; ring
      · exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hS : ∑ ma : Fin (L + 1) × Fin k, ‖colAmpQ bR Zt X Ct i ma‖ ^ 2 ≤ 1 := by
      have h := sum_sq_tri (show (0 : ℝ) ≤ 2 / 3 by norm_num) hε0
        ((h49 (Sum.inr i)).trans (by norm_num)) htgt
      refine le_trans (le_of_eq_of_le (Finset.sum_congr rfl fun ma _ => ?_) h) ?_
      · congr 2; ring
      · nlinarith
    have h := ampRecs_good (Q := Q) (B := 2 ^ bB) colLabels_nodup mem_colLabels
      (amp := colAmpQ bR Zt X Ct i) (mass := colMassQ bR Zt X Ct i) (colMassQ_eq bR Zt X Ct i)
      hS (ph := colPhQ prec bB bR Zt X Ct i)
      (fun ma => by unfold colPhQ; split_ifs; exacts [hB, Nat.mod_lt _ hB]) hB hθ0
      (fun ma hma => by
        unfold colAmpQ at hma ⊢
        unfold colPhQ
        split_ifs at hma ⊢ with hm
        · exact absurd rfl hma
        · set g := (colRow bR Zt X Ct i ma.1).get 0 ma.2
          have hg : star (QC.toC g) ≠ 0 := fun h0 => hma (by rw [h0, mul_zero])
          have hgq : star g ≠ 0 := fun h0 => hg (by rw [← QC.toC_star, h0, QC.toC_zero])
          have hc : (0 : ℝ) < 1 / 2 * Real.sqrt (ma.1 : ℕ) := by
            have : (0 : ℝ) < Real.sqrt (ma.1 : ℕ) :=
              Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hm)
            positivity
          have e : (1 / 2 : ℂ) * ((Real.sqrt (ma.1 : ℕ) : ℝ) : ℂ) * star (QC.toC g) =
              (((1 / 2 * Real.sqrt (ma.1 : ℕ) : ℝ)) : ℂ) * star (QC.toC g) := by push_cast; ring
          rw [e, real_div_norm_of_pos hc hg, ← QC.toC_star]
          exact angleIdx_err hprec hbB hgq hbε hε1)
      (colAmp Kc V (Sum.inr i) z) hε0 htgt
    exact ⟨h.1, h.2⟩

end ColGood

section RowRecs


variable {L nR s : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {κ : Type*} [Fintype κ] [DecidableEq κ]
  [Enum κ] (Kc : Code 𝔽 s nR)

/-- The masses of the row state of `t = (w, (m, a))`. -/
def rowMassB (t : BGrid L nR × (Fin (L + 1) × κ)) (y : TgR L s κ) : ℚ :=
  match Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) with
  | some μ =>
      if (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1 then
        match y with
        | Sum.inl (Sum.inl _) => 0
        | Sum.inl (Sum.inr i) => if i ∈ μ then 1 / ((t.2.1 : ℕ) : ℚ) else 0
        | Sum.inr k => if (k : ℕ) < (t.2.1 : ℕ) - μ.toFinset.card then 1 / ((t.2.1 : ℕ) : ℚ) else 0
      else if y = Sum.inl (Sum.inl t.2.2) then 1 else 0
  | none => if y = Sum.inl (Sum.inl t.2.2) then 1 else 0

/-- **The executable row records**: lengths from the rational masses in the order of the
enumeration of the labels, phases `0`. -/
def rowRecsB (Q : ℕ) (t : BGrid L nR × (Fin (L + 1) × κ)) : Recs (TgR L s κ) :=
  ⟨lensQ Q (rowMassB Kc t) (Enum.labels (TgR L s κ)), fun _ => 0⟩

variable {Kc}

theorem norm_sq_inv_sqrtB {m : ℕ} (hm : m ≠ 0) :
    ‖((Real.sqrt m : ℝ) : ℂ)⁻¹‖ ^ 2 = (((1 / (m : ℚ) : ℚ)) : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hm'.le]
  push_cast; ring

/-- The masses are the squared moduli of the row state. -/
theorem rowMassQ_eqB (t : BGrid L nR × (Fin (L + 1) × κ)) (y : TgR L s κ) :
    ((rowMassB Kc t y : ℚ) : ℝ) = ‖rowState (s := s) Kc t y‖ ^ 2 := by
  unfold rowMassB rowState rowAmp
  cases hd : Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) with
  | none => dsimp only; split_ifs <;> simp
  | some μ =>
    dsimp only
    by_cases h : (t.2.1 : ℕ) ≠ 0 ∧ Multiset.card μ = t.2.1
    · rw [ite_eq_left h, ite_eq_left h]
      obtain ⟨hm0, -⟩ := h
      rcases y with (b | i) | k
      · simp
      · dsimp only; split_ifs <;> simp
      · dsimp only; split_ifs <;> simp
    · rw [ite_eq_right h, ite_eq_right h]; split_ifs <;> simp

/-- The row state has nonnegative real amplitudes. -/
theorem rowState_realB (t : BGrid L nR × (Fin (L + 1) × κ)) (y : TgR L s κ) :
    ∃ r : ℝ, 0 ≤ r ∧ rowState (s := s) Kc t y = r := by
  unfold rowState rowAmp
  have h1 : ∀ m : ℕ, ∃ r : ℝ, 0 ≤ r ∧ ((Real.sqrt m : ℝ) : ℂ)⁻¹ = r :=
    fun m => ⟨(Real.sqrt m)⁻¹, inv_nonneg.2 (Real.sqrt_nonneg _), by push_cast; rfl⟩
  have h0 : ∃ r : ℝ, 0 ≤ r ∧ (0 : ℂ) = r := ⟨0, le_rfl, by simp⟩
  have h1' : ∃ r : ℝ, 0 ≤ r ∧ (1 : ℂ) = r := ⟨1, zero_le_one, by simp⟩
  cases hd : Decoder.decodeB Kc.coord Kc.ofCoord Kc.α L (-t.1) with
  | none => dsimp only; split_ifs; exacts [h1', h0]
  | some μ =>
    dsimp only
    split_ifs
    · rcases y with (b | i) | k
      · exact h0
      · dsimp only; split_ifs; exacts [h1 _, h0]
      · dsimp only; split_ifs; exacts [h1 _, h0]
    · exact h1'
    · exact h0

/-- **The executable row records meet the stage tolerances**: valid, and within `√(2D₀/Q) ≤ δ/2`
of the row state. -/
theorem rowRecsB_good {Q B : ℕ} [NeZero Q] (hB : 0 < B) {δ η : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8)
    (hQ : 8 * (Fintype.card (TgR L s κ) : ℝ) / δ ^ 2 ≤ Q) (t : BGrid L nR × (Fin (L + 1) × κ)) :
    (rowRecsB (s := s) Kc Q t).Valid Q B ∧
      ∑ y, ‖recAmp Q B (rowRecsB (s := s) Kc Q t) y - rowState (s := s) Kc t y‖ ^ 2 ≤
        (η / 8) ^ 2 := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hv := rowState_norm (s := s) Kc t
  have hmeq := rowMassQ_eqB (Kc := Kc) (κ := κ) t
  have hm0 : ∀ y, 0 ≤ rowMassB (s := s) Kc t y := fun y => by
    have : (0 : ℝ) ≤ ((rowMassB (s := s) Kc t y : ℚ) : ℝ) := by rw [hmeq]; positivity
    exact_mod_cast this
  have hm1 : ((Enum.labels (TgR L s κ)).map (rowMassB (s := s) Kc t)).sum = 1 := by
    have e : ((Enum.labels (TgR L s κ)).map (rowMassB (s := s) Kc t)).sum =
        ∑ y, rowMassB (s := s) Kc t y := by
      rw [← List.sum_toFinset _ Enum.labels_nodup]; congr 1; ext y; simp [Enum.mem_labels y]
    rw [e]
    have : ((∑ y, rowMassB (s := s) Kc t y : ℚ) : ℝ) = 1 := by
      push_cast; simp only [hmeq]; exact hv
    exact_mod_cast this
  have hsum := sum_lensQ (Q := Q) Enum.labels_nodup Enum.mem_labels hm0 hm1
  refine ⟨⟨hsum, fun _ => hB⟩, ?_⟩
  have herr := recAmp_err (B := B) (r := rowRecsB (s := s) Kc Q t) hv hsum
    (fun y => by
      have := lensQ_err (Q := Q) Enum.labels_nodup Enum.mem_labels hm0 (NeZero.pos Q) y
      rw [hmeq] at this; exact this)
    (fun y hy => by
      refine lensQ_eq_zero Enum.labels_nodup Enum.mem_labels hm0 ?_
      have : ((rowMassB (s := s) Kc t y : ℚ) : ℝ) = 0 := by rw [hmeq, hy]; simp
      exact_mod_cast this)
    le_rfl
    (fun y hy => by
      obtain ⟨r, hr0, hr⟩ := rowState_realB (s := s) (Kc := Kc) t y
      have hr' : 0 < r := by
        rcases hr0.eq_or_lt with h | h
        · exfalso; apply hy; rw [hr, ← h]; simp
        · exact h
      have e : rowState (s := s) Kc t y / ((‖rowState (s := s) Kc t y‖ : ℝ) : ℂ) = 1 := by
        rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr']
        exact div_self (by exact_mod_cast hr'.ne')
      simp only [rowRecsB, binPhase_zero, Nat.cast_zero, e, sub_self, norm_zero, le_refl])
  refine herr.trans ?_
  rw [zero_add, Real.sq_sqrt (by positivity)]
  have h8 : 8 * (Fintype.card (TgR L s κ) : ℝ) ≤ Q * δ ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hQ
  have hδ2 : δ ^ 2 ≤ (η / 8) ^ 2 := pow_le_pow_left₀ hδ.le hδ8 2
  rw [div_le_iff₀ hQ0]
  nlinarith

end RowRecs

section Step

variable {k s L : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] {nR : ℕ}

/-- **The rounded child matrix on the binary grid** of a supplied matrix `V'` with row
permutation `π` at the point `z`, to accuracy `2^{-t}`: the phases `phaseQB`, the feedback system
`(I - D'Z̃)Ω = C'` solved through its normal equations by the fixed-point Cholesky decomposition at
`cholBits` fraction bits, and the update `A' + B'Z̃X` rounded at `stepBits` bits (Appendix H.5). -/
noncomputable def childQB (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s))
    (Kc : Code 𝔽 s nR) (t : ℕ) (z : BGrid L nR) : QArr k k :=
  let W := sumArr (permRowsQ π V')
  CholE.feedbackC (stepBits k s t) (CholE.cholBits k s t) (sumView W)
    (phaseQB (phaseBits s (estar L) t) Kc z)

/-- **The reduction step for any row permutation with a contracting block.** As in
`reduceStep_spec`, the permutation enters only through `‖D(P_π⁻¹ U)‖ ≤ 1/2`; the solve error is
`CholE.feedbackC_err`. -/
theorem reduceStepB_of_blkD (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (π : Equiv.Perm (Fin k ⊕ Fin s)) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16)
    (hD : ‖blkD (permMat π⁻¹ * U)‖ ≤ 1 / 2) (Kc : Code 𝔽 s nR) (t : ℕ) (z : BGrid L nR) :
    ‖cm (childQB V' π Kc t z).get - feedback (permMat π⁻¹ * U) (Refined.binPhase Kc.coord Kc.α z)‖ ≤
      16 * e + (1 / 2) ^ t := by
  set W := permMat π⁻¹ * U
  have hW : W ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ :=
    Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
  have hWe : ‖cm (permRowsQ π V') - W‖ ≤ e := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
  have hZ : Refined.binPhase Kc.coord Kc.α z ∈ unitaryGroup (Fin s) ℂ := binPhase_mem_unitaryGroup Kc z
  have hZ1 : ‖Refined.binPhase Kc.coord Kc.α z‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hZ
  -- the blocks of the computed matrix
  have hWn : ‖cm (permRowsQ π V')‖ ≤ 17 / 16 := by
    have hW1 : ‖W‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hW
    have := norm_sub_norm_le (cm (permRowsQ π V')) W; linarith
  have hB : ‖blkB (cm (permRowsQ π V'))‖ ≤ 17 / 16 := (norm_toBlocks₁₂_le _).trans hWn
  have hC : ‖blkC (cm (permRowsQ π V'))‖ ≤ 17 / 16 := (norm_toBlocks₂₁_le _).trans hWn
  have hDn : ‖blkD (cm (permRowsQ π V'))‖ ≤ 9 / 16 := by
    have h1 : ‖blkD (cm (permRowsQ π V')) - blkD W‖ ≤ e := by
      have : blkD (cm (permRowsQ π V')) - blkD W = (cm (permRowsQ π V') - W).toBlocks₂₂ := by
        ext i j; rfl
      rw [this]; exact (norm_toBlocks₂₂_le _).trans hWe
    have := norm_sub_norm_le (blkD (cm (permRowsQ π V'))) (blkD W)
    linarith
  obtain ⟨hpb, hph1, hfc, htot, hph16⟩ := CholE.stepC_params k s (estar L) t
  have hZt := phaseQB_err hpb hph1 Kc z
  have hcomp := CholE.feedbackC_err (W := permRowsQ π V') hZ1 hB hC hDn (hZt.trans hph16)
    (stepBits k s t) (CholE.cholBits k s t) hfc
  have hpert := feedback_perturbation hW hD hZ hWe he1
  have hchild : childQB V' π Kc t z = CholE.feedbackC (stepBits k s t) (CholE.cholBits k s t)
      (permRowsQ π V') (phaseQB (phaseBits s (estar L) t) Kc z) := by
    simp only [childQB, sumView_sumArr]
  have hcomp' : ‖cm (childQB V' π Kc t z).get - feedback (cm (permRowsQ π V')) (Refined.binPhase Kc.coord Kc.α z)‖ ≤
      (1 / 2) ^ t := by
    rw [hchild]
    refine hcomp.trans (le_trans ?_ htot)
    have := mul_le_mul_of_nonneg_left hZt (by norm_num : (0 : ℝ) ≤ 20)
    linarith
  calc ‖cm (childQB V' π Kc t z).get - feedback W (Refined.binPhase Kc.coord Kc.α z)‖
      ≤ ‖cm (childQB V' π Kc t z).get - feedback (cm (permRowsQ π V')) (Refined.binPhase Kc.coord Kc.α z)‖ +
          ‖feedback (cm (permRowsQ π V')) (Refined.binPhase Kc.coord Kc.α z) - feedback W (Refined.binPhase Kc.coord Kc.α z)‖ := by
        have := norm_add_le (cm (childQB V' π Kc t z).get -
          feedback (cm (permRowsQ π V')) (Refined.binPhase Kc.coord Kc.α z))
          (feedback (cm (permRowsQ π V')) (Refined.binPhase Kc.coord Kc.α z) - feedback W (Refined.binPhase Kc.coord Kc.α z))
        rwa [sub_add_sub_cancel] at this
    _ ≤ (1 / 2) ^ t + 16 * e := add_le_add hcomp' hpert
    _ = 16 * e + (1 / 2) ^ t := by ring

/-- **One executable reduction step for any selector**: `reduceStep_spec` with the row
permutation supplied by `sel`. -/
theorem reduceStepB_spec_sel (sel : RowSelector) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (dflt : Fin k ⊕ Fin s) (hd : 256 ≤ k + s) (hs : s = (k + s) / 128)
    {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ} (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ)
    {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) (Kc : Code 𝔽 s nR) (t : ℕ) (z : BGrid L nR) :
    ‖blkD (permMat (sel.perm V' dflt)⁻¹ * U)‖ ≤ 1 / 2 ∧
      ‖cm (childQB V' (sel.perm V' dflt) Kc t z).get -
          feedback (permMat (sel.perm V' dflt)⁻¹ * U) (Refined.binPhase Kc.coord Kc.α z)‖ ≤ 16 * e + (1 / 2) ^ t := by
  have hD := sel.spec V' dflt hd hs (norm_le_one_of_mem_unitaryGroup hU) hUe he1
  exact ⟨hD, reduceStepB_of_blkD V' _ hU hUe he1 hD Kc t z⟩


end Step

section Tree

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- **The stage output of the dyadic evaluator on the binary grid** for a supplied matrix `W`, the
code `Kc` of the stage and the row permutation `π`: the column records of `P_π⁻¹ W` and of its
adjoint. -/
def qOutB (Q prec bB bR bZ : ℕ) {k s : ℕ} (Kc : Code 𝔽 s nR)
    (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s)) :
    StageOut L nR k s where
  perm := π
  colIn i z := colRecsQB Q prec bB bR bZ Kc (permRowsQ π W) i z
  colOut i z := colRecsQB Q prec bB bR bZ Kc (permRowsQ π W)ᴴ i z

/-- **The dyadic evaluator on the binary grid**: at level `i + 1`, the row permutation `π` of the
supplied matrix chosen by the selector, the stage output with the code of the stage, and for
every point of the binary grid the output of level `i` for the rounded child `childQB` (rounding
`2^{-(Dτ + 5(i+1))}`); at level `0` the terminal records. -/
noncomputable def qTreeB (sel : RowSelector) (Q prec bB bR bZ Dτ : ℕ) (Kf : (s : ℕ) → Code 𝔽 s nR) (d₀ : ℕ)
    (hd0 : 1 ≤ d₀) (s : ℕ → ℕ) :
    (i : ℕ) → Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC → EvalTree L nR d₀ s i
  | 0, Uq => termRecsQ Q prec bB Uq
  | i + 1, Uq =>
    (qOutB Q prec bB bR bZ (Kf (s (i + 1))) (Uq.submatrix finSumFinEquiv finSumFinEquiv)
        (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩)),
      fun z => qTreeB sel Q prec bB bR bZ Dτ Kf d₀ hd0 s i
        (childQB (Uq.submatrix finSumFinEquiv finSumFinEquiv)
          (sel.perm (Uq.submatrix finSumFinEquiv finSumFinEquiv) (Sum.inl ⟨0, dimR_pos s hd0 i⟩))
          (Kf (s (i + 1))) (Dτ + 5 * (i + 1)) z).get)

end Tree

section Good

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

/-- **The dyadic evaluator meets the tolerances**: along a schedule with `d_{i+1} ≥ 256` and
`s_{i+1} = ⌊d_{i+1}/128⌋` (`i < J`), under `τ₀ = 2^{-Dτ} ≤ 1/16`, `L * τ₀ < 1`, the phase-approximation
and precision bounds, the per-stage column budgets `hcol` and `hcol3` (independent `1/3` bound) for every `i < J`,
and the terminal budget `hterm`, for every level `i ≤ J`, every unitary `U` of level `i`, and every supplied `Uq` with
`‖cm Uq - U‖ ≤ τ₀ 17^{-i}`, the output `qTreeB Uq` is good for `U`. -/
theorem qTreeB_good (sel : RowSelector) (Kf : (s : ℕ) → Code 𝔽 s nR) {Q prec bB bR bZ Dτ : ℕ} [NeZero Q] {d₀ : ℕ} (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
    {J : ℕ} (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : BGrid L nR,
      ‖cm (phaseQB bZ (Kf (s (i + 1))) z).get -
        Refined.binPhase (Kf (s (i + 1))).coord (Kf (s (i + 1))).α z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
    {τ₀ η ν : ℝ} (hτ₀ : τ₀ = (1 / 2 : ℝ) ^ Dτ) (hτ1 : τ₀ ≤ 1 / 16) (hLτ : (L : ℝ) * τ₀ < 1)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ τ₀ * (1 / 17) ^ i →
        Good (L := L) (nR := nR) Q (2 ^ bB) η ν Kf d₀ s i U
          (qTreeB sel Q prec bB bR bZ Dτ Kf d₀ hd0 s i Uq) := by
  have hτ0 : 0 ≤ τ₀ := by rw [hτ₀]; positivity
  intro i
  induction i with
  | zero =>
    intro _ U hU Uq hUe
    have hUe' : ‖cm Uq - U‖ ≤ τ₀ := by simpa using hUe
    have : NeZero (dimR d₀ s 0) := ⟨by simp only [dimR]; omega⟩
    exact termRecsQ_good (L := L) hU hτ0 (hτ1.trans (by norm_num)) hUe' hprec hbB hbε hε1 hterm
  | succ i ih =>
    intro hi U hU Uq hUe
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    simp only [dimR] at h256 hsdef
    set τ := τ₀ * (1 / 17 : ℝ) ^ (i + 1) with hτdef
    have hp1 : ((1 : ℝ) / 17) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hτle : τ ≤ τ₀ := mul_le_of_le_one_right hτ0 hp1
    have hτ0' : 0 ≤ τ := (norm_nonneg _).trans hUe
    set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s i + s (i + 1)) :=
      finSumFinEquiv with he
    set W := Uq.submatrix e e with hW
    set dflt : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) := Sum.inl ⟨0, dimR_pos s hd0 i⟩ with hdflt
    set π := sel.perm W dflt with hπ
    have hUr : U.submatrix e e ∈ unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU e
    have hUre : ‖cm W - U.submatrix e e‖ ≤ τ :=
      (norm_submatrix_le (cm Uq - U) e.injective e.injective).trans hUe
    have hD : ‖blkD (stageMat U π)‖ ≤ 1 / 2 :=
      sel.spec W dflt h256 hsdef (norm_le_one_of_mem_unitaryGroup hUr) hUre (hτle.trans hτ1)
    have hVs : stageMat U π ∈ unitaryGroup _ ℂ :=
      Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUr
    have hVe : ‖cm (permRowsQ π W) - stageMat U π‖ ≤ τ := by
      show ‖cm (permRowsQ π W) - permMat π⁻¹ * U.submatrix e e‖ ≤ τ
      rw [cm_permRowsQ, ← Matrix.mul_sub]
      exact norm_mul_le_of_norm_le_one
        (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUre
    have hV' : (stageMat U π)ᴴ ∈ unitaryGroup _ ℂ := conjTranspose_mem_unitaryGroup hVs
    have hD' : ‖blkD (stageMat U π)ᴴ‖ ≤ 1 / 2 := by
      rw [blkD_conjTranspose, norm_conjTranspose']; exact hD
    have hVe' : ‖cm (permRowsQ π W)ᴴ - (stageMat U π)ᴴ‖ ≤ τ := by
      rw [cm_conjTranspose, ← Matrix.conjTranspose_sub, norm_conjTranspose']; exact hVe
    have hLe : (L : ℝ) * τ < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hτle (Nat.cast_nonneg L)) hLτ
    have hε' : 2 * ((L : ℝ) + 1) ^ 2 * τ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤
        2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) := by
      have : 2 * ((L : ℝ) + 1) ^ 2 * τ ≤ 2 * ((L : ℝ) + 1) ^ 2 * τ₀ :=
        mul_le_mul_of_nonneg_left hτle (by positivity)
      linarith
    have : Nonempty (Fin (dimR d₀ s i)) := ⟨⟨0, dimR_pos s hd0 i⟩⟩
    have hεZ0 : 0 ≤ εZ := (norm_nonneg _).trans (hZt i (by omega) 0)
    have hθ0 : 0 ≤ Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) := by
      have := Real.pi_pos; positivity
    have hεtot0 : 0 ≤ 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) :=
      add_nonneg (mul_nonneg (by positivity) hτ0) (mul_nonneg (by positivity)
        (add_nonneg hεZ0 (by positivity)))
    have hnn : 0 ≤ Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
        Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
        (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
          (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) :=
      add_nonneg (add_nonneg hθ0 (Real.sqrt_nonneg _)) hεtot0
    refine ⟨⟨hD, fun x z => ?_, fun x z => ?_⟩, fun z => ?_⟩
    · have h := colRecsQB_good (Kf (s (i + 1))) (Q := Q) (prec := prec) (bB := bB) (bR := bR) hVs hD hτ0' hVe
        (hτle.trans hτ1) hLe (hZt i (by omega)) hεZ hprec hbB hbε hε1 hε' (hcol3 i (by omega)) x z
      exact ⟨h.1, h.2.trans (pow_le_pow_left₀ hnn (hcol i (by omega)) 2)⟩
    · have h := colRecsQB_good (Kf (s (i + 1))) (Q := Q) (prec := prec) (bB := bB) (bR := bR) hV' hD' hτ0' hVe'
        (hτle.trans hτ1) hLe (hZt i (by omega)) hεZ hprec hbB hbε hε1 hε' (hcol3 i (by omega)) x z
      exact ⟨h.1, h.2.trans (pow_le_pow_left₀ hnn (hcol i (by omega)) 2)⟩
    · have hred := (reduceStepB_spec_sel sel W dflt h256 hsdef hUr hUre (hτle.trans hτ1)
        (Kf (s (i + 1))) (Dτ + 5 * (i + 1)) z).2
      refine ih (by omega) _ (feedback_mem_unitaryGroup hVs (binPhase_mem_unitaryGroup (Kf (s (i + 1))) z) hD
        (by norm_num)) _ (hred.trans ?_)
      have h17 := pow_half_le_17 Dτ i
      rw [← hτ₀] at h17
      have e17 : τ₀ * (1 / 17 : ℝ) ^ i = 17 * τ := by rw [hτdef, pow_succ]; ring
      rw [e17]
      linarith


end Good

end Bin

end Refined

end LinearQuerySynthesis
