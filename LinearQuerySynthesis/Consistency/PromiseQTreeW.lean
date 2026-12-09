import LinearQuerySynthesis.Consistency.PromiseTol

/-! # Theorem A.1: the evaluator induction with the manuscript's 16-recurrence -/

/-!
## Theorem A.1 (channel statements) at the operator tolerance `tolW`, hence at the manuscript `τ`

* `Exec.qTree_good_tl`: `qTree_good` of `Exec/QEval.lean` (its own proof) with the level tolerance
  `τ₀ 17^{-i}` replaced by any `tl` with `16 tl(i+1) + 2^{-(Dτ+5(i+1))} ≤ tl i` under a cap: the
  feedback recurrence `e_j ≤ 16 e_{j-1} + τ_j` of the manuscript (Eq. `classicalerrorsum`).
* `qEval_goodTop_w`: the package's evaluator `Prm.qEval` (unchanged) is good for `U` whenever
  `‖U_q - U‖ ≤ Prm.tolW n p` (level tolerance `Prm.sT`, cap `Prm.capW`).
* `oracle_synthesis_bit_w`, `oracle_synthesis_bitX_w`, `oracle_synthesis_bit_cleanX_w`: the channel
  statements at `‖U_in - U‖ ≤ tolW`; corollaries `_tau` (manuscript: `‖U_in - U‖ ≤ τ`), `_coord_tau`
  (manuscript: `τ/(2N)` per real and imaginary coordinate), `_op_of_w` (the `tolIn` statements of
  `Consistency/InputPromiseCore.lean`) and `_of_w` (the package's entrywise statements).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option synthInstance.maxSize 8192
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {L : ℕ}

set_option maxHeartbeats 1000000 in
/-- **The dyadic evaluator meets the tolerances, any level tolerance** (`qTree_good` of
`Exec/QEval.lean` with its proof, the level tolerance `τ₀ 17^{-i}` replaced by any `tl i` with
`tl i ≤ τ₀` and `16 tl(i+1) + 2^{-(Dτ + 5(i+1))} ≤ tl i`, the rounding of the child of level
`i + 1`): for every unitary `U` of level `i` and every supplied `Uq` with `‖Uq - U‖ ≤ tl i`, the
output `qTree Uq` is good for `U`, provided the record budgets hold at the cap `τ₀`. -/
theorem qTree_good_tl {Q prec bB bR bZ K P Dτ : ℕ} [NeZero Q] {d₀ : ℕ} (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
    {J : ℕ} (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : Grid (2 ^ K) L,
      ‖cm (phaseQ (s := s (i + 1)) bZ K P z).get - gridPhase P z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
    {tl : ℕ → ℝ} {τ₀ η ν : ℝ} (hτ0 : 0 ≤ τ₀) (htc : ∀ i ≤ J, tl i ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 16)
    (hLτ : (L : ℝ) * τ₀ < 1)
    (htl : ∀ i < J, 16 * tl (i + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ tl i)
    (hcol : ∀ i < J, Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card ((Fin (L + 1) × Fin (dimR d₀ s i)) ⊕ Unit) / Q) +
      (2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR)) ≤ η / 8)
    (hcol3 : ∀ i < J, 2 * ((L : ℝ) + 1) ^ 2 * τ₀ + ((L : ℝ) + 1) ^ 2 *
        (εZ + (1 + s (i + 1) + dimR d₀ s i) * (1 / 2 : ℝ) ^ bR) ≤ 1 / 3)
    (hterm : Real.pi / 2 ^ bB + 2 * (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) +
      Real.sqrt (2 * Fintype.card (Fin d₀ ⊕ Unit) / Q) + τ₀ / 2 ≤ ν) :
    ∀ i ≤ J, ∀ U ∈ unitaryGroup (Fin (dimR d₀ s i)) ℂ,
      ∀ Uq : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) QC, ‖cm Uq - U‖ ≤ tl i →
        Good (M := 2 ^ K) (L := L) P Q (2 ^ bB) η ν d₀ s i U
          (qTree Q prec bB bR bZ K P Dτ d₀ hd0 s i Uq) := by
  intro i
  induction i with
  | zero =>
    intro _ U hU Uq hUe
    have hUe' : ‖cm Uq - U‖ ≤ τ₀ := hUe.trans (htc 0 (Nat.zero_le _))
    have : NeZero (dimR d₀ s 0) := ⟨by simp only [dimR]; omega⟩
    exact termRecsQ_good (L := L) hU hτ0 (hτ1.trans (by norm_num)) hUe' hprec hbB hbε hε1 hterm
  | succ i ih =>
    intro hi U hU Uq hUe
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    simp only [dimR] at h256 hsdef
    set τ := tl (i + 1) with hτdef
    have hτle : τ ≤ τ₀ := htc (i + 1) hi
    have hτ0' : 0 ≤ τ := (norm_nonneg _).trans hUe
    set e : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) ≃ Fin (dimR d₀ s i + s (i + 1)) :=
      finSumFinEquiv with he
    set W := Uq.submatrix e e with hW
    set dflt : Fin (dimR d₀ s i) ⊕ Fin (s (i + 1)) := Sum.inl ⟨0, dimR_pos s hd0 i⟩ with hdflt
    set π := execPerm W dflt with hπ
    have hUr : U.submatrix e e ∈ unitaryGroup _ ℂ := WCirc.submatrix_equiv_mem_unitaryGroup hU e
    have hUre : ‖cm W - U.submatrix e e‖ ≤ τ :=
      (norm_submatrix_le (cm Uq - U) e.injective e.injective).trans hUe
    have hD : ‖blkD (stageMat U π)‖ ≤ 1 / 2 :=
      execPerm_spec W dflt h256 hsdef (norm_le_one_of_mem_unitaryGroup hUr) hUre (hτle.trans hτ1)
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
    · have h := colRecsQ_good P (Q := Q) (prec := prec) (bB := bB) (bR := bR) hVs hD hτ0' hVe
        (hτle.trans hτ1) hLe (hZt i (by omega)) hεZ hprec hbB hbε hε1 hε' (hcol3 i (by omega)) x z
      exact ⟨h.1, h.2.trans (pow_le_pow_left₀ hnn (hcol i (by omega)) 2)⟩
    · have h := colRecsQ_good P (Q := Q) (prec := prec) (bB := bB) (bR := bR) hV' hD' hτ0' hVe'
        (hτle.trans hτ1) hLe (hZt i (by omega)) hεZ hprec hbB hbε hε1 hε' (hcol3 i (by omega)) x z
      exact ⟨h.1, h.2.trans (pow_le_pow_left₀ hnn (hcol i (by omega)) 2)⟩
    · have hred := (reduceStep_spec W dflt h256 hsdef hUr hUre (hτle.trans hτ1) K P
        (Dτ + 5 * (i + 1)) z).2
      refine ih (by omega) _ (feedback_mem_unitaryGroup hVs (gridPhase_mem_unitaryGroup P z) hD
        (by norm_num)) _ (hred.trans ?_)
      exact htl i (by omega)

end Exec

open Matrix Exec

/-- **The dyadic evaluator meets the tolerances, operator-norm promise**: for a unitary `U` on `n`
qubits and a supplied Gaussian-rational matrix `Uq` with `‖Uq - U‖ ≤ tolW` (which contains the
manuscript's `τ`), the output of the executable evaluator `qEval` is good for `U`. -/
theorem qEval_goodTop_w (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU' : ‖cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    Prm.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (Prm.qEval n p Uq) := by
  have h := Prm.ok n p
  have htop : cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (Prm.topEquiv n)
        (Prm.topEquiv n) := by
    ext i j; rfl
  have hnorm' : ‖cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      sT (Prm.aW n p) (Prm.τ₀ n p) (Prm.J n) := by
    rw [htop]
    exact (norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans hU'
  have hUt : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈ unitaryGroup _ ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  -- the budget facts
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ Prm.D n p := by positivity
  have hu1 : (1 / 2 : ℝ) ^ Prm.D n p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hπu : Real.pi * (1 / 2) ^ Prm.D n p ≤ 3.15 * (1 / 2) ^ Prm.D n p :=
    mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hu0
  have hθ : Real.pi / 2 ^ Prm.bB n p + 2 * ((Prm.bB n p - 1 : ℕ) : ℝ) *
      (Real.pi * (28 * (1 / 2 : ℝ) ^ Prm.prec n p)) ≤
      Real.pi / 8 * (1 / 2) ^ Prm.D n p + (1 / 2) ^ Prm.D n p / 1024 :=
    theta_budget (Prm.D n p)
  have hZ : ((Prm.L n p : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p *
      (30 * (1 / 2) ^ Prm.bZ n p))) ≤ (1 / 2) ^ Prm.D n p / 128 :=
    phase_budget (a := Prm.lam n p) (D := Prm.D n p) h.hL2
  have hL1 : (1 : ℝ) ≤ ((Prm.L n p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
    nlinarith
  have hεZ0 : (0 : ℝ) ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p * (30 * (1 / 2) ^ Prm.bZ n p)) := by
    positivity
  have hεZ1 := le_mul_of_one_le_left hεZ0 hL1
  have hsd : ∀ i < Prm.J n, Prm.s n (i + 1) + dimR (Prm.d₀ n) (Prm.s n) i ≤ 2 ^ n := fun i hi => by
    have := h.hDmax (i + 1) (by omega)
    simp only [dimR] at this
    omega
  have hcard : ∀ i < Prm.J n,
      Fintype.card ((Fin (Prm.L n p + 1) × Fin (dimR (Prm.d₀ n) (Prm.s n) i)) ⊕ Unit) ≤
        2 ^ Prm.K₁ n p := fun i hi => by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul_left (Prm.L n p + 1) (h.hDmax i (by omega))
    have h2 := h.hK
    have h3 : 1 ≤ (Prm.L n p + 1) * 2 ^ n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h4 : 2 * (Prm.L n p + 1) * 2 ^ n = 2 * ((Prm.L n p + 1) * 2 ^ n) := by ring
    omega
  have hcard0 : Fintype.card (Fin (Prm.d₀ n) ⊕ Unit) ≤ 2 ^ Prm.K₁ n p := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have h1 := h.hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h1
    have h2 := h.hK'
    have h3 := h.hL1
    omega
  have hτ0 := Prm.capW_nonneg n p
  have hLτ0 : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.capW n p := mul_nonneg (by positivity) hτ0
  have hδτ := Prm.capW_δτ n p
  have hδD := h.hδD
  have hτL := Prm.capW_budget n p
  have hτ₀0 := h.hτ₀
  have haW := Prm.aW_le n p
  have hcapW : Prm.capW n p = Prm.aW n p + Prm.τ₀ n p / 16 := rfl
  have hδη := h.hδη
  have hη1 := h.hη1
  have hδ := h.hδ
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := Prm.KM n p) (D := Prm.D n p)
  refine qTree_good_tl (L := Prm.L n p) (Q := Prm.Q n p) (prec := Prm.prec n p) (bB := Prm.bB n p)
    (bR := Prm.bR n p) (bZ := Prm.bZ n p) (K := Prm.KM n p) (P := Prm.P n p) (Dτ := Prm.Dτ n p)
    (εZ := (2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p * (30 * (1 / 2) ^ Prm.bZ n p)))
    (tl := sT (Prm.aW n p) (Prm.τ₀ n p)) (τ₀ := Prm.capW n p) (η := Prm.η n p) (ν := Prm.ν n p)
    h.hd0 h.hstep (by unfold Prm.prec; omega) (by unfold Prm.bB; omega)
    (angle_budget (Prm.D n p)).1 (angle_budget (Prm.D n p)).2 ?_ ?_ hτ0
    (fun i _ => Prm.sT_le_capW n p i) (Prm.capW_le n p) ?_ (fun i _ => Prm.sT_stepW n p i) ?_ ?_ ?_
    (Prm.J n) le_rfl _ hUt _ hnorm'
  · -- the phase tables
    intro i hi z
    refine (phaseQ_err hbZ9 hbZK (Prm.P n p) z).trans ?_
    have hs : (Prm.s n (i + 1) : ℝ) ≤ 2 ^ n := by
      have h1 := (h.hstep i hi).2
      have h2 := h.hDmax (i + 1) (by omega)
      have h3 := Nat.div_le_self (dimR (Prm.d₀ n) (Prm.s n) (i + 1)) 128
      have : Prm.s n (i + 1) ≤ 2 ^ n := by omega
      exact_mod_cast this
    exact mul_le_mul_of_nonneg_right hs (by positivity)
  · -- `εZ ≤ 1/2`
    linarith
  · -- `L τ₀ < 1`
    have hLL : (Prm.L n p : ℝ) ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
      nlinarith
    have := mul_le_mul_of_nonneg_right hLL hτ0
    have := Prm.capW_3 n p
    linarith
  · -- the column records
    intro i hi
    have hS := sqrt_budget (Q := Prm.Q n p) hδ (hcard i hi) h.hQ
    have hR : ((Prm.L n p : ℝ) + 1) ^ 2 * ((1 + (Prm.s n (i + 1) : ℝ) +
        (dimR (Prm.d₀ n) (Prm.s n) i : ℝ)) * (1 / 2 : ℝ) ^ Prm.bR n p) ≤
        (1 / 2) ^ Prm.D n p / 128 :=
      round_budget (a := Prm.lam n p) (D := Prm.D n p) h.hL2 (hsd i hi)
    nlinarith
  · -- the column records, the second budget
    intro i hi
    have hR : ((Prm.L n p : ℝ) + 1) ^ 2 * ((1 + (Prm.s n (i + 1) : ℝ) +
        (dimR (Prm.d₀ n) (Prm.s n) i : ℝ)) * (1 / 2 : ℝ) ^ Prm.bR n p) ≤
        (1 / 2) ^ Prm.D n p / 128 :=
      round_budget (a := Prm.lam n p) (D := Prm.D n p) h.hL2 (hsd i hi)
    nlinarith
  · -- the terminal records
    have hS := sqrt_budget (Q := Prm.Q n p) hδ hcard0 h.hQ
    show _ ≤ Prm.δ n p + Prm.τ₀ n p / 2
    rw [hcapW]
    linarith

/-- **`oracle_synthesis_bit` with the operator-norm promise `tolW`**: the same circuit data and the same
conclusion (diamond-norm error `2^{-p}`, workspace discarded) for every unitary `U` and every
dyadic input with `‖U_in - U‖ ≤ tolW` (`tolW ≥ τ`). -/
theorem oracle_synthesis_bit_w_exact_queries (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 1 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 1 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries = 26 * Prm.J n + 106 ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.width n p + 1 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hle : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 4 := by
    rw [pow_succ]
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    nlinarith
  have hJ' := (hchain.mono (h.hacc.trans hle) le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 1 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBit_of_levelSpecG hJ' hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.width n p + 1 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) := by
    have e := h.hwidth
    show Prm.K₁ n p + Prm.K₂ n p + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 1 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf := hC U (Prm.qEval n p (Prm.inQC n p Uin))
    (qEval_goodTop_w n p U (Prm.inQC n p Uin) hU')
  have e : 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p := by ring
  rw [e] at hf
  exact hf

/-- Specialization retaining the public query upper bound. -/
theorem oracle_synthesis_bit_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.width n p + 1 - n)))
      (eR : ((Fin (Prm.width n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.width n p + 1 - n)))
      (C : OCirc (Fin (Prm.width n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.width n p + 1 ≤ 464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBit n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hu, _, h⟩ := oracle_synthesis_bit_w_exact_queries n p
  exact ⟨w₀, eR, C, hu, h⟩

/-- **`oracle_synthesis_bitX` with the operator-norm promise `tolW`**: at most `4680 n + 106` queries to
`Prm.oracleBitX n p Uin` and diamond-norm error `2^{-p}` (workspace discarded) for every unitary
`U` and every dyadic input with `‖U_in - U‖ ≤ tolW` (`tolW ≥ τ`). -/
theorem oracle_synthesis_bitX_w_exact_queries (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries = 26 * Prm.J n + 106 ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, heq, hCq, hW, hC⟩ := oracle_synthesis_bit_w_exact_queries n p
  have hι := Prm.addrXP_injective n p
  have hX := Prm.widthX_eq n p
  have hn : n ≤ Prm.width n p + 1 := by
    have e := Fintype.card_congr eR
    simp only [Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit, Fintype.card_fin,
      mul_one] at e
    by_contra h
    push Not at h
    have h0 : Prm.width n p + 1 - n = 0 := by omega
    rw [h0, pow_zero, mul_one, ← pow_succ] at e
    have h2 : 2 ^ (Prm.width n p + 1) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) h
    omega
  have hcard : Fintype.card (((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit) =
      2 ^ n * Fintype.card (Fin (2 ^ (Prm.widthX n p + 1 - n))) := by
    simp only [Fintype.card_prod, card_word, ZMod.card, Fintype.card_unit, Fintype.card_fin,
      mul_one]
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  have hWk : Fintype.card (Fin (2 ^ (Prm.width n p + 1 - n))) ≤
      Fintype.card (Fin (2 ^ (Prm.widthX n p + 1 - n))) := by
    simp only [Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨eR', w₀', hT⟩ := transport_channel hι C eR w₀ hcard hWk
  refine ⟨w₀', eR', C.transport (Prm.addrXP n p), transport_isUnitary hι hCU,
    by rw [transport_queries]; exact heq, by rw [transport_queries]; exact hCq, by omega, fun U Uin hU => hT _ _ _ ?_⟩
  have hf : (Prm.oracleBitX n p Uin ∘ Prm.addrXP n p) = Prm.oracleBit n p Uin :=
    funext fun a => (Prm.oracleBit_eq_oracleBitX n p Uin a).symm
  rw [hf]
  exact hC U Uin hU

/-- Specialization retaining the public query upper bound. -/
theorem oracle_synthesis_bitX_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hu, _, h⟩ := oracle_synthesis_bitX_w_exact_queries n p
  exact ⟨w₀, eR, C, hu, h⟩

/-- **`oracle_synthesis_bit_cleanX` with the operator-norm promise `tolW`**: clean workspace, operator
error and joint diamond-norm error `2^{-p}` for every unitary `U` and every dyadic input with
`‖U_in - U‖ ≤ tolW` (`tolW ≥ τ`). -/
theorem oracle_synthesis_bit_cleanX_w_exact_queries (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries = 3 * (26 * Prm.J n + 106) ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  have h := Prm.ok n p
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hchain := levelSpecG_chain (J := Prm.J n) (L := Prm.L n p) (K₁ := Prm.K₁ n p)
    (K₂ := Prm.K₂ n p) (d₀ := Prm.d₀ n) (s := Prm.s n) h.hd0 h.hd0' (Nmax := 2 ^ n) h.hDmax
    (P := Prm.P n p) (M := Prm.M n p) (Q := Prm.Q n p) (B := Prm.B n p) (KM := Prm.KM n p) h.hP
    h.hNP h.hLP h.hM h.hL1 h.hLM h.hη hν h.hK h.hK' h.hrec h.hMK h.hδ
    (by have := h.hδτ; have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p :=
      mul_nonneg (by positivity) h.hτ₀; linarith) h.hQ h.hBB (Prm.J n) le_rfl
  have hJ' := (hchain.mono h.hacc le_rfl).reindex (Prm.topEquiv n).symm
  have hnK : n ≤ Prm.K₁ n p := by
    have h1 : 2 ^ n ≤ 2 ^ Prm.K₁ n p := le_trans (Nat.le_add_right _ _) h.hK'
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1
  have hm : n ≤ Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) +
      addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 := by
    omega
  obtain ⟨w₀, eR, C, hCU, hCq, hcR, hC⟩ := topBitCleanX_of_levelSpecG hJ'
    (ext := gWord (Prm.K₁ n p) (Prm.K₂ n p) (Prm.Q n p) (Prm.B n p) (Prm.Kh n p) (Prm.bF n p))
    (fun w m => dot_gWord_maskX w m) hm
  have hW : addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) ≤
      Nat.clog 2 (8 * (Prm.J n + 1) + 1) + n + Prm.w n p := by
    have e1 := addrW_le (J := Prm.J n) (m := n) hcR
    rw [Nat.mul_comm (Prm.J n + 1) 8] at e1
    exact e1
  have hwidth : Prm.widthX n p + 3 ≤
      464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p := by
    have e := h.hwidth
    show Prm.K₁ n p + (Prm.K₂ n p + Prm.Kx n p) + addrW (Prm.J n) (2 ^ n) (Prm.cRTop n p) + 3 ≤ _
    omega
  refine ⟨w₀, eR, C, hCU, hCq, hCq.le.trans (by have := h.hJ; omega), hwidth, fun U Uin hU' => ?_⟩
  have hf : ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀)) -
      basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) :=
    hC U (Prm.qEval n p (Prm.inQC n p Uin)) (qEval_goodTop_w n p U (Prm.inQC n p Uin) hU')
  have hp0 : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
  have hα : (1 / 2 : ℝ) ^ (p + 1) / 8 ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [pow_succ]; nlinarith
  have hs2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hinj : Function.Injective fun u : Fin (2 ^ n) => (u, w₀) := fun u u' h => by
    simpa using h
  refine ⟨hf.trans ?_, ?_⟩
  · calc 2 * Real.sqrt 2 * ((1 / 2 : ℝ) ^ (p + 1) / 8) = Real.sqrt 2 / 8 * (1 / 2) ^ p := by
          rw [pow_succ]; ring
      _ ≤ 1 * (1 / 2) ^ p := by gcongr; linarith
      _ = (1 / 2) ^ p := one_mul _
  · have hV1 : ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
        basisEmb (fun u => (u, w₀))‖ ≤ 1 :=
      norm_le_one_of_isometry (isometry_mul_basisEmb (WCirc.submatrix_equiv_mem_unitaryGroup
        (OCirc.eval_mem_unitaryGroup _ hCU) eR.symm) hinj)
    have hV2 : ‖basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ 1 :=
      norm_mul_le_of_norm_le_one (norm_le_one_of_isometry (basisEmb_isometry hinj))
        (norm_le_one_of_mem_unitaryGroup U.2)
    exact global_cleaning_channel hV1 hV2 hp0 hf hα

/-- Specialization retaining the public query upper bound. -/
theorem oracle_synthesis_bit_cleanX_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolW n p →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hu, _, h⟩ := oracle_synthesis_bit_cleanX_w_exact_queries n p
  exact ⟨w₀, eR, C, hu, h⟩


/-- `oracle_synthesis_bitX` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_bitX_w`. -/
theorem oracle_synthesis_bitX_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tauMs n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `oracle_synthesis_bitX` with the manuscript's promise: errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_bitX_w`. -/
theorem oracle_synthesis_bitX_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `oracle_synthesis_bitX` (promise `tolIn`), as a corollary: from `oracle_synthesis_bitX_w`. -/
theorem oracle_synthesis_bitX_op_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin ((hU.trans (Prm.tolIn_le_tolW n p)))⟩

/-- `oracle_synthesis_bitX` (the package's promise `2^{-800(n+p+1)}` entrywise), as a corollary: from `oracle_synthesis_bitX_w`. -/
theorem oracle_synthesis_bitX_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × Unit ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 1 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) Unit),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Prm.widthX n p + 1 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1)))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bitX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

/-- `oracle_synthesis_bit_cleanX` with the manuscript's promise `‖U_in - U‖ ≤ τ`, `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`): from `oracle_synthesis_bit_cleanX_w`. -/
theorem oracle_synthesis_bit_cleanX_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tauMs n p) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_tauMs n p hU)⟩

/-- `oracle_synthesis_bit_cleanX` with the manuscript's promise: errors at most `τ/(2N)` in each real and imaginary coordinate: from `oracle_synthesis_bit_cleanX_w`. -/
theorem oracle_synthesis_bit_cleanX_coord_tau (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j,
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).re| ≤
            Prm.tauMs n p / (2 * 2 ^ n) ∧
          |((Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j).im| ≤
            Prm.tauMs n p / (2 * 2 ^ n))) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_coord n p _ Uin hU)⟩

/-- `oracle_synthesis_bit_cleanX` (promise `tolIn`), as a corollary: from `oracle_synthesis_bit_cleanX_w`. -/
theorem oracle_synthesis_bit_cleanX_op_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          Prm.tolIn n p) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin ((hU.trans (Prm.tolIn_le_tolW n p)))⟩

/-- `oracle_synthesis_bit_cleanX` (the package's promise `2^{-800(n+p+1)}` entrywise), as a corollary: from `oracle_synthesis_bit_cleanX_w`. -/
theorem oracle_synthesis_bit_cleanX_of_w (n p : ℕ) :
    ∃ (w₀ : Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (eR : ((Fin (Prm.widthX n p) → ZMod 2) × ZMod 2) × (Bool × Bool) ≃
        Fin (2 ^ n) × Fin (2 ^ (Prm.widthX n p + 3 - n)))
      (C : OCirc (Fin (Prm.widthX n p) → ZMod 2) (Bool × Bool)),
      C.IsUnitary ∧ C.queries ≤ 3 * (4680 * n + 106) ∧
      Prm.widthX n p + 3 ≤
        464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1))) + Prm.Kx n p ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        ((∀ i j, ‖(Uin i j).toC - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1)))) →
        ‖(C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb (fun u => (u, w₀)) -
            basisEmb (fun u => (u, w₀)) * (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
          (1 / 2 : ℝ) ^ p ∧
        Channels.DiamondNormLE
          (Channels.conjMap ((C.eval (Prm.oracleBitX n p Uin)).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀)) -
            Channels.conjMap (basisEmb (fun u => (u, w₀)) *
              (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)))
          ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨w₀, eR, C, hCU, hCq, hW, hC⟩ := oracle_synthesis_bit_cleanX_w n p
  exact ⟨w₀, eR, C, hCU, hCq, hW, fun U Uin hU =>
    hC U Uin (Prm.tolW_of_entry n p _ Uin hU)⟩

end LinearQuerySynthesis
