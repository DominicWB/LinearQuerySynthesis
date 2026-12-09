import LinearQuerySynthesis.Consistency.PromiseTol
import LinearQuerySynthesis.Refined.BinMain
import LinearQuerySynthesis.Refined.ChainWord
import LinearQuerySynthesis.Refined.AddrChain
import LinearQuerySynthesis.Refined.AddrVal

/-! # Theorem A.2: the leaves of the promise re-threading (evaluator, history circuit, address chain) -/

/-!
## the leaves of Theorem A.2 at the level tolerance `sT aW τ₀`

* `Bin.qTreeB_good_tl`, `ChainC.chain_parts_tl`, `ChainC.chain_circuit_pos_tl`, `AddrS.hist_inv_tl`:
  any level tolerance `tl` with `tl ≤ τ₀` and `16 tl(l+1) + 2^{-(Dτ+5(l+1))} ≤ tl l` (the
  manuscript's recurrence, Eq. `classicalerrorsum`); `AddrS.InvT` is `AddrS.Inv` at `tl`.
* `Bin.PrmB.qEval_goodTop_w`, `Bin.PrmB.history_circuit_w`, `AddrP.chain_at_w`: at
  `‖U_in - U‖ ≤ Prm.tolW n p` (operator norm), with the level tolerance `sT aW τ₀`.
* `AddrP.AdmW`: admissibility at `tolW`; `AddrP.Adm.admW`: the package's `Adm` implies it.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace Bin

open Matrix Exec

section Good

variable {L nR : ℕ} {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]

set_option maxHeartbeats 1000000 in
/-- **The dyadic evaluator meets the tolerances**: along a schedule with `d_{i+1} ≥ 256` and
`s_{i+1} = ⌊d_{i+1}/128⌋`, for every unitary `U` of level `i` and every supplied `Uq` with
`‖Uq - U‖ ≤ tl i`, the output `qTree Uq` is good for `U`, provided the record budgets hold at the
cap `τ₀`. `qTreeB_good` with its own proof, the level tolerance `τ₀ 17^{-i}` replaced by any `tl` with
`tl i ≤ τ₀` and `16 tl(i+1) + 2^{-(Dτ+5(i+1))} ≤ tl i` (the rounding of the child of level `i+1`). -/
theorem qTreeB_good_tl (sel : RowSelector) (Kf : (s : ℕ) → Code 𝔽 s nR) {Q prec bB bR bZ Dτ : ℕ} [NeZero Q] {d₀ : ℕ} (hd0 : 1 ≤ d₀) {s : ℕ → ℕ}
    {J : ℕ} (hstep : ∀ i < J, 256 ≤ dimR d₀ s (i + 1) ∧ s (i + 1) = dimR d₀ s (i + 1) / 128)
    (hprec : 7 ≤ prec) (hbB : 1 ≤ bB)
    (hbε : (bB - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec)) ≤ Real.pi / 8)
    (hε1 : 28 * (1 / 2 : ℝ) ^ prec ≤ 1 / 2) {εZ : ℝ}
    (hZt : ∀ i < J, ∀ z : BGrid L nR,
      ‖cm (phaseQB bZ (Kf (s (i + 1))) z).get -
        Refined.binPhase (Kf (s (i + 1))).coord (Kf (s (i + 1))).α z‖ ≤ εZ) (hεZ : εZ ≤ 1 / 2)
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
        Good (L := L) (nR := nR) Q (2 ^ bB) η ν Kf d₀ s i U
          (qTreeB sel Q prec bB bR bZ Dτ Kf d₀ hd0 s i Uq) := by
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
      exact htl i (by omega)

end Good

set_option maxHeartbeats 1000000 in
/-- **The mathematical evaluator specification `PrmB.qEval` of the refined construction meets the tolerances**: for a unitary
`U` on `n` qubits and a supplied Gaussian-rational matrix `Uq` with `‖Uq - U‖ ≤ tolW` (which
contains the manuscript's `τ`), the output of `PrmB.qEval` is good for `U`: at every stage, for
the exact matrix along the permutations chosen by the one-pass selector, and at every point of the
binary grid along every history. -/
theorem PrmB.qEval_goodTop_w (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU' : ‖cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) :
    PrmB.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (PrmB.qEval n p Uq) := by
  have h := Prm.ok n p
  -- the input at the top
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
  have hZ : ((Prm.L n p : ℝ) + 1) ^ 2 * ((2 : ℝ) ^ n * ((4 : ℝ) ^ estar (Prm.L n p) *
      (30 * (1 / 2) ^ PrmB.bZ n p))) ≤ (1 / 2) ^ Prm.D n p / 128 :=
    phase_budget (a := Prm.lam n p) (D := Prm.D n p) (K := estar (Prm.L n p)) h.hL2
  have hL1 : (1 : ℝ) ≤ ((Prm.L n p : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ Prm.L n p := Nat.cast_nonneg _
    nlinarith
  have hεZ0 : (0 : ℝ) ≤ (2 : ℝ) ^ n * ((4 : ℝ) ^ estar (Prm.L n p) *
      (30 * (1 / 2) ^ PrmB.bZ n p)) := by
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
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := estar (Prm.L n p))
    (D := Prm.D n p)
  refine qTreeB_good_tl (L := Prm.L n p) (nR := fieldDeg n) RowSelector.onePass (PrmB.Kf n)
    (Q := Prm.Q n p) (prec := Prm.prec n p) (bB := Prm.bB n p) (bR := Prm.bR n p)
    (bZ := PrmB.bZ n p) (Dτ := Prm.Dτ n p)
    (εZ := (2 : ℝ) ^ n * ((4 : ℝ) ^ estar (Prm.L n p) * (30 * (1 / 2) ^ PrmB.bZ n p)))
    (tl := sT (Prm.aW n p) (Prm.τ₀ n p)) (τ₀ := Prm.capW n p) (η := Prm.η n p) (ν := Prm.ν n p)
    h.hd0 h.hstep (by unfold Prm.prec; omega) (by unfold Prm.bB; omega)
    (angle_budget (Prm.D n p)).1 (angle_budget (Prm.D n p)).2 ?_ ?_ hτ0
    (fun i _ => Prm.sT_le_capW n p i) (Prm.capW_le n p) ?_ (fun i _ => Prm.sT_stepW n p i) ?_ ?_ ?_
    (Prm.J n) le_rfl _ hUt _ hnorm'
  · -- the phase tables
    intro i hi z
    refine (phaseQB_err hbZ9 hbZK (PrmB.Kf n (Prm.s n (i + 1))) z).trans ?_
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

end Bin

namespace ChainC

open SLC XC Exec CholE Matrix

section Chain

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
variable {L m d₀ W Dτ : ℕ} {s : ℕ → ℕ} {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

/-- **The chain of levels as a program, any level tolerance** (`chain_parts` with its own proof,
the level tolerance `τ₀ 17^{-i}` replaced by any `tl` with `tl ≤ τ₀` and
`16 tl(l+1) + 2^{-(Dτ+5(l+1))} ≤ tl l`). -/
theorem chain_parts_tl {τ₀ : ℝ} {tl : ℕ → ℝ} (htc : ∀ l, tl l ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 16)
    (htl : ∀ l, 16 * tl (l + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (l + 1)) ≤ tl l)
    (zs : ℕ → BGrid L m) : ∀ (i : ℕ),
    (∀ l < i, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128) →
    (∀ l < i, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1))) →
    (∀ l < i, LvW L m d₀ W Dτ s eS l) →
    ∀ (U : Mat d₀ s i), (∀ x y, DenC (2 ^ eS i) (U x y)) →
    ∀ (Uc : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ),
    Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s i)) ℂ → ‖cm U - Uc‖ ≤ tl i →
    XLetsOK (chP L m d₀ W Dτ s Kf eS i) (inCh L m d₀ s i) ∧
      XIsFix (chP L m d₀ W Dτ s Kf eS i) (chV L m d₀ W Dτ s Kf eS i U zs) (inCh L m d₀ s i) ∧
      (∀ y ∈ chP L m d₀ W Dτ s Kf eS i, y.AllIn W (chV L m d₀ W Dτ s Kf eS i U zs) ∧
        y.Pre (chV L m d₀ W Dτ s Kf eS i U zs)) ∧
      (∀ u < inCh L m d₀ s i, chIn L m d₀ s eS i U zs u = chV L m d₀ W Dτ s Kf eS i U zs u) ∧
      (∀ u < i * (1 + L * m), InRange W (zIn L m zs u)) ∧
      (0 < i → ∀ u < inCh L m d₀ s i, InRange W (chV L m d₀ W Dτ s Kf eS i U zs u)) ∧
      ChOut L m d₀ W Dτ s Kf eS (chV L m d₀ W Dτ s Kf eS i U zs) zs i 0 U := by
  have hnZ : 0 < 1 + L * m := by omega
  intro i
  induction i with
  | zero =>
    intro _ _ _ U _ Uc _ _
    refine ⟨fun j hj => absurd hj (by simp [chP]), fun j hj => absurd hj (by simp [chP]),
      fun y hy => absurd hy (by simp [chP]), fun u _ => rfl, fun u hu => by simp at hu,
      fun h => absurd h (lt_irrefl 0), fun q _ => ?_⟩
    show chIn L m d₀ s eS 0 U zs (0 + q) = _
    rw [chIn, ite_eq_right (by simp), zero_mul, Nat.sub_zero, zero_add]
  | succ i ih =>
    intro hstep heS hW U hden Uc hUc hUe
    -- the parameters of level `i + 1`
    set k := dimR d₀ s i with hk
    set s' := s (i + 1) with hs'
    set t := Dτ + 5 * (i + 1) with ht
    have hdim : dimR d₀ s (i + 1) = k + s' := rfl
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    rw [hdim] at h256 hsdef
    obtain ⟨hWM, hB, hTW⟩ := hW i (by omega)
    set e' : Fin k ⊕ Fin s' ≃ Fin (k + s') := finSumFinEquiv with he'
    set V' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC := U.submatrix e' e' with hV'
    set Uc' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') ℂ := Uc.submatrix e' e' with hUc'
    have hden' : ∀ x y, DenC (2 ^ eS (i + 1)) (V' x y) := fun x y => hden _ _
    have hUc'u : Uc' ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s') ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
    set τ := tl (i + 1) with hτdef
    have hτle : τ ≤ τ₀ := htc (i + 1)
    have hUe' : ‖cm V' - Uc'‖ ≤ τ := by
      have e1 : cm V' - Uc' = (cm U - Uc).submatrix e' e' := by ext x y; rfl
      rw [e1]
      exact (norm_submatrix_le (cm U - Uc) e'.injective e'.injective).trans hUe
    -- the level
    obtain ⟨lok, lfix, lall, lin, lout⟩ := LevelC.level_parts V' hden' h256 hsdef hUc'u hUe'
      (hτle.trans hτ1) (Kf s') t (zs (i + 1)) hWM hB hTW
    -- the child and its tolerance
    set U' := stepM L m d₀ Dτ s Kf i U (zs (i + 1)) with hU'
    have hden2 : ∀ x y, DenC (2 ^ eS i) (U' x y) := fun x y => by
      rw [heS i (by omega)]; exact den_stepM i U (zs (i + 1)) x y
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        rw [h0, zero_add] at hsdef h256
        rw [← hs'] at hsdef
        omega
      · exact h0
    have hred := Bin.reduceStepB_spec_sel (L := L) RowSelector.onePass V' (Sum.inl ⟨0, hk1⟩)
      h256 hsdef hUc'u hUe' (hτle.trans hτ1) (Kf s') t (zs (i + 1))
    set π := onePassPerm V' with hπ
    set Uc2 := feedback (permMat π⁻¹ * Uc')
      (Refined.binPhase (Kf s').coord (Kf s').α (zs (i + 1))) with hUc2
    have hUc2u : Uc2 ∈ Matrix.unitaryGroup (Fin k) ℂ :=
      feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUc'u)
        (Bin.binPhase_mem_unitaryGroup (Kf s') (zs (i + 1))) hred.1 (by norm_num)
    have hUe2 : ‖cm U' - Uc2‖ ≤ tl i := by
      have h2 : ‖cm U' - Uc2‖ ≤ 16 * τ + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) := hred.2
      exact h2.trans (htl i)
    obtain ⟨bok, bfix, ball, bin, bz, -, bout⟩ :=
      ih (fun l hl => hstep l (by omega)) (fun l hl => heS l (by omega))
        (fun l hl => hW l (by omega)) U' hden2 Uc2 hUc2u hUe2
    -- the composition
    have hnW : StageC.nW k s' = 2 * ((k + s') * (k + s')) := rfl
    have hinS : inCh L m d₀ s (i + 1) = (1 + L * m) + StageC.nW k s' + i * (1 + L * m) := by
      unfold inCh; rw [hdim, hnW, Nat.succ_mul]; ring
    have hinB : inCh L m d₀ s i = i * (1 + L * m) + 2 * (k * k) := rfl
    set A := (PL L m d₀ W Dτ s Kf eS i).map (XE.shift (i * (1 + L * m))) with hA
    have hAl : A.length = (PL L m d₀ W Dτ s Kf eS i).length := by rw [hA, List.length_map]
    have hPL : PL L m d₀ W Dτ s Kf eS i = LevelC.lvP k s' L m t (eS (i + 1)) W (Kf s') := rfl
    set FA := FAv L m d₀ W Dτ s Kf eS i U zs with hFA
    set FB := chV L m d₀ W Dτ s Kf eS i U' zs with hFB
    have hFAlv : ∀ u, FA (u + i * (1 + L * m)) = LevelC.lvVal k s' L m t (eS (i + 1)) W (Kf s') V'
        (zs (i + 1)) u := fun u => by
      rw [hFA, FAv, ite_eq_right (by omega), Nat.add_sub_cancel]
    have hAok : XLetsOK A (inCh L m d₀ s (i + 1)) := by
      have := xLetsOK_map_shift (b := i * (1 + L * m)) lok
      rw [hinS]; rwa [← hPL] at this
    have hpos : ∀ q < 2 * (k * k), (1 + L * m) + StageC.nW k s' ≤ chPos L m d₀ s i q ∧
        chPos L m d₀ s i q < (1 + L * m) + StageC.nW k s' + (PL L m d₀ W Dτ s Kf eS i).length := by
      intro q hq
      refine ⟨?_, ?_⟩
      · show (1 + L * m) + StageC.nW k s' ≤ LevelC.oB k s' (1 + L * m) +
          (StageC.oA k s' (1 + L * m) (estar L) + (ChildC.oF k s' + q))
        unfold LevelC.oB; rw [hnW]
        have := LevelC.nW_le_oO (k := k) (s := s'); rw [hnW] at this; omega
      · rw [hPL]; exact LevelC.child_lt_lvP k s' L m t (eS (i + 1)) W (Kf s') hq
    have had : ∀ p < inCh L m d₀ s i,
        adCh L m d₀ s i p < inCh L m d₀ s (i + 1) + A.length := by
      intro p hp
      rw [hAl, hinS]
      unfold adCh
      by_cases h : p < i * (1 + L * m)
      · rw [ite_eq_left h]; omega
      · rw [ite_eq_right h]
        have := (hpos (p - i * (1 + L * m)) (by rw [hinB] at hp; omega)).2
        omega
    have hFAin : ∀ u < inCh L m d₀ s (i + 1),
        chIn L m d₀ s eS (i + 1) U zs u = FA u := by
      intro u hu
      rw [hinS] at hu
      rw [hFA, FAv, chIn]
      by_cases h1 : u < i * (1 + L * m)
      · rw [ite_eq_left h1, ite_eq_left (by rw [Nat.succ_mul]; omega)]
      · rw [ite_eq_right h1]
        obtain ⟨v, rfl⟩ : ∃ v, u = i * (1 + L * m) + v := ⟨u - i * (1 + L * m), by omega⟩
        rw [Nat.add_sub_cancel_left, ← (lin v (by omega)).1]
        unfold LevelC.lvInW LevelC.lvIn
        by_cases h2 : v < (1 + L * m)
        · rw [ite_eq_left (by rw [Nat.succ_mul]; omega), ite_eq_left h2, zIn_eq h2]
        · rw [ite_eq_right (by rw [Nat.succ_mul]; omega), ite_eq_right h2,
            show i * (1 + L * m) + v - (i + 1) * (1 + L * m) = v - (1 + L * m) by
              rw [Nat.succ_mul]; omega]
          exact (selIn_matIn (k := k) (s := s') (e := eS (i + 1)) U (v - (1 + L * m))).symm
    have hl : ∀ p < inCh L m d₀ s i, FB p = FA (adCh L m d₀ s i p) := by
      intro p hp
      rw [← bin p hp, chIn]
      unfold adCh
      by_cases h : p < i * (1 + L * m)
      · rw [ite_eq_left h, ite_eq_left h, hFA, FAv, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, Nat.add_comm (i * (1 + L * m)), hFAlv]
        have hq : p - i * (1 + L * m) < 2 * (k * k) := by rw [hinB] at hp; omega
        rw [heS i (by omega)]
        have hre : ∀ x c : Fin k, LevelC.lvVal k s' L m t (eS (i + 1)) W (Kf s') V' (zs (i + 1))
            (LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) + ChildC.oF k s') +
              (↑x * k + ↑c)) = numQ (stepBits k s' t) (U' x c).re := fun x c => by
          rw [show LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) +
              ChildC.oF k s') + (↑x * k + ↑c) = LevelC.oB k s' (1 + L * m) +
              (StageC.oA k s' (1 + L * m) (estar L) + ChildC.fRI k s' x c) by
                unfold ChildC.fRI; omega]
          exact (lout x c).1
        have him : ∀ x c : Fin k, LevelC.lvVal k s' L m t (eS (i + 1)) W (Kf s') V' (zs (i + 1))
            (LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) + ChildC.oF k s') +
              (k * k + (↑x * k + ↑c))) = numQ (stepBits k s' t) (U' x c).im := fun x c => by
          rw [show LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) +
              ChildC.oF k s') + (k * k + (↑x * k + ↑c)) = LevelC.oB k s' (1 + L * m) +
              (StageC.oA k s' (1 + L * m) (estar L) + ChildC.fII k s' x c) by
                unfold ChildC.fII; omega]
          exact (lout x c).2
        have hcw := child_word hre him hq
        have hpos' : chPos L m d₀ s i (p - i * (1 + L * m)) = LevelC.oB k s' (1 + L * m) +
            (StageC.oA k s' (1 + L * m) (estar L) + ChildC.oF k s') + (p - i * (1 + L * m)) := by
          show LevelC.oB k s' (1 + L * m) + (StageC.oA k s' (1 + L * m) (estar L) +
            (ChildC.oF k s' + (p - i * (1 + L * m)))) = _
          omega
        rw [hpos', hcw]
    have hAfix : XIsFix A FA (inCh L m d₀ s (i + 1)) := by
      have h1 : XIsFix (PL L m d₀ W Dτ s Kf eS i) (fun u => FA (u + i * (1 + L * m)))
          ((1 + L * m) + StageC.nW k s') := by
        rw [hPL]
        exact xIsFix_congr lok (fun u _ => (hFAlv u).symm) lfix
      have := xIsFix_map_shift h1
      rwa [← hinS] at this
    have hAall : ∀ y ∈ A, y.AllIn W FA ∧ y.Pre FA := by
      rw [hA, hPL]
      exact StageC.allIn_pre_shift lok (fun u _ => (hFAlv u).symm) lall
    have hr : ∀ p < inCh L m d₀ s i, InRange W (FA (adCh L m d₀ s i p)) := by
      intro p hp
      unfold adCh
      by_cases h : p < i * (1 + L * m)
      · rw [ite_eq_left h, hFA, FAv, ite_eq_left h]; exact bz p h
      · rw [ite_eq_right h, Nat.add_comm (i * (1 + L * m)), hFAlv]
        have hq : p - i * (1 + L * m) < 2 * (k * k) := by rw [hinB] at hp; omega
        obtain ⟨h1, h2⟩ := hpos _ hq
        rw [hPL] at h2
        exact fix_inRange lfix (fun y hy => (lall y hy).1) h1 h2
    have hseqfix := seq_fix hAok bok hAfix bfix had hl
    have hseqall := seq_allIn hAok bok hAall ball had hr
    have hchV : chV L m d₀ W Dτ s Kf eS (i + 1) U zs =
        seqV (inCh L m d₀ s (i + 1) + A.length) FA FB := by
      rw [hAl]; rfl
    have hchP : chP L m d₀ W Dτ s Kf eS (i + 1) =
        seqProg (inCh L m d₀ s (i + 1)) (inCh L m d₀ s i) A (adCh L m d₀ s i)
          (chP L m d₀ W Dτ s Kf eS i) := rfl
    have hagree : ∀ u < inCh L m d₀ s (i + 1),
        chIn L m d₀ s eS (i + 1) U zs u = chV L m d₀ W Dτ s Kf eS (i + 1) U zs u := by
      intro u hu
      rw [hFAin u hu, hchV, seqV, ite_eq_left (by omega)]
    refine ⟨?_, ?_, ?_, hagree, ?_, ?_, ?_⟩
    · rw [hchP]; exact seq_ok hAok had bok
    · rw [hchP, hchV]; exact hseqfix
    · rw [hchP, hchV]; exact hseqall
    · intro u hu
      by_cases h1 : u < i * (1 + L * m)
      · exact bz u h1
      · obtain ⟨v, rfl⟩ : ∃ v, u = i * (1 + L * m) + v := ⟨u - i * (1 + L * m), by omega⟩
        have hv : v < (1 + L * m) := by rw [Nat.succ_mul] at hu; omega
        rw [zIn_eq hv]
        have := lin v (by omega)
        unfold LevelC.lvInW LevelC.lvIn at this
        rw [ite_eq_left hv] at this
        rw [this.1]; exact this.2
    · intro _ u hu
      rw [← hagree u hu, hFAin u hu]
      rw [hinS] at hu
      by_cases h1 : u < i * (1 + L * m)
      · rw [hFA, FAv, ite_eq_left h1]; exact bz u h1
      · obtain ⟨v, rfl⟩ : ∃ v, u = i * (1 + L * m) + v := ⟨u - i * (1 + L * m), by omega⟩
        rw [Nat.add_comm, hFAlv]
        exact (lin v (by omega)).2
    · refine ⟨fun q hq => ?_, ?_⟩
      · rw [zero_add, ← hagree _ (by unfold inCh; omega), chIn, ite_eq_right (by omega),
          Nat.add_sub_cancel_left]
      · have := chOut_shift (G := chV L m d₀ W Dτ s Kf eS (i + 1) U zs)
          (o := inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length)
          (fun u => by rw [hchV, seqV, ite_eq_right (by omega), hAl, Nat.add_sub_cancel_left])
          i 0 U' bout
        have e0 : inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length + 0 =
            0 + (inCh L m d₀ s (i + 1) + (PL L m d₀ W Dτ s Kf eS i).length) := by omega
        rw [e0] at this
        exact this

/-- `chain_circuit_pos` (its own proof) with any level tolerance `tl` (`chain_parts_tl`). -/
theorem chain_circuit_pos_tl {τ₀ : ℝ} {tl : ℕ → ℝ} (htc : ∀ l, tl l ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 16)
    (htl : ∀ l, 16 * tl (l + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (l + 1)) ≤ tl l)
    (zs : ℕ → BGrid L m) (i : ℕ) (hi : 0 < i)
    (hstep : ∀ l < i, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128)
    (heS : ∀ l < i, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1)))
    (hW : ∀ l < i, LvW L m d₀ W Dτ s eS l) (U : Mat d₀ s i)
    (hden : ∀ x y, DenC (2 ^ eS i) (U x y))
    (Uc : Matrix (Fin (dimR d₀ s i)) (Fin (dimR d₀ s i)) ℂ)
    (hUc : Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s i)) ℂ)
    (hUe : ‖cm U - Uc‖ ≤ tl i) :
    WF (inCh L m d₀ s i * W) (chCirc L m d₀ W Dτ s Kf eS i) ∧
      (chCirc L m d₀ W Dτ s Kf eS i).length ≤
        2 + 32 * W ^ 2 * xletsSize (chP L m d₀ W Dτ s Kf eS i) ∧
      (∀ u < inCh L m d₀ s i + (chP L m d₀ W Dτ s Kf eS i).length,
        Holds (run (inBits W (inCh L m d₀ s i) (chIn L m d₀ s eS i U zs))
            (inCh L m d₀ s i * W) (chCirc L m d₀ W Dτ s Kf eS i))
          (chOut L m d₀ W Dτ s Kf eS i u) W (chV L m d₀ W Dτ s Kf eS i U zs u)) ∧
      ChOut L m d₀ W Dτ s Kf eS (chV L m d₀ W Dτ s Kf eS i U zs) zs i 0 U := by
  obtain ⟨hok, hfix, hall, hagree, -, hin, hout⟩ :=
    chain_parts_tl (Kf := Kf) htc hτ1 htl zs i hstep heS hW U hden Uc hUc hUe
  have hW1 : 1 ≤ W := by
    have := ChildC.w_three (hW 0 hi).2.1
    omega
  obtain ⟨c1, c2, c3⟩ := xletCirc_of_fix hW1 hok hagree (hin hi) hfix hall
  exact ⟨c1, c3, c2, hout⟩

end Chain

end ChainC

namespace Bin

namespace PrmB

open SLC XC WordB ChainC CholE Exec

variable (n p : ℕ)

/-- **The history of the refined evaluator as one Boolean circuit.** For `n` qubits with at least
one stage (`n ≥ 8`), every unitary `U`, every input `U_in` of dyadic entries with
`‖U_in - U‖ ≤ tolW` (which contains the manuscript's `τ`), and every history `zs` of points of the binary grid, the circuit
of the chain of the `J` levels at the word length `Wh = O(n + p)` is well formed, has at most
`2 + 32 Wh² ∑_{l<J} (604 (d_{l+1}+1)³ + 38 s_{l+1} (2 + L m + e_*))` gates, holds every value of the
chain on the words of `zs 1, …, zs J` and of the top matrix `toTopQ (inQC U_in)`, and these values
hold the words of the matrix of every level along `zs` (`ChOut`): the matrices of the refined
evaluator `qEval` (`= qTreeB … (toTopQ (inQC U_in))`) along the history (`ChainC.qTreeB_child`). -/
theorem history_circuit_w (hJ : 0 < Prm.J n) (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) :
    WF (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) * Wh n p)
        (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
          (eS n p) (Prm.J n)) ∧
      (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
          (eS n p) (Prm.J n)).length ≤ 2 + 32 * Wh n p ^ 2 *
        ∑ l ∈ Finset.range (Prm.J n), (604 * (dimR (Prm.d₀ n) (Prm.s n) (l + 1) + 1) ^ 3 +
          38 * Prm.s n (l + 1) * (1 + Prm.L n p * fieldDeg n + estar (Prm.L n p) + 1)) ∧
      (∀ u < inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) +
          (chP (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
            (eS n p) (Prm.J n)).length,
        Holds (run (inBits (Wh n p) (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n))
            (chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (eS n p) (Prm.J n)
              (Prm.toTopQ n (Prm.inQC n p Uin)) zs))
            (inCh (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (Prm.J n) * Wh n p)
            (chCirc (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
              (eS n p) (Prm.J n)))
          (chOut (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
            (eS n p) (Prm.J n) u) (Wh n p)
          (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n)
            (eS n p) (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) zs u)) ∧
      ChOut (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n) (eS n p)
        (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Wh n p) (Prm.Dτ n p) (Prm.s n) (Kf n) (eS n p)
          (Prm.J n) (Prm.toTopQ n (Prm.inQC n p Uin)) zs) zs (Prm.J n) 0
        (Prm.toTopQ n (Prm.inQC n p Uin)) := by
  have h := Prm.ok n p
  have heS : ∀ l < Prm.J n, eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l) (Prm.s n (l + 1))
      (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by unfold eS; rw [ite_eq_left hl]
  have hden : ∀ x y, DenC (2 ^ eS n p (Prm.J n)) (Prm.toTopQ n (Prm.inQC n p Uin) x y) := by
    intro x y
    unfold eS
    rw [ite_eq_right (lt_irrefl _)]
    exact DyC.denC_toQC _
  have hUc : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have htop : cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix
        (Prm.topEquiv n) (Prm.topEquiv n) := by
    ext i j; rfl
  have hUe : ‖cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      sT (Prm.aW n p) (Prm.τ₀ n p) (Prm.J n) := by
    rw [htop]
    exact (norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans hU
  obtain ⟨c1, c2, c3, c4⟩ := ChainC.chain_circuit_pos_tl (Kf := Kf n) (fun l => Prm.sT_le_capW n p l) (Prm.capW_le n p) (fun l => Prm.sT_stepW n p l)
    zs (Prm.J n) hJ
    h.hstep heS (fun l hl => lvW_all n p hl) (Prm.toTopQ n (Prm.inQC n p Uin)) hden _ hUc hUe
  exact ⟨c1, c2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (ChainC.chain_size _ _ _ _ _ _ _ _ _)) _), c3, c4⟩

end PrmB

end Bin

namespace AddrS

open SLC XC Exec CholE Matrix ChainC Bin

section Inv

variable {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
variable {L m d₀ Dτ : ℕ} {s : ℕ → ℕ} {Kf : (s : ℕ) → Bin.Code 𝔽 s m} {eS : ℕ → ℕ}

/-- The invariant of a level-`l` matrix at a level tolerance `tl`: entries at the scale `2^{eS l}`,
within `tl l` of a unitary (`Inv` with `tl l` in place of `τ₀ 17^{-l}`). -/
def InvT (eS : ℕ → ℕ) (tl : ℕ → ℝ) (l : ℕ) (U : Mat d₀ s l) : Prop :=
  (∀ x y, DenC (2 ^ eS l) (U x y)) ∧ ∃ Uc : Matrix (Fin (dimR d₀ s l)) (Fin (dimR d₀ s l)) ℂ,
    Uc ∈ Matrix.unitaryGroup (Fin (dimR d₀ s l)) ℂ ∧ ‖cm U - Uc‖ ≤ tl l

/-- **The invariant along a history, any level tolerance** (`hist_inv` with its own proof): from a
level-`i` matrix with the invariant, every matrix reached along any history has the invariant of
its level. -/
theorem hist_inv_tl {τ₀ : ℝ} {tl : ℕ → ℝ} (htc : ∀ l, tl l ≤ τ₀) (hτ1 : τ₀ ≤ 1 / 16)
    (htl : ∀ l, 16 * tl (l + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (l + 1)) ≤ tl l)
    (zs : ℕ → BGrid L m) : ∀ (i : ℕ),
    (∀ l < i, 256 ≤ dimR d₀ s (l + 1) ∧ s (l + 1) = dimR d₀ s (l + 1) / 128) →
    (∀ l < i, eS l = stepBits (dimR d₀ s l) (s (l + 1)) (Dτ + 5 * (l + 1))) →
    ∀ (U : Mat d₀ s i), InvT eS tl i U → ∀ l ≤ i, InvT eS tl l (histM L m d₀ Dτ s Kf zs i U l)
  | 0, _, _, U, hU, l, hl => by
    obtain rfl : l = 0 := by omega
    rw [histM_self]; exact hU
  | i + 1, hstep, heS, U, hU, l, hl => by
    rcases Nat.lt_or_ge i l with h | h
    · obtain rfl : l = i + 1 := by omega
      rw [histM_self]; exact hU
    rw [histM_succ Kf zs i U h]
    apply hist_inv_tl htc hτ1 htl zs i (fun l hl => hstep l (by omega)) (fun l hl => heS l (by omega))
      _ _ l h
    obtain ⟨hden, Uc, hUc, hUe⟩ := hU
    set k := dimR d₀ s i with hk
    set s' := s (i + 1) with hs'
    set t := Dτ + 5 * (i + 1) with ht
    have hdim : dimR d₀ s (i + 1) = k + s' := rfl
    obtain ⟨h256, hsdef⟩ := hstep i (by omega)
    rw [hdim] at h256 hsdef
    set e' : Fin k ⊕ Fin s' ≃ Fin (k + s') := finSumFinEquiv with he'
    set V' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') QC := U.submatrix e' e' with hV'
    set Uc' : Matrix (Fin k ⊕ Fin s') (Fin k ⊕ Fin s') ℂ := Uc.submatrix e' e' with hUc'
    have hUc'u : Uc' ∈ Matrix.unitaryGroup (Fin k ⊕ Fin s') ℂ :=
      WCirc.submatrix_equiv_mem_unitaryGroup hUc e'
    set τ := tl (i + 1) with hτdef
    have hτle : τ ≤ τ₀ := htc (i + 1)
    have hUe' : ‖cm V' - Uc'‖ ≤ τ := by
      have e1 : cm V' - Uc' = (cm U - Uc).submatrix e' e' := by ext x y; rfl
      rw [e1]
      exact (norm_submatrix_le (cm U - Uc) e'.injective e'.injective).trans hUe
    set U' := stepM L m d₀ Dτ s Kf i U (zs (i + 1)) with hU'
    have hk1 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        rw [h0, zero_add] at hsdef h256
        rw [← hs'] at hsdef
        omega
      · exact h0
    have hred := Bin.reduceStepB_spec_sel (L := L) RowSelector.onePass V' (Sum.inl ⟨0, hk1⟩)
      h256 hsdef hUc'u hUe' (hτle.trans hτ1) (Kf s') t (zs (i + 1))
    set π := onePassPerm V' with hπ
    set Uc2 := feedback (permMat π⁻¹ * Uc')
      (Refined.binPhase (Kf s').coord (Kf s').α (zs (i + 1))) with hUc2
    have hUc2u : Uc2 ∈ Matrix.unitaryGroup (Fin k) ℂ :=
      feedback_mem_unitaryGroup (Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hUc'u)
        (Bin.binPhase_mem_unitaryGroup (Kf s') (zs (i + 1))) hred.1 (by norm_num)
    have hUe2 : ‖cm U' - Uc2‖ ≤ tl i := by
      have h2 : ‖cm U' - Uc2‖ ≤ 16 * τ + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) := hred.2
      exact h2.trans (htl i)
    exact ⟨fun x y => by rw [heS i (by omega)]; exact den_stepM i U (zs (i + 1)) x y,
      Uc2, hUc2u, hUe2⟩

end Inv

end AddrS

namespace AddrP

open SLC XC Exec Bin ChainC

/-- An admissible input at the operator tolerance `tolW` (which contains the manuscript's `τ`): within
`tolW` of a unitary in the operator norm (`Adm`, entrywise `2^{-800(n+p+1)}`, implies it). -/
def AdmW (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))) : Prop :=
  ∃ U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ,
    ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p

theorem Adm.admW {n p : ℕ} {Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p))}
    (hA : Adm n p Uin) : AdmW n p Uin := by
  obtain ⟨U, hU⟩ := hA
  exact ⟨U, Prm.tolW_of_entry n p _ Uin hU⟩

section ChainAt

variable (n p : ℕ)

/-- **The chain of the refined evaluator at its parameters**, for an input with
`‖U_in - U‖ ≤ tolW` (which contains the manuscript's `τ`) and any history: the conclusions of
`chain_parts_tl` at the level tolerance `sT aW τ₀` (`chain_at` with its own proof). -/
theorem chain_at_w (U : Matrix.unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (hU : ‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.tolW n p)
    (zs : ℕ → BGrid (Prm.L n p) (fieldDeg n)) :
    XLetsOK (chainP n p) (nCh n p) ∧
      XIsFix (chainP n p) (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
        (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs) (nCh n p) ∧
      (∀ y ∈ chainP n p, y.AllIn (PrmB.Wh n p) (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n)
          (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs) ∧
        y.Pre (chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p) (Prm.s n)
          (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs)) ∧
      (∀ u < nCh n p, chIn (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (Prm.s n) (PrmB.eS n p) (Prm.J n)
          (Mtop n p Uin) zs u = chV (Prm.L n p) (fieldDeg n) (Prm.d₀ n) (PrmB.Wh n p) (Prm.Dτ n p)
          (Prm.s n) (PrmB.Kf n) (PrmB.eS n p) (Prm.J n) (Mtop n p Uin) zs u) ∧
      AddrS.InvT (PrmB.eS n p) (sT (Prm.aW n p) (Prm.τ₀ n p)) (Prm.J n) (Mtop n p Uin) := by
  have h := Prm.ok n p
  have heS : ∀ l < Prm.J n, PrmB.eS n p l = stepBits (dimR (Prm.d₀ n) (Prm.s n) l) (Prm.s n (l + 1))
      (Prm.Dτ n p + 5 * (l + 1)) := fun l hl => by unfold PrmB.eS; rw [ite_eq_left hl]
  have hden : ∀ x y, DenC (2 ^ PrmB.eS n p (Prm.J n)) (Prm.toTopQ n (Prm.inQC n p Uin) x y) := by
    intro x y
    unfold PrmB.eS
    rw [ite_eq_right (lt_irrefl _)]
    exact DyC.denC_toQC _
  have hUc : Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ∈
      Matrix.unitaryGroup (Fin (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))) ℂ :=
    WCirc.submatrix_equiv_mem_unitaryGroup U.2 _
  have htop : cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix
        (Prm.topEquiv n) (Prm.topEquiv n) := by
    ext i j; rfl
  have hUe : ‖cm (Prm.toTopQ n (Prm.inQC n p Uin)) -
      Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      sT (Prm.aW n p) (Prm.τ₀ n p) (Prm.J n) := by
    rw [htop]
    exact (norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans hU
  obtain ⟨c1, c2, c3, c4, -, -, -⟩ := chain_parts_tl (Kf := PrmB.Kf n) (fun l => Prm.sT_le_capW n p l) (Prm.capW_le n p) (fun l => Prm.sT_stepW n p l)
    zs (Prm.J n) h.hstep
    heS (fun l hl => PrmB.lvW_all n p hl) _ hden _ hUc hUe
  exact ⟨c1, c2, c3, c4, hden, _, hUc, hUe⟩

end ChainAt

end AddrP

end Refined

end LinearQuerySynthesis
