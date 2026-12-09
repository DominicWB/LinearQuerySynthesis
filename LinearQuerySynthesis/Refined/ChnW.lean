/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TrmW5

/-!
# The circuit of Appendix H.4 in elementary gates: the induction and the top level

* `LevelSpecXE.mono`: weakening the two errors and the four counts.
* `wRX`, `wPX`, `gCX`, `gOX`: the register wires, the pool wires (with the reference) and the
  elementary gates of level `i`, with and without the preparations of the reference: those of the
  terminal plus `i` times those of one stage.
* **`levelSpecXE_chain`**: every level `i ≤ J` satisfies `LevelSpecXE` with the logical error of
  `levelSpecX_chain`, the implementation error `53 d₀·8·2^{-r} + i·24·2 e_*·8·2^{-r}` and the
  counts `wRX`, `wPX`, `gCX`, `gOX` of level `i`.
* **`levelSpecXE_top`**: the top level at the parameters of Theorem A.2, with the coefficients
  `RefP.abR` of the grid transforms.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Chain

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **Weakening the errors and the counts** of an elementary level specification. -/
theorem LevelSpecXE.mono {i d : ℕ} {α α' ε ε' : ℝ} {wR wR' wP wP' gC gC' gO gO' : ℕ}
    {good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    (h : LevelSpecXE J L nR K₁ q Kh r β F d₀ hd0 s RR i d α good ε wR wP gC gO) (hα : α ≤ α')
    (hε : ε ≤ ε') (hwR : wR ≤ wR') (hwP : wP ≤ wP') (hgC : gC ≤ gC') (hgO : gO ≤ gO') :
    LevelSpecXE J L nR K₁ q Kh r β F d₀ hd0 s RR i d α' good ε' wR' wP' gC' gO' := by
  obtain ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, h5, h6, h7, ⟨ε₀, hε₀, he⟩, h8, h9, h10, ⟨eo, hR, hO⟩,
    h11⟩ := h
  exact ⟨R, RW, WR, WP, iR, jR, iW, jW, iWR, jWR, iWP, jWP, idxEq, rw₀, c, wd, hist, loc, E, ci,
    hw, lw, e, ιS, h1, h2, h3, h0, h4, fun U hU o ho => (h5 U hU o ho).trans hα, h6, h7,
    ⟨ε₀, hε₀.trans hε, he⟩, h8.trans hwR, h9.trans hwP, h10.trans hgC, ⟨eo, hR, hO.trans hgO⟩,
    h11⟩

end Chain

/-! ### The counts of a level -/

/-- **The register wires of level `i`**: those of the terminal and `i` stages. -/
noncomputable abbrev wRX (K₁ q Kh r β L nR i : ℕ) : ℕ :=
  Fintype.card (TWrX K₁ q Kh r β) + i * Fintype.card (EWX K₁ q Kh r β L nR K₁)

/-- **The pool wires of every level**: the terminal's pool, one stage pool, which every stage
shares, and the reference, which every grid transform shares (the level `_i` does not matter). -/
noncomputable abbrev wPX (K₁ q Kh r β L nR _i : ℕ) : ℕ :=
  Fintype.card (TPoolX K₁ q Kh r β) + Fintype.card (StPoolX K₁ q Kh r β L nR K₁) +
    Fintype.card (QA r L)

/-- **The elementary gates of level `i`**: those of the terminal (`53` unamplified terminals and
`26` pairs of reflections) and `i` stages. -/
noncomputable abbrev gCX (K₁ q Kh r β L nR d₀ i : ℕ) : ℕ :=
  53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β + i * stGX K₁ q Kh r β L nR K₁

/-- **The elementary gates of level `i` with the cores of the grid transforms**: those of the
terminal and `i` stages with the cores (the reference prepared once, outside). -/
noncomputable abbrev gOX (K₁ q Kh r β L nR d₀ i : ℕ) : ℕ :=
  53 * tUnGX K₁ q Kh r β d₀ + 26 * trPB K₁ q Kh r β + i * stGOX K₁ q Kh r β L nR K₁

section Chain

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **The induction over the stages in elementary gates**: along dimensions
`d_{i+1} = d_i + s_{i+1}` with `1 ≤ d_0 < 256`, every level `i ≤ J` satisfies `LevelSpecXE` with
the logical error of `levelSpecX_chain` and the implementation error
`53 d₀·8·2^{-r} + i·24·2 e_*·8·2^{-r}`, for the coefficients `RefP.abR` of the grid
transforms. -/
theorem levelSpecXE_chain (hKh : flagH (2 ^ q) < 2 ^ Kh) (hq : q < 2 ^ Kh)
    (hcw : (IvB.famXW q Kh r β hKh).cw = F.cw)
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽] [CharP 𝔽 2]
    (hd0' : d₀ < 256) {Nmax : ℕ} (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax)
    (Kf : (s : ℕ) → Code 𝔽 s nR) (hKf : ∀ i, i + 1 ≤ J → (Kf (s (i + 1))).Valid) (hL1 : 1 ≤ L)
    {η ν : ℝ} (hη : 0 < η) (hν : 0 ≤ ν) (hK : 2 * (L + 1) * Nmax ≤ 2 ^ K₁)
    (hK' : Nmax + L ≤ 2 ^ K₁)
    (hRR : ∀ i, i + 1 ≤ J → ∀ t, (RR (s (i + 1)) (dimR d₀ s i) t).Valid (2 ^ q) (2 ^ β) ∧
      ∑ y, ‖recAmp (2 ^ q) (2 ^ β) (RR (s (i + 1)) (dimR d₀ s i) t) y -
        Bin.rowState (s := s (i + 1)) (Kf (s (i + 1))) t y‖ ^ 2 ≤ (η / 8) ^ 2) :
    ∀ i ≤ J, LevelSpecXE J L nR K₁ q Kh r β F d₀ hd0 s RR i (dimR d₀ s i)
      (ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
          (IvB.famXW q Kh r β hKh).εΦ)))))
      (Bin.Good (2 ^ q) (2 ^ β) η ν Kf d₀ s i)
      (53 * (d₀ * (8 * (1 / 2 ^ r))) + i * (24 * (2 * (estar L * (8 * (1 / 2 ^ r))))))
      (wRX K₁ q Kh r β L nR i) (wPX K₁ q Kh r β L nR i) (gCX K₁ q Kh r β L nR d₀ i)
      (gOX K₁ q Kh r β L nR d₀ i) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hε : 0 ≤ (IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ :=
    add_nonneg (IvB.famXW q Kh r β hKh).εU_nonneg (IvB.famXW q Kh r β hKh).εΦ_nonneg
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hKT : 2 * d₀ ≤ 2 ^ K₁ :=
      calc 2 * d₀ ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ K₁ := hK
    exact (levelSpecXE_zero (J := J) (L := L) (nR := nR) (F := F) (d₀ := d₀) (hd0 := hd0)
      (s := s) (RR := RR) hKh hq hcw hd0 hd0' hν hKT (le_trans (by omega) hK')).mono
      (by simp) (by simp) (by simp [wRX]) (by simp [wPX]) (by simp [gCX]) (by simp [gOX])
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hNmax : 1 ≤ Nmax := le_trans (dimR_pos s hd0 i) hDi
    have hα : 0 ≤ ampLip 26 * (ν + ((IvB.famXW q Kh r β hKh).εU + (IvB.famXW q Kh r β hKh).εΦ)) +
        i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + (η + 8 * ((IvB.famXW q Kh r β hKh).εU +
          (IvB.famXW q Kh r β hKh).εΦ)))) := by positivity
    have h := levelSpecXE_succ (F := F) hKh hq hcw (ih (by omega)) hi (hKf i hi) hL1 hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ K₁ := hK)
      (by omega) hα (fun t => (hRR i hi t).1) (fun t => (hRR i hi t).2)
      (by calc L + 1 ≤ 2 * (L + 1) * Nmax := by nlinarith
            _ ≤ 2 ^ K₁ := hK)
    refine h.mono (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
      (le_of_eq ?_)
    · push_cast
      ring
    · push_cast
      ring
    · unfold wRX
      ring
    · unfold wPX
      ring
    · unfold gCX
      ring
    · unfold gOX
      ring

end Chain

section Top

variable (n p r : ℕ)

/-- **The circuit of Appendix H.4 at the parameters of Theorem A.2 in elementary gates**: at the
top level `J`, the logical error of `levelSpecX_top`, the implementation error
`53 d₀·8·2^{-r} + J·24·2 e_*·8·2^{-r}` and the counts `wRX`, `wPX`, `gCX` of level `J`. -/
theorem levelSpecXE_top :
    LevelSpecXE (Prm.J n) (Prm.L n p) (fieldDeg n) (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r
      (Prm.D n p + 3) (OW.famW n p r) (Prm.d₀ n) (Prm.ok n p).hd0 (Prm.s n) (PrmB.RR n p)
      (Prm.J n) (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))
      (ampLip 26 * (Prm.ν n p + 32 * (1 / 2 ^ r)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + (Prm.η n p + 8 * (32 * (1 / 2 ^ r))))))
      (Bin.Good (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (PrmB.Kf n) (Prm.d₀ n) (Prm.s n)
        (Prm.J n))
      (53 * (Prm.d₀ n * (8 * (1 / 2 ^ r))) +
        Prm.J n * (24 * (2 * (estar (Prm.L n p) * (8 * (1 / 2 ^ r))))))
      (wRX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (wPX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.J n))
      (gCX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n))
      (gOX (Prm.K₁ n p) (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.L n p) (fieldDeg n)
        (Prm.d₀ n) (Prm.J n)) := by
  have h := Prm.ok n p
  have hqK : Prm.qQ n p < 2 ^ Prm.Kh n p := by
    unfold Prm.Kh
    have := Nat.le_pow_clog (show 1 < 2 by norm_num) (Prm.qQ n p + 1)
    omega
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [h.hδ, h.hτ₀]
  have hc := levelSpecXE_chain (J := Prm.J n) (L := Prm.L n p) (nR := fieldDeg n)
    (K₁ := Prm.K₁ n p) (q := Prm.qQ n p) (Kh := Prm.Kh n p) (r := r) (β := Prm.D n p + 3)
    (F := OW.famW n p r) (d₀ := Prm.d₀ n) (hd0 := h.hd0) (s := Prm.s n) (RR := PrmB.RR n p)
    (Prm.hKh n p) hqK (famXP_cw n p r) (𝔽 := Fld n) h.hd0' (Nmax := 2 ^ n) h.hDmax
    (PrmB.Kf n) (fun i hi => PrmB.Kf_valid n hi) h.hL1 h.hη hν h.hK h.hK'
    (fun i hi t => PrmB.RR_good n p hi t) (Prm.J n) le_rfl
  have he : (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)).εU +
      (IvB.famXW (Prm.qQ n p) (Prm.Kh n p) r (Prm.D n p + 3) (Prm.hKh n p)).εΦ =
        32 * (1 / 2 ^ r) := famXP_err n p r
  rw [he] at hc
  exact hc

end Top

end RS

end Refined

end LinearQuerySynthesis
