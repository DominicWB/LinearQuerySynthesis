/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.LevelEG
import LinearQuerySynthesis.Elem.MainE

/-!
# The elementary levels for any evaluator: the chain and the top

* **`levelSpecEG_chain`**: the induction over the stages for every evaluator output meeting the
  tolerances `Good`: error `L_{26} ν + 16 i (4^{-L} + η)` at level `i`, the evaluator trees
  `EvalTree`, the register counts `cRB` and the executable words `WB` of `Evaluator.lean`, the
  elementary error, wires and gates of `levelSpecE_chain`.
* **`levelSpecEG_top`**: at the equal-register parameters, the level-`J` circuit with error
  `2^{-(p+1)}/8` for every output good at the top (`Good` of the level `J`), the words of the
  oracle `Prm.WTop` (complete: `Prm.WTopX`), and the counts `nRE`, `nPE`, `gE`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Chain

variable {J L : ℕ}

/-- **The induction over the stages in elementary gates for any evaluator**: as
`levelSpecG_chain` (the trees `EvalTree`, the tolerances `Good`, the words `WB`), with the
elementary error, wires and gates of `levelSpecE_chain`. -/
theorem levelSpecEG_chain (pp : PPar) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh)
    (hb : 2 ≤ pp.b) (hK : 0 < pp.K₁) {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {k mb : ℕ} (hmb : L + 1 ≤ 2 ^ mb) (hmbK : mb ≤ pp.K₁)
    {d₀ : ℕ} {s : ℕ → ℕ} (hd0 : 1 ≤ d₀) (hd0' : d₀ < 256) {Nmax : ℕ}
    (hDmax : ∀ i ≤ J, dimR d₀ s i ≤ Nmax) {P : ℕ} (hP : P.Prime) (hNP : Nmax < P)
    (hLP : L < P) (hM : L * (P - 1) < 2 ^ k) (hL1 : 1 ≤ L) (hLM : 2 * L < 2 ^ k) {η ν : ℝ}
    (hη : 0 < η) (hν : 0 ≤ ν) (hK₁ : 2 * (L + 1) * Nmax ≤ 2 ^ pp.K₁)
    (hK' : Nmax + L ≤ 2 ^ pp.K₁) {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ η / 8)
    (hQ : 8 * (2 ^ pp.K₁ : ℝ) / δ ^ 2 ≤ pp.Qn) :
    ∀ i ≤ J, LevelSpecEG J L pp i (dimR d₀ s i)
      (ampLip 26 * ν + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)))
      (EvalTree (2 ^ k) L d₀ s i) (Good P pp.Qn pp.Bn η ν d₀ s i)
      (cRB (2 ^ k) L pp.K₁ pp.K₂ pp.Qn d₀ s i)
      (WB J P (2 ^ k) L pp.K₁ pp.K₂ pp.Qn pp.Bn d₀ hd0 s i)
      (tErr (tUnErr pp d₀ ηr) 26 + i * (18 * ((L + 1) * qftErr ηr k) + 12 * pErrS pp ηr))
      (Fintype.card (TWr pp) + i * cEW pp k L mb)
      (Fintype.card (TPool pp) + i * poolB pp k L mb (nRmax pp k L mb J))
      (trmB pp d₀ Lw 26 + i * stGB pp k L mb Lw (nRmax pp k L mb J)) := by
  have hL0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  have hdpos : ∀ i, 1 ≤ dimR d₀ s i := dimR_pos s hd0
  intro i
  induction i with
  | zero =>
    intro _
    have h0 := hDmax 0 (Nat.zero_le _)
    simp only [dimR] at h0
    have hKT : 2 * d₀ ≤ 2 ^ pp.K₁ :=
      calc 2 * d₀ ≤ 2 * (L + 1) * Nmax := by nlinarith
        _ ≤ 2 ^ pp.K₁ := hK₁
    have hdL : d₀ + L ≤ 2 ^ pp.K₁ := le_trans (by omega) hK'
    have h := levelSpecEG_zero (J := J) (L := L) pp hp hKh hb hK hwd hwL hd0 hd0' hν hKT hdL
    simp only [Nat.cast_zero, zero_mul, add_zero]
    exact h
  | succ i ih =>
    intro hi
    have hDi := hDmax i (by omega)
    have hDi1 := hDmax (i + 1) hi
    simp only [dimR] at hDi1
    have hα : 0 ≤ ampLip 26 * ν + i * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by positivity
    have h := levelSpecEG_succ pp hp hKh hb hwd hwL (P := P) (k := k) (mb := mb)
      (s := s (i + 1)) (ih (by omega)) hi (hdpos i) hP (by omega) hLP hM hL1 hLM hη
      (by calc 2 * (L + 1) * dimR d₀ s i ≤ 2 * (L + 1) * Nmax := Nat.mul_le_mul_left _ hDi
              _ ≤ 2 ^ pp.K₁ := hK₁)
      (by omega) hmb hmbK hα hδ hδ8 hQ
    have hRi : Fintype.card (TWr pp) + i * cEW pp k L mb ≤ nRmax pp k L mb J :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    have h' := h.mono le_rfl
      (nR' := Fintype.card (TWr pp) + (i + 1) * cEW pp k L mb) (le_of_eq (by
        generalize cEW pp k L mb = a
        generalize Fintype.card (TWr pp) = c
        ring))
      (nP' := Fintype.card (TPool pp) + (i + 1) * poolB pp k L mb (nRmax pp k L mb J))
      (by
        have h1 := poolB_mono pp k L mb hRi
        generalize poolB pp k L mb (Fintype.card (TWr pp) + i * cEW pp k L mb) = a at h1 ⊢
        generalize poolB pp k L mb (nRmax pp k L mb J) = b at h1 ⊢
        generalize Fintype.card (TPool pp) = c
        rw [Nat.succ_mul]
        omega)
      (g' := trmB pp d₀ Lw 26 + (i + 1) * stGB pp k L mb Lw (nRmax pp k L mb J))
      (by
        have h1 := stGB_mono pp k L mb Lw hRi
        generalize stGB pp k L mb Lw (Fintype.card (TWr pp) + i * cEW pp k L mb) = a at h1 ⊢
        generalize stGB pp k L mb Lw (nRmax pp k L mb J) = b at h1 ⊢
        generalize trmB pp d₀ Lw 26 = c
        rw [Nat.succ_mul]
        omega)
    have eα : ampLip 26 * ν + (i : ℝ) * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) +
        16 * ((1 / 2 : ℝ) ^ (2 * L) + η) =
        ampLip 26 * ν + ((i + 1 : ℕ) : ℝ) * (16 * ((1 / 2 : ℝ) ^ (2 * L) + η)) := by
      push_cast; ring
    have eε : stErr ((L + 1) * qftErr ηr k) (pErrS pp ηr)
        (tErr (tUnErr pp d₀ ηr) 26 + (i : ℝ) * (18 * ((L + 1) * qftErr ηr k) + 12 * pErrS pp ηr)) =
        tErr (tUnErr pp d₀ ηr) 26 +
          ((i + 1 : ℕ) : ℝ) * (18 * ((L + 1) * qftErr ηr k) + 12 * pErrS pp ηr) := by
      rw [stErr_eq]; push_cast; ring
    rw [eα, eε] at h'
    exact h'

end Chain

/-! ### The top level of the equal-register construction -/

/-- **The top level of the equal-register construction in elementary gates, for any evaluator**: error `2^{-(p+1)}/8`
for every output good at the top, the words of the executable oracle `Prm.WTop`, the elementary
error `εE n p η` and the counts of `levelSpecE_top`. -/
theorem levelSpecEG_top (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) :
    LevelSpecEG (Prm.J n) (Prm.L n p) (ppT n p) (Prm.J n) (dimR (Prm.d₀ n) (Prm.s n) (Prm.J n))
      ((1 / 2 : ℝ) ^ (p + 1) / 8) (Prm.Tree n p)
      (Good (Prm.P n p) (Prm.Q n p) (Prm.B n p) (Prm.η n p) (Prm.ν n p) (Prm.d₀ n) (Prm.s n)
        (Prm.J n))
      (Prm.cRTop n p) (Prm.WTop n p) (εE n p η) (nRE n p) (nPE n p) (gE n p Lw) := by
  have hok := Prm.ok n p
  have hmb : Prm.L n p + 1 ≤ 2 ^ mbT n p := Nat.le_pow_clog (by norm_num) _
  have hmbK : mbT n p ≤ (ppT n p).K₁ := by
    refine Nat.clog_le_of_le_pow ?_
    have := hok.hK'
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    show Prm.L n p + 1 ≤ 2 ^ Prm.K₁ n p
    omega
  have hν : 0 ≤ Prm.ν n p := by
    show 0 ≤ Prm.δ n p + Prm.τ₀ n p / 2
    linarith [hok.hδ, hok.hτ₀]
  have hδ8 : Prm.δ n p ≤ Prm.η n p / 8 := by
    have := hok.hδτ
    have : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p := mul_nonneg (by positivity) hok.hτ₀
    linarith
  have hchain := levelSpecEG_chain (J := Prm.J n) (L := Prm.L n p) (ppT n p) (ppT_ok n p)
    (ppT_hKh n p) (ppT_hb n p) (ppT_hK n p) hwd hwL (k := Prm.KM n p) hmb hmbK
    (d₀ := Prm.d₀ n) (s := Prm.s n) hok.hd0 hok.hd0' (Nmax := 2 ^ n) hok.hDmax (P := Prm.P n p)
    hok.hP hok.hNP hok.hLP hok.hM hok.hL1 hok.hLM hok.hη hν hok.hK hok.hK' hok.hδ hδ8 hok.hQ
    (Prm.J n) le_rfl
  exact hchain.mono hok.hacc le_rfl le_rfl le_rfl

end Elem

end LinearQuerySynthesis
