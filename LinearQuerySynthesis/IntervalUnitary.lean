/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.IntervalLookup

/-!
# The query-free interval unitary `U_d` and Lemma D.1 on clean input

"For `d > 0`, let `A_d` apply Hadamards to the low `h = ⌈log₂ d⌉` bits, compute `[v < d]`, and
conditionally rotate a zero flag so that its one-amplitude is `√(2^h/(4d))`; uncompute the
comparison. Writing `|ψ⟩ = A_d|0⟩`, `Π` for the flag-one projection, and `|G⟩ = |u_d⟩|1⟩`, we have
`Π|ψ⟩ = |G⟩/2`. … the map `-A_d S₀ A_d† S_G A_d` returns `|G⟩`. Flipping the flag gives
`U_d|0⟩ = |u_d⟩|0⟩`."

Registers: the offset register `Fin Q` and the flag `Bool`.

* `adOut Q d`: the clean output `A_d|0⟩` of the Hadamards, comparison and rotation.
* `flagOne_conjTranspose_mul_adOut`: `Π|ψ⟩ = |G⟩/2`, from `interval_amplitudes`.
* `intervalU A = (flag flip) · oaaRound A |0⟩ Π`; **`intervalU_clean`**: if `A_d|0⟩ = |ψ⟩`, then
  `U_d|0,0⟩ = |u_d⟩|0⟩`; `intervalU_mem_unitaryGroup`.
* **`lemma_4_1_exact`**: with `U_{d_x} = intervalU A_{d_x}`, the two lookups and the interval
  unitary of `interval_circuit_exact` realise `∑_x e^{iφ_x} √(d_x/Q) |x⟩|0⟩` on clean input, for
  `Q = 2^q`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix

section Ud

variable {Q : ℕ} [NeZero Q]

/-- The flag-one embedding `|v⟩ ↦ |v⟩|1⟩`: the good space of `A_d`. -/
def flagOne : Matrix (Fin Q × Bool) (Fin Q) ℂ := Matrix.of fun p v => if p = (v, true) then 1 else 0

theorem flagOne_conjTranspose_mul {n : Type*} (ψ : Matrix (Fin Q × Bool) n ℂ) (w : Fin Q) (u : n) :
    ((flagOne (Q := Q))ᴴ * ψ) w u = ψ (w, true) u := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w, true)]
  · simp [flagOne, conjTranspose_apply]
  · intro p _ hp; simp [flagOne, conjTranspose_apply, hp]
  · simp

theorem flagOne_isometry : (flagOne (Q := Q))ᴴ * flagOne (Q := Q) = 1 := by
  ext v v'
  rw [flagOne_conjTranspose_mul (flagOne (Q := Q)) v v']
  by_cases h : v = v' <;> simp [flagOne, Matrix.one_apply, h]

theorem flagOne_mul_ket (w : Fin Q) : flagOne * ket w = ket (w, true) := by
  ext p u
  simp only [flagOne, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

theorem ket_isometry {S : Type*} [Fintype S] [DecidableEq S] (s : S) : (ket s)ᴴ * ket s = 1 := by
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · simp [ket, conjTranspose_apply]
  · intro p _ hp; simp [ket, conjTranspose_apply, hp]
  · simp

/-- The flag flip `|v, f⟩ ↦ |v, ¬f⟩`. -/
def flagFlip : Equiv.Perm (Fin Q × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv p := by simp
  right_inv p := by simp

/-- The clean output `A_d|0⟩`: uniform on the low `h = ⌈log₂ d⌉` bits, with the flag rotated to
one-amplitude `√(2^h/(4d))` when `v < d`. -/
noncomputable def adOut (Q d : ℕ) : Matrix (Fin Q × Bool) Unit ℂ :=
  Matrix.of fun p _ => if (p.1 : ℕ) < 2 ^ Nat.clog 2 d then
    ((Real.sqrt (2 ^ Nat.clog 2 d) : ℝ) : ℂ)⁻¹ * (if (p.1 : ℕ) < d then
      (if p.2 then ((Real.sqrt (2 ^ Nat.clog 2 d / (4 * d)) : ℝ) : ℂ)
        else ((Real.sqrt (1 - 2 ^ Nat.clog 2 d / (4 * d)) : ℝ) : ℂ))
      else (if p.2 then 0 else 1)) else 0

/-- The uniform interval state `|u_d⟩ = d^{-1/2} ∑_{v<d} |v⟩`. -/
noncomputable def uState (Q d : ℕ) [NeZero Q] (hdQ : d ≤ Q) : Matrix (Fin Q) Unit ℂ :=
  ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdQ v)

theorem uState_apply {d : ℕ} (hdQ : d ≤ Q) (w : Fin Q) (u : Unit) :
    uState Q d hdQ w u = if (w : ℕ) < d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0 := by
  simp only [uState, Matrix.smul_apply, Matrix.sum_apply, ket, Matrix.of_apply, smul_eq_mul]
  by_cases hw : (w : ℕ) < d
  · rw [ite_eq_left hw, Finset.sum_eq_single ⟨w, hw⟩]
    · simp
    · intro v _ hv
      rw [ite_eq_right]
      intro h; apply hv; ext; simp [h]
    · simp
  · rw [ite_eq_right hw, Finset.sum_eq_zero, mul_zero]
    intro v _
    rw [ite_eq_right]
    intro h; apply hw; rw [h]; simp

theorem uState_isometry {d : ℕ} (hd : 1 ≤ d) (hdQ : d ≤ Q) :
    (uState Q d hdQ)ᴴ * uState Q d hdQ = 1 := by
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have hc : star (((Real.sqrt d : ℝ) : ℂ)⁻¹) * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = (d : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  ext ⟨⟩ ⟨⟩
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, uState_apply]
  have e : ∀ w : Fin Q, star (if (w : ℕ) < d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) *
      (if (w : ℕ) < d then ((Real.sqrt d : ℝ) : ℂ)⁻¹ else 0) =
      if (w : ℕ) < d then (d : ℂ)⁻¹ else 0 := by
    intro w; split_ifs
    · exact hc
    · simp
  simp only [e]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Fin.card_filter_val_lt,
    min_eq_right hdQ, nsmul_eq_mul, mul_inv_cancel₀ hd', Matrix.one_apply_eq]

/-- `Π A_d|0⟩ = |G⟩/2`: the attenuated selected amplitude is exactly `1/2` (`interval_amplitudes`). -/
theorem flagOne_conjTranspose_mul_adOut {d : ℕ} (hd : 1 ≤ d) (hdQ : d ≤ Q) :
    (flagOne (Q := Q))ᴴ * adOut Q d = (1 / 2 : ℂ) • uState Q d hdQ := by
  obtain ⟨hle, -, h12⟩ := interval_amplitudes hd
  set h := Nat.clog 2 d
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < d))
  have hs2 : 0 < Real.sqrt (2 ^ h) := Real.sqrt_pos.2 (by positivity)
  have hr : (Real.sqrt (2 ^ h))⁻¹ * Real.sqrt (2 ^ h / (4 * d)) = 1 / 2 * (Real.sqrt d)⁻¹ := by
    rw [Real.sqrt_div (Nat.cast_nonneg d)] at h12
    have e : (Real.sqrt (2 ^ h))⁻¹ * Real.sqrt (2 ^ h / (4 * d)) =
        (Real.sqrt d / Real.sqrt (2 ^ h) * Real.sqrt (2 ^ h / (4 * d))) / Real.sqrt d := by
      field_simp
    rw [e, h12]; ring
  ext w u
  rw [flagOne_conjTranspose_mul, Matrix.smul_apply, uState_apply, smul_eq_mul]
  simp only [adOut, Matrix.of_apply, ↓reduceIte]
  by_cases hw : (w : ℕ) < d
  · have hw' : (w : ℕ) < 2 ^ h := lt_of_lt_of_le hw hle
    rw [ite_eq_left hw', ite_eq_left hw, ite_eq_left hw]
    have hrC := congrArg (fun r : ℝ => (r : ℂ)) hr
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat] at hrC
    exact hrC
  · rw [ite_eq_right hw, mul_zero]
    split_ifs <;> simp

/-- The query-free interval unitary `U_d = (flag flip)(-A_d S₀ A_d† S_G A_d)`. -/
noncomputable def intervalU (A : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ) :
    Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ :=
  permMat flagFlip * oaaRound A (ket ((0 : Fin Q), false)) flagOne

theorem intervalU_mem_unitaryGroup {A : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ}
    (hA : A ∈ unitaryGroup _ ℂ) : intervalU A ∈ unitaryGroup _ ℂ :=
  Submonoid.mul_mem _ (permMat_mem_unitaryGroup _)
    (oaaRound_mem_unitaryGroup hA (ket_isometry _) flagOne_isometry)

/-- **`U_d|0⟩ = |u_d⟩|0⟩`** with all auxiliary bits clean (this includes `d = 1`). -/
theorem intervalU_clean {d : ℕ} (hd : 1 ≤ d) (hdQ : d ≤ Q)
    {A : Matrix (Fin Q × Bool) (Fin Q × Bool) ℂ} (hA : A ∈ unitaryGroup _ ℂ)
    (hψ : A * ket ((0 : Fin Q), false) = adOut Q d) :
    intervalU A * ket ((0 : Fin Q), false) =
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdQ v, false) := by
  have hgood : (flagOne (Q := Q))ᴴ * A * ket ((0 : Fin Q), false) =
      (1 / 2 : ℂ) • uState Q d hdQ := by
    rw [Matrix.mul_assoc, hψ, flagOne_conjTranspose_mul_adOut hd hdQ]
  have h := uniform_interval_round hA (ket_isometry _) flagOne_isometry (uState_isometry hd hdQ)
    hgood
  have e : intervalU A * ket ((0 : Fin Q), false) =
      permMat flagFlip * (flagOne * uState Q d hdQ) := by
    rw [← h, intervalU, oaaRound]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  rw [e, uState, Matrix.mul_smul, Matrix.mul_sum, Matrix.mul_smul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [flagOne_mul_ket, permMat_mul_ket]
  rfl

end Ud

section Lemma41

variable {D₀ : ℕ} (d : Fin D₀ → ℕ) [NeZero (∑ x, d x)]
variable {Lb Rc : Type*} [AddCommGroup Lb] [AddCommGroup Rc] [Fintype Lb] [Fintype Rc]
  [DecidableEq Lb] [DecidableEq Rc]

/-- **Lemma D.1 on clean input**, with the query-free `U_d` built from the attenuated preparations
`A_d` by one round of amplitude amplification: the two record lookups and the interval unitary give
`∑_x e^{iφ_x} √(d_x/Q) |x⟩|0⟩_work`. The hypothesis `hAψ` is the clean action of the Hadamards,
comparison and flag rotation; `adOut` is `H^{⊗h}|0⟩` with a rotated flag, a unit vector when
`2^⌈log₂ d_x⌉ ≤ Q` (for instance `Q = 2^q`), which is not restated in Lean. -/
theorem lemma_4_1_exact
    {Had : Matrix (Fin (∑ x, d x) × Bool) (Fin (∑ x, d x) × Bool) ℂ}
    (hHad : Had * ket ((0 : Fin (∑ x, d x)), false) =
      ((Real.sqrt (∑ x, d x) : ℝ) : ℂ)⁻¹ • ∑ t, ket (t, false))
    {A : ℕ → Matrix (Fin (∑ x, d x) × Bool) (Fin (∑ x, d x) × Bool) ℂ}
    (hA : ∀ n, A n ∈ unitaryGroup _ ℂ)
    (hAψ : ∀ x, 0 < d x → A (d x) * ket ((0 : Fin (∑ y, d y)), false) = adOut (∑ y, d y) (d x))
    (enc : Fin D₀ → Lb) (rec : Fin D₀ → Rc) {lRec : Rc → Fin (∑ x, d x)} {dRec : Rc → ℕ}
    {φRec : Rc → ℝ} {g : Lb → Rc} (φ : Fin D₀ → ℝ)
    (hl : ∀ x, 0 < d x → ((lRec (rec x) : Fin _) : ℕ) = leftEnd d x)
    (hd : ∀ x, dRec (rec x) = d x) (hφ : ∀ x, φRec (rec x) = φ x) (hg : ∀ x, g (enc x) = rec x) :
    intervalCircuit d Had (fun n => intervalU (A n)) enc rec lRec dRec φRec g *
        ket (((0 : Lb), (0 : Rc)), ((0 : Fin _), false)) =
      ∑ x, (Complex.exp (φ x * Complex.I) * ((Real.sqrt (d x / ∑ y, d y) : ℝ) : ℂ)) •
        ket ((enc x, (0 : Rc)), ((0 : Fin _), false)) := by
  refine interval_circuit_exact d false hHad (fun n => intervalU_mem_unitaryGroup (hA n)) ?_
    enc rec φ hl hd hφ hg
  intro x hx
  exact intervalU_clean hx (d_le_sum d x) (hA _) (hAψ x hx)

end Lemma41

end LinearQuerySynthesis
