import LinearQuerySynthesis.GatePrep

/-!
# Lemma D.1: the conclusion for arbitrary interval lengths and phases

* `lemma_4_1`, `lemma_4_1_eta`, `lemma_4_1_ctrl`, `lemma_4_1_bool`, `card_lemma41_reg`: Lemma D.1
  (`lem:interval`; Lemma 4.1 in the numbering of the Lean names) for arbitrary interval lengths
  summing to `2^q` and arbitrary phases, `B = 2^{e+4}`, `b_flag = e+6`: the two-query circuit maps the
  clean register to within `2^{-e}/2 ≤ η/2` of the target state.
-/

/-! ## Section definitions (`hadAt_full_ket_zero`, `gateU_near`, `lemma_4_1`, `lemma_4_1_eta`, `lemma41Circ`, ...) -/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

open Matrix

/-- `q` Hadamards on the offset register give the uniform offset (general `q`). -/
theorem hadAt_full_ket_zero (q : ℕ) :
    (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ)) * ket ((0 : Fin (2 ^ q)), false) =
      ((Real.sqrt ((2 ^ q : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ • ∑ t : Fin (2 ^ q), ket (t, false) := by
  rw [kron_one_mul_ket, hadAt_ket_zero, min_self]
  ext ⟨t, f⟩ u
  simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, ket, Prod.mk.injEq,
    smul_eq_mul]
  rw [ite_eq_left t.2]
  have hQ : ((2 ^ q : ℕ) : ℝ) = (2 : ℝ) ^ q := by push_cast; rfl
  rw [hQ]
  cases f
  · simp
  · simp

/-- **`U_d` with any stored angle within `(π + 1/8) 2^{-b}` of `θ_d`** (the manuscript's
hypothesis on the flag-angle encoding; `gateU_res` is the instance `flagRes`). -/
theorem gateU_near {q d : ℕ} (hd : 1 ≤ d) (hdq : d ≤ 2 ^ q) {α δ : ℝ}
    (hα : |α - flagAngle d| ≤ δ) :
    ‖gateU q (flagH d) d α * ket ((0 : Fin (2 ^ q)), false) -
      ((Real.sqrt d : ℝ) : ℂ)⁻¹ • ∑ v : Fin d, ket (Fin.castLE hdq v, false)‖ ≤ 3 / 2 * δ := by
  rw [← gateU_clean hd hdq, ← Matrix.sub_mul]
  refine (norm_mul_le_of_norm_le_one_right (norm_gateU_sub _ _ _ _ _)
    (norm_le_one_of_isometry (ket_isometry _))).trans ?_
  linarith

section Lemma41

variable {T : Type*} {Tg : Type*} [Fintype Tg] [DecidableEq Tg] {K₁ K₂ : ℕ}
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} (en : X ≃ Fin n)

/-- **Lemma 4.1 (Lemma D.1 of the manuscript), angle-rounding part, general intervals and phases.**
`Q = 2^q`, lengths `d_x` summing to `Q`, phases `φ_x`, `B = 2^{e+4}`, `b_flag = e+6`. The record
`r x` of a label stores the left endpoint (`lF`), the phase integer (`kF`, within `2π/B` of
`e^{iφ_x}`, Eq. (intervalphaseprecision)), the width `h_x = ⌈log d_x⌉` (`hF`), the length (`dF`) and
a flag residue (`mF`) whose angle is within `(π + 1/8) 2^{-b_flag}` of `θ_{d_x}`; `G` gives the two
lookups. Then the two-query circuit `prepCircG` with `q` Hadamards and the interval unitaries
`gateU` read from the record maps the clean register to within `2^{-e}/2` of
`∑_x e^{iφ_x} √(d_x/Q) |x⟩` with every word, the offset and the flag clean. -/
theorem lemma_4_1 (q e : ℕ)
    {hF dF mF lF : (Fin K₂ → ZMod 2) → ℕ} {kF : (Fin K₂ → ZMod 2) → ℤ}
    (code : Tg → (Fin K₁ → ZMod 2)) (hinj : Function.Injective code) {tg₀ : Tg}
    (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {lg : X → Tg} (hlg : Function.Injective lg)
    (d : X → ℕ) (hd : ∑ x, d x = 2 ^ q) (φ : X → ℝ) (k : X → ℤ)
    (hφ : ∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)‖ ≤
      2 * Real.pi / 2 ^ (e + 4))
    (r : X → Fin K₂ → ZMod 2)
    (hl : ∀ x, lF (r x) = ivLeft en d (en x)) (hk : ∀ x, kF (r x) = k x)
    (hh : ∀ x, 0 < d x → hF (r x) = flagH (d x)) (hdF : ∀ x, 0 < d x → dF (r x) = d x)
    (hm : ∀ x, 0 < d x → |2 * Real.pi * (mF (r x) : ℝ) / 2 ^ (e + 6) - flagAngle (d x)| ≤
      (Real.pi + 1 / 8) / 2 ^ (e + 6))
    (G : T → GReg Tg K₁ K₂ (2 ^ q) → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin (2 ^ q), G t₁ ((tg₀, (0, (0, 0))), (t, false)) =
      Fin.append (code (lg (ivLabel en d hd t))) (r (ivLabel en d hd t)))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, false)) = Fin.append 0 (r x)) :
    (prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
        (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
        lF kF code t₁ t₂).queries = 2 ∧
    (prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
        (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
        lF kF code t₁ t₂).IsUnitary ∧
    ‖(prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
        (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
        lF kF code t₁ t₂).evalW G * ket (gClean tg₀) -
      ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x))‖ ≤
      (1 / 2 : ℝ) ^ e / 2 := by
  refine ⟨prepCircG_queries _ _ _ _ _ _ _ _, prepCircG_isUnitary _
    (kronecker_mem_unitary (hadAt_mem _ _) (Submonoid.one_mem _)) (fun _ => gateU_mem _ _ _ _)
    _ _ _ _ _, ?_⟩
  have hpi := Real.pi_pos
  -- the circuit against the phase-rounded target
  have h1 := prepCircG_approx (T := T) (Tg := Tg) (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) en
    (2 ^ (e + 4)) (hadAt_full_ket_zero q)
    (U := fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
    (fun w => gateU_mem _ _ _ _) (lF := lF) (kF := kF) code hinj hc₀ t₁ t₂ hlg d hd k r hl hk
    (ε := 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ (e + 6))) (by positivity)
    (fun x hx => by
      show ‖gateU q (hF (r x)) (dF (r x)) (2 * Real.pi * (mF (r x) : ℝ) / 2 ^ (e + 6)) *
        ket ((0 : Fin (2 ^ q)), false) - uStateF (2 ^ q) (d x) (d_le_sum' d hd x)‖ ≤ _
      rw [hh x hx, hdF x hx, uStateF]
      exact gateU_near hx (d_le_sum' d hd x) (hm x hx))
    G h₁ h₂
  -- the phase rounding
  have hQ0 : (0 : ℝ) < ((2 ^ q : ℕ) : ℝ) := by positivity
  have hsum : ∑ x, (d x : ℝ) / ((2 ^ q : ℕ) : ℝ) = 1 := by
    rw [← Finset.sum_div, ← Nat.cast_sum, hd, div_self hQ0.ne']
  have h2 : ‖∑ x, (binPhase (2 ^ (e + 4)) (k x) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x)) -
      ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x))‖ ≤
      2 * Real.pi / 2 ^ (e + 4) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_smul, ← sub_mul]
    refine Dense.norm_sum_smul_ket (fun x => gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x))
      (gClean_injective.comp hlg) _ (by positivity) ?_
    calc ∑ x, ‖(binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)) *
          ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)‖ ^ 2
        ≤ ∑ x, (2 * Real.pi / 2 ^ (e + 4)) ^ 2 * ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          have hdx0 : (0 : ℝ) ≤ (d x : ℝ) / ((2 ^ q : ℕ) : ℝ) := by positivity
          rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hdx0]
          rcases Nat.eq_zero_or_pos (d x) with h0 | hpos
          · rw [h0]; simp
          · have := hφ x hpos
            have h0 := norm_nonneg (binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I))
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 this 2) hdx0
      _ = (2 * Real.pi / 2 ^ (e + 4)) ^ 2 := by rw [← Finset.mul_sum, hsum, mul_one]
  have h3 := norm_sub_le_norm_sub_add_norm_sub
    ((prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
        (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
        lF kF code t₁ t₂).evalW G * ket (gClean tg₀))
    (∑ x, (binPhase (2 ^ (e + 4)) (k x) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x)))
    (∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x)))
  -- Eq. (intervalanglerounding): 2π/B + (3/2)(π + 1/8) 2^{-b_flag} < 2^{-e}/2
  have h4 : 2 * Real.pi / 2 ^ (e + 4) + 3 / 2 * ((Real.pi + 1 / 8) / 2 ^ (e + 6)) ≤
      (1 / 2 : ℝ) ^ e / 2 := by
    have hpi2 := Real.pi_lt_d2
    have h2e : (0 : ℝ) < 2 ^ e := by positivity
    rw [pow_add, pow_add, _root_.one_div_pow]
    have e1 : 2 * Real.pi / ((2 : ℝ) ^ e * 2 ^ 4) + 3 / 2 * ((Real.pi + 1 / 8) / (2 ^ e * 2 ^ 6)) =
        (19 / 128 * Real.pi + 3 / 1024) / 2 ^ e := by
      field_simp; ring
    have e2 : (1 : ℝ) / 2 ^ e / 2 = (1 / 2) / 2 ^ e := by ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) h2e.le
  have h5 : (prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
        (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
        lF kF code t₁ t₂).evalW G * ket (gClean tg₀) -
      ∑ x, (binPhase (2 ^ (e + 4)) (k x) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x)) = _ := rfl
  linarith [h1]

/-- **Lemma 4.1 in the manuscript's parameters**: requested error `η` with `2^{-e} ≤ η`
(`e = ⌈log₂(1/η)⌉`), the stored residue `flagRes (e+6) d_x`; error at most `η/2 ≤ η`. -/
theorem lemma_4_1_eta (q e : ℕ) {η : ℝ} (hη : (1 / 2 : ℝ) ^ e ≤ η)
    {hF dF mF lF : (Fin K₂ → ZMod 2) → ℕ} {kF : (Fin K₂ → ZMod 2) → ℤ}
    (code : Tg → (Fin K₁ → ZMod 2)) (hinj : Function.Injective code) {tg₀ : Tg}
    (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {lg : X → Tg} (hlg : Function.Injective lg)
    (d : X → ℕ) (hd : ∑ x, d x = 2 ^ q) (φ : X → ℝ) (k : X → ℤ)
    (hφ : ∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)‖ ≤
      2 * Real.pi / 2 ^ (e + 4))
    (r : X → Fin K₂ → ZMod 2)
    (hl : ∀ x, lF (r x) = ivLeft en d (en x)) (hk : ∀ x, kF (r x) = k x)
    (hh : ∀ x, 0 < d x → hF (r x) = flagH (d x)) (hdF : ∀ x, 0 < d x → dF (r x) = d x)
    (hm : ∀ x, 0 < d x → mF (r x) = flagRes (e + 6) (d x))
    (G : T → GReg Tg K₁ K₂ (2 ^ q) → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin (2 ^ q), G t₁ ((tg₀, (0, (0, 0))), (t, false)) =
      Fin.append (code (lg (ivLabel en d hd t))) (r (ivLabel en d hd t)))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, false)) = Fin.append 0 (r x)) :
    ‖(prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
        (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6)))
        lF kF code t₁ t₂).evalW G * ket (gClean tg₀) -
      ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x))‖ ≤ η / 2 := by
  have h := (lemma_4_1 en q e (hF := hF) (dF := dF) (mF := mF) (lF := lF) (kF := kF) code hinj hc₀ t₁ t₂ hlg d hd φ k hφ r hl hk hh hdF
    (fun x hx => by rw [hm x hx]; exact flagRes_err (by omega) hx) G h₁ h₂).2.2
  linarith

/-- The circuit of `lemma_4_1`: `q` Hadamards, the two lookups, and the interval unitaries read
from the record (width `hF`, length `dF`, flag residue `mF` in `e + 6` bits), phases in
`B = 2^{e+4}`. It does not depend on the lengths, the phases or the lookups' contents. -/
noncomputable def lemma41Circ (q e : ℕ) (hF dF mF lF : (Fin K₂ → ZMod 2) → ℕ)
    (kF : (Fin K₂ → ZMod 2) → ℤ) (code : Tg → (Fin K₁ → ZMod 2)) (t₁ t₂ : T) :
    WCirc T (K₁ + K₂) (GReg Tg K₁ K₂ (2 ^ q)) :=
  prepCircG (2 ^ (e + 4)) (hadAt q q ⊗ₖ (1 : Matrix Bool Bool ℂ))
    (fun w => gateU q (hF w) (dF w) (2 * Real.pi * (mF w : ℝ) / 2 ^ (e + 6))) lF kF code t₁ t₂

/-- **Lemma 4.1 with two queries to a single Boolean oracle**: the compiled circuit
(`compile`, one Boolean query per lookup) with the tagged oracle `tagOracle G` of the two lookups
maps the clean register (word buffer, tag and response included) to within `2^{-e}/2` of
`∑_x e^{iφ_x} √(d_x/Q) |x⟩|0⟩_work`. -/
theorem lemma_4_1_bool [Fintype T] [DecidableEq T] (q e : ℕ)
    {hF dF mF lF : (Fin K₂ → ZMod 2) → ℕ} {kF : (Fin K₂ → ZMod 2) → ℤ}
    (code : Tg → (Fin K₁ → ZMod 2)) (hinj : Function.Injective code) {tg₀ : Tg}
    (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {lg : X → Tg} (hlg : Function.Injective lg)
    (d : X → ℕ) (hd : ∑ x, d x = 2 ^ q) (φ : X → ℝ) (k : X → ℤ)
    (hφ : ∀ x, 0 < d x → ‖binPhase (2 ^ (e + 4)) (k x) - Complex.exp (φ x * Complex.I)‖ ≤
      2 * Real.pi / 2 ^ (e + 4))
    (r : X → Fin K₂ → ZMod 2)
    (hl : ∀ x, lF (r x) = ivLeft en d (en x)) (hk : ∀ x, kF (r x) = k x)
    (hh : ∀ x, 0 < d x → hF (r x) = flagH (d x)) (hdF : ∀ x, 0 < d x → dF (r x) = d x)
    (hm : ∀ x, 0 < d x → |2 * Real.pi * (mF (r x) : ℝ) / 2 ^ (e + 6) - flagAngle (d x)| ≤
      (Real.pi + 1 / 8) / 2 ^ (e + 6))
    (G : T → GReg Tg K₁ K₂ (2 ^ q) → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ t : Fin (2 ^ q), G t₁ ((tg₀, (0, (0, 0))), (t, false)) =
      Fin.append (code (lg (ivLabel en d hd t))) (r (ivLabel en d hd t)))
    (h₂ : ∀ x, G t₂ ((tg₀, (code (lg x), (0, 0))), (0, false)) = Fin.append 0 (r x)) :
    (compile (lemma41Circ q e hF dF mF lF kF code t₁ t₂)).queries = 2 ∧
    (compile (lemma41Circ q e hF dF mF lF kF code t₁ t₂)).IsUnitary ∧
    ‖(compile (lemma41Circ q e hF dF mF lF kF code t₁ t₂)).eval (tagOracle G) *
        ket (cleanPt (gClean tg₀)) -
      ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (cleanPt (T := T) (K := K₁ + K₂) (gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x)))‖ ≤
      (1 / 2 : ℝ) ^ e / 2 := by
  obtain ⟨hq, hu, h⟩ := lemma_4_1 en q e (hF := hF) (dF := dF) (mF := mF) (lF := lF) (kF := kF)
    code hinj hc₀ t₁ t₂ hlg d hd φ k hφ r hl hk hh hdF hm G h₁ h₂
  refine ⟨by rw [queries_compile]; exact hq, isUnitary_compile hu, ?_⟩
  have h1 := compile_correct G (lemma41Circ q e hF dF mF lF kF code t₁ t₂)
  have e1 : ∀ z : GReg Tg K₁ K₂ (2 ^ q),
      cleanEmb (T := T) (K := K₁ + K₂) * ket z = ket (cleanPt z) := by
    intro z
    ext p u
    simp only [cleanEmb, basisEmb, ket, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have e2 : ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (cleanPt (T := T) (K := K₁ + K₂) (gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x))) =
      cleanEmb (T := T) (K := K₁ + K₂) * ∑ x, (Complex.exp (φ x * Complex.I) *
        ((Real.sqrt ((d x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x)) := by
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.mul_smul, e1]
  rw [← e1, e2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← Matrix.mul_sub]
  rw [show cleanEmb (T := T) (K := K₁ + K₂) =
    basisEmb (cleanPt (T := T) (K := K₁ + K₂) (Y := GReg Tg K₁ K₂ (2 ^ q))) from rfl,
    norm_isometry_mul (basisEmb_isometry cleanPt_injective)]
  exact h

omit [DecidableEq Tg] in
/--
 **The register of `lemma_4_1_bool` has `O(q + K₁ + K₂)` qubits**: with word buffer, tag,
response and flag, at most `2^{3K₁ + 2K₂ + q + ⌈log₂(|T|+1)⌉ + ⌈log₂ |Tg|⌉ + 2}` basis states.
-/
theorem card_lemma41_reg [Fintype T] (q : ℕ) :
    Fintype.card (CReg T (K₁ + K₂) (GReg Tg K₁ K₂ (2 ^ q))) =
      2 ^ (K₁ + K₂) * ((Fintype.card T + 1) *
        (Fintype.card Tg * (2 ^ K₁ * (2 ^ K₂ * 2 ^ K₁)) * (2 ^ q * 2))) * 2 := by
  rw [show Fintype.card (CReg T (K₁ + K₂) (GReg Tg K₁ K₂ (2 ^ q))) =
      Fintype.card ((((Fin (K₁ + K₂) → ZMod 2) × (Option T × GReg Tg K₁ K₂ (2 ^ q))) ×
        ZMod 2) × Unit)
    from Fintype.card_congr (Equiv.refl _)]
  simp only [Fintype.card_prod, card_word, Fintype.card_option, Fintype.card_bool, ZMod.card,
    Fintype.card_fin, Fintype.card_unit, mul_one]

theorem ketC_sub' {Γ κ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype κ] (γ : Γ)
    (v w : Matrix κ Unit ℂ) : ketC γ (v - w) = ketC γ v - ketC γ w := by
  ext p u; simp only [ketC, Matrix.of_apply, Matrix.sub_apply]; split_ifs <;> simp

/--
 **Lemma 4.1 uniformly in a preserved control `c`**: the lengths, phases and records
may depend on `c`; ONE circuit (`lemma41Circ` lifted to the register with the control, which no
gate changes) and ONE word assignment `G` (the lookups read `c` in place) serve all `c`, and on
every superposition `∑_c a_c |c⟩|clean⟩`, `∑ |a_c|² ≤ 1`, the error is at most `2^{-e}/2`: the
branches of different controls are orthogonal, so the error is the largest branch error.
-/
theorem lemma_4_1_ctrl {Cc : Type*} [Fintype Cc] [DecidableEq Cc] (q e : ℕ)
    {hF dF mF lF : (Fin K₂ → ZMod 2) → ℕ} {kF : (Fin K₂ → ZMod 2) → ℤ}
    (code : Tg → (Fin K₁ → ZMod 2)) (hinj : Function.Injective code) {tg₀ : Tg}
    (hc₀ : code tg₀ = 0) (t₁ t₂ : T) {lg : X → Tg} (hlg : Function.Injective lg)
    (d : Cc → X → ℕ) (hd : ∀ c, ∑ x, d c x = 2 ^ q) (φ : Cc → X → ℝ) (k : Cc → X → ℤ)
    (hφ : ∀ c x, 0 < d c x →
      ‖binPhase (2 ^ (e + 4)) (k c x) - Complex.exp (φ c x * Complex.I)‖ ≤
        2 * Real.pi / 2 ^ (e + 4))
    (r : Cc → X → Fin K₂ → ZMod 2)
    (hl : ∀ c x, lF (r c x) = ivLeft en (d c) (en x)) (hk : ∀ c x, kF (r c x) = k c x)
    (hh : ∀ c x, 0 < d c x → hF (r c x) = flagH (d c x))
    (hdF : ∀ c x, 0 < d c x → dF (r c x) = d c x)
    (hm : ∀ c x, 0 < d c x →
      |2 * Real.pi * (mF (r c x) : ℝ) / 2 ^ (e + 6) - flagAngle (d c x)| ≤
        (Real.pi + 1 / 8) / 2 ^ (e + 6))
    (G : T → Cc × GReg Tg K₁ K₂ (2 ^ q) → Fin (K₁ + K₂) → ZMod 2)
    (h₁ : ∀ c (t : Fin (2 ^ q)), G t₁ (c, ((tg₀, (0, (0, 0))), (t, false))) =
      Fin.append (code (lg (ivLabel en (d c) (hd c) t))) (r c (ivLabel en (d c) (hd c) t)))
    (h₂ : ∀ c x, G t₂ (c, ((tg₀, (code (lg x), (0, 0))), (0, false))) = Fin.append 0 (r c x))
    (a : Cc → ℂ) (ha : ∑ c, ‖a c‖ ^ 2 ≤ 1) :
    ((lemma41Circ q e hF dF mF lF kF code t₁ t₂).lift
        (Equiv.refl (Cc × GReg Tg K₁ K₂ (2 ^ q)))).queries = 2 ∧
    ‖((lemma41Circ q e hF dF mF lF kF code t₁ t₂).lift
        (Equiv.refl (Cc × GReg Tg K₁ K₂ (2 ^ q)))).evalW G *
          ∑ c, a c • ket (c, gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) tg₀) -
      ∑ c, a c • ∑ x, (Complex.exp (φ c x * Complex.I) *
        ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (c, gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x))‖ ≤ (1 / 2 : ℝ) ^ e / 2 := by
  refine ⟨by rw [WCirc.queries_lift]; exact prepCircG_queries _ _ _ _ _ _ _ _, ?_⟩
  have key : ∀ c, ‖(lemma41Circ q e hF dF mF lF kF code t₁ t₂).evalW (fun t y' => G t (c, y')) *
        ket (gClean tg₀) -
      ∑ x, (Complex.exp (φ c x * Complex.I) *
        ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x))‖ ≤
      (1 / 2 : ℝ) ^ e / 2 := fun c =>
    (lemma_4_1 en q e (hF := hF) (dF := dF) (mF := mF) (lF := lF) (kF := kF) code hinj hc₀ t₁ t₂
      hlg (d c) (hd c) (φ c) (k c) (hφ c) (r c) (hl c) (hk c) (hh c) (hdF c) (hm c)
      (fun t y' => G t (c, y')) (h₁ c) (h₂ c)).2.2
  rw [WCirc.evalW_lift]
  have hsub : ∀ N : Matrix (Cc × GReg Tg K₁ K₂ (2 ^ q)) (Cc × GReg Tg K₁ K₂ (2 ^ q)) ℂ,
      N.submatrix (Equiv.refl (Cc × GReg Tg K₁ K₂ (2 ^ q))) (Equiv.refl _) = N := fun N => rfl
  rw [hsub]
  have E : (ctrl fun σ : Cc => (lemma41Circ q e hF dF mF lF kF code t₁ t₂).evalW
        (fun t y' => G t ((Equiv.refl (Cc × GReg Tg K₁ K₂ (2 ^ q))).symm (σ, y')))) *
          ∑ c, a c • ket (c, gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) tg₀) -
      ∑ c, a c • ∑ x, (Complex.exp (φ c x * Complex.I) *
        ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) •
          ket (c, gClean (K₁ := K₁) (K₂ := K₂) (Q := 2 ^ q) (lg x)) =
      ∑ c, ketC c (a c • ((lemma41Circ q e hF dF mF lF kF code t₁ t₂).evalW
          (fun t y' => G t (c, y')) * ket (gClean tg₀) -
        ∑ x, (Complex.exp (φ c x * Complex.I) *
          ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x)))) := by
    rw [Matrix.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_smul, ket_pair, ctrl_mul_ketC, ketC_smul, ketC_sub', smul_sub, ketC_sum]
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ketC_smul, ket_pair]
  rw [E]
  refine norm_sum_ketC_le id Function.injective_id _ (by positivity) ?_
  have he0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ e / 2 := by positivity
  calc ∑ c, ‖a c • ((lemma41Circ q e hF dF mF lF kF code t₁ t₂).evalW
          (fun t y' => G t (c, y')) * ket (gClean tg₀) -
        ∑ x, (Complex.exp (φ c x * Complex.I) *
          ((Real.sqrt ((d c x : ℝ) / ((2 ^ q : ℕ) : ℝ)) : ℝ) : ℂ)) • ket (gClean (lg x)))‖ ^ 2
      ≤ ∑ c, ‖a c‖ ^ 2 * ((1 / 2 : ℝ) ^ e / 2) ^ 2 := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [norm_smul, mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (key c) 2) (by positivity)
    _ = (∑ c, ‖a c‖ ^ 2) * ((1 / 2 : ℝ) ^ e / 2) ^ 2 := by rw [Finset.sum_mul]
    _ ≤ ((1 / 2 : ℝ) ^ e / 2) ^ 2 := by nlinarith [sq_nonneg ((1 / 2 : ℝ) ^ e / 2)]

end Lemma41



end LinearQuerySynthesis
