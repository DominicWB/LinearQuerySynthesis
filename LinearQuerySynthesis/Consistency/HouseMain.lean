import LinearQuerySynthesis.Consistency.HouseCircuit
import LinearQuerySynthesis.Consistency.HouseQRRun

/-!
# Proposition G.1: error, query and qubit clauses (`householder_synthesis`)

Proves the error, query, and qubit clauses of Proposition G.1 (`prop:householder`):
the input is within `ε / (64 N)` of `U` in operator norm (`norm_le_card_mul_of_entry_le`);
fixed-point QR at `t = p + 3 n + 16` bits (`qrRun_spec` in
`LinearQuerySynthesis/Consistency/HouseQRRun.lean`) produces an upper-triangular `R` and stored
vectors with `‖Q_H R - U‖ ≤ ε / (32 N)`; the diagonal of `R` is nonzero; the Householder circuit
(`hhCirc_error`, `LinearQuerySynthesis/Consistency/HouseCircuit.lean`) realises
`Q_H diag(R_ii / |R_ii|)` to `4 N · 2^{-e} + 2^{-e} / 2` with rounded unit vectors
(`Dense.round_input`) and phase residues (`angleIdx_err`, `Dense.phase_budget`); and the diagonal
stage costs `√2 N (2 δ + δ²) + δ` (`triangular_remainder_error`). With `e = p + n + 6` the total
error is at most `0.2 ε` on standard Lean axioms.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

/-! ### Auxiliary facts -/

section Aux

variable {N : ℕ}

/-- Normalising a nonzero vector gives a unit vector. -/
theorem hh_normalize_unit {w : Fin N → ℂ} (hS : 0 < ∑ i, ‖w i‖ ^ 2) :
    ∑ i, ‖w i / (Real.sqrt (∑ i, ‖w i‖ ^ 2) : ℂ)‖ ^ 2 = 1 := by
  simp only [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, ← Finset.sum_div]
  rw [Real.sq_sqrt hS.le, div_self hS.ne']

/-- The reflection about a nonzero vector equals the reflection about its normalisation. -/
theorem hh_refl_normalize {w : Fin N → ℂ} (hS : 0 < ∑ i, ‖w i‖ ^ 2) :
    refl (fun i => w i / (Real.sqrt (∑ i, ‖w i‖ ^ 2) : ℂ)) = refl w := by
  have h1 := hh_normalize_unit hS
  set S := ∑ i, ‖w i‖ ^ 2 with hSdef
  have hs : (Real.sqrt S : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hS).ne'
  have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hss : (Real.sqrt S : ℂ) * (Real.sqrt S : ℂ) = (S : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hS.le]
  have hst : star ((Real.sqrt S : ℝ) : ℂ) = ((Real.sqrt S : ℝ) : ℂ) := Complex.conj_ofReal _
  ext i j
  have key : w i / (Real.sqrt S : ℂ) * star (w j / (Real.sqrt S : ℂ)) = w i * star (w j) / (S : ℂ) := by
    rw [star_div₀, hst, div_mul_div_comm, hss]
  simp only [refl, h1, ← hSdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  rw [key]
  push_cast
  ring

/-- `‖R†R - 1‖ ≤ 2δ + δ²` when `‖QR - U‖ ≤ δ` with `Q, U` unitary (the first steps of the proof of
`triangular_remainder_error`, copied). -/
theorem hh_RR_bound {Q R U : Matrix (Fin N) (Fin N) ℂ} (hQ : Q ∈ unitaryGroup (Fin N) ℂ)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) {δ : ℝ} (hδ : ‖Q * R - U‖ ≤ δ) :
    ‖Rᴴ * R - 1‖ ≤ 2 * δ + δ ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hQQ : Qᴴ * Q = 1 := by simpa [star_eq_conjTranspose] using hQ.1
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
  set Δ := Q * R - U with hΔ
  have hQR : Q * R = U + Δ := by rw [hΔ]; abel
  have hE : Rᴴ * R - 1 = Uᴴ * Δ + Δᴴ * U + Δᴴ * Δ := by
    have h1 : Rᴴ * R = (Q * R)ᴴ * (Q * R) := by
      rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQQ, Matrix.one_mul]
    rw [h1, hQR, conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hUU]
    abel
  have hU1 : ‖U‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hU
  have hUh1 : ‖Uᴴ‖ ≤ 1 := by rw [norm_conjTranspose']; exact hU1
  have hΔh : ‖Δᴴ‖ ≤ δ := by rw [norm_conjTranspose']; exact hδ
  rw [hE]
  have a1 : ‖Uᴴ * Δ‖ ≤ 1 * δ :=
    (norm_mul_le' _ _).trans (mul_le_mul hUh1 hδ (norm_nonneg _) zero_le_one)
  have a2 : ‖Δᴴ * U‖ ≤ δ * 1 := (norm_mul_le' _ _).trans (mul_le_mul hΔh hU1 (norm_nonneg _) hδ0)
  have a3 : ‖Δᴴ * Δ‖ ≤ δ * δ := (norm_mul_le' _ _).trans (mul_le_mul hΔh hδ (norm_nonneg _) hδ0)
  have := norm_add₃_le (a := Uᴴ * Δ) (b := Δᴴ * U) (c := Δᴴ * Δ)
  nlinarith

/-- The diagonal of the triangular factor is nonzero (`R` is invertible). -/
theorem hh_diag_ne_zero {Q R U : Matrix (Fin N) (Fin N) ℂ} (hQ : Q ∈ unitaryGroup (Fin N) ℂ)
    (hU : U ∈ unitaryGroup (Fin N) ℂ) (hup : R.BlockTriangular id) {δ : ℝ}
    (hδ : ‖Q * R - U‖ ≤ δ) (hδ5 : δ ≤ 1 / 5) (i : Fin N) : R i i ≠ 0 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hE := hh_RR_bound hQ hU hδ
  have hE2 : ‖Rᴴ * R - 1‖ ≤ 1 / 2 := by nlinarith
  obtain ⟨hR, -, -⟩ := triangular_inverse_norm hE2
  rw [Matrix.det_of_isUpperTriangular hup] at hR
  exact Finset.prod_ne_zero_iff.1 hR.ne_zero i (Finset.mem_univ i)

/-- The comparison product of stored vectors of positive norm is unitary. -/
theorem hh_qH_mem (V : Matrix (Fin N) (Fin N) QC) (hV : ∀ j, 0 < ∑ i, ‖QC.toC (V i j)‖ ^ 2) :
    qH V ∈ unitaryGroup (Fin N) ℂ := by
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
  rw [← hh_refl_normalize (hV j)]
  exact hh_refl_mem (hh_normalize_unit (hV j))

end Aux

/-! ### Proposition G.1 -/

section Main

open _root_.LinearQuerySynthesis.Dense

/-- The numbers of the budget: with `e = p + n + 6`, `N·2^{-e} = ε/64` and `ε = 2^{-p} ≤ 1/2`. -/
theorem hh_numbers (n p : ℕ) (hp : 1 ≤ p) :
    (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ hhE n p = (1 / 2 : ℝ) ^ p / 64 ∧
      (1 / 2 : ℝ) ^ hhE n p ≤ (1 / 2 : ℝ) ^ p / 64 ∧ (1 / 2 : ℝ) ^ p ≤ 1 / 2 := by
  have h2n : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hNA : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ hhE n p = (1 / 2 : ℝ) ^ p / 64 := by
    rw [hhE, pow_add, pow_add]
    calc (2 : ℝ) ^ n * ((1 / 2) ^ p * (1 / 2) ^ n * (1 / 2) ^ 6) =
        (1 / 2) ^ p * ((2 : ℝ) ^ n * (1 / 2) ^ n) * (1 / 2) ^ 6 := by ring
      _ = _ := by rw [h2n]; ring
  refine ⟨hNA, ?_, ?_⟩
  · have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ hhE n p := by positivity
    nlinarith
  · calc (1 / 2 : ℝ) ^ p ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hp
      _ = 1 / 2 := by norm_num

/-- **The error clause of Proposition G.1 from the guarantee of the fixed-point QR** (ms
l.2343-2353, Eq. (G.16)): if the stored triangular factor `R` is upper triangular, every stored
vector is nonzero, and `‖Q_H R - U‖ ≤ K·2^{-e}` with `K ≤ 12` (the QR analysis gives `K = 2`:
`δ + c_QR N² 2^{-t}` with `δ, c_QR N² 2^{-t} ≤ 2^{-e}`), then the circuit is within `ε` of `U` on
the clean workspace. The slack in `K` keeps the clause valid for any `c_QR ≤ 11·2^{10}` at the same
working precision. -/
theorem householder_error_of_qr (n p : ℕ) (hp : 1 ≤ p) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    {K : ℝ} (hK0 : 0 ≤ K) (hK : K ≤ 12)
    (hup : (cm (qrRun (hhT n p) Uin).M).BlockTriangular id)
    (hVpos : ∀ j, 0 < ∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2)
    (hQR : ‖qH (qrRun (hhT n p) Uin).V * cm (qrRun (hhT n p) Uin).M - U‖ ≤
      K * (1 / 2 : ℝ) ^ hhE n p) :
    ‖(hhCirc (2 ^ n) (hhE n p)).eval
          (hhOracle (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin)) *
        hhEmb (2 ^ n) (hhE n p) - hhEmb (2 ^ n) (hhE n p) * U‖ ≤ (1 / 2 : ℝ) ^ p := by
  have hNcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  obtain ⟨hNA, hAle, hε1⟩ := hh_numbers n p hp
  set ε : ℝ := (1 / 2 : ℝ) ^ p with hε
  set A : ℝ := (1 / 2 : ℝ) ^ hhE n p with hA
  have hε0 : 0 < ε := by positivity
  have hA0 : 0 < A := by positivity
  set R := cm (qrRun (hhT n p) Uin).M with hRdef
  set Q := qH (qrRun (hhT n p) Uin).V with hQdef
  have hQ : Q ∈ unitaryGroup _ ℂ := hh_qH_mem _ hVpos
  have hKA : K * A ≤ 3 / 32 := by
    have : K * A ≤ 12 * (1 / 128) := mul_le_mul hK (by linarith) hA0.le (by norm_num)
    linarith
  have hδ5 : K * A ≤ 1 / 5 := by linarith
  have hRne := hh_diag_ne_zero hQ hU hup hQR hδ5
  have hTri := triangular_remainder_error hQ hU hup hQR hδ5
  -- the phases (the angle search on the diagonal of `R`)
  have hφ : ∀ x, ‖binPhase (Bn (hhE n p)) (((hhPhases n p Uin x : ℕ)) : ℤ) -
      R x x / (‖R x x‖ : ℂ)‖ ≤ A / 2 := by
    intro x
    have hz : (qrRun (hhT n p) Uin).M x x ≠ 0 := fun h => hRne x (by rw [hRdef, cm_apply, h, QC.toC_zero])
    have hk : ((hhPhases n p Uin x : ℕ)) =
        angleIdx (prec (hhE n p)) (bP (hhE n p)) ((qrRun (hhT n p) Uin).M x x) := by
      rw [hhPhases, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (by unfold angleIdx; exact Nat.mod_lt _ (by positivity))
    have hprec : 7 ≤ prec (hhE n p) := by unfold prec; omega
    have hb : 1 ≤ bP (hhE n p) := by unfold bP; omega
    have hε1' : 28 * (1 / 2 : ℝ) ^ prec (hhE n p) ≤ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ prec (hhE n p) ≤ (1 / 2) ^ 18 := pow_le_pow_of_le_one (by norm_num)
        (by norm_num) (by unfold prec; omega)
      norm_num at this ⊢; linarith
    have hpb := Dense.phase_budget (hhE n p)
    have hbε : ((bP (hhE n p) - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ prec (hhE n p))) ≤
        Real.pi / 8 := by
      have hpi := Real.pi_gt_three
      have h0 : 0 ≤ Real.pi / 2 ^ bP (hhE n p) := by positivity
      have hr' : (1 / 2 : ℝ) ^ (hhE n p) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    have := angleIdx_err hprec hb hz hbε hε1'
    rw [hk]
    calc _ = ‖binPhase (2 ^ bP (hhE n p)) (angleIdx (prec (hhE n p)) (bP (hhE n p))
            ((qrRun (hhT n p) Uin).M x x) : ℕ) - QC.toC ((qrRun (hhT n p) Uin).M x x) /
            ((‖QC.toC ((qrRun (hhT n p) Uin).M x x)‖ : ℝ) : ℂ)‖ := rfl
      _ ≤ _ := this
      _ ≤ A / 2 := by rw [hA]; linarith
  -- the supplied unit vectors (the normalised stored vectors, `Dense.round_input`)
  set w : Fin (2 ^ n) → Fin (2 ^ n) → ℂ := fun j i => QC.toC ((qrRun (hhT n p) Uin).V i j) with hw
  let v : Fin (2 ^ n + 1) → Fin (2 ^ n) → ℂ := fun σ x =>
    if h : (σ : ℕ) = 0 then 0 else
      w ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩ x /
        (Real.sqrt (∑ i, ‖w ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩ i‖ ^ 2) : ℂ)
  have hvj : ∀ (σ : Fin (2 ^ n + 1)) (j : Fin (2 ^ n)), (j : ℕ) = 2 ^ n - (σ : ℕ) → (σ : ℕ) ≠ 0 →
      v σ = fun x => w j x / (Real.sqrt (∑ i, ‖w j i‖ ^ 2) : ℂ) := by
    intro σ j hj hσ
    have hj' : (⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩ : Fin (2 ^ n)) = j := Fin.ext hj.symm
    funext x
    simp only [v, hσ, ↓reduceDIte]
    rw [hj']
  have hσj : ∀ σ : Fin (2 ^ n + 1), (σ : ℕ) ≠ 0 →
      ∃ j : Fin (2 ^ n), (j : ℕ) = 2 ^ n - (σ : ℕ) :=
    fun σ hσ => ⟨⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩, rfl⟩
  have hv : ∀ σ, σ ≠ 0 → ∑ x, ‖v σ x‖ ^ 2 = 1 := by
    intro σ hσ
    have hσ' : (σ : ℕ) ≠ 0 := fun h => hσ (Fin.ext h)
    obtain ⟨j, hj⟩ := hσj σ hσ'
    rw [hvj σ j hj hσ']
    exact hh_normalize_unit (hVpos j)
  have hy : ∀ σ, σ ≠ 0 → ∑ x, ‖QC.toC (hhVecs n p Uin σ x) - v σ x‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 := by
    intro σ hσ
    have hσ' : (σ : ℕ) ≠ 0 := fun h => hσ (Fin.ext h)
    have hvec : ∀ x, hhVecs n p Uin σ x = roundC (bIn (2 ^ n) (hhE n p)) (v σ x) := fun x => by
      simp only [hhVecs, v, hσ', ↓reduceDIte]
      rfl
    simp only [hvec]
    exact (round_input (2 ^ n) (hhE n p) (v σ) (hv σ hσ)).2
  -- the reflections of the circuit are those of the comparison product
  have hPv : ((List.finRange (2 ^ n)).reverse.map fun j : Fin (2 ^ n) => refl (v j.succ)).prod =
      Q := by
    rw [List.finRange_reverse, List.map_map, hQdef, qH]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    have hσ' : ((Fin.rev j).succ : ℕ) ≠ 0 := by simp
    have hj : (j : ℕ) = 2 ^ n - ((Fin.rev j).succ : ℕ) := by
      rw [Fin.val_succ, Fin.val_rev]; have := j.2; omega
    simp only [Function.comp]
    rw [hvj _ j hj hσ', hh_refl_normalize (hVpos j)]
  have hErr := hhCirc_error (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin) v hv hy
    (fun x => R x x / (‖R x x‖ : ℂ)) hφ
  rw [hPv] at hErr
  -- the total (Eq. (G.16))
  have hEmb : (hhEmb (2 ^ n) (hhE n p))ᴴ * hhEmb (2 ^ n) (hhE n p) = 1 := by
    exact basisEmb_isometry fun x x' h =>
      congrArg (fun r : HReg (2 ^ n) (hhE n p) => r.2.1.1) (cleanPt_injective h)
  have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hD : Real.sqrt 2 * ((2 ^ n : ℕ) : ℝ) * (2 * (K * A) + (K * A) ^ 2) =
      Real.sqrt 2 * (ε / 64) * (K * (2 + K * A)) := by
    rw [hNcast]
    calc Real.sqrt 2 * (2 : ℝ) ^ n * (2 * (K * A) + (K * A) ^ 2) =
        Real.sqrt 2 * ((2 : ℝ) ^ n * A) * (K * (2 + K * A)) := by ring
      _ = _ := by rw [hNA]
  have h3 : Real.sqrt 2 * (ε / 64) * (K * (2 + K * A)) ≤ (3 / 2) * (ε / 64) * (12 * (67 / 32)) := by
    have hin : K * (2 + K * A) ≤ 12 * (67 / 32) :=
      mul_le_mul hK (by linarith) (by positivity) (by norm_num)
    have hsε : Real.sqrt 2 * (ε / 64) ≤ (3 / 2) * (ε / 64) :=
      mul_le_mul_of_nonneg_right hs2 (by positivity)
    exact mul_le_mul hsε hin (by positivity) (by positivity)
  have hKA' : K * A ≤ 12 * (ε / 64) := mul_le_mul hK hAle hA0.le (by norm_num)
  have h4 : 4 * ((2 ^ n : ℕ) : ℝ) * A = ε / 16 := by rw [hNcast, mul_assoc, hNA]; ring
  calc _ ≤ ‖(hhCirc (2 ^ n) (hhE n p)).eval
            (hhOracle (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin)) *
          hhEmb (2 ^ n) (hhE n p) - hhEmb (2 ^ n) (hhE n p) *
            (Q * diagonal fun x => R x x / (‖R x x‖ : ℂ))‖ +
        ‖hhEmb (2 ^ n) (hhE n p) * (Q * diagonal fun x => R x x / (‖R x x‖ : ℂ)) -
          hhEmb (2 ^ n) (hhE n p) * U‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(hhCirc (2 ^ n) (hhE n p)).eval
            (hhOracle (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin)) *
          hhEmb (2 ^ n) (hhE n p) - hhEmb (2 ^ n) (hhE n p) *
            (Q * diagonal fun x => R x x / (‖R x x‖ : ℂ))‖ +
        ‖Q * (diagonal fun x => R x x / (‖R x x‖ : ℂ)) - U‖ := by
        rw [← Matrix.mul_sub, norm_isometry_mul hEmb]
    _ ≤ (4 * ((2 ^ n : ℕ) : ℝ) * A + A / 2) +
        (Real.sqrt 2 * ((2 ^ n : ℕ) : ℝ) * (2 * (K * A) + (K * A) ^ 2) + K * A) :=
        add_le_add hErr hTri
    _ ≤ ε := by rw [hD, h4]; linarith

/-- **Proposition G.1 (`prop:householder`), error, query and qubit clauses** (ms l.2200-2210:
"an entrywise input-error bound of at most `cε/N²` suffices for a deterministic compiler to
construct one Boolean oracle and a target-independent quantum oracle circuit satisfying
`‖Ũ J - J U‖ ≤ ε` … The circuit uses `O(N)` Boolean queries and `O(n+p)` qubits, including the
work and oracle registers").  Here `ε = 2^{-p}`, `p ≥ 1` (`0 < ε ≤ 1/2`), the absolute constant is
`c = 1/64`, the circuit `hhCirc` depends on `(n, p)` only, the number of queries is `4N + 2`, and
the register has at most `2^{22n + 12p + 128}` states.

No hypothesis beyond the manuscript's: `U` unitary and the entrywise input bound. -/
theorem householder_synthesis (n p : ℕ) (hp : 1 ≤ p) (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hin : ∀ i j, ‖QC.toC (Uin i j) - U i j‖ ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) :
    (hhCirc (2 ^ n) (hhE n p)).queries = 4 * 2 ^ n + 2 ∧ (hhCirc (2 ^ n) (hhE n p)).IsUnitary ∧
      Fintype.card (CReg Bool (K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p)) (HReg (2 ^ n) (hhE n p))) ≤
        2 ^ (22 * n + 12 * p + 128) ∧
      ‖(hhCirc (2 ^ n) (hhE n p)).eval
            (hhOracle (2 ^ n) (hhE n p) (hhVecs n p Uin) (hhPhases n p Uin)) *
          hhEmb (2 ^ n) (hhE n p) - hhEmb (2 ^ n) (hhE n p) * U‖ ≤ (1 / 2 : ℝ) ^ p := by
  obtain ⟨hq, hun⟩ := hhCirc_queries (2 ^ n) (hhE n p)
  refine ⟨hq, hun, ?_, ?_⟩
  · refine (hhCirc_card (2 ^ n) (hhE n p)).trans (le_of_eq ?_)
    rw [Nat.clog_pow 2 n (by norm_num), hhE]; congr 1; ring
  have hN0 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hNcast : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
  have h2n : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨hNA, hAle, hε1⟩ := hh_numbers n p hp
  set ε : ℝ := (1 / 2 : ℝ) ^ p with hε
  set A : ℝ := (1 / 2 : ℝ) ^ hhE n p with hA
  -- the input error: `‖Uin - U‖ ≤ N · ε/(64N²) = 2^{-e}`
  have hδ0 : ‖cm Uin - U‖ ≤ A := by
    have h := norm_le_card_mul_of_entry_le (M := cm Uin - U)
      (h := (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) (by positivity)
      (fun i j => by simpa only [Matrix.sub_apply, cm_apply] using hin i j)
    refine h.trans (le_of_eq ?_)
    rw [hNcast, ← hε]
    field_simp
    linarith [hNA]
  -- fixed-point QR error budget (`qrRun_spec`): `c_QR N² 2^{-t} = 2^{-e}` at `t = p + 3n + 16`
  have htA : 2 ^ 10 * ((2 ^ n : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ hhT n p = A := by
    rw [hNcast, hA, hhT, hhE]
    have h2 : (1 / 2 : ℝ) ^ (p + 3 * n + 16) =
        (1 / 2) ^ (p + n + 6) * ((1 / 2) ^ n) ^ 2 * (1 / 2) ^ 10 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [h2]
    calc (2 : ℝ) ^ 10 * ((2 : ℝ) ^ n) ^ 2 * ((1 / 2) ^ (p + n + 6) * ((1 / 2) ^ n) ^ 2 * (1 / 2) ^ 10) =
        (1 / 2) ^ (p + n + 6) * ((2 : ℝ) ^ n * (1 / 2) ^ n) ^ 2 * ((2 : ℝ) ^ 10 * (1 / 2) ^ 10) := by
          ring
      _ = _ := by rw [h2n]; norm_num
  have hA4 : A ≤ 1 / 4 := by linarith
  obtain ⟨hup, hV, hQR⟩ := qrRun_spec Uin hU hδ0 hA4 (by rw [htA]; exact hA4)
  rw [htA, ← two_mul] at hQR
  exact householder_error_of_qr n p hp U hU Uin (by norm_num) (by norm_num) hup
    (fun j => by linarith [(hV j).1]) hQR

end Main

end Householder

end LinearQuerySynthesis
