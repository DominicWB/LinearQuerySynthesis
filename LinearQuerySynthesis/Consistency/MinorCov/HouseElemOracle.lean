import LinearQuerySynthesis.Consistency.MinorCov.HouseElemCirc
import LinearQuerySynthesis.Consistency.MinorCov.DenseLinRawCircuit
import LinearQuerySynthesis.Consistency.HouseQRCostMain
import LinearQuerySynthesis.Consistency.HouseHH2a
import LinearQuerySynthesis.Consistency.DenseGenerator

set_option autoImplicit false
set_option synthInstance.maxSize 8192

/-!
# Elementary-gate Householder synthesis, Boolean oracle, and classical compilation (Proposition G.1)

Completes the full end-to-end Proposition G.1 statement on top of `MinorCov.HouseElemCirc` and
`MinorCov.DenseLinRawCircuit`:

1. **Computable normalized Householder vectors** `hhVecsComp n p Uin` computed directly from the
   fixed-point QR columns `(qrRun (hhT n p) Uin).V` via `Householder.sqrtG` and `Exec.rndC` at
   precision `hhNormB n p = hhE n p + n + 12`, together with `hhVecsComp_approx_of_bounds` (under
   QR column squared-norm bounds in `[1/16, 16]` and `σ ≠ 0`: `ℓ²` error `≤ 2^{-hhE n p} / 10` from `hhNormVecs n p Uin` and `Bd (2 ^ hhNormB n p) 2`).
2. **Raw-wire straight-line Boolean circuit** `hhBoolCirc n p Uin : List SLC.Gt` operating directly
   on the physical query wires `Fin (KD) ⊕ (Fin (n + 2) ⊕ (WDL ⊕ PRef))` of `WHH n p`, reusing
   `denseCircCore` across the `2^n` reflection steps and `eqGt`/`parGt` at step `0`, with:
   * size `≤ 20000 * (2 ^ n) ^ 2 * (n + p + 1)` gates (independent of `Uin`);
   * exact indexed bit-cost evaluation via `Refined.BitEval.evalBits` returning
     `wordFn (gHH n p (hhVecsComp n p Uin) (hhPhases n p Uin))` at cost
     `≤ 10 ^ 8 * (2 ^ n) ^ 2 * (n + p + 1) ^ 2`.
3. **Counted classical compilation** `hhCompileC n p Uin : Cnt (List Bool)` computing
   `IBC.serial (hhWidth n p) (hhBoolCirc n p Uin)` from `Uin` in `Exec.Cnt` at cost
   `≤ cHHCompile * (2 ^ n) ^ 3 * (n + p + 1) ^ 5 = N^3 poly(n + p)` (combining
   counted layout/width `hhLayoutC`, `Householder.householder_qr_classical_cost`,
   counted normalization, bounded phase indices, single-pass counted prefix scan `denseScanC`,
   counted gate assembly `hhBoolCircFromRowsC`, and counted gate serialization `emitLocalC`).
4. **Unified Proposition G.1** (`householder_elementary_complete`): one target-independent
   elementary-gate (`H, T, T†, CNOT`) circuit with `4N + 2` Boolean queries, `O(n + p)` qubits,
   `O(N (n + p + 1) (ℓ_w + 1))` elementary gates, error `2^{-p}` under entrywise error `2^{-p}/(64 N^2)` on the `2^{-hhT n p}` grid (both real and imaginary parts),
   paired with the raw-wire Boolean circuit, its `N^3 poly(n + p)` classical compilation cost, and
   its `O(N^2 (n + p)^2)` indexed bit-cost evaluation.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace LinearQuerySynthesis

namespace MinorCov

open Matrix SLC Exec Elem Householder
open _root_.LinearQuerySynthesis.Dense

/-! ### 1. Computable normalized QR columns `hhVecsComp` -/

section CompVecs

/-- Normalization grid precision `b = hhE n p + n + 12 = 2n + p + 18`. -/
def hhNormB (n p : ℕ) : ℕ := hhE n p + n + 12

/-- Computable fixed-point normalized Householder vectors from `(qrRun (hhT n p) Uin).V`. -/
def hhVecsComp (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) :
    Fin (2 ^ n + 1) → Fin (2 ^ n) → QC := fun σ x =>
  if hσ : (σ : ℕ) = 0 then 0
  else
    let j : Fin (2 ^ n) := ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩
    let v : Fin (2 ^ n) → QC := fun i => (qrRun (hhT n p) Uin).V i j
    let S : ℚ := ∑ i, QC.normSq (v i)
    let u : ℚ := sqrtG (hhNormB n p) S
    if u = 0 then 0 else rndC (hhNormB n p) (v x * QC.ofQ (1 / u))

/-- Approximation and grid-bound guarantees for `hhVecsComp` under the QR column norm bounds. -/
theorem hhVecsComp_approx_of_bounds (n p : ℕ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hV : ∀ j : Fin (2 ^ n), 1 / 16 ≤ ∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2 ∧
      ∑ i, ‖QC.toC ((qrRun (hhT n p) Uin).V i j)‖ ^ 2 ≤ 16)
    {σ : Fin (2 ^ n + 1)} (hσ : σ ≠ 0) :
    (∑ x, ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2) ∧
    (∀ x, Bd (2 ^ hhNormB n p) 2 (hhVecsComp n p Uin σ x)) := by
  have hσ' : (σ : ℕ) ≠ 0 := fun h => hσ (Fin.ext h)
  set j : Fin (2 ^ n) := ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩
  set v : Fin (2 ^ n) → QC := fun i => (qrRun (hhT n p) Uin).V i j
  set S : ℚ := ∑ i, QC.normSq (v i)
  set b : ℕ := hhNormB n p
  set u : ℚ := sqrtG b S
  have hSR : (S : ℝ) = ∑ i, ‖QC.toC (v i)‖ ^ 2 := by
    dsimp only [S]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => QC.normSq_eq (v i)
  have hSlo : (1 / 16 : ℝ) ≤ (S : ℝ) := by rw [hSR]; exact (hV j).1
  have hShi : (S : ℝ) ≤ 16 := by rw [hSR]; exact (hV j).2
  have hSq0 : (0 : ℚ) ≤ S := by exact_mod_cast (by linarith : (0 : ℝ) ≤ (S : ℝ))
  have hsqLo : (1 / 4 : ℝ) ≤ Real.sqrt (S : ℝ) := by
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hSlo
  have hsqHi : Real.sqrt (S : ℝ) ≤ 4 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hShi
  obtain ⟨huErr, huLe, hu0⟩ := sqrtG_spec b hSq0
  have hb18 : 18 ≤ b := by dsimp only [b]; unfold hhNormB hhE; omega
  have h2b_le : (1 / 2 : ℝ) ^ b ≤ 1 / 8 := by
    calc (1 / 2 : ℝ) ^ b ≤ (1 / 2) ^ 18 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hb18
      _ ≤ 1 / 8 := by norm_num
  have huLo : (1 / 8 : ℝ) ≤ (u : ℝ) := by
    have := abs_sub_le_iff.1 huErr
    linarith
  have huNe : u ≠ 0 := by
    intro h0; rw [h0, Rat.cast_zero] at huLo; linarith
  have hinvErr : |1 / (u : ℝ) - 1 / Real.sqrt (S : ℝ)| ≤ 32 * (1 / 2 : ℝ) ^ b := by
    have huPos : (0 : ℝ) < (u : ℝ) := by linarith
    have hsPos : (0 : ℝ) < Real.sqrt (S : ℝ) := by linarith
    have hsub : 1 / (u : ℝ) - 1 / Real.sqrt (S : ℝ) = (Real.sqrt (S : ℝ) - (u : ℝ)) / ((u : ℝ) * Real.sqrt (S : ℝ)) := by
      field_simp
    rw [hsub, abs_div, abs_of_pos (mul_pos huPos hsPos), abs_sub_comm]
    have hden : (1 / 32 : ℝ) ≤ (u : ℝ) * Real.sqrt (S : ℝ) := by nlinarith
    have h0b : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ b := by positivity
    change |↑u - Real.sqrt (S : ℝ)| ≤ (1 / 2 : ℝ) ^ b at huErr
    rw [div_le_iff₀ (mul_pos huPos hsPos)]
    nlinarith
  have hentry : ∀ x : Fin (2 ^ n),
      ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ≤
        2 * (1 / 2 : ℝ) ^ b + 32 * (1 / 2 : ℝ) ^ b * ‖QC.toC (v x)‖ := by
    intro x
    have hcomp : hhVecsComp n p Uin σ x = rndC b (v x * QC.ofQ (1 / u)) := by
      simp [hhVecsComp, hσ', j, v, S, b, u, huNe]
    have hnorm : hhNormVecs n p Uin σ x = QC.toC (v x) / (Real.sqrt (S : ℝ) : ℂ) := by
      simp [hhNormVecs, hσ', j, v, hSR]
    rw [hcomp, hnorm]
    have h1 := Exec.rndC_err b (v x * QC.ofQ (1 / u))
    have h2 : QC.toC (v x * QC.ofQ (1 / u)) - QC.toC (v x) / (Real.sqrt (S : ℝ) : ℂ) =
        ((1 / (u : ℝ) - 1 / Real.sqrt (S : ℝ) : ℝ) : ℂ) * QC.toC (v x) := by
      rw [QC.toC_mul, QC.toC_ofQ]
      push_cast
      ring
    have h3 : ‖QC.toC (v x * QC.ofQ (1 / u)) - QC.toC (v x) / (Real.sqrt (S : ℝ) : ℂ)‖ ≤
        32 * (1 / 2 : ℝ) ^ b * ‖QC.toC (v x)‖ := by
      rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hinvErr (norm_nonneg _)
    have htri := norm_sub_le_norm_sub_add_norm_sub (QC.toC (rndC b (v x * QC.ofQ (1 / u))))
      (QC.toC (v x * QC.ofQ (1 / u))) (QC.toC (v x) / (Real.sqrt (S : ℝ) : ℂ))
    linarith
  have hsum : ∑ x, ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
      ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 := by
    have hsq : ∀ x : Fin (2 ^ n),
        ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
          8 * ((1 / 2 : ℝ) ^ b) ^ 2 + 2048 * ((1 / 2 : ℝ) ^ b) ^ 2 * ‖QC.toC (v x)‖ ^ 2 := by
      intro x
      have hx := hentry x
      have h0 : 0 ≤ ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ := norm_nonneg _
      have h1 : ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
          (2 * (1 / 2 : ℝ) ^ b + 32 * (1 / 2 : ℝ) ^ b * ‖QC.toC (v x)‖) ^ 2 :=
        pow_le_pow_left₀ h0 hx 2
      have h2 : ∀ a c : ℝ, (a + c) ^ 2 ≤ 2 * a ^ 2 + 2 * c ^ 2 := fun a c => by nlinarith [sq_nonneg (a - c)]
      have h3 := h2 (2 * (1 / 2 : ℝ) ^ b) (32 * (1 / 2 : ℝ) ^ b * ‖QC.toC (v x)‖)
      linarith
    have htot := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hsq x
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← hSR] at htot
    have h2n1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hpow : ((1 / 2 : ℝ) ^ b) ^ 2 = ((1 / 2 : ℝ) ^ hhE n p) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ 24 := by
      dsimp only [b]; unfold hhNormB
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    have h2n_mul : (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2 ≤ 1 := by
      have hc : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2
          = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ n := by ring
        _ = (1 / 2 : ℝ) ^ n := by rw [hc, one_mul]
        _ ≤ 1 := h1
    have hhalf2 : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have hbound : ((2 ^ n : ℕ) : ℝ) * (8 * ((1 / 2 : ℝ) ^ b) ^ 2) +
        2048 * ((1 / 2 : ℝ) ^ b) ^ 2 * (S : ℝ) ≤ ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 := by
      push_cast
      rw [hpow]
      have hA : (2 : ℝ) ^ n * (8 * (((1 / 2 : ℝ) ^ hhE n p) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ 24)) ≤
          8 * (1 / 2 : ℝ) ^ 24 * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 := by
        have : (2 : ℝ) ^ n * (8 * (((1 / 2 : ℝ) ^ hhE n p) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ 24)) =
            8 * (1 / 2 : ℝ) ^ 24 * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 * ((2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n) ^ 2) := by ring
        rw [this]
        exact mul_le_of_le_one_right (by positivity) h2n_mul
      have hB : 2048 * (((1 / 2 : ℝ) ^ hhE n p) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ 24) * (S : ℝ) ≤
          32768 * (1 / 2 : ℝ) ^ 24 * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 := by
        have : 2048 * (((1 / 2 : ℝ) ^ hhE n p) ^ 2 * ((1 / 2 : ℝ) ^ n) ^ 2 * (1 / 2 : ℝ) ^ 24) * (S : ℝ) ≤
            2048 * (((1 / 2 : ℝ) ^ hhE n p) ^ 2 * 1 * (1 / 2 : ℝ) ^ 24) * 16 := by
          gcongr
        linarith
      have hC : (8 * (1 / 2 : ℝ) ^ 24 + 32768 * (1 / 2 : ℝ) ^ 24) ≤ (1 / 10 : ℝ) ^ 2 := by norm_num
      have hE0 : 0 ≤ ((1 / 2 : ℝ) ^ hhE n p) ^ 2 := by positivity
      calc _ ≤ 8 * (1 / 2 : ℝ) ^ 24 * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 +
              32768 * (1 / 2 : ℝ) ^ 24 * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 := add_le_add hA hB
        _ = (8 * (1 / 2 : ℝ) ^ 24 + 32768 * (1 / 2 : ℝ) ^ 24) * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 := by ring
        _ ≤ (1 / 10 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ hhE n p) ^ 2 := mul_le_mul_of_nonneg_right hC hE0
        _ = ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 := by ring
    exact htot.trans hbound
  refine ⟨hsum, fun x => ?_⟩
  have hcomp : hhVecsComp n p Uin σ x = rndC b (v x * QC.ofQ (1 / u)) := by
    simp [hhVecsComp, hσ', j, v, S, b, u, huNe]
  refine ⟨?_, ?_⟩
  · rw [hcomp]; exact ⟨den_rndQ_dvd b _, den_rndQ_dvd b _⟩
  · have hnorm_le1 : ‖hhNormVecs n p Uin σ x‖ ≤ 1 := by
      have hunit : ∑ i, ‖hhNormVecs n p Uin σ i‖ ^ 2 = 1 := by
        have heq : hhNormVecs n p Uin σ = fun i =>
            QC.toC (v i) / (Real.sqrt (∑ k, ‖QC.toC (v k)‖ ^ 2) : ℂ) := by
          funext i; simp [hhNormVecs, hσ', j, v]
        rw [heq]; exact hh_normalize_unit (by linarith [(hV j).1])
      have hsqx : ‖hhNormVecs n p Uin σ x‖ ^ 2 ≤ 1 := by
        rw [← hunit]
        exact Finset.single_le_sum (f := fun i => ‖hhNormVecs n p Uin σ i‖ ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ x)
      nlinarith [norm_nonneg (hhNormVecs n p Uin σ x)]
    have hdiff_sq : ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 :=
      (Finset.single_le_sum (f := fun i => ‖QC.toC (hhVecsComp n p Uin σ i) - hhNormVecs n p Uin σ i‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ x)).trans hsum
    have hdiff : ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ≤ 1 := by
      have hle : ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 ≤ 1 := by
        have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ hhE n p := by positivity
        have h1 : (1 / 2 : ℝ) ^ hhE n p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      nlinarith [norm_nonneg (QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x)]
    have htri := norm_sub_norm_le (QC.toC (hhVecsComp n p Uin σ x)) (hhNormVecs n p Uin σ x)
    linarith

end CompVecs

/-! ### 2. Raw wire layout for `WHH n p` and flat Boolean circuit `hhBoolCirc` -/

section RawCircHH

variable (n p : ℕ)

/-- Unused wires of `WDL (2^n) (hhE n p) ⊕ PRef (2^n) (hhE n p)`: everything except target (`K₁`),
label word (`K₁`), and offset (`q`). -/
abbrev RestWHH : Type :=
  ((Fin (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) ⊕ Fin (K₁ (2 ^ n))) ⊕
    (Fin 1 ⊕ PoolDL (2 ^ n) (hhE n p))) ⊕ PRef (2 ^ n) (hhE n p)

/-- Number of unused wires in `RestWHH n p`. -/
def nRestWHH : ℕ :=
  (K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p)) + K₁ (2 ^ n) + 1 +
    600 * K₂ (2 ^ n) (hhE n p) + Fintype.card (PRef (2 ^ n) (hhE n p))

theorem card_restWHH : Fintype.card (RestWHH n p) = nRestWHH n p := by
  simp only [RestWHH, PoolDL, nRestWHH, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Canonical raw wire positions in the query vector of `WHH n p`. -/
abbrev posMaskHH : ℕ := 0
abbrev posTagHH : ℕ := KD (2 ^ n) (hhE n p)
abbrev posStepHH : ℕ := KD (2 ^ n) (hhE n p) + 1
abbrev posTgtHH : ℕ := KD (2 ^ n) (hhE n p) + 1 + (n + 1)
abbrev posLabHH : ℕ := KD (2 ^ n) (hhE n p) + 1 + (n + 1) + K₁ (2 ^ n)
abbrev posOffHH : ℕ := KD (2 ^ n) (hhE n p) + 1 + (n + 1) + K₁ (2 ^ n) + K₁ (2 ^ n)

/-- Total number of raw query wires `Fin (KD) ⊕ (Fin (n + 2) ⊕ (WDL ⊕ PRef))` of `WHH n p`. -/
abbrev nRawHH : ℕ :=
  KD (2 ^ n) (hhE n p) + 1 + (n + 1) + K₁ (2 ^ n) + K₁ (2 ^ n) + q (2 ^ n) (hhE n p) + nRestWHH n p

theorem nRawHH_le : nRawHH n p ≤ 500000 * (n + p + 1) := by
  have hnw := nwDL_le (2 ^ n) (hhE n p)
  have hpr := card_PRef (2 ^ n) (hhE n p)
  have hKD := KD_le (D := 2 ^ n) (e := hhE n p)
  have hKh := Kh_le_q (D := 2 ^ n) (e := hhE n p)
  have hK1 : K₁ (2 ^ n) = n := by unfold K₁; exact Nat.clog_pow 2 n (by norm_num)
  have hq : q (2 ^ n) (hhE n p) = n + 2 * (p + n + 6) + 8 := by unfold q hhE; rw [Nat.clog_pow 2 n (by norm_num)]
  have hK2 : K₂ (2 ^ n) (hhE n p) = 2 * n + 5 * (p + n + 6) + 22 := by
    unfold K₂ q bP hhE; rw [Nat.clog_pow 2 n (by norm_num)]; ring
  unfold nRawHH nRestWHH Kx bF hhE at *
  omega

/-- Bijection between `Fin (nRawHH n p)` and the physical query wires of `WHH n p`. -/
noncomputable def rawWireEquivHH :
    Fin (nRawHH n p) ≃
      Fin (KD (2 ^ n) (hhE n p)) ⊕
        (Fin (n + 2) ⊕ (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))) :=
  let D := 2 ^ n
  let e := hhE n p
  let eAddr : Fin 1 ⊕ Fin (n + 1) ≃ Fin (n + 2) :=
    { toFun := fun
        | .inl _ => 0
        | .inr j => j.succ
      invFun := fun i =>
        if h : i.val = 0 then .inl 0 else .inr ⟨i.val - 1, by have := i.2; omega⟩
      left_inv := fun
        | .inl u => by fin_cases u; simp
        | .inr j => by simp
      right_inv := fun i => by
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; apply Fin.ext; simp; omega }
  let eBody : (WDL D e ⊕ PRef D e) ≃ ((Fin (K₁ D) ⊕ Fin (K₁ D)) ⊕ Fin (q D e)) ⊕ RestWHH n p :=
    { toFun := fun
        | .inl (.inl (.inl (.inl t))) => .inl (.inl (.inl t))
        | .inl (.inl (.inl (.inr (.inl l)))) => .inl (.inl (.inr l))
        | .inl (.inl (.inl (.inr (.inr r)))) => .inr (.inl (.inl r))
        | .inl (.inl (.inr (.inl o))) => .inl (.inr o)
        | .inl (.inl (.inr (.inr f))) => .inr (.inl (.inr (.inl f)))
        | .inl (.inr pool) => .inr (.inl (.inr (.inr pool)))
        | .inr pr => .inr (.inr pr)
      invFun := fun
        | .inl (.inl (.inl t)) => .inl (.inl (.inl (.inl t)))
        | .inl (.inl (.inr l)) => .inl (.inl (.inl (.inr (.inl l))))
        | .inl (.inr o) => .inl (.inl (.inr (.inl o)))
        | .inr (.inl (.inl r)) => .inl (.inl (.inl (.inr (.inr r))))
        | .inr (.inl (.inr (.inl f))) => .inl (.inl (.inr (.inr f)))
        | .inr (.inl (.inr (.inr pool))) => .inl (.inr pool)
        | .inr (.inr pr) => .inr pr
      left_inv := fun w => by rcases w with (((t | (l | r)) | (o | f)) | pool) | pr <;> rfl
      right_inv := fun w => by rcases w with ((t | l) | o) | ((r | (f | pool)) | pr) <;> rfl }
  let eRest : Fin (nRestWHH n p) ≃ RestWHH n p :=
    (Equiv.cast (congrArg Fin (card_restWHH n p).symm)).trans (Fintype.equivFin (RestWHH n p)).symm
  let e1 : Fin (nRawHH n p) ≃
      ((((((Fin (KD D e) ⊕ Fin 1) ⊕ Fin (n + 1)) ⊕ Fin (K₁ D)) ⊕ Fin (K₁ D)) ⊕ Fin (q D e)) ⊕ Fin (nRestWHH n p)) :=
    finSumFinEquiv.symm.trans <| Equiv.sumCongr
      (finSumFinEquiv.symm.trans <| Equiv.sumCongr
        (finSumFinEquiv.symm.trans <| Equiv.sumCongr
          (finSumFinEquiv.symm.trans <| Equiv.sumCongr
            (finSumFinEquiv.symm.trans <| Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
            (Equiv.refl _))
          (Equiv.refl _))
        (Equiv.refl _))
      (Equiv.refl _)
  let e2 : ((((((Fin (KD D e) ⊕ Fin 1) ⊕ Fin (n + 1)) ⊕ Fin (K₁ D)) ⊕ Fin (K₁ D)) ⊕ Fin (q D e)) ⊕ Fin (nRestWHH n p)) ≃
      Fin (KD D e) ⊕ ((Fin 1 ⊕ Fin (n + 1)) ⊕ (((Fin (K₁ D) ⊕ Fin (K₁ D)) ⊕ Fin (q D e)) ⊕ RestWHH n p)) :=
    { toFun := fun
        | .inl (.inl (.inl (.inl (.inl (.inl m))))) => .inl m
        | .inl (.inl (.inl (.inl (.inl (.inr t))))) => .inr (.inl (.inl t))
        | .inl (.inl (.inl (.inl (.inr s)))) => .inr (.inl (.inr s))
        | .inl (.inl (.inl (.inr tg))) => .inr (.inr (.inl (.inl (.inl tg))))
        | .inl (.inl (.inr lb)) => .inr (.inr (.inl (.inl (.inr lb))))
        | .inl (.inr o) => .inr (.inr (.inl (.inr o)))
        | .inr r => .inr (.inr (.inr (eRest r)))
      invFun := fun
        | .inl m => .inl (.inl (.inl (.inl (.inl (.inl m)))))
        | .inr (.inl (.inl t)) => .inl (.inl (.inl (.inl (.inl (.inr t)))))
        | .inr (.inl (.inr s)) => .inl (.inl (.inl (.inl (.inr s))))
        | .inr (.inr (.inl (.inl (.inl tg)))) => .inl (.inl (.inl (.inr tg)))
        | .inr (.inr (.inl (.inl (.inr lb)))) => .inl (.inl (.inr lb))
        | .inr (.inr (.inl (.inr o))) => .inl (.inr o)
        | .inr (.inr (.inr r)) => .inr (eRest.symm r)
      left_inv := fun x => by rcases x with (((((m | t) | s) | tg) | lb) | o) | r <;> simp
      right_inv := fun x => by rcases x with m | ((t | s) | (((tg | lb) | o) | r)) <;> simp }
  e1.trans (e2.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr eAddr eBody.symm)))

/-- **Raw wire vector** of a query input to `wordFn (gHH n p y κ)`. -/
noncomputable def rawBitsHH
    (q_in : (Fin (KD (2 ^ n) (hhE n p)) → ZMod 2) ×
      (St (Fin (n + 2)) × St (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))))
    (i : Fin (nRawHH n p)) : ZMod 2 :=
  match rawWireEquivHH n p i with
  | .inl j => q_in.1 j
  | .inr (.inl a) => q_in.2.1 a
  | .inr (.inr w) => q_in.2.2 w

/-- Flat memory initialized with `rawBitsHH n p q_in` on `0 .. nRawHH - 1`. -/
noncomputable def rawMemHH
    (q_in : (Fin (KD (2 ^ n) (hhE n p)) → ZMod 2) ×
      (St (Fin (n + 2)) × St (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))))
    (i : ℕ) : ZMod 2 :=
  if h : i < nRawHH n p then rawBitsHH n p q_in ⟨i, h⟩ else 0

theorem rawBitsHH_mask (q_in) (j : Fin (KD (2 ^ n) (hhE n p))) :
    rawMemHH n p q_in j.val = q_in.1 j := by
  have hj : j.val < nRawHH n p := by unfold nRawHH; omega
  have h1 : (⟨j.val, hj⟩ : Fin (nRawHH n p)) =
      Fin.castAdd (nRestWHH n p) (Fin.castAdd (q (2 ^ n) (hhE n p)) (Fin.castAdd (K₁ (2 ^ n))
        (Fin.castAdd (K₁ (2 ^ n)) (Fin.castAdd (n + 1) (Fin.castAdd 1 j))))) := by ext; simp
  simp only [rawMemHH, hj, ↓reduceDIte, rawBitsHH, h1, rawWireEquivHH, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl]
  rfl

theorem rawBitsHH_tag (q_in) : rawMemHH n p q_in (posTagHH n p) = q_in.2.1 0 := by
  have ht : posTagHH n p < nRawHH n p := by unfold posTagHH nRawHH; omega
  have h1 : (⟨posTagHH n p, ht⟩ : Fin (nRawHH n p)) =
      Fin.castAdd (nRestWHH n p) (Fin.castAdd (q (2 ^ n) (hhE n p)) (Fin.castAdd (K₁ (2 ^ n))
        (Fin.castAdd (K₁ (2 ^ n)) (Fin.castAdd (n + 1) (Fin.natAdd (KD (2 ^ n) (hhE n p)) (0 : Fin 1)))))) := by
    ext; simp [posTagHH]
  simp only [rawMemHH, ht, ↓reduceDIte, rawBitsHH, h1, rawWireEquivHH, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl]
  rfl

theorem rawBitsHH_step (q_in) (j : Fin (n + 1)) :
    rawMemHH n p q_in (posStepHH n p + j.val) = q_in.2.1 j.succ := by
  have hs : posStepHH n p + j.val < nRawHH n p := by unfold posStepHH nRawHH; omega
  have h1 : (⟨posStepHH n p + j.val, hs⟩ : Fin (nRawHH n p)) =
      Fin.castAdd (nRestWHH n p) (Fin.castAdd (q (2 ^ n) (hhE n p)) (Fin.castAdd (K₁ (2 ^ n))
        (Fin.castAdd (K₁ (2 ^ n)) (Fin.natAdd (KD (2 ^ n) (hhE n p) + 1) j)))) := by
    ext; simp [posStepHH]
  simp only [rawMemHH, hs, ↓reduceDIte, rawBitsHH, h1, rawWireEquivHH, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rfl

theorem rawBitsHH_tgt (q_in) (j : Fin (K₁ (2 ^ n))) :
    rawMemHH n p q_in (posTgtHH n p + j.val) = q_in.2.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) := by
  have ht : posTgtHH n p + j.val < nRawHH n p := by unfold posTgtHH nRawHH; omega
  have h1 : (⟨posTgtHH n p + j.val, ht⟩ : Fin (nRawHH n p)) =
      Fin.castAdd (nRestWHH n p) (Fin.castAdd (q (2 ^ n) (hhE n p)) (Fin.castAdd (K₁ (2 ^ n))
        (Fin.natAdd (KD (2 ^ n) (hhE n p) + 1 + (n + 1)) j))) := by
    ext; simp [posTgtHH]
  simp only [rawMemHH, ht, ↓reduceDIte, rawBitsHH, h1, rawWireEquivHH, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rfl

theorem rawBitsHH_lab (q_in) (j : Fin (K₁ (2 ^ n))) :
    rawMemHH n p q_in (posLabHH n p + j.val) = q_in.2.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl j))))) := by
  have hl : posLabHH n p + j.val < nRawHH n p := by unfold posLabHH nRawHH; omega
  have h1 : (⟨posLabHH n p + j.val, hl⟩ : Fin (nRawHH n p)) =
      Fin.castAdd (nRestWHH n p) (Fin.castAdd (q (2 ^ n) (hhE n p))
        (Fin.natAdd (KD (2 ^ n) (hhE n p) + 1 + (n + 1) + K₁ (2 ^ n)) j)) := by
    ext; simp [posLabHH]
  simp only [rawMemHH, hl, ↓reduceDIte, rawBitsHH, h1, rawWireEquivHH, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rfl

theorem rawBitsHH_off (q_in) (j : Fin (q (2 ^ n) (hhE n p))) :
    rawMemHH n p q_in (posOffHH n p + j.val) = q_in.2.2 (Sum.inl (Sum.inl (Sum.inr (Sum.inl j)))) := by
  have ho : posOffHH n p + j.val < nRawHH n p := by unfold posOffHH nRawHH; omega
  have h1 : (⟨posOffHH n p + j.val, ho⟩ : Fin (nRawHH n p)) =
      Fin.castAdd (nRestWHH n p)
        (Fin.natAdd (KD (2 ^ n) (hhE n p) + 1 + (n + 1) + K₁ (2 ^ n) + K₁ (2 ^ n)) j) := by
    ext; simp [posOffHH]
  simp only [rawMemHH, ho, ↓reduceDIte, rawBitsHH, h1, rawWireEquivHH, Equiv.trans_apply,
    finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
    Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
  rfl

/-! #### Straight-line Boolean circuit `hhBoolCirc` multiplexing `σ = 0` and `σ = 1 .. 2^n` -/

/-- Number of gates per diagonal row (`σ = 0`). -/
def hhDiagRowLen : ℕ := (2 * K₁ (2 ^ n) + 1) + (2 * K₂ (2 ^ n) (hhE n p) + 1) + 2

/-- Number of gates in the `σ = 0` diagonal branch. -/
def hhDiagLen : ℕ := (2 * (n + 1) + 1) + 1 + 2 ^ n * hhDiagRowLen n p + 2

/-- Number of gates per reflection branch (`σ = 1 .. 2^n`). -/
def hhReflBranchLen : ℕ := (2 * (n + 1) + 1) + denseCircLen (2 ^ n) (hhE n p) + 2

/-- Total number of gates of `hhBoolCirc` (completely independent of `Uin`). -/
def hhCircLen : ℕ := 3 + hhDiagLen n p + 2 ^ n * hhReflBranchLen n p

/-- Diagonal row loop for `σ = 0`. -/
def hhDiagLoop (z0 z1 : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List SLC.Gt
  | [], _, _ => []
  | (x, kx) :: rs, acc, k =>
      let gEq := eqGt z0 z1 (posTgtHH n p) (K₁ (2 ^ n)) x k
      let wEq := k + 2 * K₁ (2 ^ n)
      let k1 := k + 2 * K₁ (2 ^ n) + 1
      let gPar := parGt z0 z1 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) kx k1
      let wPar := k1 + 2 * K₂ (2 ^ n) (hhE n p)
      let k2 := k1 + 2 * K₂ (2 ^ n) (hhE n p) + 1
      let gTail := [Gt.and wEq wPar, Gt.xor acc k2]
      gEq ++ gPar ++ gTail ++ hhDiagLoop z0 z1 rs (k2 + 1) (k2 + 2)

theorem hhDiagLoop_length (z0 z1 : ℕ) (rows : List (ℕ × ℕ)) (acc k : ℕ) :
    (hhDiagLoop n p z0 z1 rows acc k).length = rows.length * hhDiagRowLen n p := by
  induction rows generalizing acc k with
  | nil => simp [hhDiagLoop]
  | cons r rs ih =>
    rcases r with ⟨x, kx⟩
    simp only [hhDiagLoop, List.length_append, List.length_cons, List.length_nil,
      eqGt_length, parGt_length, ih, hhDiagRowLen, Nat.succ_mul]
    omega

theorem hhDiagLoop_wf (z0 z1 : ℕ) (rows : List (ℕ × ℕ)) (acc k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (ha : acc < k)
    (htgt : posTgtHH n p + K₁ (2 ^ n) ≤ k)
    (hmask : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) ≤ k) :
    SLC.WF k (hhDiagLoop n p z0 z1 rows acc k) := by
  induction rows generalizing acc k with
  | nil => intro j hj; simp [hhDiagLoop] at hj
  | cons r rs ih =>
    rcases r with ⟨x, kx⟩
    set k1 := k + 2 * K₁ (2 ^ n) + 1
    set k2 := k1 + 2 * K₂ (2 ^ n) (hhE n p) + 1
    have h1 := eqGt_wf z0 z1 (posTgtHH n p) (K₁ (2 ^ n)) x k hz0 hz1 htgt
    have h2 := parGt_wf z0 z1 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) kx k1
      (by omega) (by omega) (by omega)
    have h3 : SLC.WF k2 [Gt.and (k + 2 * K₁ (2 ^ n)) (k1 + 2 * K₂ (2 ^ n) (hhE n p)), Gt.xor acc k2] := by
      intro j hj
      cases j with
      | zero => simp [Gt.Reads]; omega
      | succ j =>
        cases j with
        | zero => simp [Gt.Reads]; omega
        | succ j => simp at hj
    have hk1 : k + (2 * K₁ (2 ^ n) + 1) = k1 := by dsimp only [k1]; omega
    have hk2 : k1 + (2 * K₂ (2 ^ n) (hhE n p) + 1) = k2 := by dsimp only [k2]; omega
    have h4 := ih (k2 + 1) (k2 + 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [hhDiagLoop]
    rw [List.append_assoc, List.append_assoc]
    exact wf_append h1 (by
      rw [eqGt_length, hk1]
      exact wf_append h2 (by
        rw [parGt_length, hk2]
        exact wf_append h3 h4))

theorem hhDiagLoop_eval (w : ℕ → ZMod 2) (z0 z1 : ℕ) (rows : List (ℕ × ℕ)) (acc k : ℕ)
    (hz0 : z0 < k) (hz1 : z1 < k) (hw0 : w z0 = 0) (hw1 : w z1 = 1) (ha : acc < k)
    (htgt : posTgtHH n p + K₁ (2 ^ n) ≤ k)
    (hmask : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) ≤ k) :
    SLC.run w k (hhDiagLoop n p z0 z1 rows acc k)
        (if rows.length = 0 then acc else k + rows.length * hhDiagRowLen n p - 1) =
      w acc + (rows.map fun r =>
        (if wireNum w (posTgtHH n p) (K₁ (2 ^ n)) = r.1 % 2 ^ K₁ (2 ^ n) then (1 : ZMod 2) else 0) *
          parVal w (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r.2).sum := by
  induction rows generalizing w acc k with
  | nil => simp [hhDiagLoop, SLC.run]
  | cons r rs ih =>
    rcases r with ⟨x, kx⟩
    simp only [hhDiagLoop, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.map_cons, List.sum_cons]
    set gEq := eqGt z0 z1 (posTgtHH n p) (K₁ (2 ^ n)) x k
    set wEq := k + 2 * K₁ (2 ^ n)
    set k1 := k + 2 * K₁ (2 ^ n) + 1
    set gPar := parGt z0 z1 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) kx k1
    set wPar := k1 + 2 * K₂ (2 ^ n) (hhE n p)
    set k2 := k1 + 2 * K₂ (2 ^ n) (hhE n p) + 1
    set gTail := [Gt.and wEq wPar, Gt.xor acc k2]
    have hL1 : gEq.length = 2 * K₁ (2 ^ n) + 1 := eqGt_length ..
    have hL2 : gPar.length = 2 * K₂ (2 ^ n) (hhE n p) + 1 := parGt_length ..
    have hL3 : gTail.length = 2 := rfl
    have hk1 : k + (2 * K₁ (2 ^ n) + 1) = k1 := by dsimp only [k1]; omega
    have hk2 : k1 + (2 * K₂ (2 ^ n) (hhE n p) + 1) = k2 := by dsimp only [k2]; omega
    change SLC.run w k (gEq ++ gPar ++ gTail ++ hhDiagLoop n p z0 z1 rs (k2 + 1) (k2 + 2)) _ = _
    rw [List.append_assoc, List.append_assoc, SLC.run_append, SLC.run_append, SLC.run_append,
        hL1, hk1, hL2, hk2, hL3]
    set w1 := SLC.run w k gEq
    set w2 := SLC.run w1 k1 gPar
    set w3 := SLC.run w2 k2 gTail
    have hw1_lt : ∀ j < k, w1 j = w j := fun j hj => run_lt w k gEq hj
    have hw2_lt : ∀ j < k1, w2 j = w1 j := fun j hj => run_lt w1 k1 gPar hj
    have hw3_lt : ∀ j < k2, w3 j = w2 j := fun j hj => run_lt w2 k2 gTail hj
    have hw1_eq : w1 wEq = if wireNum w (posTgtHH n p) (K₁ (2 ^ n)) = x % 2 ^ K₁ (2 ^ n) then 1 else 0 :=
      eqGt_eval w z0 z1 (posTgtHH n p) (K₁ (2 ^ n)) x k hz0 hz1 hw0 hw1 htgt
    have hw2_par : w2 wPar = parVal w (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) kx := by
      have h := parGt_eval w1 z0 z1 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) kx k1
        (by omega) (by omega) (by rw [hw1_lt z0 hz0, hw0]) (by rw [hw1_lt z1 hz1, hw1]) (by omega)
      dsimp only [w2, wPar, gPar]
      rw [h]
      exact parVal_congr fun j hj => hw1_lt _ (by omega)
    have hw3_acc : w3 (k2 + 1) = w acc + w1 wEq * w2 wPar := by
      dsimp only [w3, gTail]
      simp only [SLC.run_cons, SLC.run_nil, Gt.val]
      rw [Function.update_self, Function.update_of_ne (by omega : acc ≠ k2), Function.update_self,
          hw2_lt acc (by omega), hw1_lt acc ha, hw2_lt wEq (by omega)]
    have hih := ih w3 (k2 + 1) (k2 + 2) (by omega) (by omega)
      (by rw [hw3_lt z0 (by omega), hw2_lt z0 (by omega), hw1_lt z0 hz0, hw0])
      (by rw [hw3_lt z1 (by omega), hw2_lt z1 (by omega), hw1_lt z1 hz1, hw1])
      (by omega) (by omega) (by omega)
    have hidx : (if rs.length = 0 then k2 + 1 else k2 + 2 + rs.length * hhDiagRowLen n p - 1) =
        k + (rs.length + 1) * hhDiagRowLen n p - 1 := by
      have hstep : k2 + 2 = k + hhDiagRowLen n p := by dsimp only [k2, k1, hhDiagRowLen]; omega
      split_ifs with h0
      · simp [h0]; omega
      · rw [Nat.succ_mul]; omega
    rw [hidx] at hih
    have hwn : wireNum w3 (posTgtHH n p) (K₁ (2 ^ n)) = wireNum w (posTgtHH n p) (K₁ (2 ^ n)) :=
      wireNum_congr fun j hj => by rw [hw3_lt _ (by omega), hw2_lt _ (by omega), hw1_lt _ (by omega)]
    have hpv : ∀ r' : ℕ × ℕ, parVal w3 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r'.2 =
        parVal w (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r'.2 := fun r' =>
      parVal_congr fun j hj => by rw [hw3_lt _ (by omega), hw2_lt _ (by omega), hw1_lt _ (by omega)]
    have hmap : (rs.map fun r' =>
        (if wireNum w3 (posTgtHH n p) (K₁ (2 ^ n)) = r'.1 % 2 ^ K₁ (2 ^ n) then (1 : ZMod 2) else 0) *
          parVal w3 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r'.2) =
        (rs.map fun r' =>
        (if wireNum w (posTgtHH n p) (K₁ (2 ^ n)) = r'.1 % 2 ^ K₁ (2 ^ n) then (1 : ZMod 2) else 0) *
          parVal w (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r'.2) :=
      List.map_congr_left fun r' _ => by rw [hwn, hpv r']
    change SLC.run w3 (k2 + 2) (hhDiagLoop n p z0 z1 rs (k2 + 1) (k2 + 2)) _ = _
    rw [hih, hw3_acc, hw1_eq, hw2_par, hmap, add_assoc]

/-- The `σ = 0` diagonal branch gates, updating accumulator `acc` from start wire `k`. -/
def hhDiagBranch (z0 z1 : ℕ) (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (acc k : ℕ) : List SLC.Gt :=
  let gEq0 := eqGt z0 z1 (posStepHH n p) (n + 1) 0 k
  let wEq0 := k + 2 * (n + 1)
  let k1 := k + 2 * (n + 1) + 1
  let gInit := [Gt.const 0]
  let rows : List (ℕ × ℕ) := (List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val)
  let gLoop := hhDiagLoop n p z0 z1 rows k1 (k1 + 1)
  let wDiag := k1 + 1 + 2 ^ n * hhDiagRowLen n p - 1
  let kEnd := k1 + 1 + 2 ^ n * hhDiagRowLen n p
  gEq0 ++ gInit ++ gLoop ++ [Gt.and wEq0 wDiag, Gt.xor acc kEnd]

theorem hhDiagBranch_length (z0 z1 : ℕ) (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (acc k : ℕ) :
    (hhDiagBranch n p z0 z1 κ acc k).length = hhDiagLen n p := by
  simp only [hhDiagBranch, List.length_append, List.length_cons, List.length_nil,
    eqGt_length, hhDiagLoop_length, List.length_map, List.length_finRange, hhDiagLen]

/-- One reflection branch (`σ = j.succ`, `j : Fin (2^n)`), reusing `denseCircCore` directly! -/
def hhReflBranch (z0 z1 : ℕ) (σ : ℕ) (vd : Bool) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (acc k : ℕ) : List SLC.Gt :=
  let gEq := eqGt z0 z1 (posStepHH n p) (n + 1) σ k
  let wEq := k + 2 * (n + 1)
  let k1 := k + 2 * (n + 1) + 1
  let gDense := denseCircCore (2 ^ n) (hhE n p) k1 posMaskHH (posTagHH n p) (posLabHH n p)
    (posOffHH n p) vd rows
  let wDense := k1 + denseCircLen (2 ^ n) (hhE n p) - 1
  let k2 := k1 + denseCircLen (2 ^ n) (hhE n p)
  gEq ++ gDense ++ [Gt.and wEq wDense, Gt.xor acc k2]

/-- Loop over all `2^n` reflection branches (`σ = 1 .. 2^n`). -/
def hhReflLoop (z0 z1 : ℕ) :
    List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) → ℕ → ℕ → List SLC.Gt
  | [], _, _ => []
  | (σ, vd, rows) :: rs, acc, k =>
      let kNext := k + hhReflBranchLen n p
      hhReflBranch n p z0 z1 σ vd rows acc k ++ hhReflLoop z0 z1 rs (kNext - 1) kNext

/-- **Flat straight-line Boolean circuit** evaluating `wordFn (gHH n p y κ)` directly on the raw
query wires `rawBitsHH n p` of `WHH n p`. -/
def hhBoolCircOf (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) : List SLC.Gt :=
  let z0 := nRawHH n p
  let z1 := nRawHH n p + 1
  let kDiag := nRawHH n p + 3
  let kRefl := kDiag + hhDiagLen n p
  let refls : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) :=
    (List.finRange (2 ^ n)).map fun j =>
      (j.val + 1, valid (2 ^ n) (hhE n p) (y j.succ), denseRows (2 ^ n) (hhE n p) (y j.succ))
  [Gt.const 0, Gt.const 1, Gt.const 0] ++
    hhDiagBranch n p z0 z1 κ (nRawHH n p + 2) kDiag ++
    hhReflLoop n p z0 z1 refls (kRefl - 1) kRefl

/-- The concrete Householder Boolean circuit for `Uin` using `hhVecsComp` and `hhPhases`. -/
def hhBoolCirc (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) : List SLC.Gt :=
  hhBoolCircOf n p (hhVecsComp n p Uin) (hhPhases n p Uin)

theorem hhBoolCircOf_length (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) :
    (hhBoolCircOf n p y κ).length = hhCircLen n p := by
  have hloop : ∀ (rs : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) (acc k : ℕ),
      (∀ r ∈ rs, r.2.2.length = 2 ^ n) →
      (hhReflLoop n p (nRawHH n p) (nRawHH n p + 1) rs acc k).length = rs.length * hhReflBranchLen n p := by
    intro rs
    induction rs with
    | nil => intros; simp [hhReflLoop]
    | cons r rs ih =>
      intro acc k hr
      rcases r with ⟨σ, vd, rows⟩
      have hlen0 : rows.length = 2 ^ n := hr _ List.mem_cons_self
      have hih := ih (k + hhReflBranchLen n p - 1) (k + hhReflBranchLen n p)
        fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')
      dsimp only [hhReflLoop]
      rw [List.length_append, hih]
      simp only [hhReflBranch, List.length_append, List.length_cons, List.length_nil,
        eqGt_length, denseCircCore_length, hlen0, hhReflBranchLen, denseCircLen, Nat.succ_mul]
      omega
  unfold hhBoolCircOf
  rw [List.length_append, List.length_append, hhDiagBranch_length, hloop]
  · simp [hhCircLen]
  · intro r hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hr
    exact denseRows_length (2 ^ n) (hhE n p) (y j.succ)

theorem hhCircLen_le : hhCircLen n p ≤ 20000 * (2 ^ n) ^ 2 * (n + p + 1) := by
  have hD := denseCircLen_le (2 ^ n) (hhE n p)
  have hclog : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  rw [hclog] at hD
  have hK1 : K₁ (2 ^ n) = n := hclog
  have hK2 : K₂ (2 ^ n) (hhE n p) = 2 * n + 5 * (p + n + 6) + 22 := by
    unfold K₂ q bP hhE; rw [hclog]; ring
  have hM : n + hhE n p + 1 ≤ 8 * (n + p + 1) := by unfold hhE; omega
  have hD' : denseCircLen (2 ^ n) (hhE n p) ≤ 8000 * 2 ^ n * (n + p + 1) := by
    calc denseCircLen (2 ^ n) (hhE n p)
        ≤ 1000 * 2 ^ n * (n + hhE n p + 1) := hD
      _ ≤ 1000 * 2 ^ n * (8 * (n + p + 1)) := Nat.mul_le_mul_left _ hM
      _ = 8000 * 2 ^ n * (n + p + 1) := by ring
  have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hDR : hhDiagRowLen n p ≤ 200 * (n + p + 1) := by unfold hhDiagRowLen; omega
  have hDL : hhDiagLen n p ≤ 300 * 2 ^ n * (n + p + 1) := by
    unfold hhDiagLen
    have h1 : 2 ^ n * hhDiagRowLen n p ≤ 200 * 2 ^ n * (n + p + 1) := by
      calc 2 ^ n * hhDiagRowLen n p ≤ 2 ^ n * (200 * (n + p + 1)) := Nat.mul_le_mul_left _ hDR
        _ = 200 * 2 ^ n * (n + p + 1) := by ring
    have h2 : 2 * (n + 1) + 4 ≤ 100 * 2 ^ n * (n + p + 1) := by
      have ha : n + p + 1 ≤ 2 ^ n * (n + p + 1) := Nat.le_mul_of_pos_left _ h2n1
      have hb : 100 * 2 ^ n * (n + p + 1) = 100 * (2 ^ n * (n + p + 1)) := by ring
      omega
    have h3 : 200 * 2 ^ n * (n + p + 1) + 100 * 2 ^ n * (n + p + 1) = 300 * 2 ^ n * (n + p + 1) := by ring
    omega
  have hRB : hhReflBranchLen n p ≤ 9000 * 2 ^ n * (n + p + 1) := by
    unfold hhReflBranchLen
    have h1 : 2 * (n + 1) + 3 ≤ 1000 * 2 ^ n * (n + p + 1) := by
      have ha : n + p + 1 ≤ 2 ^ n * (n + p + 1) := Nat.le_mul_of_pos_left _ h2n1
      have hb : 1000 * 2 ^ n * (n + p + 1) = 1000 * (2 ^ n * (n + p + 1)) := by ring
      omega
    have h2 : 1000 * 2 ^ n * (n + p + 1) + 8000 * 2 ^ n * (n + p + 1) = 9000 * 2 ^ n * (n + p + 1) := by ring
    omega
  have hsq : 2 ^ n * (9000 * 2 ^ n * (n + p + 1)) = 9000 * (2 ^ n) ^ 2 * (n + p + 1) := by ring
  have hDL2 : hhDiagLen n p ≤ 300 * (2 ^ n) ^ 2 * (n + p + 1) := by
    have : 2 ^ n ≤ (2 ^ n) ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ h2n1
    calc hhDiagLen n p ≤ 300 * 2 ^ n * (n + p + 1) := hDL
      _ ≤ 300 * (2 ^ n) ^ 2 * (n + p + 1) := by gcongr
  have hRtot : 2 ^ n * hhReflBranchLen n p ≤ 9000 * (2 ^ n) ^ 2 * (n + p + 1) := by
    calc 2 ^ n * hhReflBranchLen n p ≤ 2 ^ n * (9000 * 2 ^ n * (n + p + 1)) := Nat.mul_le_mul_left _ hRB
      _ = 9000 * (2 ^ n) ^ 2 * (n + p + 1) := hsq
  have h3 : 3 ≤ 1000 * (2 ^ n) ^ 2 * (n + p + 1) := by
    have : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow 2 (2 ^ n) h2n1
    nlinarith
  have htot : 1000 * (2 ^ n) ^ 2 * (n + p + 1) + 300 * (2 ^ n) ^ 2 * (n + p + 1) +
      9000 * (2 ^ n) ^ 2 * (n + p + 1) ≤ 20000 * (2 ^ n) ^ 2 * (n + p + 1) := by
    have e1 : 1000 * (2 ^ n) ^ 2 * (n + p + 1) + 300 * (2 ^ n) ^ 2 * (n + p + 1) +
        9000 * (2 ^ n) ^ 2 * (n + p + 1) = 10300 * ((2 ^ n) ^ 2 * (n + p + 1)) := by ring
    have e2 : 20000 * (2 ^ n) ^ 2 * (n + p + 1) = 20000 * ((2 ^ n) ^ 2 * (n + p + 1)) := by ring
    omega
  unfold hhCircLen; omega

theorem hhBoolCircOf_wf (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) :
    SLC.WF (nRawHH n p) (hhBoolCircOf n p y κ) := by
  set z0 := nRawHH n p
  set z1 := nRawHH n p + 1
  set kDiag := nRawHH n p + 3
  set kRefl := kDiag + hhDiagLen n p
  have hpro : SLC.WF (nRawHH n p) [Gt.const 0, Gt.const 1, Gt.const 0] := by
    intro j hj
    rcases j with _ | _ | _ | j
    · trivial
    · trivial
    · trivial
    · exfalso; simp at hj; omega
  have hposStep : posStepHH n p + (n + 1) ≤ nRawHH n p := by unfold posStepHH nRawHH; omega
  have hposTgt : posTgtHH n p + K₁ (2 ^ n) ≤ nRawHH n p := by unfold posTgtHH nRawHH; omega
  have hposMask : posMaskHH + KD (2 ^ n) (hhE n p) ≤ nRawHH n p := by unfold posMaskHH nRawHH; omega
  have hposMaskR : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) ≤ nRawHH n p := by
    unfold posMaskHH nRawHH KD; omega
  have hposTag : posTagHH n p < nRawHH n p := by unfold posTagHH nRawHH; omega
  have hposLab : posLabHH n p + K₁ (2 ^ n) ≤ nRawHH n p := by unfold posLabHH nRawHH; omega
  have hposOff : posOffHH n p + q (2 ^ n) (hhE n p) ≤ nRawHH n p := by unfold posOffHH nRawHH; omega
  have hdiag : SLC.WF kDiag (hhDiagBranch n p z0 z1 κ (nRawHH n p + 2) kDiag) := by
    unfold hhDiagBranch
    set k1 := kDiag + 2 * (n + 1) + 1
    set kEnd := k1 + 1 + 2 ^ n * hhDiagRowLen n p
    have hw1 := eqGt_wf z0 z1 (posStepHH n p) (n + 1) 0 kDiag (by omega) (by omega) (by omega)
    have hw2 : SLC.WF k1 [Gt.const 0] := fun j hj => by cases j <;> simp [Gt.Reads] at hj ⊢
    have hw3 := hhDiagLoop_wf n p z0 z1 ((List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val))
      k1 (k1 + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
    have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hDR1 : 1 ≤ hhDiagRowLen n p := by unfold hhDiagRowLen; omega
    have hw4 : SLC.WF kEnd [Gt.and (kDiag + 2 * (n + 1)) (k1 + 1 + 2 ^ n * hhDiagRowLen n p - 1),
        Gt.xor (nRawHH n p + 2) kEnd] := by
      intro j hj
      cases j with
      | zero => simp [Gt.Reads]; omega
      | succ j =>
        cases j with
        | zero => simp [Gt.Reads]; omega
        | succ j => simp at hj
    have hlen1 : (eqGt z0 z1 (posStepHH n p) (n + 1) 0 kDiag).length = 2 * (n + 1) + 1 := eqGt_length ..
    have hk1_eq : kDiag + (2 * (n + 1) + 1) = k1 := by dsimp only [k1]; omega
    have hlen3 : (hhDiagLoop n p z0 z1 ((List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val)) k1 (k1 + 1)).length =
        2 ^ n * hhDiagRowLen n p := by
      rw [hhDiagLoop_length, List.length_map, List.length_finRange]
    have hC1 := wf_append hw3 (by rw [hlen3]; exact hw4)
    have hB1 := wf_append hw2 (by rw [List.length_singleton]; exact hC1)
    have hA1 := wf_append hw1 (by rw [hlen1, hk1_eq]; exact hB1)
    rw [List.append_assoc, List.append_assoc]
    exact hA1
  have hrefl : ∀ (rs : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) (acc k : ℕ),
      (∀ r ∈ rs, r.2.2.length = 2 ^ n) → nRawHH n p + 2 ≤ k → acc < k →
      SLC.WF k (hhReflLoop n p z0 z1 rs acc k) := by
    intro rs
    induction rs with
    | nil => intros; intro j hj; simp [hhReflLoop] at hj
    | cons r rs ih =>
      intro acc k hr hk hacc
      rcases r with ⟨σ, vd, rows⟩
      have hlen0 : rows.length = 2 ^ n := hr _ List.mem_cons_self
      set k1 := k + 2 * (n + 1) + 1
      set k2 := k1 + denseCircLen (2 ^ n) (hhE n p)
      have hw1 := eqGt_wf z0 z1 (posStepHH n p) (n + 1) σ k (by omega) (by omega) (by omega)
      have hw2 := denseCircCore_wf (2 ^ n) (hhE n p) k1 posMaskHH (posTagHH n p) (posLabHH n p)
        (posOffHH n p) vd rows (by omega) (by omega) (by omega) (by omega)
      have hDc1 : 1 ≤ denseCircLen (2 ^ n) (hhE n p) := by unfold denseCircLen; omega
      have hw3 : SLC.WF k2 [Gt.and (k + 2 * (n + 1)) (k1 + denseCircLen (2 ^ n) (hhE n p) - 1),
          Gt.xor acc k2] := by
        intro j hj
        cases j with
        | zero => simp [Gt.Reads]; omega
        | succ j =>
          cases j with
          | zero => simp [Gt.Reads]; omega
          | succ j => simp at hj
      have hk1_eq : k + (2 * (n + 1) + 1) = k1 := by dsimp only [k1]; omega
      have hB1 := wf_append hw2 (by rw [denseCircCore_length, hlen0]; exact hw3)
      have hA1 := wf_append hw1 (by rw [eqGt_length, hk1_eq]; exact hB1)
      have hBlen : (hhReflBranch n p z0 z1 σ vd rows acc k).length = hhReflBranchLen n p := by
        simp only [hhReflBranch, List.length_append, List.length_cons, List.length_nil,
          eqGt_length, denseCircCore_length, hlen0, hhReflBranchLen, denseCircLen]
      have hih := ih (k + hhReflBranchLen n p - 1) (k + hhReflBranchLen n p)
        (fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')) (by omega) (by unfold hhReflBranchLen; omega)
      dsimp only [hhReflLoop]
      exact wf_append (by unfold hhReflBranch; rw [List.append_assoc]; exact hA1) (by rw [hBlen]; exact hih)
  have hpro_len : ([Gt.const 0, Gt.const 1, Gt.const 0] : List SLC.Gt).length = 3 := rfl
  have hrefl_wf := hrefl
    ((List.finRange (2 ^ n)).map fun j =>
      (j.val + 1, valid (2 ^ n) (hhE n p) (y j.succ), denseRows (2 ^ n) (hhE n p) (y j.succ)))
    (kRefl - 1) kRefl
    (fun r hr => by obtain ⟨j, _, rfl⟩ := List.mem_map.1 hr; exact denseRows_length ..)
    (by omega) (by dsimp only [kRefl, hhDiagLen]; omega)
  unfold hhBoolCircOf
  rw [List.append_assoc]
  exact wf_append hpro (by
    rw [hpro_len]
    exact wf_append hdiag (by rw [hhDiagBranch_length]; exact hrefl_wf))

set_option maxHeartbeats 600000 in
/-- **Exact raw-wire semantic evaluation** of `hhBoolCircOf` on `rawMemHH`. -/
theorem hhBoolCircOf_eval (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    (q_in : (Fin (KD (2 ^ n) (hhE n p)) → ZMod 2) ×
      (St (Fin (n + 2)) × St (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p)))) :
    SLC.run (rawMemHH n p q_in) (nRawHH n p) (hhBoolCircOf n p y κ)
        (nRawHH n p + hhCircLen n p - 1) =
      wordFn (gHH n p y κ) q_in := by
  set w0 := rawMemHH n p q_in
  set z0 := nRawHH n p
  set z1 := nRawHH n p + 1
  set kDiag := nRawHH n p + 3
  set kRefl := kDiag + hhDiagLen n p
  set σVal := bitsNat fun j : Fin (n + 1) => q_in.2.1 j.succ
  have hσ_lt : σVal < 2 ^ (n + 1) := bitsNat_lt _
  have hstep_wn : wireNum w0 (posStepHH n p) (n + 1) = σVal := by
    rw [wireNum_eq_bitsNat]
    congr 1; funext j; exact rawBitsHH_step n p q_in j
  have htgt_wn : wireNum w0 (posTgtHH n p) (K₁ (2 ^ n)) =
      bitsNat fun j : Fin (K₁ (2 ^ n)) => q_in.2.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))) := by
    rw [wireNum_eq_bitsNat]
    congr 1; funext j; exact rawBitsHH_tgt n p q_in j
  have hpro_len : ([Gt.const 0, Gt.const 1, Gt.const 0] : List SLC.Gt).length = 3 := rfl
  unfold hhBoolCircOf
  rw [List.append_assoc, SLC.run_append, hpro_len, SLC.run_append, hhDiagBranch_length]
  set w1 := SLC.run w0 (nRawHH n p) [Gt.const 0, Gt.const 1, Gt.const 0]
  have hw1_lt : ∀ j < nRawHH n p, w1 j = w0 j := fun j hj => run_lt w0 _ _ hj
  have hw1_z0 : w1 z0 = 0 := by
    dsimp only [w1, z0]; rw [SLC.run_cons, SLC.run_cons, SLC.run_cons, SLC.run_nil]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]; rfl
  have hw1_z1 : w1 z1 = 1 := by
    dsimp only [w1, z1]; rw [SLC.run_cons, SLC.run_cons, SLC.run_cons, SLC.run_nil]
    rw [Function.update_of_ne (by omega), Function.update_self]; rfl
  have hw1_acc : w1 (nRawHH n p + 2) = 0 := by
    dsimp only [w1]; rw [SLC.run_cons, SLC.run_cons, SLC.run_cons, SLC.run_nil]
    rw [Function.update_self]; rfl
  -- Evaluate diagonal branch
  set w2 := SLC.run w1 kDiag (hhDiagBranch n p z0 z1 κ (nRawHH n p + 2) kDiag)
  have hw2_lt : ∀ j < kDiag, w2 j = w1 j := fun j hj => run_lt w1 _ _ hj
  have hdiag_val : w2 (kRefl - 1) =
      if σVal = 0 then
        wordFn (gHH n p y κ) q_in
      else 0 := by
    dsimp only [w2, hhDiagBranch]
    set k1 := kDiag + 2 * (n + 1) + 1
    set rows := (List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val)
    set kEnd := k1 + 1 + 2 ^ n * hhDiagRowLen n p
    have hk1_eq : kDiag + (2 * (n + 1) + 1) = k1 := by dsimp only [k1]; omega
    rw [List.append_assoc, List.append_assoc, SLC.run_append, SLC.run_append, SLC.run_append,
        eqGt_length, hk1_eq, List.length_singleton, hhDiagLoop_length, List.length_map, List.length_finRange]
    set wa := SLC.run w1 kDiag (eqGt z0 z1 (posStepHH n p) (n + 1) 0 kDiag)
    set wb := SLC.run wa k1 [Gt.const 0]
    set wc := SLC.run wb (k1 + 1) (hhDiagLoop n p z0 z1 rows k1 (k1 + 1))
    have hwa_lt : ∀ j < kDiag, wa j = w1 j := fun j hj => run_lt _ _ _ hj
    have hwb_lt : ∀ j < k1, wb j = wa j := fun j hj => run_lt _ _ _ hj
    have hwc_lt : ∀ j < k1 + 1, wc j = wb j := fun j hj => run_lt _ _ _ hj
    have hwa_eq : wa (kDiag + 2 * (n + 1)) = if σVal = 0 then 1 else 0 := by
      have h := eqGt_eval w1 z0 z1 (posStepHH n p) (n + 1) 0 kDiag (by omega) (by omega) hw1_z0 hw1_z1
        (by dsimp only [kDiag]; unfold posStepHH nRawHH; omega)
      have hwn : wireNum w1 (posStepHH n p) (n + 1) = σVal := by
        rw [← hstep_wn]; exact wireNum_congr fun j hj => hw1_lt _ (by unfold posStepHH nRawHH; omega)
      dsimp only [wa]
      rw [h, hwn, Nat.zero_mod]
    have hwb_init : wb k1 = 0 := by dsimp only [wb]; simp [SLC.run_cons, SLC.run_nil, Gt.val]
    have h2n_pos : (2 ^ n : ℕ) ≠ 0 := by positivity
    have hwc_diag : wc (k1 + 1 + 2 ^ n * hhDiagRowLen n p - 1) =
        (rows.map fun r =>
          (if wireNum w0 (posTgtHH n p) (K₁ (2 ^ n)) = r.1 % 2 ^ K₁ (2 ^ n) then (1 : ZMod 2) else 0) *
            parVal w0 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r.2).sum := by
      have h := hhDiagLoop_eval n p wb z0 z1 rows k1 (k1 + 1)
        (by omega) (by omega)
        (by rw [hwb_lt z0 (by omega), hwa_lt z0 (by omega), hw1_z0])
        (by rw [hwb_lt z1 (by omega), hwa_lt z1 (by omega), hw1_z1])
        (by omega) (by dsimp only [k1, kDiag]; unfold posTgtHH nRawHH; omega)
        (by dsimp only [k1, kDiag]; unfold posMaskHH nRawHH KD; omega)
      simp only [rows, List.length_map, List.length_finRange, h2n_pos, ↓reduceIte] at h
      dsimp only [wc, rows]
      rw [h, hwb_init, zero_add]
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      have hwn : wireNum wb (posTgtHH n p) (K₁ (2 ^ n)) = wireNum w0 (posTgtHH n p) (K₁ (2 ^ n)) :=
        wireNum_congr fun j hj => by
          rw [hwb_lt _ (by dsimp only [k1, kDiag]; unfold posTgtHH nRawHH; omega),
              hwa_lt _ (by dsimp only [kDiag]; unfold posTgtHH nRawHH; omega),
              hw1_lt _ (by unfold posTgtHH nRawHH; omega)]
      have hpv : parVal wb (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r.2 =
          parVal w0 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r.2 :=
        parVal_congr fun j hj => by
          rw [hwb_lt _ (by dsimp only [k1, kDiag]; unfold posMaskHH nRawHH KD; omega),
              hwa_lt _ (by dsimp only [kDiag]; unfold posMaskHH nRawHH KD; omega),
              hw1_lt _ (by unfold posMaskHH nRawHH KD; omega)]
      rw [hwn, hpv]
    have hidx : kRefl - 1 = kEnd + 1 := by dsimp only [kRefl, kEnd, k1, hhDiagLen]; omega
    rw [hidx]
    simp only [SLC.run_cons, SLC.run_nil, Gt.val]
    rw [Function.update_self, Function.update_of_ne (by omega : nRawHH n p + 2 ≠ kEnd),
        Function.update_self, hwc_lt (nRawHH n p + 2) (by omega), hwb_lt (nRawHH n p + 2) (by omega),
        hwa_lt (nRawHH n p + 2) (by omega), hw1_acc, zero_add,
        hwc_lt (kDiag + 2 * (n + 1)) (by omega), hwb_lt (kDiag + 2 * (n + 1)) (by omega),
        hwa_eq, hwc_diag]
    by_cases h0 : σVal = 0
    · simp only [h0, ↓reduceIte, one_mul]
      set xTgt : Fin (2 ^ n) :=
        ⟨bitsNat fun j : Fin (K₁ (2 ^ n)) => q_in.2.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))),
          bitsNat_K1_pow_lt n _⟩
      have hK1 : 2 ^ K₁ (2 ^ n) = 2 ^ n := congrArg (2 ^ ·) (Nat.clog_pow 2 n (by norm_num))
      have hsum : (rows.map fun r =>
          (if wireNum w0 (posTgtHH n p) (K₁ (2 ^ n)) = r.1 % 2 ^ K₁ (2 ^ n) then (1 : ZMod 2) else 0) *
            parVal w0 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) r.2).sum =
          parVal w0 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) (κ xTgt).val := by
        simp only [rows, List.map_map, Function.comp_apply, ← Fin.sum_univ_def, htgt_wn]
        have heq : ∀ x : Fin (2 ^ n),
            (xTgt.val = x.val % 2 ^ K₁ (2 ^ n)) ↔ x = xTgt := fun x => by
          rw [hK1, Nat.mod_eq_of_lt x.2]; exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
        simp_rw [show bitsNat (fun j : Fin (K₁ (2 ^ n)) => q_in.2.2 (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))))) = xTgt.val from rfl,
          heq, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq']
        simp
      rw [hsum]
      change _ = dot (gHH n p y κ q_in.2) q_in.1
      unfold gHH
      dsimp only
      rw [show (bitsNat fun j : Fin (n + 1) => q_in.2.1 j.succ) = σVal from rfl]
      simp only [h0, ↓reduceIte]
      have hsplit : q_in.1 = Fin.append (splitL q_in.1)
          (Fin.append (splitL (splitR q_in.1)) (splitR (splitR q_in.1))) := by
        rw [append_split, append_split]
      conv_rhs => rw [hsplit]
      simp only [dot_append, dot_zero_left, zero_add, add_zero]
      rw [parVal_eq_dot]
      have hrc : recCode (K₂ (2 ^ n) (hhE n p)) (Qn (2 ^ n) (hhE n p)) (Bn (hhE n p)) (0, 0, κ xTgt) =
          natBits (K₂ (2 ^ n) (hhE n p)) (κ xTgt).val := by
        unfold recCode enumCode
        refine congrArg (natBits (K₂ (2 ^ n) (hhE n p))) ?_
        rw [index_recT]
        simp only [Fin.val_zero, mul_zero, add_zero]
      rw [hrc]
      refine congrArg (dot (natBits (K₂ (2 ^ n) (hhE n p)) (κ xTgt).val)) ?_
      funext j
      have hj : K₁ (2 ^ n) + j.val < KD (2 ^ n) (hhE n p) := by unfold KD; omega
      have hm := rawBitsHH_mask n p q_in ⟨K₁ (2 ^ n) + j.val, hj⟩
      change rawMemHH n p q_in (K₁ (2 ^ n) + j.val) = splitL (splitR q_in.1) j
      rw [hm]
      unfold splitL splitR
      exact congrArg q_in.1 (Fin.ext rfl)
    · simp [h0]
  -- Evaluate reflection loop
  have hrefl_eval : ∀ (l : List (Fin (2 ^ n))) (w : ℕ → ZMod 2) (acc k : ℕ),
      (∀ j < nRawHH n p, w j = w0 j) →
      w z0 = 0 → w z1 = 1 → nRawHH n p + 2 ≤ k → acc < k →
      SLC.run w k (hhReflLoop n p z0 z1
          (l.map fun j => (j.val + 1, valid (2 ^ n) (hhE n p) (y j.succ), denseRows (2 ^ n) (hhE n p) (y j.succ)))
          acc k)
        (if l.length = 0 then acc else k + l.length * hhReflBranchLen n p - 1) =
      w acc + (l.map fun j =>
        (if σVal = j.val + 1 then (1 : ZMod 2) else 0) *
          wordFn (gDL (y j.succ)) (q_in.1, (fun _ => q_in.2.1 0, fun v => q_in.2.2 (Sum.inl v)))).sum := by
    intro l
    induction l with
    | nil => intros; simp [hhReflLoop, SLC.run]
    | cons j ls ih =>
      intro w acc k hw hz0w hz1w hk hacc
      simp only [List.map_cons, hhReflLoop, List.length_cons, Nat.succ_ne_zero, ↓reduceIte, List.sum_cons]
      set kNext := k + hhReflBranchLen n p
      have hblen : (hhReflBranch n p z0 z1 (j.val + 1) (valid (2 ^ n) (hhE n p) (y j.succ))
          (denseRows (2 ^ n) (hhE n p) (y j.succ)) acc k).length = hhReflBranchLen n p := by
        simp only [hhReflBranch, List.length_append, List.length_cons, List.length_nil,
          eqGt_length, denseCircCore_length, denseRows_length, hhReflBranchLen, denseCircLen]
      rw [SLC.run_append, hblen]
      set w' := SLC.run w k (hhReflBranch n p z0 z1 (j.val + 1) (valid (2 ^ n) (hhE n p) (y j.succ))
        (denseRows (2 ^ n) (hhE n p) (y j.succ)) acc k)
      have hw'_lt : ∀ i < k, w' i = w i := fun i hi => run_lt _ _ _ hi
      have hw'_acc : w' (kNext - 1) = w acc +
          (if σVal = j.val + 1 then (1 : ZMod 2) else 0) *
            wordFn (gDL (y j.succ)) (q_in.1, (fun _ => q_in.2.1 0, fun v => q_in.2.2 (Sum.inl v))) := by
        dsimp only [w', hhReflBranch]
        set k1 := k + 2 * (n + 1) + 1
        set k2 := k1 + denseCircLen (2 ^ n) (hhE n p)
        have hk1_eq : k + (2 * (n + 1) + 1) = k1 := by dsimp only [k1]; omega
        have hk2_eq : k1 + (5 + 2 ^ n * denseStepLen (2 ^ n) (hhE n p) + 8) = k2 := rfl
        rw [List.append_assoc, SLC.run_append, SLC.run_append, eqGt_length, hk1_eq,
            denseCircCore_length, denseRows_length, hk2_eq]
        set wa := SLC.run w k (eqGt z0 z1 (posStepHH n p) (n + 1) (j.val + 1) k)
        set wb := SLC.run wa k1 (denseCircCore (2 ^ n) (hhE n p) k1 posMaskHH (posTagHH n p)
          (posLabHH n p) (posOffHH n p) (valid (2 ^ n) (hhE n p) (y j.succ))
          (denseRows (2 ^ n) (hhE n p) (y j.succ)))
        have hwa_lt : ∀ i < k, wa i = w i := fun i hi => run_lt _ _ _ hi
        have hwb_lt : ∀ i < k1, wb i = wa i := fun i hi => run_lt _ _ _ hi
        have hwa_eq : wa (k + 2 * (n + 1)) = if σVal = j.val + 1 then 1 else 0 := by
          have h := eqGt_eval w z0 z1 (posStepHH n p) (n + 1) (j.val + 1) k (by omega) (by omega)
            hz0w hz1w (by unfold posStepHH; unfold nRawHH at hk; omega)
          have hwn : wireNum w (posStepHH n p) (n + 1) = σVal := by
            rw [← hstep_wn]; exact wireNum_congr fun i hi => hw _ (by unfold posStepHH nRawHH; omega)
          have hmod : (j.val + 1) % 2 ^ (n + 1) = j.val + 1 := by
            have := j.2; rw [pow_succ]; exact Nat.mod_eq_of_lt (by omega)
          dsimp only [wa]
          rw [h, hwn, hmod]
        have hwb_dense : wb (k1 + denseCircLen (2 ^ n) (hhE n p) - 1) =
            wordFn (gDL (y j.succ)) (q_in.1, (fun _ => q_in.2.1 0, fun v => q_in.2.2 (Sum.inl v))) :=
          denseCircCore_eq_wordFn (2 ^ n) (hhE n p) (y j.succ)
            (q_in.1, (fun _ => q_in.2.1 0, fun v => q_in.2.2 (Sum.inl v))) wa k1
            posMaskHH (posTagHH n p) (posLabHH n p) (posOffHH n p)
            (by dsimp only [k1]; unfold posMaskHH; unfold nRawHH at hk; omega)
            (by dsimp only [k1]; unfold posTagHH; unfold nRawHH at hk; omega)
            (by dsimp only [k1]; unfold posLabHH; unfold nRawHH at hk; omega)
            (by dsimp only [k1]; unfold posOffHH; unfold nRawHH at hk; omega)
            (fun i => by rw [hwa_lt _ (by unfold posMaskHH; unfold nRawHH at hk; omega), hw _ (by unfold posMaskHH nRawHH; omega)]; simpa [posMaskHH] using rawBitsHH_mask n p q_in i)
            (by rw [hwa_lt _ (by unfold posTagHH; unfold nRawHH at hk; omega), hw _ (by unfold posTagHH nRawHH; omega)]; exact rawBitsHH_tag n p q_in)
            (fun i => by rw [hwa_lt _ (by unfold posLabHH; unfold nRawHH at hk; omega), hw _ (by unfold posLabHH nRawHH; omega)]; exact rawBitsHH_lab n p q_in i)
            (fun i => by rw [hwa_lt _ (by unfold posOffHH; unfold nRawHH at hk; omega), hw _ (by unfold posOffHH nRawHH; omega)]; exact rawBitsHH_off n p q_in i)
        have hidx : kNext - 1 = k2 + 1 := by dsimp only [kNext, k2, k1, hhReflBranchLen]; omega
        rw [hidx]
        simp only [SLC.run_cons, SLC.run_nil, Gt.val]
        rw [Function.update_self, Function.update_of_ne (by omega : acc ≠ k2), Function.update_self,
            hwb_lt acc (by omega), hwa_lt acc hacc, hwb_lt (k + 2 * (n + 1)) (by omega),
            hwa_eq, hwb_dense]
      have hih := ih w' (kNext - 1) kNext
        (fun i hi => by rw [hw'_lt i (by omega), hw i hi])
        (by rw [hw'_lt z0 (by omega), hz0w]) (by rw [hw'_lt z1 (by omega), hz1w])
        (by omega) (by dsimp only [kNext]; unfold hhReflBranchLen; omega)
      have hidx : (if ls.length = 0 then kNext - 1 else kNext + ls.length * hhReflBranchLen n p - 1) =
          k + (ls.length + 1) * hhReflBranchLen n p - 1 := by
        split_ifs with h0
        · dsimp only [kNext]; simp [h0]
        · dsimp only [kNext]; rw [Nat.succ_mul]; omega
      rw [hidx] at hih
      rw [hih, hw'_acc, add_assoc]
  have h2n_ne : (2 ^ n : ℕ) ≠ 0 := by positivity
  have hmain := hrefl_eval (List.finRange (2 ^ n)) w2 (kRefl - 1) kRefl
    (fun j hj => by rw [hw2_lt j (by omega), hw1_lt j hj])
    (by rw [hw2_lt z0 (by omega), hw1_z0])
    (by rw [hw2_lt z1 (by omega), hw1_z1])
    (by omega) (by dsimp only [kRefl, hhDiagLen]; omega)
  have hidx_fin : (if (List.finRange (2 ^ n)).length = 0 then kRefl - 1
      else kRefl + (List.finRange (2 ^ n)).length * hhReflBranchLen n p - 1) =
      nRawHH n p + hhCircLen n p - 1 := by
    simp only [List.length_finRange, h2n_ne, ↓reduceIte]
    dsimp only [kRefl, kDiag, hhCircLen]; omega
  rw [hidx_fin] at hmain
  rw [hmain, hdiag_val]
  by_cases h0 : σVal = 0
  · simp only [h0, ↓reduceIte]
    have hsum0 : ((List.finRange (2 ^ n)).map fun j : Fin (2 ^ n) =>
        (if (0 : ℕ) = j.val + 1 then (1 : ZMod 2) else 0) *
          wordFn (gDL (y j.succ)) (q_in.1, (fun _ => q_in.2.1 0, fun v => q_in.2.2 (Sum.inl v)))).sum = 0 := by
      simp
    rw [hsum0, add_zero]
  · simp only [h0, ↓reduceIte, zero_add]
    simp only [← Fin.sum_univ_def]
    by_cases hlt : σVal < 2 ^ n + 1
    · set j0 : Fin (2 ^ n) := ⟨σVal - 1, by omega⟩
      have heq : ∀ j : Fin (2 ^ n), (σVal = j.val + 1) ↔ j = j0 := fun j =>
        ⟨fun h => Fin.ext (by dsimp only [j0]; omega), fun h => by subst h; dsimp only [j0]; omega⟩
      simp_rw [heq, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      have hj0 : j0.succ = ⟨σVal, hlt⟩ := Fin.ext (by simp [j0]; omega)
      rw [hj0]
      change dot (gDL (y ⟨σVal, hlt⟩) _) q_in.1 = dot (gHH n p y κ q_in.2) q_in.1
      refine congrArg (fun v => dot v q_in.1) ?_
      unfold gHH gDL
      dsimp only
      rw [show (bitsNat fun j : Fin (n + 1) => q_in.2.1 j.succ) = σVal from rfl,
          ite_eq_right_iff.2 (fun h => (h0 h).elim)]
      simp only [hlt, ↓reduceDIte]
    · have hnone : ∀ j : Fin (2 ^ n), σVal ≠ j.val + 1 := fun j => by have := j.2; omega
      simp only [hnone, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      symm
      change dot (gHH n p y κ q_in.2) q_in.1 = 0
      unfold gHH
      dsimp only
      rw [show (bitsNat fun j : Fin (n + 1) => q_in.2.1 j.succ) = σVal from rfl,
          ite_eq_right_iff.2 (fun h => (h0 h).elim)]
      simp only [hlt, ↓reduceDIte, dot_zero_left]

/-! ### 3. Indexed bit-cost evaluation of `hhBoolCirc` via `Refined.BitEval.evalBits` -/

/-- Field width `v` for serializing and evaluating `hhBoolCirc n p Uin` (independent of `Uin`). -/
def hhWidth : ℕ := RandomSubcubic.EvaluateBit.width (nRawHH n p) (hhCircLen n p)

theorem hhWidth_le : hhWidth n p ≤ 3 * n + 2 * (n + p + 1) + 25 := by
  unfold hhWidth RandomSubcubic.EvaluateBit.width
  have hR := nRawHH_le n p
  have hC := hhCircLen_le n p
  set M := n + p + 1
  have hM1 : 1 ≤ M := by omega
  have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have h2n2 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow 2 _ h2n1
  have hMpow : M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : nRawHH n p + hhCircLen n p + 1 ≤ 2 ^ (2 * n + M + 20) := by
    have hA : nRawHH n p + hhCircLen n p + 1 ≤ 2 ^ 20 * (2 ^ n) ^ 2 * M := by
      have hMle : M ≤ (2 ^ n) ^ 2 * M := Nat.le_mul_of_pos_left M h2n2
      have h20 : 2 ^ 20 * (2 ^ n) ^ 2 * M = 1048576 * ((2 ^ n) ^ 2 * M) := by ring
      have hC' : hhCircLen n p ≤ 20000 * ((2 ^ n) ^ 2 * M) := by simpa [mul_assoc] using hC
      rw [h20]; omega
    calc nRawHH n p + hhCircLen n p + 1
        ≤ 2 ^ 20 * (2 ^ n) ^ 2 * M := hA
      _ ≤ 2 ^ 20 * (2 ^ n) ^ 2 * 2 ^ M := Nat.mul_le_mul_left _ hMpow
      _ = 2 ^ (2 * n + M + 20) := by
          rw [sq, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hcl := Nat.clog_le_of_le_pow h1
  omega

/-- **Indexed bit-cost evaluation of `hhBoolCirc`** on the raw query wires of `WHH n p`. -/
theorem hhBoolCircOf_bitEval (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    (q_in : (Fin (KD (2 ^ n) (hhE n p)) → ZMod 2) ×
      (St (Fin (n + 2)) × St (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p)))) :
    let v := hhWidth n p
    let bs := IBC.serial v (hhBoolCircOf n p y κ)
    let ev := Refined.BitEval.evalBits v (hhCircLen n p) (List.ofFn (rawBitsHH n p q_in)) bs
    ev.val = wordFn (gHH n p y κ) q_in ∧
      ev.cost ≤ 10 ^ 8 * (2 ^ n) ^ 2 * (n + p + 1) ^ 2 := by
  set v := hhWidth n p
  have hv3 : 3 ≤ v := by unfold v hhWidth RandomSubcubic.EvaluateBit.width; omega
  have hv_gt : 2 < 2 ^ v := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3) (Nat.pow_le_pow_right (by norm_num) hv3)
  have hfit : nRawHH n p + hhCircLen n p < 2 ^ v := by
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (nRawHH n p + hhCircLen n p + 1)
    have h2 : 2 ^ Nat.clog 2 (nRawHH n p + hhCircLen n p + 1) ≤ 2 ^ v :=
      Nat.pow_le_pow_right (by norm_num) (by unfold v hhWidth RandomSubcubic.EvaluateBit.width; omega)
    omega
  have hlen : (hhBoolCircOf n p y κ).length = hhCircLen n p := hhBoolCircOf_length n p y κ
  have hGpos : 0 < (hhBoolCircOf n p y κ).length := by rw [hlen]; unfold hhCircLen; omega
  have hreads : ∀ g ∈ hhBoolCircOf n p y κ, g.Reads (2 ^ v) := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
    have hw := hhBoolCircOf_wf n p y κ j hj
    have hlt : nRawHH n p + j < 2 ^ v := by rw [hlen] at hj; omega
    cases hgx : (hhBoolCircOf n p y κ)[j] with
    | const _ => trivial
    | not a => rw [hgx] at hw; exact lt_trans hw hlt
    | and a b => rw [hgx] at hw; exact ⟨lt_trans hw.1 hlt, lt_trans hw.2 hlt⟩
    | xor a b => rw [hgx] at hw; exact ⟨lt_trans hw.1 hlt, lt_trans hw.2 hlt⟩
  have hev := Refined.BitEval.evalBits_spec v (List.ofFn (rawBitsHH n p q_in)) (hhBoolCircOf n p y κ)
    (by simp [hlen, hfit]) hreads hv_gt hGpos
  rw [hlen] at hev
  have hrunIn : SLC.run (fun _ => 0) 0 ((List.ofFn (rawBitsHH n p q_in)).map Gt.const) = rawMemHH n p q_in := by
    rw [Refined.BitEval.run_inputs]; rfl
  refine ⟨?_, ?_⟩
  · change (Refined.BitEval.evalBits v (hhCircLen n p) (List.ofFn (rawBitsHH n p q_in))
      (RandomSubcubic.ProductSerial.emit v (hhBoolCircOf n p y κ)).val).val = _
    rw [hev.1, hrunIn, List.length_ofFn]
    exact hhBoolCircOf_eval n p y κ q_in
  · change (Refined.BitEval.evalBits v (hhCircLen n p) (List.ofFn (rawBitsHH n p q_in))
      (RandomSubcubic.ProductSerial.emit v (hhBoolCircOf n p y κ)).val).cost ≤ _
    have hc := hev.2
    rw [List.length_ofFn] at hc
    set M := n + p + 1
    have h2n1 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
    have hR := nRawHH_le n p
    have hR2 : nRawHH n p ≤ 500000 * (2 ^ n) ^ 2 * M := by
      have h1 : M ≤ (2 ^ n) ^ 2 * M := Nat.le_mul_of_pos_left M h2n1
      calc nRawHH n p ≤ 500000 * M := hR
        _ ≤ 500000 * ((2 ^ n) ^ 2 * M) := Nat.mul_le_mul_left _ h1
        _ = 500000 * (2 ^ n) ^ 2 * M := by ring
    have hC := hhCircLen_le n p
    have hvL : v ≤ 30 * M := by have := hhWidth_le n p; omega
    have h2v : 2 * v + 2 ≤ 62 * M := by omega
    have h6v : 6 * v + 8 ≤ 188 * M := by omega
    have h1 : nRawHH n p * (2 * v + 2) ≤ (500000 * (2 ^ n) ^ 2 * M) * (62 * M) :=
      Nat.mul_le_mul hR2 h2v
    have h2 : hhCircLen n p * (6 * v + 8) ≤ (20000 * (2 ^ n) ^ 2 * M) * (188 * M) :=
      Nat.mul_le_mul hC h6v
    calc _ ≤ nRawHH n p * (2 * v + 2) + hhCircLen n p * (6 * v + 8) := hc
      _ ≤ (500000 * (2 ^ n) ^ 2 * M) * (62 * M) + (20000 * (2 ^ n) ^ 2 * M) * (188 * M) :=
          Nat.add_le_add h1 h2
      _ = 34760000 * ((2 ^ n) ^ 2 * M ^ 2) := by ring
      _ ≤ 10 ^ 8 * ((2 ^ n) ^ 2 * M ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
      _ = 10 ^ 8 * (2 ^ n) ^ 2 * M ^ 2 := by ring

end RawCircHH

/-! ### 4. Counted classical compilation cost (`N^3 poly(n + p)`) and unified Proposition G.1 -/

section CompileCost

/-! #### Basic counted helpers (`pow2C`, `clog2C`, counted layout and width) -/

private theorem sum_cN_step {x a b k B : ℕ} (hx : x ≤ (k + 1) * cN B B)
    (ha : a ≤ B) (hb : b ≤ B) : x + cN a b ≤ (k + 2) * cN B B := by
  have h1 : (k + 2) * cN B B = (k + 1) * cN B B + cN B B := by ring
  rw [h1]; exact Nat.add_le_add hx (cN_mono ha hb)

private theorem one_mul_cN {a b B : ℕ} (ha : a ≤ B) (hb : b ≤ B) :
    cN a b ≤ 1 * cN B B := by
  simpa using cN_mono ha hb

/-- Counted exponentiation `2 ^ k` by repeated doubling, charging both the loop-counter decrement
and the doubling step. -/
def pow2C : ℕ → Cnt ℕ
  | 0 => ⟨1, 0⟩
  | k + 1 =>
      let r := pow2C k
      ⟨2 * r.val, cN (k + 1) 1 + cN 2 r.val + r.cost⟩

theorem pow2C_val : ∀ k : ℕ, (pow2C k).val = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp only [pow2C, pow2C_val k, pow_succ']

theorem pow2C_cost_le : ∀ (k B : ℕ), 2 ≤ B → 2 ^ k ≤ B → (pow2C k).cost ≤ 2 * k * cN B B
  | 0, _, _, _ => by simp [pow2C]
  | k + 1, B, hB, hpow => by
      simp only [pow2C, pow2C_val]
      have hk1 : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have h2k : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1 : cN (k + 1) 1 ≤ cN B B := cN_mono (le_trans hk1 hpow) (by omega)
      have h2 : cN 2 (2 ^ k) ≤ cN B B := cN_mono hB (le_trans h2k hpow)
      have ih := pow2C_cost_le k B hB (le_trans h2k hpow)
      have hr : 2 * (k + 1) * cN B B = 2 * cN B B + 2 * k * cN B B := by ring
      omega

/-- Counted loop computing `Nat.clog 2 m` by doubling `pw = 2 ^ k` until `m ≤ pw`, charging
`cN` for fuel decrement, comparison `m ≤ pw`, increment `k + 1`, and doubling `2 * pw`. -/
def clog2LoopC (m : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, k, _ => ⟨k, 0⟩
  | fuel + 1, k, pw =>
      if m ≤ pw then ⟨k, cN (fuel + 1) 1 + cN m pw⟩
      else
        let rest := clog2LoopC m fuel (k + 1) (2 * pw)
        ⟨rest.val, cN (fuel + 1) 1 + cN m pw + cN k 1 + cN 2 pw + rest.cost⟩

/-- Counted ceiling base-2 logarithm `Nat.clog 2 m`. -/
def clog2C (m : ℕ) : Cnt ℕ := clog2LoopC m m 0 1

theorem clog2LoopC_val (m : ℕ) :
    ∀ (fuel k : ℕ), k ≤ Nat.clog 2 m → Nat.clog 2 m - k ≤ fuel →
      (clog2LoopC m fuel k (2 ^ k)).val = Nat.clog 2 m
  | 0, k, hk, hrem => by
      have : k = Nat.clog 2 m := by omega
      simp [clog2LoopC, this]
  | fuel + 1, k, hk, hrem => by
      unfold clog2LoopC
      split_ifs with hle
      · have : Nat.clog 2 m ≤ k := Nat.clog_le_of_le_pow hle
        dsimp only; omega
      · have hlt : k < Nat.clog 2 m := by
          by_contra hge
          have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
          have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact hle (le_trans h1 h2)
        have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        rw [hp]
        exact clog2LoopC_val m fuel (k + 1) (by omega) (by omega)

theorem clog2C_val (m : ℕ) : (clog2C m).val = Nat.clog 2 m := by
  have hle : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
  simpa [clog2C] using clog2LoopC_val m m 0 (Nat.zero_le _) (by omega)

theorem clog2LoopC_cost_le (m B : ℕ) (hB : 2 ≤ B) (hm : 2 * m ≤ B) :
    ∀ (fuel k : ℕ), fuel ≤ m → k ≤ Nat.clog 2 m →
      (clog2LoopC m fuel k (2 ^ k)).cost ≤ (4 * (Nat.clog 2 m - k) + 2) * cN B B
  | 0, k, _, _ => by simp [clog2LoopC]
  | fuel + 1, k, hf, hk => by
      unfold clog2LoopC
      split_ifs with hle
      · have hpw : 2 ^ k ≤ B := by
          rcases Nat.eq_zero_or_pos k with rfl | hkpos
          · simp; omega
          · have h1 : k - 1 < Nat.clog 2 m := by omega
            have h2 : 2 ^ (k - 1) < m := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 h1
            have h3 : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
            omega
        have c1 : cN (fuel + 1) 1 ≤ cN B B := cN_mono (by omega) (by omega)
        have c2 : cN m (2 ^ k) ≤ cN B B := cN_mono (by omega) hpw
        have hr : 2 * cN B B ≤ (4 * (Nat.clog 2 m - k) + 2) * cN B B :=
          Nat.mul_le_mul_right _ (by omega)
        dsimp only; omega
      · have hlt : k < Nat.clog 2 m := by
          by_contra hge
          have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
          have h2 : 2 ^ Nat.clog 2 m ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact hle (le_trans h1 h2)
        have hpw : 2 ^ k < m := by omega
        have hkB : k ≤ B := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (by omega)
        have c1 : cN (fuel + 1) 1 ≤ cN B B := cN_mono (by omega) (by omega)
        have c2 : cN m (2 ^ k) ≤ cN B B := cN_mono (by omega) (by omega)
        have c3 : cN k 1 ≤ cN B B := cN_mono hkB (by omega)
        have c4 : cN 2 (2 ^ k) ≤ cN B B := cN_mono hB (by omega)
        have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        rw [hp]
        have ih := clog2LoopC_cost_le m B hB hm fuel (k + 1) (by omega) (by omega)
        have hdiff : Nat.clog 2 m - k = (Nat.clog 2 m - (k + 1)) + 1 := by omega
        rw [hdiff]
        have hr : (4 * (Nat.clog 2 m - (k + 1) + 1) + 2) * cN B B =
            4 * cN B B + (4 * (Nat.clog 2 m - (k + 1)) + 2) * cN B B := by ring
        dsimp only; omega

theorem clog2C_cost_le (m B : ℕ) (hB : 2 ≤ B) (hm : 2 * m ≤ B) :
    (clog2C m).cost ≤ (4 * Nat.clog 2 m + 2) * cN B B := by
  simpa [clog2C] using clog2LoopC_cost_le m B hB hm m 0 le_rfl (Nat.zero_le _)

/-- Precomputed scalar parameters, wire offsets, branch lengths, and serialization field width
for `hhBoolCirc` at `(n, p)`, computed once by `hhLayoutC n p` with full `Exec.cN` charges. -/
structure HHLayout where
  N : ℕ
  n1 : ℕ
  t : ℕ
  e : ℕ
  b : ℕ
  bPE : ℕ
  bFE : ℕ
  precE : ℕ
  K1N : ℕ
  qN : ℕ
  K2N : ℕ
  KhN : ℕ
  KxN : ℕ
  KDN : ℕ
  QnN : ℕ
  Qn1 : ℕ
  BnE : ℕ
  nw : ℕ
  nPRef : ℕ
  nRest : ℕ
  posMask : ℕ
  posTag : ℕ
  posStep : ℕ
  posTgt : ℕ
  posLab : ℕ
  posOff : ℕ
  nRaw : ℕ
  pRec : ℕ
  newAcc1 : ℕ
  newHit : ℕ
  newAcc2 : ℕ
  denseStep : ℕ
  denseCirc : ℕ
  diagRow : ℕ
  diagLen : ℕ
  reflBranch : ℕ
  circLen : ℕ
  width : ℕ

/-- Specification asserting that every field of `L : HHLayout` matches the canonical layout
constant at `(n, p)`. -/
structure HHLayoutSpec (n p : ℕ) (L : HHLayout) : Prop where
  hN : L.N = 2 ^ n
  hn1 : L.n1 = n + 1
  ht : L.t = hhT n p
  he : L.e = hhE n p
  hb : L.b = hhNormB n p
  hbPE : L.bPE = bP (hhE n p)
  hbFE : L.bFE = bF (hhE n p)
  hprecE : L.precE = prec (hhE n p)
  hK1N : L.K1N = K₁ (2 ^ n)
  hqN : L.qN = q (2 ^ n) (hhE n p)
  hK2N : L.K2N = K₂ (2 ^ n) (hhE n p)
  hKhN : L.KhN = Kh (2 ^ n) (hhE n p)
  hKxN : L.KxN = Kx (2 ^ n) (hhE n p)
  hKDN : L.KDN = KD (2 ^ n) (hhE n p)
  hQnN : L.QnN = Qn (2 ^ n) (hhE n p)
  hQn1 : L.Qn1 = Qn (2 ^ n) (hhE n p) + 1
  hBnE : L.BnE = Bn (hhE n p)
  hnw : L.nw = nwDL (2 ^ n) (hhE n p)
  hnPRef : L.nPRef = Fintype.card (PRef (2 ^ n) (hhE n p))
  hnRest : L.nRest = nRestWHH n p
  hposMask : L.posMask = posMaskHH
  hposTag : L.posTag = posTagHH n p
  hposStep : L.posStep = posStepHH n p
  hposTgt : L.posTgt = posTgtHH n p
  hposLab : L.posLab = posLabHH n p
  hposOff : L.posOff = posOffHH n p
  hnRaw : L.nRaw = nRawHH n p
  hpRec : L.pRec = pRecOff (2 ^ n) (hhE n p)
  hnewAcc1 : L.newAcc1 = newAcc1Off (2 ^ n) (hhE n p)
  hnewHit : L.newHit = newHitOff (2 ^ n) (hhE n p)
  hnewAcc2 : L.newAcc2 = newAcc2Off (2 ^ n) (hhE n p)
  hdenseStep : L.denseStep = denseStepLen (2 ^ n) (hhE n p)
  hdenseCirc : L.denseCirc = denseCircLen (2 ^ n) (hhE n p)
  hdiagRow : L.diagRow = hhDiagRowLen n p
  hdiagLen : L.diagLen = hhDiagLen n p
  hreflBranch : L.reflBranch = hhReflBranchLen n p
  hcircLen : L.circLen = hhCircLen n p
  hwidth : L.width = hhWidth n p

private structure HHBasicVals where
  N : ℕ
  n1 : ℕ
  t : ℕ
  e : ℕ
  b : ℕ
  bPE : ℕ
  bFE : ℕ
  precE : ℕ
  K1N : ℕ
  qN : ℕ
  qN1 : ℕ
  K2N : ℕ
  KhN : ℕ
  KxN : ℕ
  kd1 : ℕ
  KDN : ℕ
  QnN : ℕ
  Qn1 : ℕ
  BnE : ℕ

private def hhBasicLayoutC (n p : ℕ) : Cnt HHBasicVals :=
  let pN := pow2C n
  let N := pN.val
  let n1 := n + 1
  let t1 := 3 * n
  let t2 := p + t1
  let t := t2 + 16
  let e1 := p + n
  let e := e1 + 6
  let b1 := e + n
  let b := b1 + 12
  let bPE := e + 4
  let bFE := e + 6
  let pr1 := 2 * e
  let precE := pr1 + 18
  let K1N := n
  let q2 := n + pr1
  let qN := q2 + 8
  let k21 := 2 * qN
  let k22 := k21 + bPE
  let K2N := k22 + 2
  let qN1 := qN + 1
  let cKh := clog2C qN1
  let KhN := cKh.val
  let KxN := KhN + bFE
  let kd1 := K2N + KxN
  let KDN := K1N + kd1
  let pQ := pow2C qN
  let QnN := pQ.val
  let Qn1 := QnN + 1
  let pB := pow2C bPE
  let BnE := pB.val
  let cBasic :=
    cN n 1 + cN 3 n + cN p t1 + cN t2 16 + cN p n + cN e1 6 + cN e n + cN b1 12 +
    cN e 4 + cN e 6 + cN 2 e + cN pr1 18 + cN n pr1 + cN q2 8 +
    cN 2 qN + cN k21 bPE + cN k22 2 + cN qN 1 + cN KhN bFE + cN K2N KxN + cN K1N kd1 + cN QnN 1
  ⟨{ N, n1, t, e, b, bPE, bFE, precE, K1N, qN, qN1, K2N, KhN, KxN, kd1, KDN, QnN, Qn1, BnE },
   pN.cost + cKh.cost + pQ.cost + pB.cost + cBasic⟩

private structure HHWireVals where
  nw : ℕ
  nPRef : ℕ
  nRest : ℕ
  posMask : ℕ
  posTag : ℕ
  posStep : ℕ
  posTgt : ℕ
  posLab : ℕ
  posOff : ℕ
  nRaw : ℕ

private def hhWireLayoutC (n1 K1N qN qN1 K2N kd1 KDN : ℕ) : Cnt HHWireVals :=
  let nw1 := kd1 + K1N
  let nw2 := K1N + nw1
  let nw3 := K1N + nw2
  let nw5 := nw3 + qN1
  let nw6 := 600 * K2N
  let nw := nw5 + nw6
  let np1 := 13 * nw
  let nPRef := np1 + 31
  let nr1 := nw1 + 1
  let nr2 := nr1 + nw6
  let nRest := nr2 + nPRef
  let posMask := 0
  let posTag := KDN
  let posStep := KDN + 1
  let posTgt := posStep + n1
  let posLab := posTgt + K1N
  let posOff := posLab + K1N
  let nRaw1 := posOff + qN
  let nRaw := nRaw1 + nRest
  let cWires :=
    cN kd1 K1N + cN K1N nw1 + cN K1N nw2 + cN nw3 qN1 + cN 600 K2N + cN nw5 nw6 +
    cN 13 nw + cN np1 31 + cN nw1 1 + cN nr1 nw6 + cN nr2 nPRef +
    cN KDN 1 + cN posStep n1 + cN posTgt K1N + cN posLab K1N + cN posOff qN + cN nRaw1 nRest
  ⟨{ nw, nPRef, nRest, posMask, posTag, posStep, posTgt, posLab, posOff, nRaw }, cWires⟩

private structure HHDenseOffVals where
  k121 : ℕ
  k221 : ℕ
  pRec : ℕ
  newAcc1 : ℕ
  newHit : ℕ
  newAcc2 : ℕ
  denseStep : ℕ
  denseCirc : ℕ

private def hhDenseOffLayoutC (N K1N qN K2N KhN bFE : ℕ) : Cnt HHDenseOffVals :=
  let q4 := 4 * qN
  let q42 := q4 + 2
  let q43 := q42 + 1
  let k12 := 2 * K1N
  let k121 := k12 + 1
  let k22' := 2 * K2N
  let k221 := k22' + 1
  let kh2 := 2 * KhN
  let kh21 := kh2 + 1
  let bf2 := 2 * bFE
  let bf21 := bf2 + 1
  let prA := q43 + q43
  let prB := prA + k121
  let prC := prB + k221
  let prD := prC + kh21
  let prE := prD + bf21
  let pRec := prE + 1
  let newAcc1 := pRec + 3
  let nh1 := pRec + 4
  let newHit := nh1 + k121
  let newAcc2 := newHit + 2
  let ds1 := 8 * qN
  let ds2 := 4 * K1N
  let ds3 := ds1 + ds2
  let ds4 := ds3 + k22'
  let ds5 := ds4 + kh2
  let ds6 := ds5 + bf2
  let denseStep := ds6 + 19
  let dc1 := N * denseStep
  let dc2 := 5 + dc1
  let denseCirc := dc2 + 8
  let cDenseOff :=
    cN 4 qN + cN q4 2 + cN q42 1 + cN 2 K1N + cN k12 1 + cN 2 K2N + cN k22' 1 +
    cN 2 KhN + cN kh2 1 + cN 2 bFE + cN bf2 1 +
    cN q43 q43 + cN prA k121 + cN prB k221 + cN prC kh21 + cN prD bf21 + cN prE 1 +
    cN pRec 3 + cN pRec 4 + cN nh1 k121 + cN newHit 2 +
    cN 8 qN + cN 4 K1N + cN ds1 ds2 + cN ds3 k22' + cN ds4 kh2 + cN ds5 bf2 + cN ds6 19 +
    cN N denseStep + cN 5 dc1 + cN dc2 8
  ⟨{ k121, k221, pRec, newAcc1, newHit, newAcc2, denseStep, denseCirc }, cDenseOff⟩

private structure HHBranchVals where
  diagRow : ℕ
  diagLen : ℕ
  reflBranch : ℕ
  circLen : ℕ
  width : ℕ

private def hhBranchLayoutC (N n1 k121 k221 denseCirc nRaw : ℕ) : Cnt HHBranchVals :=
  let dr1 := k121 + k221
  let diagRow := dr1 + 2
  let n2 := 2 * n1
  let n21 := n2 + 1
  let n22 := n21 + 1
  let dl1 := N * diagRow
  let dl2 := n22 + dl1
  let diagLen := dl2 + 2
  let rb1 := n21 + denseCirc
  let reflBranch := rb1 + 2
  let cl1 := 3 + diagLen
  let cl2 := N * reflBranch
  let circLen := cl1 + cl2
  let wSum := nRaw + circLen
  let wSum1 := wSum + 1
  let cW := clog2C wSum1
  let width := 3 + cW.val
  let cHHOff :=
    cN k121 k221 + cN dr1 2 + cN 2 n1 + cN n2 1 + cN n21 1 +
    cN N diagRow + cN n22 dl1 + cN dl2 2 +
    cN n21 denseCirc + cN rb1 2 + cN 3 diagLen + cN N reflBranch + cN cl1 cl2 +
    cN nRaw circLen + cN wSum 1 + cN 3 cW.val
  ⟨{ diagRow, diagLen, reflBranch, circLen, width }, cW.cost + cHHOff⟩

/-- Single counted routine computing every layout offset, branch length, and serialization field
width for `hhBoolCirc` at `(n, p)`. -/
def hhLayoutC (n p : ℕ) : Cnt HHLayout :=
  let bV := hhBasicLayoutC n p
  let wV := hhWireLayoutC bV.val.n1 bV.val.K1N bV.val.qN bV.val.qN1 bV.val.K2N bV.val.kd1 bV.val.KDN
  let dV := hhDenseOffLayoutC bV.val.N bV.val.K1N bV.val.qN bV.val.K2N bV.val.KhN bV.val.bFE
  let rV := hhBranchLayoutC bV.val.N bV.val.n1 dV.val.k121 dV.val.k221 dV.val.denseCirc wV.val.nRaw
  ⟨{ N := bV.val.N, n1 := bV.val.n1, t := bV.val.t, e := bV.val.e, b := bV.val.b,
     bPE := bV.val.bPE, bFE := bV.val.bFE, precE := bV.val.precE,
     K1N := bV.val.K1N, qN := bV.val.qN, K2N := bV.val.K2N, KhN := bV.val.KhN,
     KxN := bV.val.KxN, KDN := bV.val.KDN, QnN := bV.val.QnN, Qn1 := bV.val.Qn1, BnE := bV.val.BnE,
     nw := wV.val.nw, nPRef := wV.val.nPRef, nRest := wV.val.nRest,
     posMask := wV.val.posMask, posTag := wV.val.posTag, posStep := wV.val.posStep,
     posTgt := wV.val.posTgt, posLab := wV.val.posLab, posOff := wV.val.posOff, nRaw := wV.val.nRaw,
     pRec := dV.val.pRec, newAcc1 := dV.val.newAcc1, newHit := dV.val.newHit, newAcc2 := dV.val.newAcc2,
     denseStep := dV.val.denseStep, denseCirc := dV.val.denseCirc,
     diagRow := rV.val.diagRow, diagLen := rV.val.diagLen,
     reflBranch := rV.val.reflBranch, circLen := rV.val.circLen, width := rV.val.width },
   bV.cost + wV.cost + dV.cost + rV.cost⟩

theorem hhLayoutC_spec (n p : ℕ) : HHLayoutSpec n p (hhLayoutC n p).val := by
  have hclog : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hK1 : K₁ (2 ^ n) = n := by unfold K₁; exact hclog
  have hq : q (2 ^ n) (hhE n p) = n + 2 * hhE n p + 8 := by unfold q; rw [hclog]
  set bV := (hhBasicLayoutC n p).val
  have hN : bV.N = 2 ^ n := pow2C_val n
  have hn1 : bV.n1 = n + 1 := rfl
  have ht : bV.t = hhT n p := rfl
  have he : bV.e = hhE n p := rfl
  have hb : bV.b = hhNormB n p := rfl
  have hbPE : bV.bPE = bP (hhE n p) := rfl
  have hbFE : bV.bFE = bF (hhE n p) := rfl
  have hprecE : bV.precE = prec (hhE n p) := rfl
  have hK1N : bV.K1N = K₁ (2 ^ n) := hK1.symm
  have hqN : bV.qN = q (2 ^ n) (hhE n p) := by show n + 2 * hhE n p + 8 = _; exact hq.symm
  have hqN1 : bV.qN1 = q (2 ^ n) (hhE n p) + 1 := by show bV.qN + 1 = _; rw [hqN]
  have hK2N : bV.K2N = K₂ (2 ^ n) (hhE n p) := by
    show 2 * bV.qN + bV.bPE + 2 = _; rw [hqN, hbPE]; rfl
  have hKhN : bV.KhN = Kh (2 ^ n) (hhE n p) := by
    show (clog2C bV.qN1).val = _; rw [clog2C_val, hqN1]; rfl
  have hKxN : bV.KxN = Kx (2 ^ n) (hhE n p) := by
    show bV.KhN + bV.bFE = _; rw [hKhN, hbFE]
  have hkd1 : bV.kd1 = K₂ (2 ^ n) (hhE n p) + Kx (2 ^ n) (hhE n p) := by
    show bV.K2N + bV.KxN = _; rw [hK2N, hKxN]
  have hKDN : bV.KDN = KD (2 ^ n) (hhE n p) := by
    show bV.K1N + bV.kd1 = _; rw [hK1N, hkd1]
  have hQnN : bV.QnN = Qn (2 ^ n) (hhE n p) := by
    show (pow2C bV.qN).val = _; rw [pow2C_val, hqN]
  have hQn1 : bV.Qn1 = Qn (2 ^ n) (hhE n p) + 1 := by show bV.QnN + 1 = _; rw [hQnN]
  have hBnE : bV.BnE = Bn (hhE n p) := by
    show (pow2C bV.bPE).val = _; rw [pow2C_val, hbPE]
  set wV := (hhWireLayoutC bV.n1 bV.K1N bV.qN bV.qN1 bV.K2N bV.kd1 bV.KDN).val
  have hnw : wV.nw = nwDL (2 ^ n) (hhE n p) := by
    show bV.K1N + (bV.K1N + (bV.kd1 + bV.K1N)) + bV.qN1 + 600 * bV.K2N = _
    rw [hK1N, hkd1, hqN1, hK2N]
    simp only [nwDL, WDL, DgW, PoolDL, Fintype.card_sum, Fintype.card_fin]
  have hnPRef : wV.nPRef = Fintype.card (PRef (2 ^ n) (hhE n p)) := by
    show 13 * wV.nw + 31 = _; rw [hnw, card_PRef]
  have hnRest : wV.nRest = nRestWHH n p := by
    show bV.kd1 + bV.K1N + 1 + 600 * bV.K2N + wV.nPRef = _
    rw [hkd1, hK1N, hK2N, hnPRef]; rfl
  have hposMask : wV.posMask = posMaskHH := rfl
  have hposTag : wV.posTag = posTagHH n p := hKDN
  have hposStep : wV.posStep = posStepHH n p := by show bV.KDN + 1 = _; rw [hKDN]
  have hposTgt : wV.posTgt = posTgtHH n p := by show wV.posStep + bV.n1 = _; rw [hposStep, hn1]
  have hposLab : wV.posLab = posLabHH n p := by show wV.posTgt + bV.K1N = _; rw [hposTgt, hK1N]
  have hposOff : wV.posOff = posOffHH n p := by show wV.posLab + bV.K1N = _; rw [hposLab, hK1N]
  have hnRaw : wV.nRaw = nRawHH n p := by show wV.posOff + bV.qN + wV.nRest = _; rw [hposOff, hqN, hnRest]
  set dV := (hhDenseOffLayoutC bV.N bV.K1N bV.qN bV.K2N bV.KhN bV.bFE).val
  have hk121 : dV.k121 = 2 * K₁ (2 ^ n) + 1 := by show 2 * bV.K1N + 1 = _; rw [hK1N]
  have hk221 : dV.k221 = 2 * K₂ (2 ^ n) (hhE n p) + 1 := by show 2 * bV.K2N + 1 = _; rw [hK2N]
  have hpRec : dV.pRec = pRecOff (2 ^ n) (hhE n p) := by
    show (4 * bV.qN + 2 + 1) + (4 * bV.qN + 2 + 1) + (2 * bV.K1N + 1) + (2 * bV.K2N + 1) +
      (2 * bV.KhN + 1) + (2 * bV.bFE + 1) + 1 = _
    rw [hqN, hK1N, hK2N, hKhN, hbFE]; rfl
  have hnewAcc1 : dV.newAcc1 = newAcc1Off (2 ^ n) (hhE n p) := by show dV.pRec + 3 = _; rw [hpRec]; rfl
  have hnewHit : dV.newHit = newHitOff (2 ^ n) (hhE n p) := by
    show dV.pRec + 4 + dV.k121 = _; rw [hpRec, hk121]; rfl
  have hnewAcc2 : dV.newAcc2 = newAcc2Off (2 ^ n) (hhE n p) := by
    show dV.newHit + 2 = _; rw [hnewHit]; rfl
  have hdenseStep : dV.denseStep = denseStepLen (2 ^ n) (hhE n p) := by
    show 8 * bV.qN + 4 * bV.K1N + 2 * bV.K2N + 2 * bV.KhN + 2 * bV.bFE + 19 = _
    rw [hqN, hK1N, hK2N, hKhN, hbFE]; rfl
  have hdenseCirc : dV.denseCirc = denseCircLen (2 ^ n) (hhE n p) := by
    show 5 + bV.N * dV.denseStep + 8 = _; rw [hN, hdenseStep]; rfl
  set rV := (hhBranchLayoutC bV.N bV.n1 dV.k121 dV.k221 dV.denseCirc wV.nRaw).val
  have hdiagRow : rV.diagRow = hhDiagRowLen n p := by
    show dV.k121 + dV.k221 + 2 = _; rw [hk121, hk221]; rfl
  have hdiagLen : rV.diagLen = hhDiagLen n p := by
    show (2 * bV.n1 + 1) + 1 + bV.N * rV.diagRow + 2 = _; rw [hn1, hN, hdiagRow]; rfl
  have hreflBranch : rV.reflBranch = hhReflBranchLen n p := by
    show (2 * bV.n1 + 1) + dV.denseCirc + 2 = _; rw [hn1, hdenseCirc]; rfl
  have hcircLen : rV.circLen = hhCircLen n p := by
    show 3 + rV.diagLen + bV.N * rV.reflBranch = _; rw [hdiagLen, hN, hreflBranch]; rfl
  have hwidth : rV.width = hhWidth n p := by
    show 3 + (clog2C (wV.nRaw + rV.circLen + 1)).val = _
    rw [clog2C_val, hnRaw, hcircLen]
    rfl
  exact ⟨hN, hn1, ht, he, hb, hbPE, hbFE, hprecE, hK1N, hqN, hK2N, hKhN, hKxN, hKDN, hQnN, hQn1, hBnE,
    hnw, hnPRef, hnRest, hposMask, hposTag, hposStep, hposTgt, hposLab, hposOff, hnRaw,
    hpRec, hnewAcc1, hnewHit, hnewAcc2, hdenseStep, hdenseCirc,
    hdiagRow, hdiagLen, hreflBranch, hcircLen, hwidth⟩

private theorem hhWireLayoutC_cost_le (n1 K1N qN qN1 K2N kd1 KDN B : ℕ)
    (hB : 600 ≤ B)
    (hraw : (hhWireLayoutC n1 K1N qN qN1 K2N kd1 KDN).val.nRaw ≤ B)
    (hnw : (hhWireLayoutC n1 K1N qN qN1 K2N kd1 KDN).val.nw ≤ B)
    (hq1 : qN1 ≤ B) :
    (hhWireLayoutC n1 K1N qN qN1 K2N kd1 KDN).cost ≤ 17 * cN B B := by
  unfold hhWireLayoutC at hraw hnw ⊢
  dsimp only at hraw hnw ⊢
  repeat refine sum_cN_step ?_ (by omega) (by omega)
  exact one_mul_cN (by omega) (by omega)

private theorem hhDenseOffLayoutC_cost_le (N K1N qN K2N KhN bFE B : ℕ)
    (hB : 19 ≤ B) (hN1 : 1 ≤ N)
    (hNB : N ≤ B)
    (hdc : (hhDenseOffLayoutC N K1N qN K2N KhN bFE).val.denseCirc ≤ B) :
    (hhDenseOffLayoutC N K1N qN K2N KhN bFE).cost ≤ 31 * cN B B := by
  unfold hhDenseOffLayoutC at hdc ⊢
  dsimp only at hdc ⊢
  have hds_le : 8 * qN + 4 * K1N + 2 * K2N + 2 * KhN + 2 * bFE + 19 ≤ B := by
    have : 8 * qN + 4 * K1N + 2 * K2N + 2 * KhN + 2 * bFE + 19 ≤
        N * (8 * qN + 4 * K1N + 2 * K2N + 2 * KhN + 2 * bFE + 19) := Nat.le_mul_of_pos_left _ hN1
    omega
  repeat refine sum_cN_step ?_ (by omega) (by omega)
  exact one_mul_cN (by omega) (by omega)

private theorem hhBranchLayoutC_cost_le (N n1 k121 k221 denseCirc nRaw B : ℕ)
    (hB : 3 ≤ B) (hN1 : 1 ≤ N) (hNB : N ≤ B)
    (h2sum : 2 * (nRaw + (hhBranchLayoutC N n1 k121 k221 denseCirc nRaw).val.circLen + 1) ≤ B) :
    (hhBranchLayoutC N n1 k121 k221 denseCirc nRaw).cost ≤
      (4 * (hhBranchLayoutC N n1 k121 k221 denseCirc nRaw).val.width + 18) * cN B B := by
  unfold hhBranchLayoutC at h2sum ⊢
  dsimp only at h2sum ⊢
  set dr := k121 + k221 + 2
  set dl := 2 * n1 + 1 + 1 + N * dr + 2
  set rb := 2 * n1 + 1 + denseCirc + 2
  set cl := 3 + dl + N * rb
  have hdr : dr ≤ N * dr := Nat.le_mul_of_pos_left _ hN1
  have hrb : rb ≤ N * rb := Nat.le_mul_of_pos_left _ hN1
  have hcW := clog2C_cost_le (nRaw + cl + 1) B (by omega) h2sum
  have hW_val : (clog2C (nRaw + cl + 1)).val = Nat.clog 2 (nRaw + cl + 1) := clog2C_val _
  have hW_le_B : (clog2C (nRaw + cl + 1)).val ≤ B := by
    rw [hW_val]
    have : Nat.clog 2 (nRaw + cl + 1) ≤ nRaw + cl + 1 :=
      Nat.clog_le_of_le_pow (Nat.le_of_lt Nat.lt_two_pow_self)
    omega
  have hcOff :
      cN k121 k221 + cN (k121 + k221) 2 + cN 2 n1 + cN (2 * n1) 1 + cN (2 * n1 + 1) 1 +
      cN N dr + cN (2 * n1 + 1 + 1) (N * dr) + cN (2 * n1 + 1 + 1 + N * dr) 2 +
      cN (2 * n1 + 1) denseCirc + cN (2 * n1 + 1 + denseCirc) 2 + cN 3 dl +
      cN N rb + cN (3 + dl) (N * rb) + cN nRaw cl + cN (nRaw + cl) 1 +
      cN 3 (clog2C (nRaw + cl + 1)).val ≤ 16 * cN B B := by
    repeat refine sum_cN_step ?_ (by omega) (by omega)
    exact one_mul_cN (by omega) (by omega)
  have hmax : Nat.clog 2 (nRaw + cl + 1) ≤ 3 + (clog2C (nRaw + cl + 1)).val := by
    rw [hW_val]; omega
  have hcombine :
      (4 * Nat.clog 2 (nRaw + cl + 1) + 2) * cN B B + 16 * cN B B ≤
      (4 * (3 + (clog2C (nRaw + cl + 1)).val) + 18) * cN B B := by
    have e1 : (4 * Nat.clog 2 (nRaw + cl + 1) + 2) * cN B B + 16 * cN B B =
        (4 * Nat.clog 2 (nRaw + cl + 1) + 18) * cN B B := by ring
    rw [e1]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

private theorem hhBasicScalars_cost_le (n p KhN QnN B : ℕ)
    (hB : 600 ≤ B) (hQnB : QnN ≤ B)
    (hK : 2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2 + (KhN + (p + n + 6 + 6)) ≤ B) :
    cN n 1 + cN 3 n + cN p (3 * n) + cN (p + 3 * n) 16 + cN p n + cN (p + n) 6 +
    cN (p + n + 6) n + cN (p + n + 6 + n) 12 + cN (p + n + 6) 4 + cN (p + n + 6) 6 +
    cN 2 (p + n + 6) + cN (2 * (p + n + 6)) 18 + cN n (2 * (p + n + 6)) +
    cN (n + 2 * (p + n + 6)) 8 + cN 2 (n + 2 * (p + n + 6) + 8) +
    cN (2 * (n + 2 * (p + n + 6) + 8)) (p + n + 6 + 4) +
    cN (2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4)) 2 +
    cN (n + 2 * (p + n + 6) + 8) 1 +
    cN KhN (p + n + 6 + 6) +
    cN (2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2) (KhN + (p + n + 6 + 6)) +
    cN n (2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2 + (KhN + (p + n + 6 + 6))) +
    cN QnN 1 ≤ 22 * cN B B := by
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  refine sum_cN_step ?_ (by omega) (by omega)
  exact one_mul_cN (by omega) (by omega)

theorem hhLayoutC_cost_le (n p B : ℕ)
    (h2K2 : 2 ^ K₂ (2 ^ n) (hhE n p) ≤ B)
    (hRawLen : 2 * (nRawHH n p + hhCircLen n p + 1) ≤ B) :
    (hhLayoutC n p).cost ≤ 400 * (n + p + 1) * cN B B := by
  let M := n + p + 1
  let e := hhE n p
  let N := 2 ^ n
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hclogN : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hq_eq : q N e = 3 * n + 2 * p + 20 := by
    dsimp only [N, e]; unfold q hhE; rw [hclogN]; omega
  have hbP_eq : bP e = p + n + 10 := by dsimp only [e]; unfold bP hhE; omega
  have hK2_eq : K₂ N e = 7 * n + 5 * p + 52 := by
    dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; ring
  have hKh_le : Kh N e ≤ q N e := Kh_le_q (D := N) (e := e)
  have hB600 : 600 ≤ B := le_trans (by norm_num : 600 ≤ 2 ^ 52)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 52 ≤ K₂ N e)) h2K2)
  have hqB : 2 ^ q N e ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : q N e ≤ K₂ N e)) h2K2
  have hbPB : 2 ^ bP e ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : bP e ≤ K₂ N e)) h2K2
  have hNB : N ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : n ≤ q N e)) hqB
  have hK2B : K₂ N e ≤ B := le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2K2
  have h2q1_le_B : 2 * (q N e + 1) ≤ B := by
    have h1 : 2 * (q N e + 1) ≤ 2 ^ (q N e + 2) := by
      have : q N e + 1 ≤ 2 ^ (q N e + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      rw [pow_succ']; omega
    exact le_trans h1 (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : q N e + 2 ≤ K₂ N e)) h2K2)
  have hlay := hhLayoutC_spec n p
  -- 1. `hhBasicLayoutC`
  have hBasicC : (hhBasicLayoutC n p).cost ≤ (2 * n + 4 * Kh N e + 2 * q N e + 2 * bP e + 24) * cN B B := by
    unfold hhBasicLayoutC
    dsimp only
    have hq_e : n + 2 * (p + n + 6) + 8 = q N e := hlay.hqN
    have hKh_e : (clog2C (n + 2 * (p + n + 6) + 8 + 1)).val = Kh N e := hlay.hKhN
    have hQn_e : (pow2C (n + 2 * (p + n + 6) + 8)).val = Qn N e := hlay.hQnN
    have cpN := pow2C_cost_le n B (by omega) hNB
    have ccKh : (clog2C (n + 2 * (p + n + 6) + 8 + 1)).cost ≤ (4 * Kh N e + 2) * cN B B := by
      rw [hq_e]; exact clog2C_cost_le (q N e + 1) B (by omega) h2q1_le_B
    have cpQ : (pow2C (n + 2 * (p + n + 6) + 8)).cost ≤ 2 * q N e * cN B B := by
      rw [hq_e]; exact pow2C_cost_le (q N e) B (by omega) hqB
    have cpB : (pow2C (p + n + 6 + 4)).cost ≤ 2 * bP e * cN B B :=
      pow2C_cost_le (bP e) B (by omega) hbPB
    have hSc :
        cN n 1 + cN 3 n + cN p (3 * n) + cN (p + 3 * n) 16 + cN p n + cN (p + n) 6 +
        cN (p + n + 6) n + cN (p + n + 6 + n) 12 + cN (p + n + 6) 4 + cN (p + n + 6) 6 +
        cN 2 (p + n + 6) + cN (2 * (p + n + 6)) 18 + cN n (2 * (p + n + 6)) +
        cN (n + 2 * (p + n + 6)) 8 + cN 2 (n + 2 * (p + n + 6) + 8) +
        cN (2 * (n + 2 * (p + n + 6) + 8)) (p + n + 6 + 4) +
        cN (2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4)) 2 +
        cN (n + 2 * (p + n + 6) + 8) 1 +
        cN (clog2C (n + 2 * (p + n + 6) + 8 + 1)).val (p + n + 6 + 6) +
        cN (2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2)
          ((clog2C (n + 2 * (p + n + 6) + 8 + 1)).val + (p + n + 6 + 6)) +
        cN n (2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2 +
          ((clog2C (n + 2 * (p + n + 6) + 8 + 1)).val + (p + n + 6 + 6))) +
        cN (pow2C (n + 2 * (p + n + 6) + 8)).val 1 ≤ 22 * cN B B := by
      rw [hKh_e, hQn_e]
      have hK_le : 2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2 +
          (Kh N e + (p + n + 6 + 6)) ≤ B := by
        have h1 : 2 * (n + 2 * (p + n + 6) + 8) + (p + n + 6 + 4) + 2 = K₂ N e := hlay.hK2N
        have h2 : KD (2 ^ n) (hhE n p) ≤ nRawHH n p := by unfold nRawHH; omega
        have h3 : KD (2 ^ n) (hhE n p) =
            K₁ (2 ^ n) + (K₂ N e + (Kh N e + (p + n + 6 + 6))) := rfl
        rw [h1]; omega
      exact hhBasicScalars_cost_le n p (Kh N e) (Qn N e) B hB600 hqB hK_le
    have hr : (2 * n + 4 * Kh N e + 2 * q N e + 2 * bP e + 24) * cN B B =
        2 * n * cN B B + (4 * Kh N e + 2) * cN B B + 2 * q N e * cN B B +
        2 * bP e * cN B B + 22 * cN B B := by ring
    omega
  -- 2. `hhWireLayoutC`, `hhDenseOffLayoutC`, `hhBranchLayoutC`
  let bV := hhBasicLayoutC n p
  let wV := hhWireLayoutC bV.val.n1 bV.val.K1N bV.val.qN bV.val.qN1 bV.val.K2N bV.val.kd1 bV.val.KDN
  let dV := hhDenseOffLayoutC bV.val.N bV.val.K1N bV.val.qN bV.val.K2N bV.val.KhN bV.val.bFE
  let rV := hhBranchLayoutC bV.val.N bV.val.n1 dV.val.k121 dV.val.k221 dV.val.denseCirc wV.val.nRaw
  have hnw_le : nwDL (2 ^ n) (hhE n p) ≤ nRawHH n p := by
    have := card_PRef (2 ^ n) (hhE n p); unfold nRawHH nRestWHH; omega
  have hdc_le : denseCircLen (2 ^ n) (hhE n p) ≤ hhCircLen n p := by
    have h0 : denseCircLen (2 ^ n) (hhE n p) ≤ hhReflBranchLen n p := by unfold hhReflBranchLen; omega
    have h1 : hhReflBranchLen n p ≤ 2 ^ n * hhReflBranchLen n p := Nat.le_mul_of_pos_left _ hN1
    have h2 : 2 ^ n * hhReflBranchLen n p ≤ hhCircLen n p := by unfold hhCircLen; omega
    omega
  have hWireC : wV.cost ≤ 17 * cN B B :=
    hhWireLayoutC_cost_le bV.val.n1 bV.val.K1N bV.val.qN bV.val.qN1 bV.val.K2N bV.val.kd1 bV.val.KDN B hB600
      (by change wV.val.nRaw ≤ B; rw [show wV.val.nRaw = nRawHH n p from hlay.hnRaw]; omega)
      (by change wV.val.nw ≤ B; rw [show wV.val.nw = nwDL (2 ^ n) (hhE n p) from hlay.hnw]; omega)
      (by show bV.val.qN + 1 ≤ B; rw [show bV.val.qN = q N e from hlay.hqN]; omega)
  have hDenseC : dV.cost ≤ 31 * cN B B :=
    hhDenseOffLayoutC_cost_le bV.val.N bV.val.K1N bV.val.qN bV.val.K2N bV.val.KhN bV.val.bFE B (by omega)
      (by rw [show bV.val.N = N from hlay.hN]; exact hN1)
      (by rw [show bV.val.N = N from hlay.hN]; exact hNB)
      (by change dV.val.denseCirc ≤ B; rw [show dV.val.denseCirc = denseCircLen (2 ^ n) (hhE n p) from hlay.hdenseCirc]; omega)
  have hBranchC : rV.cost ≤ (4 * hhWidth n p + 18) * cN B B := by
    have h := hhBranchLayoutC_cost_le bV.val.N bV.val.n1 dV.val.k121 dV.val.k221 dV.val.denseCirc wV.val.nRaw B (by omega)
      (by rw [show bV.val.N = N from hlay.hN]; exact hN1)
      (by rw [show bV.val.N = N from hlay.hN]; exact hNB)
      (by change 2 * (wV.val.nRaw + rV.val.circLen + 1) ≤ B
          rw [show wV.val.nRaw = nRawHH n p from hlay.hnRaw, show rV.val.circLen = hhCircLen n p from hlay.hcircLen]
          exact hRawLen)
    have h3 : rV.val.width = hhWidth n p := hlay.hwidth
    rwa [h3] at h
  have hW_le : hhWidth n p ≤ 28 * M := by have := hhWidth_le n p; omega
  have hCoeff :
      (2 * n + 4 * Kh N e + 2 * q N e + 2 * bP e + 24) + 17 + 31 + (4 * hhWidth n p + 18) ≤
      400 * M := by omega
  have hTot :
      (2 * n + 4 * Kh N e + 2 * q N e + 2 * bP e + 24) * cN B B + 17 * cN B B + 31 * cN B B +
      (4 * hhWidth n p + 18) * cN B B ≤ 400 * M * cN B B := by
    have e1 :
        (2 * n + 4 * Kh N e + 2 * q N e + 2 * bP e + 24) * cN B B + 17 * cN B B + 31 * cN B B +
        (4 * hhWidth n p + 18) * cN B B =
        ((2 * n + 4 * Kh N e + 2 * q N e + 2 * bP e + 24) + 17 + 31 + (4 * hhWidth n p + 18)) *
          cN B B := by ring
    rw [e1]
    exact Nat.mul_le_mul_right _ hCoeff
  change bV.cost + wV.cost + dV.cost + rV.cost ≤ 400 * M * cN B B
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hBasicC hWireC) hDenseC) hBranchC).trans hTot

/-! #### Single-pass counted builders, materialized normalization, local counted angle/flag helpers, and single-pass dense row scan -/

private theorem finRange_succ_eq_append (k : ℕ) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp [hi])]
      simp
    · have hik : i = k := by omega
      subst hik
      rw [List.getElem_append_right (by simp)]
      ext
      simp

/-- Single-pass tail-recursive counted list builder accumulating `[(f ⟨k, _⟩).val, ...]` in forward
order while charging `cN (k + 1) 1` for every loop-counter decrement. -/
def buildListLoopC {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    (k : ℕ) → k ≤ N → List α → ℕ → Cnt (List α)
  | 0, _, acc, c => ⟨acc, c⟩
  | k + 1, hk, acc, c =>
      let r := f ⟨k, hk⟩
      buildListLoopC f k (Nat.le_of_lt hk) (r.val :: acc) (c + r.cost + cN (k + 1) 1)

/-- Single-pass counted list constructor over `0, ..., N - 1`, evaluating `f` once per index without
allocating an intermediate list and explicitly charging `cN (k + 1) 1` for each index step. -/
def buildListC {α : Type*} (N : ℕ) (f : Fin N → Cnt α) : Cnt (List α) :=
  buildListLoopC f N le_rfl [] 0

theorem buildListLoopC_val {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (k : ℕ) (hk : k ≤ N) (acc : List α) (c : ℕ),
      (buildListLoopC f k hk acc c).val =
        ((List.finRange k).map fun i => (f ⟨i.val, lt_of_lt_of_le i.2 hk⟩).val) ++ acc
  | 0, _, _, _ => rfl
  | k + 1, hk, acc, c => by
      unfold buildListLoopC
      rw [buildListLoopC_val f k (Nat.le_of_lt hk), finRange_succ_eq_append k,
        List.map_append, List.map_map, List.map_singleton, List.append_assoc]
      rfl

theorem buildListC_val {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (buildListC N f).val = (List.finRange N).map fun i => (f i).val := by
  unfold buildListC
  rw [buildListLoopC_val, List.append_nil]

theorem buildListLoopC_cost {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (k : ℕ) (hk : k ≤ N) (acc : List α) (c : ℕ),
      (buildListLoopC f k hk acc c).cost =
        c + ∑ i : Fin k, ((f ⟨i.val, lt_of_lt_of_le i.2 hk⟩).cost + cN (i.val + 1) 1)
  | 0, _, _, c => by simp [buildListLoopC]
  | k + 1, hk, acc, c => by
      unfold buildListLoopC
      rw [buildListLoopC_cost f k (Nat.le_of_lt hk), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

theorem buildListC_cost {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (buildListC N f).cost = ∑ i : Fin N, ((f i).cost + cN (i.val + 1) 1) := by
  unfold buildListC
  rw [buildListLoopC_cost, zero_add]

/-- Single-pass counted array builder pushing `(f ⟨k, _⟩).val` for `k = 0, ..., N - 1` into a
materialized `VecN α N` while charging `cN k N` for the loop bound check and `cN k 1` for
advancing `k` (plus `cN N N` for the terminating bound check). -/
def buildVecLoopC {α : Type*} {N : ℕ} (f : Fin N → Cnt α) (k : ℕ) (hk : k ≤ N)
    (acc : Array α) (hacc : acc.size = k) (c : ℕ) : Cnt (VecN α N) :=
  if hlt : k < N then
    let r := f ⟨k, hlt⟩
    buildVecLoopC f (k + 1) hlt (acc.push r.val) (by simp [hacc])
      (c + r.cost + cN k N + cN k 1)
  else
    ⟨⟨acc, by omega⟩, c + cN k N⟩
termination_by N - k

/-- Single-pass counted `VecN` constructor over `0, ..., N - 1`, evaluating `f` once per index
and explicitly charging loop control (`cN k N + cN k 1` per step plus `cN N N` on exit). -/
def buildVecC {α : Type*} (N : ℕ) (f : Fin N → Cnt α) : Cnt (VecN α N) :=
  buildVecLoopC f 0 (Nat.zero_le N) (Array.mkEmpty N) (by simp) 0

theorem buildVecLoopC_get {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (d k : ℕ) (_hd : N - k = d) (hk : k ≤ N) (acc : Array α) (hacc : acc.size = k) (c : ℕ)
      (i : Fin N),
      (buildVecLoopC f k hk acc hacc c).val.get i =
        if hi : i.val < k then acc[i.val]'(by omega) else (f i).val
  | 0, k, hd, hk, acc, hacc, c, i => by
      have hnot : ¬ k < N := by omega
      unfold buildVecLoopC
      simp only [hnot, ↓reduceDIte]
      have hi : i.val < k := by have := i.2; omega
      simp [VecN.get, hi]
  | d + 1, k, hd, hk, acc, hacc, c, i => by
      have hlt : k < N := by omega
      unfold buildVecLoopC
      simp only [hlt, ↓reduceDIte]
      rw [buildVecLoopC_get f d (k + 1) (by omega) hlt (acc.push (f ⟨k, hlt⟩).val) (by simp [hacc])]
      by_cases hi : i.val < k
      · have hi1 : i.val < k + 1 := by omega
        simp only [hi, hi1, ↓reduceDIte]
        exact Array.getElem_push_lt (by omega)
      · by_cases heq : i.val = k
        · have hi1 : i.val < k + 1 := by omega
          simp only [hi, hi1, ↓reduceDIte]
          have hi_eq : i = ⟨k, hlt⟩ := Fin.ext heq
          subst hi_eq
          have hsz : k = acc.size := hacc.symm
          simp [hsz]
        · have hi1 : ¬ i.val < k + 1 := by omega
          simp only [hi, hi1, ↓reduceDIte]

theorem buildVecC_get {α : Type*} (N : ℕ) (f : Fin N → Cnt α) (i : Fin N) :
    (buildVecC N f).val.get i = (f i).val := by
  have h := buildVecLoopC_get f N 0 (by omega) (Nat.zero_le N) (Array.mkEmpty N) (by simp) 0 i
  simpa [buildVecC] using h

theorem buildVecLoopC_cost {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (d k : ℕ) (hd : N - k = d) (hk : k ≤ N) (acc : Array α) (hacc : acc.size = k) (c : ℕ),
      (buildVecLoopC f k hk acc hacc c).cost =
        c + cN N N + ∑ i : Fin d, ((f ⟨k + i.val, by have := i.2; omega⟩).cost +
          cN (k + i.val) N + cN (k + i.val) 1)
  | 0, k, hd, hk, acc, hacc, c => by
      have hkN : k = N := by omega
      have hnot : ¬ k < N := by omega
      unfold buildVecLoopC
      simp only [hnot, ↓reduceDIte, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero]
      rw [hkN]
  | d + 1, k, hd, hk, acc, hacc, c => by
      have hlt : k < N := by omega
      unfold buildVecLoopC
      simp only [hlt, ↓reduceDIte]
      rw [buildVecLoopC_cost f d (k + 1) (by omega) hlt]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
      have hsum :
          (∑ i : Fin d, ((f ⟨k + 1 + i.val, by have := i.2; omega⟩).cost +
            cN (k + 1 + i.val) N + cN (k + 1 + i.val) 1)) =
          (∑ i : Fin d, ((f ⟨k + (i.val + 1), by have := i.2; omega⟩).cost +
            cN (k + (i.val + 1)) N + cN (k + (i.val + 1)) 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have ha : k + 1 + i.val = k + (i.val + 1) := by omega
        simp [ha]
      rw [hsum]
      omega

theorem buildVecC_cost {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (buildVecC N f).cost =
      cN N N + ∑ i : Fin N, ((f i).cost + cN i.val N + cN i.val 1) := by
  have h := buildVecLoopC_cost f N 0 (by omega) (Nat.zero_le N) (Array.mkEmpty N) (by simp) 0
  simpa [buildVecC] using h

private theorem map_finRange_cast {m n : ℕ} {α : Type*} (h : m = n) (f : Fin n → α) :
    (List.finRange m).map (fun x => f (Fin.cast h x)) = (List.finRange n).map f := by
  subst h; rfl

private theorem map_finRange_cast' {m n : ℕ} {α : Type*} (h : m = n) (f : Fin n → α)
    (g : Fin m → α) (hfg : ∀ x, g x = f (Fin.cast h x)) :
    (List.finRange m).map g = (List.finRange n).map f := by
  subst h; exact List.map_congr_left fun x _ => hfg x

private theorem sum_map_finRange_cast {m n : ℕ} (h : m = n) (f : Fin n → ℕ) :
    ((List.finRange m).map (fun x => f (Fin.cast h x))).sum = ∑ x : Fin n, f x := by
  subst h; simp [Fin.sum_univ_def]

private theorem sum_fin_cast {m n : ℕ} (h : m = n) (f : Fin n → ℕ) :
    ∑ x : Fin m, f (Fin.cast h x) = ∑ x : Fin n, f x := by
  subst h; rfl

/-- Counted normalization of one QR column `v : Fin N → QC` at precomputed precision `b`:
builds the squared-norm list in one counted traversal (`buildListC`), hoists the zero-norm test
outside the entry loop, and builds the materialized `VecN` output array in one counted traversal
(`buildVecC`) charging every loop-counter comparison and step. -/
def normColWithC (b : ℕ) {N : ℕ} (v : Fin N → QC) : Cnt (Fin N → QC) :=
  let nsList := buildListC N fun i => normSqC (v i)
  let S := Householder.sumQC nsList.val
  let u := sqrtGC b S.val
  let cNorm := nsList.cost + S.cost + u.cost + cQ u.val 0
  if u.val = 0 then
    let zeroArr := buildVecC N fun _ => ⟨(0 : QC), 0⟩
    ⟨zeroArr.val.get, cNorm + zeroArr.cost⟩
  else
    let invU : ℚ := 1 / u.val
    let outArr := buildVecC N fun x =>
      let prod := v x * QC.ofQ invU
      ⟨rndC b prod, cMul (v x) (QC.ofQ invU) + cRnd b prod⟩
    ⟨outArr.val.get, cNorm + cQ 1 u.val + outArr.cost⟩

theorem normColWithC_val (b : ℕ) {N : ℕ} (v : Fin N → QC) :
    (normColWithC b v).val = fun x =>
      let u := sqrtG b (∑ i, QC.normSq (v i))
      if u = 0 then 0 else rndC b (v x * QC.ofQ (1 / u)) := by
  funext x
  unfold normColWithC
  dsimp only
  rw [buildListC_val]
  have hS : (Householder.sumQC ((List.finRange N).map fun i => (normSqC (v i)).val)).val =
      ∑ i, QC.normSq (v i) := by
    rw [Householder.sumQC_val, Fin.sum_univ_def]; rfl
  have hu : (sqrtGC b (Householder.sumQC ((List.finRange N).map fun i => (normSqC (v i)).val)).val).val =
      sqrtG b (∑ i, QC.normSq (v i)) := by
    rw [sqrtGC_val, hS]
  rw [hu]
  split_ifs with h0
  · simp [buildVecC_get]
  · simp [buildVecC_get]

private theorem normColWithC_cast {D N : ℕ} (h : D = N) (b : ℕ) (v : Fin N → QC) :
    (normColWithC b (fun i => v (Fin.cast h i))).val =
      (fun i => (normColWithC b v).val (Fin.cast h i)) ∧
    (normColWithC b (fun i => v (Fin.cast h i))).cost = (normColWithC b v).cost := by
  subst h; exact ⟨rfl, rfl⟩

theorem normColWithC_cost_le_full (b : ℕ) {N : ℕ} (v : Fin N → QC) :
    let S := Householder.sumQC ((List.finRange N).map fun i => QC.normSq (v i))
    let u := sqrtGC b S.val
    (normColWithC b v).cost ≤
      (∑ i : Fin N, ((normSqC (v i)).cost + cN (i.val + 1) 1)) + S.cost + u.cost +
        cQ u.val 0 + cQ 1 u.val + cN N N +
        ∑ x : Fin N, (cMul (v x) (QC.ofQ (1 / u.val)) + cRnd b (v x * QC.ofQ (1 / u.val)) +
          cN x.val N + cN x.val 1) := by
  unfold normColWithC
  dsimp only
  rw [buildListC_val, buildListC_cost]
  have hns : ((List.finRange N).map fun i => (normSqC (v i)).val) =
      (List.finRange N).map fun i => QC.normSq (v i) := rfl
  rw [hns]
  split_ifs
  · dsimp only
    rw [buildVecC_cost]
    dsimp only
    have hle : (∑ x : Fin N, (0 + cN x.val N + cN x.val 1)) ≤
        ∑ x : Fin N, (cMul (v x) (QC.ofQ (1 / (sqrtGC b (Householder.sumQC
          ((List.finRange N).map fun i => QC.normSq (v i))).val).val)) +
          cRnd b (v x * QC.ofQ (1 / (sqrtGC b (Householder.sumQC
            ((List.finRange N).map fun i => QC.normSq (v i))).val).val)) +
          cN x.val N + cN x.val 1) :=
      Finset.sum_le_sum fun x _ => by omega
    omega
  · dsimp only
    rw [buildVecC_cost]
    dsimp only
    omega

/-- Local counted half-angle recurrence matching `Exec.halfAngle`, explicitly charging
`cN (n + 1) 1` for every counter decrement in addition to all rational arithmetic, square-root,
and rounding costs. -/
def halfAngleLocalC (b : ℕ) : ℕ → Cnt (ℚ × ℚ)
  | 0 => ⟨(0, 1), 0⟩
  | n + 1 =>
      let p := halfAngleLocalC b n
      let s := 1 + p.val.1
      let x := s / 2
      let c := qsqrt b x
      let c2 := 2 * c
      let q := p.val.2 / c2
      ⟨(c, rndQ b q),
       cN (n + 1) 1 + p.cost + cQ 1 p.val.1 + cQ s 2 + cSqrt b x + cQ 2 c +
         cQ p.val.2 c2 + cRndQ b q⟩

theorem halfAngleLocalC_val (b : ℕ) : ∀ n, (halfAngleLocalC b n).val = halfAngle b n
  | 0 => rfl
  | n + 1 => by simp only [halfAngleLocalC, halfAngle, halfAngleLocalC_val b n]

theorem halfAngleLocalC_cost_le (b : ℕ) :
    ∀ n, (halfAngleLocalC b n).cost ≤ (halfAngleC b n).cost + n * cN n 1
  | 0 => by simp [halfAngleLocalC]
  | n + 1 => by
      have ih := halfAngleLocalC_cost_le b n
      have hval : (halfAngleLocalC b n).val = (halfAngleC b n).val := by
        rw [halfAngleLocalC_val, halfAngleC_val]
      have hmono : cN n 1 ≤ cN (n + 1) 1 := cN_mono (by omega) le_rfl
      have hmul : n * cN n 1 ≤ n * cN (n + 1) 1 := Nat.mul_le_mul_left n hmono
      have hring : (n + 1) * cN (n + 1) 1 = cN (n + 1) 1 + n * cN (n + 1) 1 := by ring
      unfold halfAngleLocalC halfAngleC
      dsimp only
      rw [hval, hring]
      omega

/-- Local counted root of unity `exp(2πi / 2^K)` matching `Exec.rootQ`, explicitly charging
the `K = 0` and `K = 1` tests, the subtraction `K - 2`, and the counter-charged half-angle chain
`halfAngleLocalC`. -/
def rootQLocalC (b K : ℕ) : Cnt QC :=
  if K = 0 then ⟨1, cN K 0⟩
  else if K = 1 then ⟨-1, cN K 0 + cN K 1⟩
  else
    let p := halfAngleLocalC b (K - 2)
    ⟨⟨p.val.1, p.val.2⟩, cN K 0 + cN K 1 + cN K 2 + p.cost⟩

theorem rootQLocalC_val (b K : ℕ) : (rootQLocalC b K).val = rootQ b K := by
  unfold rootQLocalC rootQ
  split_ifs <;> simp [halfAngleLocalC_val]

theorem rootQLocalC_cost_le (b K : ℕ) :
    (rootQLocalC b K).cost ≤ (rootQC b K).cost + (K + 3) * cN (max K 2) 2 := by
  have c0 : cN K 0 ≤ cN (max K 2) 2 := cN_mono (le_max_left K 2) (by omega)
  have c1 : cN K 1 ≤ cN (max K 2) 2 := cN_mono (le_max_left K 2) (by omega)
  have c2 : cN K 2 ≤ cN (max K 2) 2 := cN_mono (le_max_left K 2) le_rfl
  unfold rootQLocalC rootQC
  split_ifs with h0 h1
  · dsimp only
    have : cN (max K 2) 2 ≤ (K + 3) * cN (max K 2) 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · dsimp only
    have h2 : 2 * cN (max K 2) 2 ≤ (K + 3) * cN (max K 2) 2 := Nat.mul_le_mul_right _ (by omega)
    omega
  · dsimp only
    have hha := halfAngleLocalC_cost_le b (K - 2)
    have hmono : cN (K - 2) 1 ≤ cN (max K 2) 2 := cN_mono (le_trans (Nat.sub_le K 2) (le_max_left K 2)) (by omega)
    have hmul : (K - 2) * cN (K - 2) 1 ≤ K * cN (max K 2) 2 :=
      Nat.mul_le_mul (Nat.sub_le K 2) hmono
    have hring : (K + 3) * cN (max K 2) 2 = K * cN (max K 2) 2 + 3 * cN (max K 2) 2 := by ring
    omega

private theorem cQ_zero_rootQ_im_le {prec : ℕ} (hp : 7 ≤ prec) (K : ℕ) :
    cQ 0 (rootQ prec K).im ≤ 16 * (prec + 4) ^ 2 := by
  have hbd := rootQ_bd hp K
  have him_den : (rootQ prec K).im.den ∣ 2 ^ prec := hbd.1.2
  have him_abs : |((rootQ prec K).im : ℝ)| ≤ 2 := by
    have h1 : |((rootQ prec K).im : ℝ)| ≤ ‖QC.toC (rootQ prec K)‖ := by
      simpa [QC.toC] using Complex.abs_im_le_norm (QC.toC (rootQ prec K))
    exact h1.trans hbd.2
  have hsz : szQ (rootQ prec K).im ≤ 2 * prec + 4 := szQ_le_of_bd him_den him_abs
  unfold cQ
  rw [szQ_zero]
  have hle : 1 + szQ (rootQ prec K).im + 1 ≤ 2 * (prec + 4) := by omega
  calc 4 * (1 + szQ (rootQ prec K).im + 1) ^ 2
      ≤ 4 * (2 * (prec + 4)) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
    _ = 16 * (prec + 4) ^ 2 := by ring

/-- Counted bisection loop carrying `wBit = 2 ^ j` (halved by `wBit / 2` per step), using
`rootQLocalC` for each root of unity, and explicitly charging the step counter decrement,
precision shift `b - j`, bit-weight halving, complex conjugation of the root, complex product,
and positive-branch addition. -/
def bisectLocalC (prec b : ℕ) : ℕ → ℕ → QC → Cnt ℕ
  | 0, _, _ => ⟨0, 0⟩
  | j + 1, wBit, w =>
      let idx := b - j
      let half := wBit / 2
      let r := rootQLocalC prec idx
      let rStar := star r.val
      let u := w * rStar
      let stepBase :=
        cN (j + 1) 1 + cN b j + cN wBit 2 + r.cost + cQ 0 r.val.im + cMul w rStar + cQ 0 u.im
      if 0 ≤ u.im then
        let q := bisectLocalC prec b j half u
        ⟨half + q.val, stepBase + cN half q.val + q.cost⟩
      else
        let q := bisectLocalC prec b j half w
        ⟨q.val, stepBase + q.cost⟩

theorem bisectLocalC_val (prec b : ℕ) :
    ∀ (j : ℕ) (w : QC), (bisectLocalC prec b j (2 ^ j) w).val = bisect prec b j w
  | 0, _ => rfl
  | j + 1, w => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      unfold bisectLocalC bisect
      rw [hdiv]
      dsimp only
      rw [rootQLocalC_val]
      split_ifs
      · simp [bisectLocalC_val prec b j]
      · exact bisectLocalC_val prec b j w

theorem bisectLocalC_lt (prec b : ℕ) :
    ∀ (j : ℕ) (w : QC), (bisectLocalC prec b j (2 ^ j) w).val < 2 ^ j
  | 0, _ => by simp [bisectLocalC]
  | j + 1, w => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      unfold bisectLocalC
      rw [hdiv]
      dsimp only
      split_ifs
      · dsimp only
        have ih := bisectLocalC_lt prec b j (w * star (rootQLocalC prec (b - j)).val)
        rw [pow_succ']; omega
      · dsimp only
        have ih := bisectLocalC_lt prec b j w
        rw [pow_succ']; omega

theorem bisectLocalC_cost_le (prec b : ℕ) (hp : 7 ≤ prec) :
    ∀ (j : ℕ) (w : QC), j ≤ b →
      (bisectLocalC prec b j (2 ^ j) w).cost ≤
        (bisectC prec b j w).cost +
          4 * j * cN (2 ^ (b + 2)) (2 ^ (b + 2)) +
          j * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2)
  | 0, _, _ => by simp [bisectLocalC]
  | j + 1, w, hjb => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      have h1B : 1 ≤ 2 ^ (b + 2) := Nat.one_le_two_pow
      have h2B : 2 ≤ 2 ^ (b + 2) := le_trans (by norm_num : 2 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hbB : b ≤ 2 ^ (b + 2) := le_trans (le_of_lt Nat.lt_two_pow_self)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hj1B : j + 1 ≤ 2 ^ (b + 2) := le_trans hjb hbB
      have hjB : j ≤ 2 ^ (b + 2) := le_trans (by omega) hbB
      have hp1B : 2 ^ (j + 1) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hp0B : 2 ^ j ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have c1 : cN (j + 1) 1 ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hj1B h1B
      have c2 : cN b j ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hbB hjB
      have c3 : cN (2 ^ (j + 1)) 2 ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hp1B h2B
      have hrv : (rootQLocalC prec (b - j)).val = (rootQC prec (b - j)).val := by
        rw [rootQLocalC_val, rootQC_val]
      have hrc : (rootQLocalC prec (b - j)).cost ≤
          (rootQC prec (b - j)).cost + (b + 3) * cN (max b 2) 2 := by
        have h1 := rootQLocalC_cost_le prec (b - j)
        have h2 : (b - j + 3) * cN (max (b - j) 2) 2 ≤ (b + 3) * cN (max b 2) 2 :=
          Nat.mul_le_mul (by omega) (cN_mono (by omega) le_rfl)
        omega
      have hconj : cQ 0 (rootQLocalC prec (b - j)).val.im ≤ 16 * (prec + 4) ^ 2 := by
        rw [rootQLocalC_val]; exact cQ_zero_rootQ_im_le hp (b - j)
      have hr : 4 * (j + 1) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) =
          4 * cN (2 ^ (b + 2)) (2 ^ (b + 2)) + 4 * j * cN (2 ^ (b + 2)) (2 ^ (b + 2)) := by ring
      have hr2 : (j + 1) * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) =
          ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) +
          j * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) := by ring
      unfold bisectLocalC bisectC
      rw [hdiv]
      dsimp only
      rw [hrv]
      split_ifs with him
      · have ih := bisectLocalC_cost_le prec b hp j (w * star (rootQC prec (b - j)).val) (by omega)
        have hq_lt := bisectLocalC_lt prec b j (w * star (rootQC prec (b - j)).val)
        have c4 : cN (2 ^ j) (bisectLocalC prec b j (2 ^ j) (w * star (rootQC prec (b - j)).val)).val ≤
            cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hp0B (le_trans (le_of_lt hq_lt) hp0B)
        have hconj' : cQ 0 (rootQC prec (b - j)).val.im ≤ 16 * (prec + 4) ^ 2 := by rwa [← hrv]
        dsimp only; rw [hr, hr2]; omega
      · have ih := bisectLocalC_cost_le prec b hp j w (by omega)
        have hconj' : cQ 0 (rootQC prec (b - j)).val.im ≤ 16 * (prec + 4) ^ 2 := by rwa [← hrv]
        dsimp only; rw [hr, hr2]; omega

/-- Direct four-case counted quadrant selection and rotation returning `(quadrant z, rotQuad (quadrant z) z)`:
evaluates the four coordinate sign comparisons against `0` once (`2 * cQ 0 z.re + 2 * cQ 0 z.im`),
selects the quadrant from those sign bits without recomputing comparisons, and directly constructs
the rotated value while charging every rational negation (`cQ 0 z.re` / `cQ 0 z.im`) performed. -/
def quadRotLocalC (z : QC) : Cnt (ℕ × QC) :=
  let rePos : Bool := decide (0 < z.re)
  let reNeg : Bool := decide (z.re < 0)
  let imPos : Bool := decide (0 < z.im)
  let imNeg : Bool := decide (z.im < 0)
  let cSign := cQ 0 z.re + cQ z.re 0 + cQ 0 z.im + cQ z.im 0
  if rePos && !imNeg then
    ⟨(0, z), cSign⟩
  else if !rePos && imPos then
    ⟨(1, ⟨z.im, -z.re⟩), cSign + cQ 0 z.re⟩
  else if reNeg && !imPos then
    ⟨(2, ⟨-z.re, -z.im⟩), cSign + cQ 0 z.re + cQ 0 z.im⟩
  else
    ⟨(3, ⟨-z.im, z.re⟩), cSign + cQ 0 z.im⟩

theorem quadRotLocalC_val (z : QC) :
    (quadRotLocalC z).val = (quadrant z, rotQuad (quadrant z) z) := by
  have hb0 : (decide (0 < z.re) && !decide (z.im < 0)) = true ↔ (0 < z.re ∧ 0 ≤ z.im) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  have hb1 : (!decide (0 < z.re) && decide (0 < z.im)) = true ↔ (z.re ≤ 0 ∧ 0 < z.im) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  have hb2 : (decide (z.re < 0) && !decide (0 < z.im)) = true ↔ (z.re < 0 ∧ z.im ≤ 0) := by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
  unfold quadRotLocalC quadrant
  dsimp only
  by_cases h0 : 0 < z.re ∧ 0 ≤ z.im
  · simp [h0, rotQuad]
  · have h0' : (decide (0 < z.re) && !decide (z.im < 0)) = false :=
      Bool.eq_false_iff.2 fun h => h0 (hb0.1 h)
    by_cases h1 : z.re ≤ 0 ∧ 0 < z.im
    · simp [h0, h0', h1, rotQuad, rotNegI]
    · have h1' : (!decide (0 < z.re) && decide (0 < z.im)) = false :=
        Bool.eq_false_iff.2 fun h => h1 (hb1.1 h)
      by_cases h2 : z.re < 0 ∧ z.im ≤ 0
      · simp [h0, h0', h1, h1', h2, rotQuad, rotNegI]
      · have h2' : (decide (z.re < 0) && !decide (0 < z.im)) = false :=
          Bool.eq_false_iff.2 fun h => h2 (hb2.1 h)
        simp [h0, h0', h1, h1', h2, h2', rotQuad, rotNegI]

theorem quadRotLocalC_cost_le (z : QC) : (quadRotLocalC z).cost ≤ cQuad z := by
  have hre_sz : 1 ≤ szQ z.re := by
    have h1 : 0 < z.re.den.size := Nat.size_pos.2 z.re.den_pos
    unfold szQ; omega
  have him_sz : 1 ≤ szQ z.im := by
    have h1 : 0 < z.im.den.size := Nat.size_pos.2 z.im.den_pos
    unfold szQ; omega
  have hc_re : cQ 0 z.re ≤ cQ z.re z.im := by
    unfold cQ; rw [szQ_zero]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have hc_re' : cQ z.re 0 ≤ cQ z.re z.im := by
    unfold cQ; rw [szQ_zero]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have hc_im : cQ 0 z.im ≤ cQ z.re z.im := by
    unfold cQ; rw [szQ_zero]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have hc_im' : cQ z.im 0 ≤ cQ z.re z.im := by
    unfold cQ; rw [szQ_zero]
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  unfold quadRotLocalC cQuad
  dsimp only
  split_ifs <;> dsimp only <;> omega

/-- Counted floor residue computing the quadrant and rotated residual jointly via `quadRotLocalC`,
constructing `2 ^ (b - 2)` once via `Householder.pow2HC`, and carrying both into `bisectLocalC`. -/
def angleFloorLocalC (prec b : ℕ) (z : QC) : Cnt ℕ :=
  let qr := quadRotLocalC z
  let q := qr.val.1
  let rem := b - 2
  let pw := pow2HC rem
  let r := bisectLocalC prec b rem pw.val qr.val.2
  let base := q * pw.val
  ⟨base + r.val,
    qr.cost + cN b 2 + pw.cost + r.cost + cN q pw.val + cN base r.val⟩

theorem angleFloorLocalC_val (prec b : ℕ) (z : QC) :
    (angleFloorLocalC prec b z).val = angleFloor prec b z := by
  simp only [angleFloorLocalC, angleFloor, quadRotLocalC_val, pow2HC_val, bisectLocalC_val]

theorem angleFloorLocalC_lt (prec b : ℕ) (z : QC) :
    (angleFloorLocalC prec b z).val < 2 ^ (b + 2) := by
  unfold angleFloorLocalC
  dsimp only
  rw [quadRotLocalC_val, pow2HC_val]
  have hq : quadrant z ≤ 3 := quadrant_le z
  have hr : (bisectLocalC prec b (b - 2) (2 ^ (b - 2)) (rotQuad (quadrant z) z)).val < 2 ^ (b - 2) :=
    bisectLocalC_lt prec b (b - 2) _
  have hp : 2 ^ (b - 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 4 * 2 ^ b = 2 ^ (b + 2) := by rw [pow_add]; ring
  nlinarith

private theorem uN_le_cN_two_pow (k : ℕ) : uN k ≤ cN (2 ^ k) (2 ^ k) := by
  unfold uN cN
  rw [size_two_pow]
  exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)

theorem angleFloorLocalC_cost_le (prec b : ℕ) (hp : 7 ≤ prec) (z : QC) :
    (angleFloorLocalC prec b z).cost ≤
      (angleFloorC prec b z).cost + (6 * b + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) +
        b * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) := by
  unfold angleFloorLocalC angleFloorC
  dsimp only
  have hqr_c : (quadRotLocalC z).cost ≤ cQuad z := quadRotLocalC_cost_le z
  rw [quadRotLocalC_val, pow2HC_val]
  dsimp only
  have h2B : 2 ≤ 2 ^ (b + 2) := le_trans (by norm_num : 2 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h3B : 3 ≤ 2 ^ (b + 2) := le_trans (by norm_num : 3 ≤ 2 ^ 2)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbB : b ≤ 2 ^ (b + 2) := le_trans (le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpB : 2 ^ (b - 2) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq3 : quadrant z ≤ 3 := quadrant_le z
  have hbaseB : quadrant z * 2 ^ (b - 2) ≤ 2 ^ (b + 2) := by
    have h1 : 2 ^ (b - 2) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 4 * 2 ^ b = 2 ^ (b + 2) := by rw [pow_add]; ring
    nlinarith
  have hr_lt := bisectLocalC_lt prec b (b - 2) (rotQuad (quadrant z) z)
  have hbis := bisectLocalC_cost_le prec b hp (b - 2) (rotQuad (quadrant z) z) (by omega)
  have hbis2 : (b - 2) * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) ≤
      b * ((b + 3) * cN (max b 2) 2 + 16 * (prec + 4) ^ 2) :=
    Nat.mul_le_mul_right _ (Nat.sub_le b 2)
  have hpw : (pow2HC (b - 2)).cost ≤ 2 * (b - 2) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) :=
    (pow2HC_cost_le (b - 2) (b + 2) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (uN_le_cN_two_pow (b + 2)))
  have c1 : cN b 2 ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hbB h2B
  have c2 : cN (quadrant z) (2 ^ (b - 2)) ≤ cN (2 ^ (b + 2)) (2 ^ (b + 2)) :=
    cN_mono (le_trans hq3 h3B) hpB
  have c3 : cN (quadrant z * 2 ^ (b - 2))
      (bisectLocalC prec b (b - 2) (2 ^ (b - 2)) (rotQuad (quadrant z) z)).val ≤
      cN (2 ^ (b + 2)) (2 ^ (b + 2)) := cN_mono hbaseB (le_trans (le_of_lt hr_lt) hpB)
  have hcoef : (4 * (b - 2) + 2 * (b - 2) + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) ≤
      (6 * b + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) := Nat.mul_le_mul_right _ (by omega)
  have hring :
      4 * (b - 2) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) + 2 * (b - 2) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) +
      3 * cN (2 ^ (b + 2)) (2 ^ (b + 2)) =
      (4 * (b - 2) + 2 * (b - 2) + 3) * cN (2 ^ (b + 2)) (2 ^ (b + 2)) := by ring
  omega

/-- Local counted phase residue at resolution `2 ^ b`, computing `2 ^ b` once via `pow2HC` and
charging every counter/arithmetic update via `angleFloorLocalC`. -/
def angleIdxLocalC (prec b : ℕ) (z : QC) : Cnt ℕ :=
  let b1 := b + 1
  let f := angleFloorLocalC prec b1 z
  let pwB := pow2HC b
  let fp1 := f.val + 1
  let half := fp1 / 2
  ⟨half % pwB.val,
    cN b 1 + f.cost + pwB.cost + cN f.val 1 + cN fp1 2 + cN half pwB.val⟩

theorem angleIdxLocalC_val (prec b : ℕ) (z : QC) :
    (angleIdxLocalC prec b z).val = angleIdx prec b z := by
  simp only [angleIdxLocalC, angleIdx, angleFloorLocalC_val, pow2HC_val]

theorem angleIdxLocalC_lt (prec b : ℕ) (z : QC) :
    (angleIdxLocalC prec b z).val < 2 ^ b := by
  unfold angleIdxLocalC
  dsimp only
  rw [pow2HC_val]
  exact Nat.mod_lt _ (Nat.two_pow_pos b)

theorem angleIdxLocalC_cost_le (prec b : ℕ) (hp : 7 ≤ prec) (z : QC) :
    (angleIdxLocalC prec b z).cost ≤
      (angleIdxC prec b z).cost + (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) +
        (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2 + 16 * (prec + 4) ^ 2) := by
  unfold angleIdxLocalC angleIdxC
  dsimp only
  rw [pow2HC_val]
  have h1B : 1 ≤ 2 ^ (b + 3) := Nat.one_le_two_pow
  have h2B : 2 ≤ 2 ^ (b + 3) := le_trans (by norm_num : 2 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hbB : b ≤ 2 ^ (b + 3) := le_trans (le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpbB : 2 ^ b ≤ 2 ^ (b + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf_lt : (angleFloorLocalC prec (b + 1) z).val < 2 ^ (b + 3) := by
    have := angleFloorLocalC_lt prec (b + 1) z
    rwa [show b + 1 + 2 = b + 3 by omega] at this
  have hfl : (angleFloorLocalC prec (b + 1) z).cost ≤
      (angleFloorC prec (b + 1) z).cost + (6 * (b + 1) + 3) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) +
        (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2 + 16 * (prec + 4) ^ 2) := by
    have := angleFloorLocalC_cost_le prec (b + 1) hp z
    rwa [show b + 1 + 2 = b + 3 by omega, show b + 1 + 3 = b + 4 by omega] at this
  have hpw : (pow2HC b).cost ≤ 2 * b * cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    (pow2HC_cost_le b (b + 3) (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (uN_le_cN_two_pow (b + 3)))
  have c1 : cN b 1 ≤ cN (2 ^ (b + 3)) (2 ^ (b + 3)) := cN_mono hbB h1B
  have c2 : cN (angleFloorLocalC prec (b + 1) z).val 1 ≤ cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    cN_mono (le_of_lt hf_lt) h1B
  have c3 : cN ((angleFloorLocalC prec (b + 1) z).val + 1) 2 ≤ cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    cN_mono hf_lt h2B
  have c4 : cN (((angleFloorLocalC prec (b + 1) z).val + 1) / 2) (2 ^ b) ≤
      cN (2 ^ (b + 3)) (2 ^ (b + 3)) :=
    cN_mono (le_trans (Nat.div_le_self _ 2) hf_lt) hpbB
  have hring :
      (6 * (b + 1) + 3) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) + 2 * b * cN (2 ^ (b + 3)) (2 ^ (b + 3)) +
      4 * cN (2 ^ (b + 3)) (2 ^ (b + 3)) =
      (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) := by ring
  omega

private theorem angleIdxLocalC_extra_dense (e W : ℕ) (hW : e + 1 ≤ W) :
    (8 * bP e + 13) * cN (2 ^ (bP e + 3)) (2 ^ (bP e + 3)) +
      (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2 + 16 * (prec e + 4) ^ 2) ≤
      135000 * W ^ 5 := by
  have hW1 : 1 ≤ W := by omega
  have hW3 : W ^ 3 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hW4 : W ^ 4 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hbP_le : bP e ≤ 5 * W := by unfold bP; omega
  have hbP1_le : bP e + 1 ≤ 5 * W := by unfold bP; omega
  have hbP4_le : bP e + 4 ≤ 8 * W := by unfold bP; omega
  have hpr_le : prec e + 4 ≤ 22 * W := by unfold prec; omega
  have hc1 : 8 * bP e + 13 ≤ 53 * W := by omega
  have hc2 : cN (2 ^ (bP e + 3)) (2 ^ (bP e + 3)) ≤ 1444 * W ^ 2 := by
    unfold cN; rw [size_two_pow]
    have h1 : bP e + 3 + 1 + (bP e + 3 + 1) + 1 ≤ 19 * W := by omega
    calc 4 * (bP e + 3 + 1 + (bP e + 3 + 1) + 1) ^ 2
        ≤ 4 * (19 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 1444 * W ^ 2 := by ring
  have ht1 : (8 * bP e + 13) * cN (2 ^ (bP e + 3)) (2 ^ (bP e + 3)) ≤ 80000 * W ^ 5 := by
    calc (8 * bP e + 13) * cN (2 ^ (bP e + 3)) (2 ^ (bP e + 3))
        ≤ (53 * W) * (1444 * W ^ 2) := Nat.mul_le_mul hc1 hc2
      _ = 76532 * W ^ 3 := by ring
      _ ≤ 80000 * W ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 80000 * W ^ 5 := Nat.mul_le_mul_left _ hW3
  have hc3 : cN (max (bP e + 1) 2) 2 ≤ 256 * W ^ 2 := by
    unfold cN
    have hm_le : max (bP e + 1) 2 ≤ 5 * W := by omega
    have hszm : (max (bP e + 1) 2).size ≤ 5 * W :=
      Nat.size_le.2 (lt_of_le_of_lt hm_le Nat.lt_two_pow_self)
    have hsz2 : (2 : ℕ).size = 2 := by decide
    have h1 : (max (bP e + 1) 2).size + (2 : ℕ).size + 1 ≤ 8 * W := by omega
    calc 4 * ((max (bP e + 1) 2).size + (2 : ℕ).size + 1) ^ 2
        ≤ 4 * (8 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 256 * W ^ 2 := by ring
  have ht2 : (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2) ≤ 15000 * W ^ 5 := by
    calc (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2)
        ≤ (5 * W) * ((8 * W) * (256 * W ^ 2)) :=
          Nat.mul_le_mul hbP1_le (Nat.mul_le_mul hbP4_le hc3)
      _ = 10240 * W ^ 4 := by ring
      _ ≤ 15000 * W ^ 4 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 15000 * W ^ 5 := Nat.mul_le_mul_left _ hW4
  have ht3 : (bP e + 1) * (16 * (prec e + 4) ^ 2) ≤ 40000 * W ^ 5 := by
    calc (bP e + 1) * (16 * (prec e + 4) ^ 2)
        ≤ (5 * W) * (16 * (22 * W) ^ 2) :=
          Nat.mul_le_mul hbP1_le (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hpr_le 2))
      _ = 38720 * W ^ 3 := by ring
      _ ≤ 40000 * W ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 40000 * W ^ 5 := Nat.mul_le_mul_left _ hW3
  have hd : (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2 + 16 * (prec e + 4) ^ 2) =
      (bP e + 1) * ((bP e + 4) * cN (max (bP e + 1) 2) 2) +
        (bP e + 1) * (16 * (prec e + 4) ^ 2) := Nat.mul_add _ _ _
  rw [hd]
  omega

/-- Counted computation of the `lay.N` diagonal phase indices from `M : Matrix (Fin lay.N) (Fin lay.N) QC`,
building the materialized `VecN` array in one counted traversal (`buildVecC`) that explicitly charges
every loop-counter comparison and increment alongside `angleIdxLocalC`. -/
def hhPhasesWithC (n p : ℕ) (lay : HHLayout) (hN : lay.N = 2 ^ n) (hbp : lay.bPE = bP (hhE n p))
    (M : Matrix (Fin lay.N) (Fin lay.N) QC) :
    Cnt (Fin (2 ^ n) → Fin (Bn (hhE n p))) :=
  let arr := buildVecC lay.N fun x =>
    let ph := angleIdxLocalC lay.precE lay.bPE (M x x)
    ⟨⟨ph.val, by
        show ph.val < 2 ^ bP (hhE n p)
        rw [← hbp]; exact angleIdxLocalC_lt lay.precE lay.bPE (M x x)⟩,
      ph.cost⟩
  ⟨fun x => arr.val.get (Fin.cast hN.symm x), arr.cost⟩

theorem hhPhasesWithC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (M : Matrix (Fin lay.N) (Fin lay.N) QC)
    (hM : ∀ x : Fin lay.N, M x x = (qrRun (hhT n p) Uin).M (Fin.cast hlay.hN x) (Fin.cast hlay.hN x)) :
    (hhPhasesWithC n p lay hlay.hN hlay.hbPE M).val = hhPhases n p Uin := by
  funext x
  apply Fin.ext
  have hx : Fin.cast hlay.hN (Fin.cast hlay.hN.symm x) = x := by ext; rfl
  simp only [hhPhasesWithC, hhPhases, buildVecC_get, hM, hx, Fin.val_ofNat]
  rw [hlay.hprecE, hlay.hbPE, angleIdxLocalC_val]
  have hlt : angleIdx (prec (hhE n p)) (bP (hhE n p)) ((qrRun (hhT n p) Uin).M x x) <
      Bn (hhE n p) := by
    unfold angleIdx Bn; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact (Nat.mod_eq_of_lt hlt).symm

theorem hhPhasesWithC_cost_eq (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (M0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (M : Matrix (Fin lay.N) (Fin lay.N) QC)
    (hM : ∀ x : Fin lay.N, M x x = M0 (Fin.cast hlay.hN x) (Fin.cast hlay.hN x)) :
    (hhPhasesWithC n p lay hlay.hN hlay.hbPE M).cost =
      cN (2 ^ n) (2 ^ n) +
        ∑ x : Fin (2 ^ n), ((angleIdxLocalC (prec (hhE n p)) (bP (hhE n p)) (M0 x x)).cost +
          cN x.val (2 ^ n) + cN x.val 1) := by
  unfold hhPhasesWithC
  dsimp only
  rw [buildVecC_cost]
  simp only [hM, hlay.hprecE, hlay.hbPE]
  have hsum :
      (∑ x : Fin lay.N,
        ((angleIdxLocalC (prec (hhE n p)) (bP (hhE n p)) (M0 (Fin.cast hlay.hN x) (Fin.cast hlay.hN x))).cost +
          cN x.val lay.N + cN x.val 1)) =
      ∑ x : Fin (2 ^ n),
        ((angleIdxLocalC (prec (hhE n p)) (bP (hhE n p)) (M0 x x)).cost +
          cN x.val (2 ^ n) + cN x.val 1) := by
    have h1 := sum_fin_cast hlay.hN fun x =>
      (angleIdxLocalC (prec (hhE n p)) (bP (hhE n p)) (M0 x x)).cost + cN x.val (2 ^ n) + cN x.val 1
    simpa only [Fin.val_cast, hlay.hN] using h1
  rw [hsum, hlay.hN]

/-- Precomputed precision-dependent constants `(b, 2b + 10, 2b + 12, 2^(2b+10), 4^(2b+10))` for
`flagResLocalC`, constructed once via `pow2HC` and shared across every row and reflection. -/
structure FlagPows where
  b : ℕ
  s : ℕ
  precF : ℕ
  pow2S : ℕ
  pow4S : ℕ

/-- Specification predicate for `FlagPows`. -/
structure FlagPowsSpec (b : ℕ) (fp : FlagPows) : Prop where
  hb : fp.b = b
  hs : fp.s = 2 * b + 10
  hprecF : fp.precF = 2 * b + 12
  hpow2S : fp.pow2S = 2 ^ (2 * b + 10)
  hpow4S : fp.pow4S = 4 ^ (2 * b + 10)

/-- Counted constructor for `FlagPows`, computing `2 ^ (2b + 10)` once via `pow2HC` and squaring
it once to `4 ^ (2b + 10)`. -/
def flagPowsC (b : ℕ) : Cnt FlagPows :=
  let b2 := 2 * b
  let s := b2 + 10
  let precF := b2 + 12
  let p2 := pow2HC s
  let p4 := p2.val * p2.val
  ⟨{ b := b, s := s, precF := precF, pow2S := p2.val, pow4S := p4 },
    cN 2 b + cN b2 10 + cN b2 12 + p2.cost + cN p2.val p2.val⟩

theorem flagPowsC_spec (b : ℕ) : FlagPowsSpec b (flagPowsC b).val := by
  refine ⟨rfl, rfl, rfl, pow2HC_val (2 * b + 10), ?_⟩
  change (pow2HC (2 * b + 10)).val * (pow2HC (2 * b + 10)).val = 4 ^ (2 * b + 10)
  rw [pow2HC_val, show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]

theorem flagPowsC_cost_le (b M : ℕ) (hM : 1 ≤ M) (hb : b ≤ 12 * M) :
    (flagPowsC b).cost ≤ 2 ^ 21 * M ^ 3 := by
  unfold flagPowsC
  dsimp only
  rw [pow2HC_val]
  set s := 2 * b + 10
  have hs_le : s ≤ 34 * M := by omega
  have hM2 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
  have hu : uN (s + 1) ≤ 20164 * M ^ 2 := by
    unfold uN
    have h1 : 2 * (s + 1) + 1 ≤ 71 * M := by omega
    calc 4 * (2 * (s + 1) + 1) ^ 2 ≤ 4 * (71 * M) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 20164 * M ^ 2 := by ring
  have hpw : (pow2HC s).cost ≤ 1371152 * M ^ 3 := by
    have h1 := pow2HC_cost_le s (s + 1) (by omega) le_rfl
    calc (pow2HC s).cost ≤ 2 * s * uN (s + 1) := h1
      _ ≤ (68 * M) * (20164 * M ^ 2) := Nat.mul_le_mul (by omega) hu
      _ = 1371152 * M ^ 3 := by ring
  have hcN_le : ∀ x y : ℕ, x.size ≤ s + 1 → y.size ≤ s + 1 → cN x y ≤ 20164 * M ^ 2 :=
    fun x y hx hy => (cN_le_uN hx hy).trans hu
  have h2sz : (2 : ℕ).size ≤ s + 1 := by
    have h2 : (2 : ℕ).size = 2 := by decide
    omega
  have h10sz : (10 : ℕ).size ≤ s + 1 := by
    have h10 : (10 : ℕ).size = 4 := by decide
    omega
  have h12sz : (12 : ℕ).size ≤ s + 1 := by
    have h12 : (12 : ℕ).size = 4 := by decide
    omega
  have hbsz : b.size ≤ s + 1 := le_trans (size_le_self_hh b) (by omega)
  have hb2sz : (2 * b).size ≤ s + 1 := le_trans (size_le_self_hh (2 * b)) (by omega)
  have hpsz : (2 ^ s).size ≤ s + 1 := by rw [size_two_pow]
  have c1 : cN 2 b ≤ 20164 * M ^ 2 := hcN_le 2 b h2sz hbsz
  have c2 : cN (2 * b) 10 ≤ 20164 * M ^ 2 := hcN_le (2 * b) 10 hb2sz h10sz
  have c3 : cN (2 * b) 12 ≤ 20164 * M ^ 2 := hcN_le (2 * b) 12 hb2sz h12sz
  have c4 : cN (2 ^ s) (2 ^ s) ≤ 20164 * M ^ 2 := hcN_le (2 ^ s) (2 ^ s) hpsz hpsz
  have hsum : 4 * (20164 * M ^ 2) + 1371152 * M ^ 3 ≤ 2 ^ 21 * M ^ 3 := by
    calc 4 * (20164 * M ^ 2) + 1371152 * M ^ 3
        = 80656 * M ^ 2 + 1371152 * M ^ 3 := by ring
      _ ≤ 80656 * M ^ 3 + 1371152 * M ^ 3 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hM2) _
      _ = 1451808 * M ^ 3 := by ring
      _ ≤ 2 ^ 21 * M ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  omega

/-- Single-loop counted pair `(flagH d, 2 ^ flagH d)` via `Householder.sizePowC (d - 1)`, shared
between the row's width field and `flagResLocalC`. -/
def flagHPowC (d : ℕ) : Cnt (ℕ × ℕ) :=
  let dm1 := d - 1
  let sp := sizePowC dm1
  ⟨sp.val, cN d 1 + sp.cost⟩

theorem flagHPowC_val (d : ℕ) : (flagHPowC d).val = (flagH d, 2 ^ flagH d) := by
  simp only [flagHPowC, flagH, sizePowC_val]

/-- Counted flag residue reusing precomputed `fp : FlagPows` and `H = 2 ^ flagH d`, using
carried-power `Householder.isqrtHC` and `angleIdxLocalC` (zero uncharged powers). -/
def flagResLocalC (fp : FlagPows) (d H : ℕ) : Cnt ℕ :=
  if d = 0 then ⟨0, cN d 1⟩
  else
    let d2 := 2 * d
    let d4 := 4 * d
    let reN := d2 - H
    let diff4 := d4 - H
    let prod1 := H * diff4
    let rad := prod1 * fp.pow4S
    let sq := isqrtHC rad
    let z : QC := ⟨(reN : ℚ), (sq.val : ℚ) / (fp.pow2S : ℚ)⟩
    let ang := angleIdxLocalC fp.precF fp.b z
    ⟨ang.val,
      cN d 1 + cN 2 d + cN 4 d + cN d2 H + cN d4 H +
      cN H diff4 + cN prod1 fp.pow4S + sq.cost +
      cQ (sq.val : ℚ) (fp.pow2S : ℚ) + ang.cost⟩

theorem flagResLocalC_val (b d : ℕ) (fp : FlagPows) (hfp : FlagPowsSpec b fp) :
    (flagResLocalC fp d (2 ^ flagH d)).val = flagRes b d := by
  unfold flagResLocalC flagRes
  split_ifs with hd0
  · rfl
  · dsimp only
    rw [hfp.hb, hfp.hprecF, hfp.hpow2S, hfp.hpow4S, isqrtHC_val, angleIdxLocalC_val]
    unfold flagZ
    push_cast
    rfl

theorem flagResLocalC_cost_le {b d Q T : ℕ} (fp : FlagPows) (hfp : FlagPowsSpec b fp)
    (hdQ : d ≤ Q) (hT : Nat.size Q + b + 8 ≤ T) :
    (flagResLocalC fp d (2 ^ flagH d)).cost ≤ cGate * T ^ 5 := by
  have hT1 : 1 ≤ T := by omega
  have hT3 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT5 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  unfold flagResLocalC
  split_ifs with hd0
  · subst hd0
    have h16 : cN 0 1 = 16 := by decide
    have hT51 : 1 ≤ T ^ 5 := Nat.one_le_pow 5 T hT1
    have hcg : 16 ≤ cGate := by unfold cGate; omega
    dsimp only; rw [h16]
    exact le_trans hcg (Nat.le_mul_of_pos_right _ hT51)
  · dsimp only
    rw [hfp.hb, hfp.hprecF, hfp.hpow2S, hfp.hpow4S, isqrtHC_val]
    have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
    have hQ : Q < 2 ^ T := lt_of_lt_of_le (Nat.lt_size_self Q)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hdT : d < 2 ^ T := lt_of_le_of_lt hdQ hQ
    set H := 2 ^ flagH d with hH
    have hH1 : d ≤ H := le_two_pow_flagH d
    have hH2 : H < 2 * d := two_pow_flagH_lt hd
    set s := 2 * b + 10 with hs
    have hd7 : d < 2 ^ (7 * T) := lt_of_lt_of_le hdT (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4d : 4 * d < 2 ^ (7 * T) := by
      have h1 : 4 * d < 4 * 2 ^ T := by omega
      have h4 : 4 * 2 ^ T = 2 ^ (T + 2) := by rw [pow_add]; ring
      exact lt_of_lt_of_le (h1.trans_eq h4) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2d : 2 * d < 2 ^ (7 * T) := by omega
    have hH7 : H < 2 ^ (7 * T) := lt_of_lt_of_le (by omega) h4d.le
    have hdiff4 : 4 * d - H < 2 ^ (7 * T) := by omega
    have hX : H * (4 * d - H) < 2 ^ (3 * T) := by
      have e1 : H * (4 * d - H) ≤ (4 * d) * (4 * d) := Nat.mul_le_mul (by omega) (by omega)
      have e2 : (4 * d) * (4 * d) < 2 ^ (T + 2) * 2 ^ (T + 2) := by
        have : 4 * d < 2 ^ (T + 2) := by rw [pow_add]; omega
        exact Nat.mul_lt_mul'' this this
      have e3 : 2 ^ (T + 2) * 2 ^ (T + 2) ≤ 2 ^ (3 * T) := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h4s : 4 ^ s < 2 ^ (4 * T) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    set m := H * (4 * d - H) * 4 ^ s with hm
    have hm7 : m < 2 ^ (7 * T) := by
      have : m < 2 ^ (3 * T) * 2 ^ (4 * T) := Nat.mul_lt_mul'' hX h4s
      rw [← pow_add] at this
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hX7 : H * (4 * d - H) < 2 ^ (7 * T) :=
      lt_of_lt_of_le hX (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h4s7 : 4 ^ s < 2 ^ (7 * T) :=
      lt_of_lt_of_le h4s (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h17 : 1 < 2 ^ (7 * T) := Nat.one_lt_two_pow (by omega)
    have h47 : 4 < 2 ^ (7 * T) := by
      have : 2 ^ 3 ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h27 : 2 < 2 ^ (7 * T) := by omega
    have c1 : cN d 1 ≤ 900 * T ^ 2 := cN_le_T hT1 hd7 h17
    have c2 : cN 2 d ≤ 900 * T ^ 2 := cN_le_T hT1 h27 hd7
    have c3 : cN 4 d ≤ 900 * T ^ 2 := cN_le_T hT1 h47 hd7
    have c4 : cN (2 * d) H ≤ 900 * T ^ 2 := cN_le_T hT1 h2d hH7
    have c5 : cN (4 * d) H ≤ 900 * T ^ 2 := cN_le_T hT1 h4d hH7
    have c6 : cN H (4 * d - H) ≤ 900 * T ^ 2 := cN_le_T hT1 hH7 hdiff4
    have c7 : cN (H * (4 * d - H)) (4 ^ s) ≤ 900 * T ^ 2 := cN_le_T hT1 hX7 h4s7
    have c8 : (isqrtHC m).cost ≤ 142100 * T ^ 3 := by
      have hm_sz : m.size ≤ 7 * T := Nat.size_le.2 hm7
      have h1 := isqrtHC_cost_le m (7 * T) (by omega) hm_sz
      have hu : uN (2 * (7 * T) + 3) ≤ 4900 * T ^ 2 := by
        unfold uN
        have hle : 2 * (2 * (7 * T) + 3) + 1 ≤ 35 * T := by omega
        calc 4 * (2 * (2 * (7 * T) + 3) + 1) ^ 2
            ≤ 4 * (35 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
          _ = 4900 * T ^ 2 := by ring
      calc (isqrtHC m).cost ≤ (4 * (7 * T) + 1) * uN (2 * (7 * T) + 3) := h1
        _ ≤ (29 * T) * (4900 * T ^ 2) := Nat.mul_le_mul (by omega) hu
        _ = 142100 * T ^ 3 := by ring
    have c9 : cQ ((Nat.sqrt m : ℕ) : ℚ) ((2 ^ s : ℕ) : ℚ) ≤ 900 * T ^ 2 := by
      have hs1 : szQ ((Nat.sqrt m : ℕ) : ℚ) ≤ 7 * T + 1 := by
        rw [szQ_natCast]
        have := Nat.size_le.2 (lt_of_le_of_lt (Nat.sqrt_le_self m) hm7)
        omega
      have hs2 : szQ ((2 ^ s : ℕ) : ℚ) ≤ 7 * T + 1 := by
        rw [szQ_natCast]
        have := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega : s < 7 * T))
        omega
      unfold cQ
      have k : szQ ((Nat.sqrt m : ℕ) : ℚ) + szQ ((2 ^ s : ℕ) : ℚ) + 1 ≤ 15 * T := by omega
      have := Nat.pow_le_pow_left k 2
      nlinarith
    have hz_eq : (⟨((2 * d - H : ℕ) : ℚ), ((Nat.sqrt m : ℕ) : ℚ) / ((2 ^ s : ℕ) : ℚ)⟩ : QC) =
        flagZ s d := by
      unfold flagZ; push_cast; rfl
    have c10 : (angleIdxLocalC (2 * b + 12) b (flagZ s d)).cost ≤
        Dense.cAngW 16 2 1 * T ^ 5 + 192 * T ^ 3 + 16 * T ^ 4 := by
      have hloc := angleIdxLocalC_cost_le (2 * b + 12) b (by omega) (flagZ s d)
      have hang : (angleIdxC (2 * b + 12) b (flagZ s d)).cost ≤ Dense.cAngW 16 2 1 * T ^ 5 := by
        refine (angleIdxC_cost (Dz := 2 ^ s) (Mz := 4 * d) (by omega) (by positivity) (by omega)
          (by have := flagZ_bd (s := s) hd; push_cast at this ⊢; exact this)).trans ?_
        exact Dense.angCost_le_W hT1 (by omega) (by omega) (zof_flag_le hdQ hT)
      have hextra : (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3)) ≤ 128 * T ^ 3 := by
        have h1 : 8 * b + 13 ≤ 8 * T := by omega
        have h2 : cN (2 ^ (b + 3)) (2 ^ (b + 3)) ≤ 16 * T ^ 2 := by
          unfold cN; rw [size_two_pow]
          have hle : b + 3 + 1 + (b + 3 + 1) + 1 ≤ 2 * T := by omega
          calc 4 * (b + 3 + 1 + (b + 3 + 1) + 1) ^ 2
              ≤ 4 * (2 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
            _ = 16 * T ^ 2 := by ring
        calc (8 * b + 13) * cN (2 ^ (b + 3)) (2 ^ (b + 3))
            ≤ (8 * T) * (16 * T ^ 2) := Nat.mul_le_mul h1 h2
          _ = 128 * T ^ 3 := by ring
      have hcmax : cN (max (b + 1) 2) 2 ≤ 16 * T ^ 2 := by
        unfold cN
        have hm_le : max (b + 1) 2 ≤ T := by omega
        have hszm : (max (b + 1) 2).size ≤ T :=
          Nat.size_le.2 (lt_of_le_of_lt hm_le Nat.lt_two_pow_self)
        have hsz2 : (2 : ℕ).size = 2 := by decide
        have hle : (max (b + 1) 2).size + (2 : ℕ).size + 1 ≤ 2 * T := by omega
        calc 4 * ((max (b + 1) 2).size + (2 : ℕ).size + 1) ^ 2
            ≤ 4 * (2 * T) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
          _ = 16 * T ^ 2 := by ring
      have hextra2 : (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2) ≤ 16 * T ^ 4 := by
        calc (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2)
            ≤ T * (T * (16 * T ^ 2)) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hcmax)
          _ = 16 * T ^ 4 := by ring
      have hextra3 : (b + 1) * (16 * (2 * b + 12 + 4) ^ 2) ≤ 64 * T ^ 3 := by
        calc (b + 1) * (16 * (2 * b + 12 + 4) ^ 2)
            ≤ T * (16 * (2 * T) ^ 2) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
          _ = 64 * T ^ 3 := by ring
      have hdist : (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2 + 16 * (2 * b + 12 + 4) ^ 2) =
          (b + 1) * ((b + 4) * cN (max (b + 1) 2) 2) +
            (b + 1) * (16 * (2 * b + 12 + 4) ^ 2) := Nat.mul_add _ _ _
      omega
    rw [hz_eq]
    have hT4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
    have hrem : 7200 * T ^ 2 + 142292 * T ^ 3 + 16 * T ^ 4 ≤ 300000 * T ^ 5 := by
      calc 7200 * T ^ 2 + 142292 * T ^ 3 + 16 * T ^ 4
          ≤ 7200 * T ^ 3 + 142292 * T ^ 3 + 16 * T ^ 5 :=
            Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hT3) _)
              (Nat.mul_le_mul_left _ hT4)
        _ = 149492 * T ^ 3 + 16 * T ^ 5 := by ring
        _ ≤ 149492 * T ^ 5 + 16 * T ^ 5 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hT5) _
        _ = 149508 * T ^ 5 := by ring
        _ ≤ 300000 * T ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
    have hgate : cGate * T ^ 5 = Dense.cAngW 16 2 1 * T ^ 5 + 300000 * T ^ 5 := by
      unfold cGate; ring
    rw [hgate]
    omega

/-- Single-pass counted normalization of a list of squared norms by total mass `S`, dividing each
entry once without recomputing squared moduli. -/
def massListC (S : ℚ) : List ℚ → Cnt (List ℚ)
  | [] => ⟨[], 0⟩
  | a :: as =>
      let rest := massListC S as
      ⟨(a / S) :: rest.val, cQ a S + rest.cost⟩

theorem massListC_val (S : ℚ) : ∀ as : List ℚ, (massListC S as).val = as.map (· / S)
  | [] => rfl
  | a :: as => by simp [massListC, massListC_val S as]

theorem massListC_cost (S : ℚ) : ∀ as : List ℚ, (massListC S as).cost = (as.map fun a => cQ a S).sum
  | [] => rfl
  | a :: as => by simp [massListC, massListC_cost S as]

/-- Single-pass counted prefix-interval length builder carrying the previous floored endpoint
`prev = ⌊(Q : ℚ) * acc⌋₊`, binding `next := acc + m` once, multiplying `Q` by `next` once, and
charging the addition, multiplication, floor division, and endpoint subtraction on their actual
operands. -/
def lensLocalC (Q : ℕ) : List ℚ → ℚ → ℕ → Cnt (List ℕ)
  | [], _, _ => ⟨[], 0⟩
  | m :: ms, acc, prev =>
      let next := acc + m
      let prod := (Q : ℚ) * next
      let cur := ⌊prod⌋₊
      let r := lensLocalC Q ms next cur
      ⟨(cur - prev) :: r.val,
       cQ acc m + cQ (Q : ℚ) next + cN prod.num.natAbs prod.den + cN cur prev + r.cost⟩

theorem lensLocalC_val (Q : ℕ) :
    ∀ (ms : List ℚ) (acc : ℚ),
      (lensLocalC Q ms acc ⌊(Q : ℚ) * acc⌋₊).val = (Exec.lensC Q ms acc).val
  | [], _ => rfl
  | m :: ms, acc => by simp only [lensLocalC, Exec.lensC, lensLocalC_val Q ms]

theorem lensLocalC_cost_le (Q : ℕ) :
    ∀ (ms : List ℚ) (acc : ℚ),
      (lensLocalC Q ms acc ⌊(Q : ℚ) * acc⌋₊).cost ≤ (Exec.lensC Q ms acc).cost
  | [], _ => le_rfl
  | m :: ms, acc => by
      have ih := lensLocalC_cost_le Q ms (acc + m)
      have hfl : cN (((Q : ℚ) * (acc + m)).num.natAbs) (((Q : ℚ) * (acc + m)).den) ≤
          cQ (Q : ℚ) (acc + m) := by
        have hsz : szQ ((Q : ℚ) * (acc + m)) ≤ szQ (Q : ℚ) + szQ (acc + m) :=
          szQ_mul_le_hh (Q : ℚ) (acc + m)
        unfold cN cQ
        unfold szQ at hsz ⊢
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
      simp only [lensLocalC, Exec.lensC]
      omega

private theorem list_map_sum_le {α : Type*} (f g : α → ℕ) (h : ∀ x, f x ≤ g x) :
    ∀ xs : List α, (xs.map f).sum ≤ (xs.map g).sum
  | [] => le_rfl
  | x :: xs => Nat.add_le_add (h x) (list_map_sum_le f g h xs)

private theorem finRange_drop_cons {D k : ℕ} (hk : k < D) :
    (List.finRange D).drop k = ⟨k, hk⟩ :: (List.finRange D).drop (k + 1) := by
  have hk' : k < (List.finRange D).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hk']
  simp

/-- Single-pass counted scan converting index `k`, interval lengths `ls`, and running left
endpoint `lo` into `(rows, rowCount)` without allocating an index list or recomputing prefix sums,
interval lengths, or flag powers, carrying bit weights within each angle search (each row calls
`angleIdxLocalC`, which rebuilds initial powers via `pow2HC` and is charged, and nonzero interval
lengths trigger a further charged angle search), while charging `cN k D` and `cN k 1`
for index control. -/
def denseRowScanC (Q1 BnE : ℕ) (fp : FlagPows) (precE bPE : ℕ) {D : ℕ} (y : Fin D → QC) :
    ℕ → List ℕ → ℕ → Cnt (List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)
  | _, [], _ => ⟨([], 0), 0⟩
  | k, l :: ls, lo =>
      if hk : k < D then
        let x : Fin D := ⟨k, hk⟩
        let hi := lo + l
        let ph := angleIdxLocalC precE bPE (y x)
        let t1 := Q1 * lo
        let t2 := l + t1
        let t3 := BnE * t2
        let rIdx := ph.val + t3
        let hPow := flagHPowC l
        let mC := flagResLocalC fp l hPow.val.2
        let k1 := k + 1
        let rest := denseRowScanC Q1 BnE fp precE bPE y k1 ls hi
        let cnt := rest.val.2 + 1
        ⟨((k, lo, hi, rIdx, hPow.val.1, mC.val) :: rest.val.1, cnt),
         cN k D + ph.cost + cN lo l + cN Q1 lo + cN l t1 + cN BnE t2 + cN ph.val t3 +
           hPow.cost + mC.cost + cN k 1 + cN rest.val.2 1 + rest.cost⟩
      else
        ⟨([], 0), cN k D⟩

/-- Single-pass counted prefix scan computing `(valid D e y, denseRows D e y, D)` for one vector `y`:
builds the squared-norm list once via `buildListC` (charging every index step), binds the rational
sum `Exec.sumQC` once so value and cost share a single reduction, normalizes masses once
(`massListC`), computes prefix interval lengths carrying the previous floored endpoint
(`lensLocalC`), sums lengths (`Exec.sumNC`), checks validity (`cN tl.val Q`), and scans rows in one
pass (`denseRowScanC`) reusing precomputed `fp : FlagPows`. -/
def denseScanC (D : ℕ) [NeZero D] (Q Q1 BnE : ℕ) (fp : FlagPows) (precE bPE : ℕ) (y : Fin D → QC) :
    Cnt (Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) :=
  let ns := buildListC D fun x => Dense.nsqC (y x)
  let S := Exec.sumQC ns.val 0
  let ms := massListC S.val ns.val
  let ls := lensLocalC Q ms.val 0 0
  let tl := Exec.sumNC ls.val 0
  let vd : Bool := decide (tl.val = Q)
  let sc := denseRowScanC Q1 BnE fp precE bPE y 0 ls.val 0
  ⟨(vd, sc.val.1, sc.val.2),
   ns.cost + S.cost + ms.cost + ls.cost + tl.cost + cN tl.val Q + sc.cost⟩

private theorem denseScanC_cast {D N : ℕ} [NeZero D] [NeZero N] (h : D = N)
    (Q Q1 BnE : ℕ) (fp : FlagPows) (precE bPE : ℕ) (y : Fin N → QC) :
    denseScanC D Q Q1 BnE fp precE bPE (fun i => y (Fin.cast h i)) =
      denseScanC N Q Q1 BnE fp precE bPE y := by
  subst h; rfl

/-- Reference single-pass row scan with running left endpoint `lo`. -/
def scanRows (D e : ℕ) [NeZero D] (y : Fin D → QC) :
    List (Fin D) → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], _ => []
  | x :: xs, lo =>
      let dx := (recs D e y).len x
      let kx := (recs D e y).ph x
      (x.val, lo, lo + dx, recIdxOf D e lo dx kx, flagH dx, flagRes (bF e) dx) ::
        scanRows D e y xs (lo + dx)

theorem denseRowScanC_snd_le (Q1 BnE : ℕ) (fp : FlagPows) (precE bPE : ℕ) {D : ℕ} (y : Fin D → QC) :
    ∀ (ls : List ℕ) (k lo : ℕ),
      (denseRowScanC Q1 BnE fp precE bPE y k ls lo).val.2 ≤ ls.length
  | [], _, _ => by simp [denseRowScanC]
  | l :: ls, k, lo => by
      unfold denseRowScanC
      split_ifs
      · dsimp only
        have ih := denseRowScanC_snd_le Q1 BnE fp precE bPE y ls (k + 1) (lo + l)
        simp only [List.length_cons]; omega
      · simp

theorem denseRowScanC_val (D e : ℕ) [NeZero D] (fp : FlagPows) (hfp : FlagPowsSpec (bF e) fp)
    (y : Fin D → QC) :
    ∀ (d k : ℕ) (_hd : D - k = d) (_hk : k ≤ D) (lo : ℕ),
      (denseRowScanC (Qn D e + 1) (Bn e) fp (prec e) (bP e) y k
        (((List.finRange D).drop k).map (recs D e y).len) lo).val =
      (scanRows D e y ((List.finRange D).drop k) lo, d)
  | 0, k, hd, hk, lo => by
      have hkD : k = D := by omega
      subst hkD
      have hdrop : (List.finRange k).drop k = [] := List.drop_eq_nil_of_le (by simp)
      rw [hdrop]
      rfl
  | d + 1, k, hd, hk, lo => by
      have hlt : k < D := by omega
      rw [finRange_drop_cons hlt, List.map_cons]
      simp only [denseRowScanC, hlt, ↓reduceDIte, scanRows,
        denseRowScanC_val D e fp hfp y d (k + 1) (by omega) hlt,
        angleIdxLocalC_val, flagHPowC_val, flagResLocalC_val (bF e) _ fp hfp]
      rfl

theorem scanRows_length (D e : ℕ) [NeZero D] (y : Fin D → QC) :
    ∀ (xs : List (Fin D)) (lo : ℕ), (scanRows D e y xs lo).length = xs.length
  | [], _ => rfl
  | x :: xs, lo => by simp [scanRows, scanRows_length D e y xs]

theorem scanRows_getElem (D e : ℕ) [NeZero D] (y : Fin D → QC) :
    ∀ (xs : List (Fin D)) (lo k : ℕ) (hk : k < (scanRows D e y xs lo).length),
      (scanRows D e y xs lo)[k] =
        let x := xs[k]'(by rwa [scanRows_length] at hk)
        let lx := lo + ((xs.take k).map (recs D e y).len).sum
        let dx := (recs D e y).len x
        let kx := (recs D e y).ph x
        (x.val, lx, lx + dx, recIdxOf D e lx dx kx, flagH dx, flagRes (bF e) dx)
  | [], _, _, hk => absurd hk (by simp [scanRows])
  | x :: xs, lo, 0, _ => by simp [scanRows]
  | x :: xs, lo, k + 1, hk => by
      simp only [scanRows, List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [scanRows_getElem D e y xs _ k]
      have hadd : lo + (recs D e y).len x + ((xs.take k).map (recs D e y).len).sum =
          lo + ((recs D e y).len x + ((xs.take k).map (recs D e y).len).sum) := by ring
      simp only [hadd]

theorem scanRows_finRange (D e : ℕ) [NeZero D] (y : Fin D → QC) :
    scanRows D e y (List.finRange D) 0 = denseRows D e y := by
  apply List.ext_getElem
  · simp [scanRows_length, denseRows]
  · intro k h1 h2
    rw [scanRows_getElem]
    simp only [denseRows, List.getElem_map, List.getElem_finRange, Fin.cast_mk, zero_add]
    have hlo : (((List.finRange D).take k).map (recs D e y).len).sum =
        lo D e y ⟨k, by simpa [scanRows_length] using h1⟩ := by
      rw [Dense.lo_eq_take, List.map_take]
    simp only [hlo]

private theorem denseScanC_ls_eq (D e : ℕ) [NeZero D] (y : Fin D → QC) :
    let ns := buildListC D fun x => Dense.nsqC (y x)
    let S := Exec.sumQC ns.val 0
    let ms := massListC S.val ns.val
    (lensLocalC (Qn D e) ms.val 0 0).val = (List.finRange D).map (recs D e y).len := by
  dsimp only
  have hns : (buildListC D fun x => Dense.nsqC (y x)).val =
      (Enum.labels (Fin D)).map fun x => QC.normSq (y x) := by
    rw [buildListC_val, labels_fin]; rfl
  have hS : (Exec.sumQC ((buildListC D fun x => Dense.nsqC (y x)).val) 0).val =
      (Dense.totC D y).val := by
    rw [hns]; rfl
  have hms : (massListC (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).val
      (buildListC D fun x => Dense.nsqC (y x)).val).val =
      ((Enum.labels (Fin D)).map fun x => Dense.massC D y (Dense.totC D y).val x).map Cnt.val := by
    rw [massListC_val, hS, hns, List.map_map, List.map_map]
    rfl
  have hfl0 : (0 : ℕ) = ⌊(Qn D e : ℚ) * 0⌋₊ := by simp
  conv_lhs => rw [hfl0]
  rw [lensLocalC_val, hms, Dense.genC_ls y, labels_fin]

theorem denseScanC_val (D e : ℕ) [NeZero D] (fp : FlagPows) (hfp : FlagPowsSpec (bF e) fp)
    (y : Fin D → QC) :
    (denseScanC D (Qn D e) (Qn D e + 1) (Bn e) fp (prec e) (bP e) y).val =
      (valid D e y, denseRows D e y, D) := by
  unfold denseScanC
  dsimp only
  rw [denseScanC_ls_eq D e y, Exec.sumNC_val]
  have hsc := denseRowScanC_val D e fp hfp y D 0 (by omega) (Nat.zero_le D) 0
  simp only [List.drop_zero] at hsc
  rw [hsc, scanRows_finRange]
  congr 1
  simp only [valid, zero_add, Fin.sum_univ_def]

theorem denseRowScanC_cost_le (D e bi : ℕ) [NeZero D] (fp : FlagPows)
    (hfp : FlagPowsSpec (bF e) fp) (y : Fin D → QC)
    (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    let W := Nat.clog 2 D + e + bi + 1
    ∀ (ls : List ℕ) (k lo : ℕ),
      k + ls.length ≤ D → lo + ls.sum ≤ Qn D e →
      (denseRowScanC (Qn D e + 1) (Bn e) fp (prec e) (bP e) y k ls lo).cost ≤
        ls.length * ((Dense.cGen + cGate * 58 ^ 5 + 170000) * W ^ 5) := by
  intro W ls k lo hkD hsum
  have hW1 : 1 ≤ W := by omega
  have hW2 : W ^ 2 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hW3 : W ^ 3 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hK2_le : K₂ D e ≤ 22 * W := by unfold K₂ q bP; omega
  have hq_le : q D e ≤ 8 * W := by unfold q; omega
  have hD_le_B : D ≤ 2 ^ K₂ D e := by
    have h1 : D ≤ 2 ^ K₁ D := Nat.le_pow_clog (by norm_num) D
    have h2 : K₁ D ≤ K₂ D e := by unfold K₁ K₂ q bP; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hB1 : 1 ≤ 2 ^ K₂ D e := Nat.one_le_two_pow
  have hQ_le_B : Qn D e + 1 ≤ 2 ^ K₂ D e := by
    have h1 : Qn D e + 1 ≤ 2 ^ (q D e + 1) := by
      unfold Qn; rw [pow_succ']; have := Nat.one_le_two_pow (n := q D e); omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) (by unfold K₂ bP; omega))
  have hBn_le_B : Bn e ≤ 2 ^ K₂ D e :=
    Nat.pow_le_pow_right (by norm_num) (by unfold K₂ q bP; omega)
  have hcN_K2 : cN (2 ^ K₂ D e) (2 ^ K₂ D e) ≤ 10000 * W ^ 5 := by
    unfold cN
    rw [size_two_pow]
    have h1 : 2 * (K₂ D e + 1) + 1 ≤ 47 * W := by omega
    calc 4 * (K₂ D e + 1 + (K₂ D e + 1) + 1) ^ 2
        = 4 * (2 * (K₂ D e + 1) + 1) ^ 2 := by ring
      _ ≤ 4 * (47 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 8836 * W ^ 2 := by ring
      _ ≤ 10000 * W ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 10000 * W ^ 5 := Nat.mul_le_mul_left _ hW2
  have hcAng : cAngW 422 20 5 + 135000 ≤ Dense.cGen := by unfold Dense.cGen; omega
  have hfits : (Qn D e + 1) * (Qn D e + 1) * Bn e ≤ 2 ^ K₂ D e := rec_fits D e
  induction ls generalizing k lo with
  | nil => simp [denseRowScanC]
  | cons l ls ih =>
      simp only [List.length_cons, List.sum_cons] at hkD hsum ⊢
      have hlt : k < D := by omega
      have hlQ : l ≤ Qn D e := by omega
      have hloQ : lo ≤ Qn D e := by omega
      let x : Fin D := ⟨k, hlt⟩
      have hph_lt : (angleIdxLocalC (prec e) (bP e) (y x)).val < Bn e :=
        angleIdxLocalC_lt (prec e) (bP e) (y x)
      have hph_cost : (angleIdxLocalC (prec e) (bP e) (y x)).cost ≤ Dense.cGen * W ^ 5 := by
        have hloc := angleIdxLocalC_cost_le (prec e) (bP e) (by unfold prec; omega) (y x)
        have h1 := angleIdxC_cost (prec := prec e) (b := bP e) (Dz := 2 ^ bi) (Mz := 2)
          (by unfold prec; omega) (Nat.two_pow_pos bi) le_rfl (hy x)
        have h2 : angCost (prec e) (bP e) (2 ^ bi) 2 ≤ cAngW 422 20 5 * W ^ 5 :=
          Dense.angCost_dense (D := D) (e := e) bi
        have h3 := angleIdxLocalC_extra_dense e W (by omega)
        have hmul : (cAngW 422 20 5 + 135000) * W ^ 5 ≤ Dense.cGen * W ^ 5 :=
          Nat.mul_le_mul_right _ hcAng
        have e1 : cAngW 422 20 5 * W ^ 5 + 135000 * W ^ 5 = (cAngW 422 20 5 + 135000) * W ^ 5 := by ring
        omega
      have hFlagH : (flagHPowC l).cost ≤ 90000 * W ^ 5 := by
        unfold flagHPowC
        dsimp only
        have hlsz : (l - 1).size ≤ 9 * W := by
          have h2q : 2 ^ q D e < 2 ^ (q D e + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have hl2 : l - 1 < 2 ^ (q D e + 1) := lt_of_le_of_lt (le_trans (Nat.sub_le l 1) hlQ) h2q
          have := Nat.size_le.2 hl2
          omega
        have hc1 : cN l 1 ≤ 1500 * W ^ 2 := by
          have h1 : cN l 1 ≤ cN (2 ^ q D e) (2 ^ q D e) := cN_mono hlQ Nat.one_le_two_pow
          have h2 : cN (2 ^ q D e) (2 ^ q D e) ≤ 1500 * W ^ 2 := by
            unfold cN; rw [size_two_pow]
            have hle : 2 * (q D e + 1) + 1 ≤ 19 * W := by omega
            calc 4 * (q D e + 1 + (q D e + 1) + 1) ^ 2
                = 4 * (2 * (q D e + 1) + 1) ^ 2 := by ring
              _ ≤ 4 * (19 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
              _ = 1444 * W ^ 2 := by ring
              _ ≤ 1500 * W ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
          exact h1.trans h2
        have hsp : (sizePowC (l - 1)).cost ≤ 67032 * W ^ 3 := by
          have h1 := sizePowC_cost_le (l - 1) (9 * W) (by omega) hlsz
          have hu : uN (9 * W + 1) ≤ 1764 * W ^ 2 := by
            unfold uN
            have hle : 2 * (9 * W + 1) + 1 ≤ 21 * W := by omega
            calc 4 * (2 * (9 * W + 1) + 1) ^ 2
                ≤ 4 * (21 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hle 2)
              _ = 1764 * W ^ 2 := by ring
          calc (sizePowC (l - 1)).cost ≤ (4 * (9 * W) + 2) * uN (9 * W + 1) := h1
            _ ≤ (38 * W) * (1764 * W ^ 2) := Nat.mul_le_mul (by omega) hu
            _ = 67032 * W ^ 3 := by ring
        calc cN l 1 + (sizePowC (l - 1)).cost
            ≤ 1500 * W ^ 2 + 67032 * W ^ 3 := Nat.add_le_add hc1 hsp
          _ ≤ 1500 * W ^ 5 + 67032 * W ^ 5 :=
              Nat.add_le_add (Nat.mul_le_mul_left _ hW2) (Nat.mul_le_mul_left _ hW3)
          _ = 68532 * W ^ 5 := by ring
          _ ≤ 90000 * W ^ 5 := Nat.mul_le_mul_right _ (by norm_num)
      have hFlagM : (flagResLocalC fp l (flagHPowC l).val.2).cost ≤ cGate * 58 ^ 5 * W ^ 5 := by
        rw [flagHPowC_val]
        have hT : Nat.size (Qn D e) + bF e + 8 ≤ 58 * W := by
          unfold Qn bF; rw [size_two_pow]; omega
        have h1 := flagResLocalC_cost_le (b := bF e) (d := l) (Q := Qn D e) (T := 58 * W) fp hfp hlQ hT
        simpa [mul_pow, mul_assoc] using h1
      -- Bound the 8 `cN` terms in `denseRowScanC`
      have ht1_le : (Qn D e + 1) * lo ≤ (Qn D e + 1) * Qn D e := Nat.mul_le_mul_left _ hloQ
      have hsq : (Qn D e + 1) * Qn D e + Qn D e ≤ (Qn D e + 1) * (Qn D e + 1) := by
        have : (Qn D e + 1) * (Qn D e + 1) = (Qn D e + 1) * Qn D e + (Qn D e + 1) := Nat.mul_succ _ _
        omega
      have ht2_le : l + (Qn D e + 1) * lo ≤ (Qn D e + 1) * (Qn D e + 1) := by omega
      have hBn1 : 1 ≤ Bn e := Nat.one_le_two_pow
      have hsq_le_B : (Qn D e + 1) * (Qn D e + 1) ≤ 2 ^ K₂ D e := by
        have : (Qn D e + 1) * (Qn D e + 1) ≤ (Qn D e + 1) * (Qn D e + 1) * Bn e :=
          Nat.le_mul_of_pos_right _ hBn1
        exact le_trans this hfits
      have ht3_le : Bn e * (l + (Qn D e + 1) * lo) ≤ 2 ^ K₂ D e := by
        have h1 : Bn e * (l + (Qn D e + 1) * lo) ≤ Bn e * ((Qn D e + 1) * (Qn D e + 1)) :=
          Nat.mul_le_mul_left _ ht2_le
        exact le_trans h1 (by rw [Nat.mul_comm]; exact hfits)
      have hsnd_le : (denseRowScanC (Qn D e + 1) (Bn e) fp (prec e) (bP e) y (k + 1) ls (lo + l)).val.2 ≤
          2 ^ K₂ D e :=
        le_trans (denseRowScanC_snd_le _ _ _ _ _ y ls (k + 1) (lo + l)) (le_trans (by omega) hD_le_B)
      have c0 : cN k D ≤ 10000 * W ^ 5 :=
        (cN_mono (le_trans (le_of_lt hlt) hD_le_B) hD_le_B).trans hcN_K2
      have c1 : cN lo l ≤ 10000 * W ^ 5 :=
        (cN_mono (le_trans hloQ (by omega)) (le_trans hlQ (by omega))).trans hcN_K2
      have c2 : cN (Qn D e + 1) lo ≤ 10000 * W ^ 5 :=
        (cN_mono hQ_le_B (le_trans hloQ (by omega))).trans hcN_K2
      have c3 : cN l ((Qn D e + 1) * lo) ≤ 10000 * W ^ 5 :=
        (cN_mono (le_trans hlQ (by omega)) (le_trans ht1_le (le_trans (by omega) hsq_le_B))).trans hcN_K2
      have c4 : cN (Bn e) (l + (Qn D e + 1) * lo) ≤ 10000 * W ^ 5 :=
        (cN_mono hBn_le_B (le_trans ht2_le hsq_le_B)).trans hcN_K2
      have c5 : cN (angleIdxLocalC (prec e) (bP e) (y x)).val (Bn e * (l + (Qn D e + 1) * lo)) ≤
          10000 * W ^ 5 :=
        (cN_mono (le_trans (le_of_lt hph_lt) hBn_le_B) ht3_le).trans hcN_K2
      have c6 : cN k 1 ≤ 10000 * W ^ 5 :=
        (cN_mono (le_trans (le_of_lt hlt) hD_le_B) hB1).trans hcN_K2
      have c7 : cN (denseRowScanC (Qn D e + 1) (Bn e) fp (prec e) (bP e) y (k + 1) ls (lo + l)).val.2 1 ≤
          10000 * W ^ 5 :=
        (cN_mono hsnd_le hB1).trans hcN_K2
      have hih := ih (k + 1) (lo + l) (by omega) (by omega)
      dsimp only [x] at hph_cost c5
      simp only [denseRowScanC, hlt, ↓reduceDIte]
      have erow : (ls.length + 1) * ((Dense.cGen + cGate * 58 ^ 5 + 170000) * W ^ 5) =
          (Dense.cGen * W ^ 5 + cGate * 58 ^ 5 * W ^ 5 + 90000 * W ^ 5 + 8 * (10000 * W ^ 5)) +
            ls.length * ((Dense.cGen + cGate * 58 ^ 5 + 170000) * W ^ 5) := by ring
      omega

private theorem hcGenX_scan_le :
    Dense.cGen + (Dense.cGen + cGate * 58 ^ 5 + 180000) ≤ 2 * Dense.cGenX := by
  have h : ∀ a b : ℕ, a + (a + b + 180000) ≤ 2 * (a + 2 * b + 13872996) := fun a b => by omega
  have h1 := h Dense.cGen (cGate * 58 ^ 5)
  have heq : Dense.cGen + 2 * (cGate * 58 ^ 5) + 13872996 = Dense.cGenX :=
    congrArg (fun x => Dense.cGen + x + 13872996) (Nat.mul_assoc 2 cGate (58 ^ 5)).symm
  rw [heq] at h1
  exact h1

theorem denseScanC_cost_le (D e bi : ℕ) [NeZero D] (fp : FlagPows)
    (hfp : FlagPowsSpec (bF e) fp) (y : Fin D → QC)
    (hy : ∀ x, Bd (2 ^ bi) 2 (y x)) :
    (denseScanC D (Qn D e) (Qn D e + 1) (Bn e) fp (prec e) (bP e) y).cost ≤
      2 * Dense.cGenX * D * (Nat.clog 2 D + e + bi + 1) ^ 5 := by
  let W := Nat.clog 2 D + e + bi + 1
  have hW1 : 1 ≤ W := by omega
  have hW2 : W ^ 2 ≤ W ^ 5 := Nat.pow_le_pow_right hW1 (by norm_num)
  have hK2_le : K₂ D e ≤ 22 * W := by unfold K₂ q bP; omega
  have hD_le_B : D ≤ 2 ^ K₂ D e := by
    have h1 : D ≤ 2 ^ K₁ D := Nat.le_pow_clog (by norm_num) D
    have h2 : K₁ D ≤ K₂ D e := by unfold K₁ K₂ q bP; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by norm_num) h2)
  have hB1 : 1 ≤ 2 ^ K₂ D e := Nat.one_le_two_pow
  have hcN_K2 : cN (2 ^ K₂ D e) (2 ^ K₂ D e) ≤ 10000 * W ^ 5 := by
    unfold cN
    rw [size_two_pow]
    have h1 : 2 * (K₂ D e + 1) + 1 ≤ 47 * W := by omega
    calc 4 * (K₂ D e + 1 + (K₂ D e + 1) + 1) ^ 2
        = 4 * (2 * (K₂ D e + 1) + 1) ^ 2 := by ring
      _ ≤ 4 * (47 * W) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
      _ = 8836 * W ^ 2 := by ring
      _ ≤ 10000 * W ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 10000 * W ^ 5 := Nat.mul_le_mul_left _ hW2
  have hgen := (Dense.generator (D := D) (e := e) y bi hy).2.2.2
  have hpre :
      let S := Dense.totC D y
      let ms := (Enum.labels (Fin D)).map fun x => Dense.massC D y S.val x
      let ls := Exec.lensC (Qn D e) (ms.map Cnt.val) 0
      let tl := Exec.sumNC ls.val 0
      S.cost + (ms.map Cnt.cost).sum + ls.cost + tl.cost + cN tl.val (Qn D e) ≤
        Dense.cGen * D * W ^ 5 := by
    have hle :
        let S := Dense.totC D y
        let ms := (Enum.labels (Fin D)).map fun x => Dense.massC D y S.val x
        let ls := Exec.lensC (Qn D e) (ms.map Cnt.val) 0
        let tl := Exec.sumNC ls.val 0
        S.cost + (ms.map Cnt.cost).sum + ls.cost + tl.cost + cN tl.val (Qn D e) ≤
          (Dense.genC D e y).cost := by
      unfold Dense.genC; dsimp only; omega
    exact hle.trans hgen
  have hls_sum : ((List.finRange D).map (recs D e y).len).sum ≤ Qn D e := by
    rw [← labels_fin]
    have h1 := sum_lensAux (Q := Qn D e) (m := mass D y) (ys := Enum.labels (Fin D))
      Enum.labels_nodup (fun z _ => mass_nonneg D y z) le_rfl
    have htot : ((Enum.labels (Fin D)).map (mass D y)).sum ≤ 1 := by
      have he : ((Enum.labels (Fin D)).map (mass D y)).sum = ∑ z : Fin D, mass D y z := by
        rw [labels_fin, Fin.sum_univ_def]
      rw [he]
      unfold mass
      by_cases h0 : tot D y = 0
      · simp [h0]
      · have htpos : (0 : ℚ) < tot D y := lt_of_le_of_ne (tot_nonneg D y) (Ne.symm h0)
        rw [← Finset.sum_div]
        have heq : (∑ z : Fin D, QC.normSq (y z)) = tot D y := rfl
        rw [heq, div_self h0]
    have h2 : ((Enum.labels (Fin D)).map (recs D e y).len).sum =
        ((Enum.labels (Fin D)).map (lensAux (Qn D e) (mass D y) (Enum.labels (Fin D)) 0)).sum := rfl
    rw [h2]
    have hm_nn : (0 : ℚ) ≤ ((Enum.labels (Fin D)).map (mass D y)).sum :=
      List.sum_nonneg fun r hr => by obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr; exact mass_nonneg D y z
    have h3 : ((((Enum.labels (Fin D)).map (lensAux (Qn D e) (mass D y) (Enum.labels (Fin D)) 0)).sum : ℕ) : ℚ) ≤
        (Qn D e : ℚ) := by
      have h1' : (((Enum.labels (Fin D)).map (lensAux (Qn D e) (mass D y) (Enum.labels (Fin D)) 0)).sum : ℕ) =
          ⌊(Qn D e : ℚ) * ((Enum.labels (Fin D)).map (mass D y)).sum⌋₊ := by
        simpa using h1
      rw [h1']
      calc (⌊(Qn D e : ℚ) * ((Enum.labels (Fin D)).map (mass D y)).sum⌋₊ : ℚ)
          ≤ (Qn D e : ℚ) * ((Enum.labels (Fin D)).map (mass D y)).sum :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hm_nn)
        _ ≤ (Qn D e : ℚ) * 1 := mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _)
        _ = (Qn D e : ℚ) := mul_one _
    exact_mod_cast h3
  have hscan := denseRowScanC_cost_le D e bi fp hfp y hy ((List.finRange D).map (recs D e y).len) 0 0
    (by simp) (by simpa using hls_sum)
  simp only [List.length_map, List.length_finRange] at hscan
  -- Relate the local prefix cost to `hpre` plus the `buildListC` index-advance cost `≤ 10000 * D * W^5`
  have hns_val : (buildListC D fun x => Dense.nsqC (y x)).val =
      (Enum.labels (Fin D)).map fun x => QC.normSq (y x) := by
    rw [buildListC_val, labels_fin]; rfl
  have hS_val : (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).val =
      (Dense.totC D y).val := by
    rw [hns_val]; rfl
  have hms_val : (massListC (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).val
      (buildListC D fun x => Dense.nsqC (y x)).val).val =
      ((Enum.labels (Fin D)).map fun x => Dense.massC D y (Dense.totC D y).val x).map Cnt.val := by
    rw [massListC_val, hS_val, hns_val, List.map_map, List.map_map]; rfl
  have hns_cost : (buildListC D fun x => Dense.nsqC (y x)).cost =
      ((Enum.labels (Fin D)).map fun x => (Dense.nsqC (y x)).cost).sum +
        ∑ x : Fin D, cN (x.val + 1) 1 := by
    rw [buildListC_cost, Finset.sum_add_distrib, labels_fin, Fin.sum_univ_def]
  have hidx_sum : (∑ x : Fin D, cN (x.val + 1) 1) ≤ 10000 * D * W ^ 5 := by
    calc ∑ x : Fin D, cN (x.val + 1) 1
        ≤ ∑ _x : Fin D, (10000 * W ^ 5) :=
          Finset.sum_le_sum fun x _ => (cN_mono (le_trans x.2 hD_le_B) hB1).trans hcN_K2
      _ = 10000 * D * W ^ 5 := by simp; ring
  have hms_cost : (massListC (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).val
      (buildListC D fun x => Dense.nsqC (y x)).val).cost ≤
      (((Enum.labels (Fin D)).map fun x => Dense.massC D y (Dense.totC D y).val x).map Cnt.cost).sum := by
    rw [massListC_cost, hS_val, hns_val, List.map_map, List.map_map]
    exact list_map_sum_le _ _ (fun x => by simp [Dense.massC]) (Enum.labels (Fin D))
  have hls_cost : (lensLocalC (Qn D e)
      (massListC (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).val
        (buildListC D fun x => Dense.nsqC (y x)).val).val 0 0).cost ≤
      (Exec.lensC (Qn D e)
        (((Enum.labels (Fin D)).map fun x => Dense.massC D y (Dense.totC D y).val x).map Cnt.val) 0).cost := by
    have hfl0 : (0 : ℕ) = ⌊(Qn D e : ℚ) * 0⌋₊ := by simp
    conv_lhs => rw [hfl0]
    rw [hms_val]
    exact lensLocalC_cost_le (Qn D e) _ 0
  have hls_val_eq : (lensLocalC (Qn D e)
      (massListC (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).val
        (buildListC D fun x => Dense.nsqC (y x)).val).val 0 0).val =
      (Exec.lensC (Qn D e)
        (((Enum.labels (Fin D)).map fun x => Dense.massC D y (Dense.totC D y).val x).map Cnt.val) 0).val := by
    have hfl0 : (0 : ℕ) = ⌊(Qn D e : ℚ) * 0⌋₊ := by simp
    conv_lhs => rw [hfl0]
    rw [hms_val]
    exact lensLocalC_val (Qn D e) _ 0
  have hpre_local :
      let ns := buildListC D fun x => Dense.nsqC (y x)
      let S := Exec.sumQC ns.val 0
      let ms := massListC S.val ns.val
      let ls := lensLocalC (Qn D e) ms.val 0 0
      let tl := Exec.sumNC ls.val 0
      ns.cost + S.cost + ms.cost + ls.cost + tl.cost + cN tl.val (Qn D e) ≤
        Dense.cGen * D * W ^ 5 + 10000 * D * W ^ 5 := by
    dsimp only
    rw [hns_cost, hls_val_eq]
    have hS_cost : (Exec.sumQC (buildListC D fun x => Dense.nsqC (y x)).val 0).cost =
        (Exec.sumQC ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)) 0).cost := by
      rw [hns_val]
    have htot_eq : ((Enum.labels (Fin D)).map fun x => (Dense.nsqC (y x)).cost).sum +
        (Exec.sumQC ((Enum.labels (Fin D)).map fun x => QC.normSq (y x)) 0).cost =
        (Dense.totC D y).cost := rfl
    rw [hS_cost]
    dsimp only at hpre
    omega
  have hcGenX : Dense.cGen + (Dense.cGen + cGate * 58 ^ 5 + 180000) ≤ 2 * Dense.cGenX :=
    hcGenX_scan_le
  have hls_fin := denseScanC_ls_eq D e y
  dsimp only at hls_fin
  rw [← hls_fin] at hscan
  have hsum_all :
      (Dense.cGen * D * W ^ 5 + 10000 * D * W ^ 5) +
        D * ((Dense.cGen + cGate * 58 ^ 5 + 170000) * W ^ 5) ≤
      2 * Dense.cGenX * D * W ^ 5 := by
    calc (Dense.cGen * D * W ^ 5 + 10000 * D * W ^ 5) +
          D * ((Dense.cGen + cGate * 58 ^ 5 + 170000) * W ^ 5)
        = (Dense.cGen + (Dense.cGen + cGate * 58 ^ 5 + 180000)) * D * W ^ 5 := by ring
      _ ≤ 2 * Dense.cGenX * D * W ^ 5 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcGenX)
  unfold denseScanC
  dsimp only at hpre_local ⊢
  exact (Nat.add_le_add hpre_local hscan).trans hsum_all

/-- Counted little-endian `v`-bit serializer matching `RandomSubcubic.ProductSerial.bitsC`
bit-for-bit while explicitly charging `cN (v + 1) 1` for every field-width counter decrement
and `cN a 1` for the low-bit equality test (in addition to `modN x 2`, `divN x 2`, and the
bit-write charge `3`). -/
def bitsLocalC : ℕ → ℕ → List Bool → Cnt (List Bool)
  | 0, _, tail => ⟨tail, 0⟩
  | v + 1, x, tail =>
      let a := x % 2
      let b := x / 2
      let rest := bitsLocalC v b tail
      ⟨decide (a = 1) :: rest.val,
        cN (v + 1) 1 + cN x 2 + cN a 1 + cN x 2 + 3 + rest.cost⟩

theorem bitsLocalC_val : ∀ (v x : ℕ) (tail : List Bool),
    (bitsLocalC v x tail).val = (RandomSubcubic.ProductSerial.bitsC v x tail).val
  | 0, _, _ => rfl
  | v + 1, x, tail => by
      simp only [bitsLocalC, RandomSubcubic.ProductSerial.bitsC, Gen.val_bind,
        Gen.modN_val, Gen.divN_val, RandomSubcubic.ProductSerial.bitsC.pureB,
        bitsLocalC_val v (x / 2) tail]
      rfl

theorem bitsLocalC_cost_le : ∀ (v x Z : ℕ) (tail : List Bool),
    x < 2 ^ Z → 2 < 2 ^ Z → v < 2 ^ Z →
      (bitsLocalC v x tail).cost ≤ v * (4 * Gen.cB Z + 3)
  | 0, _, _, _, _, _, _ => by simp [bitsLocalC]
  | v + 1, x, Z, tail, hx, h2, hv => by
      have hc1 : cN (v + 1) 1 ≤ Gen.cB Z := Gen.cN_le_cB hv (by omega)
      have hc2 : cN x 2 ≤ Gen.cB Z := Gen.cN_le_cB hx h2
      have hmod : x % 2 < 2 := Nat.mod_lt x (by norm_num)
      have hc3 : cN (x % 2) 1 ≤ Gen.cB Z := Gen.cN_le_cB (lt_trans hmod h2) (by omega)
      have ih := bitsLocalC_cost_le v (x / 2) Z tail
        ((Nat.div_le_self _ _).trans_lt hx) h2 (by omega)
      simp only [bitsLocalC]
      rw [Nat.succ_mul]
      omega

/-- Counted single-gate serializer matching `RandomSubcubic.ProductSerial.emitGate` with explicit
field-width counter-decrement and low-bit comparison charges via `bitsLocalC`. -/
def emitGateLocalC (v : ℕ) (g : SLC.Gt) (tail : List Bool) : Cnt (List Bool) :=
  let a := RandomSubcubic.ProductSerial.fields g
  let t1 := bitsLocalC v a.2.2 tail
  let t2 := bitsLocalC v a.2.1 t1.val
  let t3 := bitsLocalC 3 a.1 t2.val
  ⟨t3.val, t1.cost + t2.cost + t3.cost⟩

theorem emitGateLocalC_val (v : ℕ) (g : SLC.Gt) (tail : List Bool) :
    (emitGateLocalC v g tail).val = (RandomSubcubic.ProductSerial.emitGate v g tail).val := by
  simp only [emitGateLocalC, RandomSubcubic.ProductSerial.emitGate, Gen.val_bind, bitsLocalC_val]

theorem emitGateLocalC_cost_le (v : ℕ) (g : SLC.Gt) (tail : List Bool)
    (hv3 : 3 ≤ v) (hg : g.Reads (2 ^ v)) :
    (emitGateLocalC v g tail).cost ≤ 2 * v * (4 * Gen.cB v + 3) + 3 * (4 * Gen.cB 3 + 3) := by
  have hv_gt : 2 < 2 ^ v := lt_of_lt_of_le (by norm_num : 2 < 2 ^ 3)
    (Nat.pow_le_pow_right (by norm_num) hv3)
  have hv_lt : v < 2 ^ v := Nat.lt_two_pow_self
  have hpos : 0 < 2 ^ v := Nat.two_pow_pos v
  have hfit :
      (RandomSubcubic.ProductSerial.fields g).1 < 2 ^ 3 ∧
      (RandomSubcubic.ProductSerial.fields g).2.1 < 2 ^ v ∧
      (RandomSubcubic.ProductSerial.fields g).2.2 < 2 ^ v := by
    cases g with
    | const c => exact ⟨(ZMod.val_lt c).trans (by decide), hpos, hpos⟩
    | not x => exact ⟨by change 2 < 8; decide, hg, hpos⟩
    | and x y => exact ⟨by change 3 < 8; decide, hg⟩
    | xor x y => exact ⟨by change 4 < 8; decide, hg⟩
  have c1 := bitsLocalC_cost_le v _ v tail hfit.2.2 hv_gt hv_lt
  have c2 := bitsLocalC_cost_le v _ v (bitsLocalC v (RandomSubcubic.ProductSerial.fields g).2.2 tail).val
    hfit.2.1 hv_gt hv_lt
  have c3 := bitsLocalC_cost_le 3 _ 3
    (bitsLocalC v (RandomSubcubic.ProductSerial.fields g).2.1
      (bitsLocalC v (RandomSubcubic.ProductSerial.fields g).2.2 tail).val).val
    hfit.1 (by decide) (by decide)
  unfold emitGateLocalC
  dsimp only
  have hr : 2 * v * (4 * Gen.cB v + 3) = v * (4 * Gen.cB v + 3) + v * (4 * Gen.cB v + 3) := by ring
  omega

/-- Counted gate-list serializer matching `IBC.serial v gs` with explicit counter-decrement charges
on every emitted bit. -/
def emitLocalC (v : ℕ) : List SLC.Gt → Cnt (List Bool)
  | [] => ⟨[], 0⟩
  | g :: gs =>
      let tail := emitLocalC v gs
      let out := emitGateLocalC v g tail.val
      ⟨out.val, tail.cost + out.cost⟩

theorem emitLocalC_val (v : ℕ) : ∀ gs : List SLC.Gt, (emitLocalC v gs).val = IBC.serial v gs
  | [] => rfl
  | g :: gs => by
      simp only [emitLocalC, IBC.serial, RandomSubcubic.ProductSerial.emit, Gen.val_bind,
        emitGateLocalC_val, emitLocalC_val v gs]

theorem emitLocalC_cost_le (v : ℕ) (hv3 : 3 ≤ v) :
    ∀ gs : List SLC.Gt, (∀ g ∈ gs, g.Reads (2 ^ v)) →
      (emitLocalC v gs).cost ≤ gs.length * (2 * v * (4 * Gen.cB v + 3) + 3 * (4 * Gen.cB 3 + 3))
  | [], _ => by simp [emitLocalC]
  | g :: gs, hg => by
      have c1 := emitGateLocalC_cost_le v g (emitLocalC v gs).val hv3 (hg g List.mem_cons_self)
      have ih := emitLocalC_cost_le v hv3 gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg'))
      simp only [emitLocalC, List.length_cons]
      rw [Nat.succ_mul]
      omega

/-! #### Counted gate-assembly constructors (shared parity bit, counted loops/powers, layout-driven) -/

/-- Counted constructor for `parGtLoop`, charging `cN` for the loop counter, remainder, low-bit
equality test, halving, and every wire-index step. -/
def parGtLoopC (z0 z1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt (List SLC.Gt)
  | _, _, 0, _, _ => ⟨[], 0⟩
  | base, acc, len + 1, c, k =>
      let rem := c % 2
      let bit : Bool := decide (rem = 1)
      let rest := parGtLoopC z0 z1 (base + 1) (k + 1) len (c / 2) (k + 2)
      ⟨Gt.and base (if bit then z1 else z0) :: Gt.xor acc k :: rest.val,
       cN (len + 1) 1 + cN c 2 + cN rem 1 + cN base 1 + cN k 1 + cN c 2 + cN k 2 + rest.cost⟩

/-- Counted constructor for `parGt`. -/
def parGtC (z0 z1 base len c k : ℕ) : Cnt (List SLC.Gt) :=
  let loop := parGtLoopC z0 z1 base k len c (k + 1)
  ⟨Gt.const 0 :: loop.val, cN k 1 + loop.cost⟩

theorem parGtLoopC_val (z0 z1 base acc len c k : ℕ) :
    (parGtLoopC z0 z1 base acc len c k).val = parGtLoop z0 z1 base acc len c k := by
  induction len generalizing base acc c k with
  | zero => rfl
  | succ len ih => simp only [parGtLoopC, parGtLoop, ih, decide_eq_true_eq]

theorem parGtC_val (z0 z1 base len c k : ℕ) :
    (parGtC z0 z1 base len c k).val = parGt z0 z1 base len c k := by
  simp only [parGtC, parGt, parGtLoopC_val]

theorem parGtLoopC_cost_le (z0 z1 base acc len c k B : ℕ)
    (hB : 2 ≤ B) (hb : base + len ≤ B) (hc : c ≤ B) (hk : k + 2 * len ≤ B) :
    (parGtLoopC z0 z1 base acc len c k).cost ≤ 7 * len * cN B B := by
  induction len generalizing base acc c k with
  | zero => simp [parGtLoopC]
  | succ len ih =>
    simp only [parGtLoopC]
    have h0 : cN (len + 1) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h1 : cN c 2 ≤ cN B B := cN_mono hc hB
    have hrem : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    have h1b : cN (c % 2) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h2 : cN base 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h3 : cN k 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h4 : cN k 2 ≤ cN B B := cN_mono (by omega) hB
    have hrest := ih (base + 1) (k + 1) (c / 2) (k + 2) (by omega)
      (le_trans (Nat.div_le_self c 2) hc) (by omega)
    have hr : 7 * (len + 1) * cN B B = 7 * cN B B + 7 * len * cN B B := by ring
    omega

theorem parGtC_cost_le (z0 z1 base len c k B : ℕ)
    (hB : 2 ≤ B) (hb : base + len ≤ B) (hc : c ≤ B) (hk : k + 2 * len + 1 ≤ B) :
    (parGtC z0 z1 base len c k).cost ≤ (7 * len + 1) * cN B B := by
  simp only [parGtC]
  have h1 : cN k 1 ≤ cN B B := cN_mono (by omega) (by omega)
  have h2 := parGtLoopC_cost_le z0 z1 base k len c (k + 1) B hB hb hc (by omega)
  have hr : (7 * len + 1) * cN B B = cN B B + 7 * len * cN B B := by ring
  omega

/-- Counted constructor for `eqGtLoop`, charging `cN` for the loop counter, remainder, low-bit
equality test, halving, and every wire-index step. -/
def eqGtLoopC (z0 z1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt (List SLC.Gt)
  | _, _, 0, _, _ => ⟨[], 0⟩
  | base, acc, len + 1, c, k =>
      let rem := c % 2
      let bit : Bool := decide (rem = 1)
      let rest := eqGtLoopC z0 z1 (base + 1) (k + 1) len (c / 2) (k + 2)
      ⟨Gt.xor base (if bit then z0 else z1) :: Gt.and acc k :: rest.val,
       cN (len + 1) 1 + cN c 2 + cN rem 1 + cN base 1 + cN k 1 + cN c 2 + cN k 2 + rest.cost⟩

/-- Counted constructor for `eqGt`. -/
def eqGtC (z0 z1 base len c k : ℕ) : Cnt (List SLC.Gt) :=
  let loop := eqGtLoopC z0 z1 base k len c (k + 1)
  ⟨Gt.const 1 :: loop.val, cN k 1 + loop.cost⟩

theorem eqGtLoopC_val (z0 z1 base acc len c k : ℕ) :
    (eqGtLoopC z0 z1 base acc len c k).val = eqGtLoop z0 z1 base acc len c k := by
  induction len generalizing base acc c k with
  | zero => rfl
  | succ len ih => simp only [eqGtLoopC, eqGtLoop, ih, decide_eq_true_eq]

theorem eqGtC_val (z0 z1 base len c k : ℕ) :
    (eqGtC z0 z1 base len c k).val = eqGt z0 z1 base len c k := by
  simp only [eqGtC, eqGt, eqGtLoopC_val]

theorem eqGtLoopC_cost_le (z0 z1 base acc len c k B : ℕ)
    (hB : 2 ≤ B) (hb : base + len ≤ B) (hc : c ≤ B) (hk : k + 2 * len ≤ B) :
    (eqGtLoopC z0 z1 base acc len c k).cost ≤ 7 * len * cN B B := by
  induction len generalizing base acc c k with
  | zero => simp [eqGtLoopC]
  | succ len ih =>
    simp only [eqGtLoopC]
    have h0 : cN (len + 1) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h1 : cN c 2 ≤ cN B B := cN_mono hc hB
    have hrem : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    have h1b : cN (c % 2) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h2 : cN base 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h3 : cN k 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h4 : cN k 2 ≤ cN B B := cN_mono (by omega) hB
    have hrest := ih (base + 1) (k + 1) (c / 2) (k + 2) (by omega)
      (le_trans (Nat.div_le_self c 2) hc) (by omega)
    have hr : 7 * (len + 1) * cN B B = 7 * cN B B + 7 * len * cN B B := by ring
    omega

theorem eqGtC_cost_le (z0 z1 base len c k B : ℕ)
    (hB : 2 ≤ B) (hb : base + len ≤ B) (hc : c ≤ B) (hk : k + 2 * len + 1 ≤ B) :
    (eqGtC z0 z1 base len c k).cost ≤ (7 * len + 1) * cN B B := by
  simp only [eqGtC]
  have h1 : cN k 1 ≤ cN B B := cN_mono (by omega) (by omega)
  have h2 := eqGtLoopC_cost_le z0 z1 base k len c (k + 1) B hB hb hc (by omega)
  have hr : (7 * len + 1) * cN B B = cN B B + 7 * len * cN B B := by ring
  omega

/-- Counted constructor for `ltGtLoop`, sharing the parity bit `decide (c % 2 = 1)` across both
gates and charging `cN` for the loop counter, remainder, low-bit equality test, halving, and
every wire-index step. -/
def ltGtLoopC (z0 z1 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Cnt (List SLC.Gt)
  | _, _, 0, _, _ => ⟨[], 0⟩
  | base, acc, len + 1, c, k =>
      let rem := c % 2
      let bit : Bool := decide (rem = 1)
      let sel := if bit then z1 else z0
      let rest := ltGtLoopC z0 z1 (base + 1) (k + 3) len (c / 2) (k + 4)
      ⟨Gt.xor base z1 ::
        Gt.xor acc sel ::
        Gt.and (if bit then base else k) (k + 1) ::
        Gt.xor (k + 2) sel :: rest.val,
       cN (len + 1) 1 + cN c 2 + cN rem 1 + cN base 1 + cN k 1 + cN k 2 + cN k 3 + cN c 2 + cN k 4 + rest.cost⟩

/-- Counted constructor for `ltGt`, computing `2 ^ len` via `pow2C len` and charging its cost
plus the comparison and output wire-index operations. -/
def ltGtC (z0 z1 base len c k : ℕ) : Cnt (List SLC.Gt) :=
  let loop := ltGtLoopC z0 z1 base k len c (k + 1)
  let pw := pow2C len
  let w4 := 4 * len
  ⟨Gt.const 0 :: (loop.val ++ [Gt.xor (k + w4) (if pw.val ≤ c then z1 else z0)]),
   cN k 1 + cN 4 len + cN k w4 + pw.cost + cN pw.val c + loop.cost⟩

theorem ltGtLoopC_val (z0 z1 base acc len c k : ℕ) :
    (ltGtLoopC z0 z1 base acc len c k).val = ltGtLoop z0 z1 base acc len c k := by
  induction len generalizing base acc c k with
  | zero => rfl
  | succ len ih => simp only [ltGtLoopC, ltGtLoop, ih, decide_eq_true_eq]

theorem ltGtC_val (z0 z1 base len c k : ℕ) :
    (ltGtC z0 z1 base len c k).val = ltGt z0 z1 base len c k := by
  simp only [ltGtC, ltGt, ltGtLoopC_val, pow2C_val]

theorem ltGtLoopC_cost_le (z0 z1 base acc len c k B : ℕ)
    (hB : 4 ≤ B) (hb : base + len ≤ B) (hc : c ≤ B) (hk : k + 4 * len ≤ B) :
    (ltGtLoopC z0 z1 base acc len c k).cost ≤ 9 * len * cN B B := by
  induction len generalizing base acc c k with
  | zero => simp [ltGtLoopC]
  | succ len ih =>
    simp only [ltGtLoopC]
    have h0 : cN (len + 1) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h1 : cN c 2 ≤ cN B B := cN_mono hc (by omega)
    have hrem : c % 2 < 2 := Nat.mod_lt c (by norm_num)
    have h1b : cN (c % 2) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h2 : cN base 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h3 : cN k 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h4 : cN k 2 ≤ cN B B := cN_mono (by omega) (by omega)
    have h5 : cN k 3 ≤ cN B B := cN_mono (by omega) (by omega)
    have h6 : cN k 4 ≤ cN B B := cN_mono (by omega) hB
    have hrest := ih (base + 1) (k + 3) (c / 2) (k + 4) (by omega)
      (le_trans (Nat.div_le_self c 2) hc) (by omega)
    have hr : 9 * (len + 1) * cN B B = 9 * cN B B + 9 * len * cN B B := by ring
    omega

theorem ltGtC_cost_le (z0 z1 base len c k B : ℕ)
    (hB : 4 ≤ B) (hb : base + len ≤ B) (hpow : 2 ^ len ≤ B) (hc : c ≤ B)
    (hk : k + 4 * len + 1 ≤ B) :
    (ltGtC z0 z1 base len c k).cost ≤ (11 * len + 4) * cN B B := by
  simp only [ltGtC, pow2C_val]
  have hlen : len ≤ B := le_trans (le_of_lt Nat.lt_two_pow_self) hpow
  have h1 : cN k 1 ≤ cN B B := cN_mono (by omega) (by omega)
  have h2 : cN 4 len ≤ cN B B := cN_mono hB hlen
  have h3 : cN k (4 * len) ≤ cN B B := cN_mono (by omega) (by omega)
  have hpw := pow2C_cost_le len B (by omega) hpow
  have h4 : cN (2 ^ len) c ≤ cN B B := cN_mono hpow hc
  have h5 := ltGtLoopC_cost_le z0 z1 base k len c (k + 1) B hB hb hc (by omega)
  have hr : (11 * len + 4) * cN B B = 4 * cN B B + 2 * len * cN B B + 9 * len * cN B B := by ring
  omega

/-- Counted constructor for `denseRowGates`, reading precomputed bit-lengths from `lay : HHLayout`
and sharing intermediate wire-index offsets so every arithmetic operation is charged 1-to-1. -/
def denseRowGatesC (lay : HHLayout) (posMask posLab posOff z0 z1 : ℕ)
    (x lo hi rIdx h m acc1 acc2 hit k : ℕ) : Cnt (List SLC.Gt) :=
  let q4 := 4 * lay.qN
  let k_q4 := k + q4
  let gLtLo := ltGtC z0 z1 posOff lay.qN lo k
  let wLtLo := k_q4 + 1
  let k1 := k_q4 + 2
  let gGeLo := [Gt.xor wLtLo z1]
  let wGeLo := k1
  let k2 := k1 + 1
  let k2_q4 := k2 + q4
  let gLtHi := ltGtC z0 z1 posOff lay.qN hi k2
  let wLtHi := k2_q4 + 1
  let k3 := k2_q4 + 2
  let gSel1 := [Gt.and wGeLo wLtHi]
  let wSel1 := k3
  let k4 := k3 + 1
  let k12 := 2 * lay.K1N
  let gPLab := parGtC z0 z1 posMask lay.K1N x k4
  let wPLab := k4 + k12
  let k5 := wPLab + 1
  let pm1 := posMask + lay.K1N
  let k22 := 2 * lay.K2N
  let gPR := parGtC z0 z1 pm1 lay.K2N rIdx k5
  let wPR := k5 + k22
  let k6 := wPR + 1
  let pm2 := pm1 + lay.K2N
  let kh2 := 2 * lay.KhN
  let gPH := parGtC z0 z1 pm2 lay.KhN h k6
  let wPH := k6 + kh2
  let k7 := wPH + 1
  let pm3 := pm2 + lay.KhN
  let bf2 := 2 * lay.bFE
  let gPM := parGtC z0 z1 pm3 lay.bFE m k7
  let wPM := k7 + bf2
  let k8 := wPM + 1
  let k8_1 := k8 + 1
  let k8_2 := k8 + 2
  let k8_3 := k8 + 3
  let gCombine :=
    [ Gt.xor wPR wPH,
      Gt.xor k8 wPM,
      Gt.xor wPLab k8_1,
      Gt.and wSel1 k8_2,
      Gt.xor acc1 k8_3 ]
  let wPRec := k8_1
  let k9 := k8 + 5
  let gEqL := eqGtC z0 z1 posLab lay.K1N x k9
  let wEqL := k9 + k12
  let k10 := wEqL + 1
  let gTail :=
    [ Gt.xor hit wEqL,
      Gt.and wEqL wPRec,
      Gt.xor acc2 (k10 + 1) ]
  let cIdx :=
    cN 4 lay.qN + cN k q4 + cN k_q4 1 + cN k_q4 2 + cN k1 1 +
    cN k2 q4 + cN k2_q4 1 + cN k2_q4 2 + cN k3 1 +
    cN 2 lay.K1N + cN k4 k12 + cN wPLab 1 +
    cN posMask lay.K1N + cN 2 lay.K2N + cN k5 k22 + cN wPR 1 +
    cN pm1 lay.K2N + cN 2 lay.KhN + cN k6 kh2 + cN wPH 1 +
    cN pm2 lay.KhN + cN 2 lay.bFE + cN k7 bf2 + cN wPM 1 +
    cN k8 1 + cN k8 2 + cN k8 3 + cN k8 5 + cN k9 k12 + cN wEqL 1 + cN k10 1
  ⟨gLtLo.val ++ gGeLo ++ gLtHi.val ++ gSel1 ++ gPLab.val ++ gPR.val ++ gPH.val ++ gPM.val ++
    gCombine ++ gEqL.val ++ gTail,
   gLtLo.cost + gLtHi.cost + gPLab.cost + gPR.cost + gPH.cost + gPM.cost + gEqL.cost + cIdx⟩

theorem denseRowGatesC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k : ℕ) :
    (denseRowGatesC lay posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k).val =
      denseRowGates (2 ^ n) (hhE n p) posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k := by
  simp only [denseRowGatesC, denseRowGates, ltGtC_val, parGtC_val, eqGtC_val,
    hlay.hqN, hlay.hK1N, hlay.hK2N, hlay.hKhN, hlay.hbFE]

theorem denseRowGatesC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k B : ℕ)
    (hB : 5 ≤ B)
    (hm : posMask + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ B)
    (hl : posLab + K₁ (2 ^ n) ≤ B) (ho : posOff + q (2 ^ n) (hhE n p) ≤ B)
    (hq : 2 ^ q (2 ^ n) (hhE n p) ≤ B) (hx : x ≤ B) (hlo : lo ≤ B) (hhi : hi ≤ B)
    (hr : rIdx ≤ B) (hh : h ≤ B) (hmx : m ≤ B)
    (hk : k + denseStepLen (2 ^ n) (hhE n p) ≤ B) :
    (denseRowGatesC lay posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k).cost ≤
      4 * denseStepLen (2 ^ n) (hhE n p) * cN B B := by
  unfold denseRowGatesC
  rw [hlay.hqN, hlay.hK1N, hlay.hK2N, hlay.hKhN, hlay.hbFE]
  set D := 2 ^ n
  set e := hhE n p
  have hstep : denseStepLen D e = 8 * q D e + 4 * K₁ D + 2 * K₂ D e + 2 * Kh D e + 2 * bF e + 19 := rfl
  have h1 := ltGtC_cost_le z0 z1 posOff (q D e) lo k B (by omega) ho hq hlo (by omega)
  have h2 := ltGtC_cost_le z0 z1 posOff (q D e) hi (k + 4 * q D e + 2 + 1) B (by omega) ho hq hhi (by omega)
  have h3 := parGtC_cost_le z0 z1 posMask (K₁ D) x (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1) B
    (by omega) (by omega) hx (by omega)
  have h4 := parGtC_cost_le z0 z1 (posMask + K₁ D) (K₂ D e) rIdx
    (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1) B (by omega) (by omega) hr (by omega)
  have h5 := parGtC_cost_le z0 z1 (posMask + K₁ D + K₂ D e) (Kh D e) h
    (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1) B (by omega) (by omega) hh (by omega)
  have h6 := parGtC_cost_le z0 z1 (posMask + K₁ D + K₂ D e + Kh D e) (bF e) m
    (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1) B
    (by omega) (by omega) hmx (by omega)
  have h7 := eqGtC_cost_le z0 z1 posLab (K₁ D) x
    (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 +
      2 * bF e + 1 + 5) B (by omega) hl hx (by omega)
  have hcIdx :
      cN 4 (q D e) + cN k (4 * q D e) + cN (k + 4 * q D e) 1 + cN (k + 4 * q D e) 2 +
      cN (k + 4 * q D e + 2) 1 +
      cN (k + 4 * q D e + 2 + 1) (4 * q D e) + cN (k + 4 * q D e + 2 + 1 + 4 * q D e) 1 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e) 2 + cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2) 1 +
      cN 2 (K₁ D) + cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1) (2 * K₁ D) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D) 1 +
      cN posMask (K₁ D) + cN 2 (K₂ D e) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1) (2 * K₂ D e) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e) 1 +
      cN (posMask + K₁ D) (K₂ D e) + cN 2 (Kh D e) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1) (2 * Kh D e) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e) 1 +
      cN (posMask + K₁ D + K₂ D e) (Kh D e) + cN 2 (bF e) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1) (2 * bF e) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e) 1 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1) 1 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1) 2 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1) 3 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1) 5 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1 + 5) (2 * K₁ D) +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1 + 5 + 2 * K₁ D) 1 +
      cN (k + 4 * q D e + 2 + 1 + 4 * q D e + 2 + 1 + 2 * K₁ D + 1 + 2 * K₂ D e + 1 + 2 * Kh D e + 1 + 2 * bF e + 1 + 5 + 2 * K₁ D + 1) 1 ≤
      31 * cN B B := by
    repeat refine sum_cN_step ?_ (by omega) (by omega)
    exact one_mul_cN (by omega) (by omega)
  have hsum :
      (11 * q D e + 4) * cN B B + (11 * q D e + 4) * cN B B + (7 * K₁ D + 1) * cN B B +
      (7 * K₂ D e + 1) * cN B B + (7 * Kh D e + 1) * cN B B + (7 * bF e + 1) * cN B B +
      (7 * K₁ D + 1) * cN B B + 31 * cN B B =
      (22 * q D e + 14 * K₁ D + 7 * K₂ D e + 7 * Kh D e + 7 * bF e + 44) * cN B B := by ring
  have hle : (22 * q D e + 14 * K₁ D + 7 * K₂ D e + 7 * Kh D e + 7 * bF e + 44) * cN B B ≤
      4 * denseStepLen D e * cN B B := by
    rw [hstep]
    exact Nat.mul_le_mul_right _ (by omega)
  dsimp only
  omega

/-- Counted constructor for `denseLoopGates`, reading precomputed row offsets from `lay : HHLayout`. -/
def denseLoopGatesC (lay : HHLayout) (posMask posLab posOff z0 z1 : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Cnt (List SLC.Gt)
  | [], _, _, _, _ => ⟨[], 0⟩
  | (x, lo, hi, rIdx, h, m) :: rs, acc1, acc2, hit, k =>
      let row := denseRowGatesC lay posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k
      let rest := denseLoopGatesC lay posMask posLab posOff z0 z1 rs
        (k + lay.newAcc1) (k + lay.newAcc2) (k + lay.newHit) (k + lay.denseStep)
      ⟨row.val ++ rest.val,
       row.cost + cN k lay.newAcc1 + cN k lay.newAcc2 + cN k lay.newHit +
         cN k lay.denseStep + rest.cost⟩

theorem denseLoopGatesC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (posMask posLab posOff z0 z1 : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc1 acc2 hit k : ℕ) :
    (denseLoopGatesC lay posMask posLab posOff z0 z1 rows acc1 acc2 hit k).val =
      denseLoopGates (2 ^ n) (hhE n p) posMask posLab posOff z0 z1 rows acc1 acc2 hit k := by
  induction rows generalizing acc1 acc2 hit k with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨x, lo, hi, rIdx, h, m⟩
    simp only [denseLoopGatesC, denseLoopGates, denseRowGatesC_val n p lay hlay,
      hlay.hnewAcc1, hlay.hnewAcc2, hlay.hnewHit, hlay.hdenseStep, ih]

theorem denseLoopGatesC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (posMask posLab posOff z0 z1 : ℕ)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (acc1 acc2 hit k B : ℕ)
    (hB : 5 ≤ B)
    (hm : posMask + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ B)
    (hl : posLab + K₁ (2 ^ n) ≤ B) (ho : posOff + q (2 ^ n) (hhE n p) ≤ B)
    (hq : 2 ^ q (2 ^ n) (hhE n p) ≤ B)
    (hrows : ∀ r ∈ rows, r.1 ≤ B ∧ r.2.1 ≤ B ∧ r.2.2.1 ≤ B ∧ r.2.2.2.1 ≤ B ∧ r.2.2.2.2.1 ≤ B ∧ r.2.2.2.2.2 ≤ B)
    (hk : k + rows.length * denseStepLen (2 ^ n) (hhE n p) ≤ B) :
    (denseLoopGatesC lay posMask posLab posOff z0 z1 rows acc1 acc2 hit k).cost ≤
      rows.length * (5 * denseStepLen (2 ^ n) (hhE n p)) * cN B B := by
  induction rows generalizing acc1 acc2 hit k with
  | nil => simp [denseLoopGatesC]
  | cons r rs ih =>
    rcases r with ⟨x, lo, hi, rIdx, h, m⟩
    simp only [denseLoopGatesC, List.length_cons] at hk ⊢
    rw [Nat.succ_mul] at hk
    rw [hlay.hnewAcc1, hlay.hnewAcc2, hlay.hnewHit, hlay.hdenseStep]
    have hr := hrows _ List.mem_cons_self
    have hstep_pos : newAcc1Off (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
        newAcc2Off (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
        newHitOff (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
        4 ≤ denseStepLen (2 ^ n) (hhE n p) := by
      unfold newAcc1Off newAcc2Off newHitOff pRecOff denseStepLen; omega
    have hrow := denseRowGatesC_cost_le n p lay hlay posMask posLab posOff z0 z1 x lo hi rIdx h m acc1 acc2 hit k B
      hB hm hl ho hq hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.1 hr.2.2.2.2.2 (by omega)
    have hrest := ih (k + newAcc1Off (2 ^ n) (hhE n p)) (k + newAcc2Off (2 ^ n) (hhE n p))
      (k + newHitOff (2 ^ n) (hhE n p)) (k + denseStepLen (2 ^ n) (hhE n p))
      (fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr')) (by omega)
    have c1 : cN k (newAcc1Off (2 ^ n) (hhE n p)) ≤ cN B B := cN_mono (by omega) (by omega)
    have c2 : cN k (newAcc2Off (2 ^ n) (hhE n p)) ≤ cN B B := cN_mono (by omega) (by omega)
    have c3 : cN k (newHitOff (2 ^ n) (hhE n p)) ≤ cN B B := cN_mono (by omega) (by omega)
    have c4 : cN k (denseStepLen (2 ^ n) (hhE n p)) ≤ cN B B := cN_mono (by omega) (by omega)
    have h45 : 4 * denseStepLen (2 ^ n) (hhE n p) * cN B B + 4 * cN B B ≤
        5 * denseStepLen (2 ^ n) (hhE n p) * cN B B := by
      have : 4 * denseStepLen (2 ^ n) (hhE n p) + 4 ≤ 5 * denseStepLen (2 ^ n) (hhE n p) := by omega
      have e1 : 4 * denseStepLen (2 ^ n) (hhE n p) * cN B B + 4 * cN B B =
          (4 * denseStepLen (2 ^ n) (hhE n p) + 4) * cN B B := by ring
      rw [e1]; exact Nat.mul_le_mul_right _ this
    have e2 : (rs.length + 1) * (5 * denseStepLen (2 ^ n) (hhE n p)) * cN B B =
        5 * denseStepLen (2 ^ n) (hhE n p) * cN B B + rs.length * (5 * denseStepLen (2 ^ n) (hhE n p)) * cN B B := by ring
    omega

/-- Counted constructor for `denseEpilogueGates`, reading precomputed row offsets from `lay : HHLayout`
and the carried row count `m`. -/
def denseEpilogueGatesC (lay : HHLayout) (nIn posTag : ℕ) (vd : Bool) (m : ℕ) : Cnt (List SLC.Gt) :=
  let z0 := nIn
  let z1 := nIn + 1
  let nIn2 := nIn + 2
  let nIn3 := nIn + 3
  let nIn4 := nIn + 4
  let nIn5 := nIn + 5
  let m0 : Bool := decide (m = 0)
  let ms := m * lay.denseStep
  let kEnd := nIn5 + ms
  let m1 := m - 1
  let m1s := m1 * lay.denseStep
  let base := nIn5 + m1s
  let wAcc1 := if m0 then nIn2 else base + lay.newAcc1
  let wAcc2 := if m0 then nIn3 else base + lay.newAcc2
  let wHit := if m0 then nIn4 else base + lay.newHit
  let wPRec0 := if m0 then z0 else nIn5 + lay.pRec
  let kE1 := kEnd + 1
  let kE2 := kEnd + 2
  let kE3 := kEnd + 3
  let kE4 := kEnd + 4
  let kE5 := kEnd + 5
  let kE6 := kEnd + 6
  let cEpi :=
    cN nIn 1 + cN nIn 2 + cN nIn 3 + cN nIn 4 + cN nIn 5 + cN m 1 +
    cN m lay.denseStep + cN nIn5 ms + cN m 1 + cN m1 lay.denseStep + cN nIn5 m1s +
    cN base lay.newAcc1 + cN base lay.newAcc2 + cN base lay.newHit + cN nIn5 lay.pRec +
    cN kEnd 1 + cN kEnd 2 + cN kEnd 3 + cN kEnd 4 + cN kEnd 5 + cN kEnd 6
  ⟨[ Gt.xor wHit z1,
     Gt.and kEnd wPRec0,
     Gt.xor wAcc2 kE1,
     Gt.and wAcc1 (if vd then z1 else z0),
     Gt.xor posTag z1,
     Gt.and kE4 kE3,
     Gt.and posTag kE2,
     Gt.xor kE5 kE6 ], cEpi⟩

theorem denseEpilogueGatesC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (nIn posTag : ℕ) (vd : Bool) (m : ℕ) :
    (denseEpilogueGatesC lay nIn posTag vd m).val =
      denseEpilogueGates (2 ^ n) (hhE n p) nIn posTag vd m := by
  simp only [denseEpilogueGatesC, denseEpilogueGates, finalAcc1, finalAcc2, finalHit,
    hlay.hdenseStep, hlay.hnewAcc1, hlay.hnewAcc2, hlay.hnewHit, hlay.hpRec, decide_eq_true_eq]

theorem denseEpilogueGatesC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (nIn posTag : ℕ) (vd : Bool) (m B : ℕ)
    (hB : 6 ≤ B) (hds : denseStepLen (2 ^ n) (hhE n p) ≤ B)
    (hk : nIn + 5 + m * denseStepLen (2 ^ n) (hhE n p) + 6 ≤ B) :
    (denseEpilogueGatesC lay nIn posTag vd m).cost ≤ 21 * cN B B := by
  unfold denseEpilogueGatesC
  rw [hlay.hdenseStep, hlay.hnewAcc1, hlay.hnewAcc2, hlay.hnewHit, hlay.hpRec]
  have hstep : newAcc1Off (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
      newAcc2Off (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
      newHitOff (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
      pRecOff (2 ^ n) (hhE n p) ≤ denseStepLen (2 ^ n) (hhE n p) ∧
      1 ≤ denseStepLen (2 ^ n) (hhE n p) := by
    unfold newAcc1Off newAcc2Off newHitOff pRecOff denseStepLen; omega
  have hm_le : m ≤ m * denseStepLen (2 ^ n) (hhE n p) := Nat.le_mul_of_pos_right m (by omega)
  have hm1_le : (m - 1) * denseStepLen (2 ^ n) (hhE n p) ≤ m * denseStepLen (2 ^ n) (hhE n p) :=
    Nat.mul_le_mul_right _ (Nat.sub_le m 1)
  dsimp only
  repeat refine sum_cN_step ?_ (by omega) (by omega)
  exact one_mul_cN (by omega) (by omega)

/-- Counted constructor for `denseCircCore`, using precomputed `lay : HHLayout` and the carried
row count `m` (never calling `rows.length`). -/
def denseCircCoreC (lay : HHLayout) (nIn posMask posTag posLab posOff : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m : ℕ) : Cnt (List SLC.Gt) :=
  let z0 := nIn
  let z1 := nIn + 1
  let loop := denseLoopGatesC lay posMask posLab posOff z0 z1 rows (nIn + 2) (nIn + 3) (nIn + 4) (nIn + 5)
  let epi := denseEpilogueGatesC lay nIn posTag vd m
  let cPro := cN nIn 1 + cN nIn 2 + cN nIn 3 + cN nIn 4 + cN nIn 5
  ⟨[Gt.const 0, Gt.const 1, Gt.const 0, Gt.const 0, Gt.const 0] ++ loop.val ++ epi.val,
   cPro + loop.cost + epi.cost⟩

theorem denseCircCoreC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (nIn posMask posTag posLab posOff : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m : ℕ) (hm : m = rows.length) :
    (denseCircCoreC lay nIn posMask posTag posLab posOff vd rows m).val =
      denseCircCore (2 ^ n) (hhE n p) nIn posMask posTag posLab posOff vd rows := by
  subst hm
  simp only [denseCircCoreC, denseCircCore, denseLoopGatesC_val n p lay hlay,
    denseEpilogueGatesC_val n p lay hlay]

theorem denseCircCoreC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (nIn posMask posTag posLab posOff : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m B : ℕ) (hm_eq : m = rows.length)
    (hB : 6 ≤ B) (hds : denseStepLen (2 ^ n) (hhE n p) ≤ B)
    (hm : posMask + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ B)
    (hl : posLab + K₁ (2 ^ n) ≤ B) (ho : posOff + q (2 ^ n) (hhE n p) ≤ B)
    (hq : 2 ^ q (2 ^ n) (hhE n p) ≤ B)
    (hrows : ∀ r ∈ rows, r.1 ≤ B ∧ r.2.1 ≤ B ∧ r.2.2.1 ≤ B ∧ r.2.2.2.1 ≤ B ∧ r.2.2.2.2.1 ≤ B ∧ r.2.2.2.2.2 ≤ B)
    (hk : nIn + (5 + rows.length * denseStepLen (2 ^ n) (hhE n p) + 8) ≤ B) :
    (denseCircCoreC lay nIn posMask posTag posLab posOff vd rows m).cost ≤
      5 * (5 + rows.length * denseStepLen (2 ^ n) (hhE n p) + 8) * cN B B := by
  subst hm_eq
  unfold denseCircCoreC
  have hloop := denseLoopGatesC_cost_le n p lay hlay posMask posLab posOff nIn (nIn + 1) rows
    (nIn + 2) (nIn + 3) (nIn + 4) (nIn + 5) B (by omega) hm hl ho hq hrows (by omega)
  have hepi := denseEpilogueGatesC_cost_le n p lay hlay nIn posTag vd rows.length B hB hds (by omega)
  have c1 : cN nIn 1 ≤ cN B B := cN_mono (by omega) (by omega)
  have c2 : cN nIn 2 ≤ cN B B := cN_mono (by omega) (by omega)
  have c3 : cN nIn 3 ≤ cN B B := cN_mono (by omega) (by omega)
  have c4 : cN nIn 4 ≤ cN B B := cN_mono (by omega) (by omega)
  have c5 : cN nIn 5 ≤ cN B B := cN_mono (by omega) (by omega)
  have hr : 5 * (5 + rows.length * denseStepLen (2 ^ n) (hhE n p) + 8) * cN B B =
      65 * cN B B + rows.length * (5 * denseStepLen (2 ^ n) (hhE n p)) * cN B B := by ring
  dsimp only
  omega

/-- Counted constructor for `hhDiagLoop`, reading precomputed offsets from `lay : HHLayout`. -/
def hhDiagLoopC (lay : HHLayout) (z0 z1 : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Cnt (List SLC.Gt)
  | [], _, _ => ⟨[], 0⟩
  | (x, kx) :: rs, acc, k =>
      let gEq := eqGtC z0 z1 lay.posTgt lay.K1N x k
      let k12 := 2 * lay.K1N
      let wEq := k + k12
      let k1 := wEq + 1
      let pm1 := lay.posMask + lay.K1N
      let gPar := parGtC z0 z1 pm1 lay.K2N kx k1
      let k22 := 2 * lay.K2N
      let wPar := k1 + k22
      let k2 := wPar + 1
      let gTail := [Gt.and wEq wPar, Gt.xor acc k2]
      let rest := hhDiagLoopC lay z0 z1 rs (k2 + 1) (k2 + 2)
      let cIdx :=
        cN 2 lay.K1N + cN k k12 + cN wEq 1 +
        cN lay.posMask lay.K1N + cN 2 lay.K2N +
        cN k1 k22 + cN wPar 1 + cN k2 1 + cN k2 2
      ⟨gEq.val ++ gPar.val ++ gTail ++ rest.val,
       gEq.cost + gPar.cost + cIdx + rest.cost⟩

theorem hhDiagLoopC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 : ℕ) (rows : List (ℕ × ℕ)) (acc k : ℕ) :
    (hhDiagLoopC lay z0 z1 rows acc k).val = hhDiagLoop n p z0 z1 rows acc k := by
  induction rows generalizing acc k with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨x, kx⟩
    simp only [hhDiagLoopC, hhDiagLoop, eqGtC_val, parGtC_val,
      hlay.hposTgt, hlay.hK1N, hlay.hposMask, hlay.hK2N, ih]

theorem hhDiagLoopC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 : ℕ) (rows : List (ℕ × ℕ)) (acc k B : ℕ)
    (hB : 2 ≤ B)
    (htgt : posTgtHH n p + K₁ (2 ^ n) ≤ B)
    (hmask : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) ≤ B)
    (hrows : ∀ r ∈ rows, r.1 ≤ B ∧ r.2 ≤ B)
    (hk : k + rows.length * hhDiagRowLen n p ≤ B) :
    (hhDiagLoopC lay z0 z1 rows acc k).cost ≤ rows.length * (4 * hhDiagRowLen n p) * cN B B := by
  induction rows generalizing acc k with
  | nil => simp [hhDiagLoopC]
  | cons r rs ih =>
    rcases r with ⟨x, kx⟩
    simp only [hhDiagLoopC, List.length_cons] at hk ⊢
    rw [Nat.succ_mul] at hk
    rw [hlay.hposTgt, hlay.hK1N, hlay.hposMask, hlay.hK2N]
    have hrl : hhDiagRowLen n p = (2 * K₁ (2 ^ n) + 1) + (2 * K₂ (2 ^ n) (hhE n p) + 1) + 2 := rfl
    have hr := hrows _ List.mem_cons_self
    have heq := eqGtC_cost_le z0 z1 (posTgtHH n p) (K₁ (2 ^ n)) x k B hB htgt hr.1 (by omega)
    have hpar := parGtC_cost_le z0 z1 (posMaskHH + K₁ (2 ^ n)) (K₂ (2 ^ n) (hhE n p)) kx
      (k + 2 * K₁ (2 ^ n) + 1) B hB hmask hr.2 (by omega)
    have hrest := ih (k + 2 * K₁ (2 ^ n) + 1 + 2 * K₂ (2 ^ n) (hhE n p) + 1 + 1)
      (k + 2 * K₁ (2 ^ n) + 1 + 2 * K₂ (2 ^ n) (hhE n p) + 1 + 2)
      (fun r' hr' => hrows r' (List.mem_cons_of_mem _ hr')) (by omega)
    have hcIdx :
        cN 2 (K₁ (2 ^ n)) + cN k (2 * K₁ (2 ^ n)) + cN (k + 2 * K₁ (2 ^ n)) 1 +
        cN posMaskHH (K₁ (2 ^ n)) + cN 2 (K₂ (2 ^ n) (hhE n p)) +
        cN (k + 2 * K₁ (2 ^ n) + 1) (2 * K₂ (2 ^ n) (hhE n p)) +
        cN (k + 2 * K₁ (2 ^ n) + 1 + 2 * K₂ (2 ^ n) (hhE n p)) 1 +
        cN (k + 2 * K₁ (2 ^ n) + 1 + 2 * K₂ (2 ^ n) (hhE n p) + 1) 1 +
        cN (k + 2 * K₁ (2 ^ n) + 1 + 2 * K₂ (2 ^ n) (hhE n p) + 1) 2 ≤ 9 * cN B B := by
      repeat refine sum_cN_step ?_ (by omega) (by omega)
      exact one_mul_cN hB (by omega)
    have hrow_le : (7 * K₁ (2 ^ n) + 1) * cN B B + (7 * K₂ (2 ^ n) (hhE n p) + 1) * cN B B + 9 * cN B B ≤
        4 * hhDiagRowLen n p * cN B B := by
      have e1 : (7 * K₁ (2 ^ n) + 1) * cN B B + (7 * K₂ (2 ^ n) (hhE n p) + 1) * cN B B + 9 * cN B B =
          (7 * K₁ (2 ^ n) + 7 * K₂ (2 ^ n) (hhE n p) + 11) * cN B B := by ring
      rw [e1, hrl]
      exact Nat.mul_le_mul_right _ (by omega)
    have e2 : (rs.length + 1) * (4 * hhDiagRowLen n p) * cN B B =
        4 * hhDiagRowLen n p * cN B B + rs.length * (4 * hhDiagRowLen n p) * cN B B := by ring
    omega

/-- Counted constructor for `hhDiagBranch`, reading precomputed layout offsets from `lay : HHLayout`
and building the row list in one fused counted traversal (`buildListC`) over `lay.N`. -/
def hhDiagBranchC (n p : ℕ) (lay : HHLayout) (hN : lay.N = 2 ^ n) (z0 z1 : ℕ)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (acc k : ℕ) : Cnt (List SLC.Gt) :=
  let gEq0 := eqGtC z0 z1 lay.posStep lay.n1 0 k
  let n2 := 2 * lay.n1
  let wEq0 := k + n2
  let k1 := wEq0 + 1
  let k1p1 := k1 + 1
  let gInit := [Gt.const 0]
  let rowsC := buildListC lay.N fun x => ⟨(x.val, (κ (Fin.cast hN x)).val), 0⟩
  let gLoop := hhDiagLoopC lay z0 z1 rowsC.val k1 k1p1
  let dProd := lay.N * lay.diagRow
  let kEnd := k1p1 + dProd
  let wDiag := kEnd - 1
  let cIdx :=
    cN 2 lay.n1 + cN k n2 + cN wEq0 1 + cN k1 1 +
    cN lay.N lay.diagRow + cN k1p1 dProd + cN kEnd 1 + rowsC.cost
  ⟨gEq0.val ++ gInit ++ gLoop.val ++ [Gt.and wEq0 wDiag, Gt.xor acc kEnd],
   gEq0.cost + gLoop.cost + cIdx⟩

theorem hhDiagBranchC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 : ℕ) (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (acc k : ℕ) :
    (hhDiagBranchC n p lay hlay.hN z0 z1 κ acc k).val = hhDiagBranch n p z0 z1 κ acc k := by
  have hrows :
      ((List.finRange lay.N).map fun x => (x.val, (κ (Fin.cast hlay.hN x)).val)) =
      (List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val) :=
    map_finRange_cast hlay.hN fun x => (x.val, (κ x).val)
  simp only [hhDiagBranchC, hhDiagBranch, buildListC_val, hrows,
    eqGtC_val, hhDiagLoopC_val n p lay hlay, hlay.hposStep, hlay.hn1, hlay.hN, hlay.hdiagRow]

theorem hhDiagBranchC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 : ℕ) (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) (acc k B : ℕ)
    (hB : 2 ≤ B)
    (hstep : posStepHH n p + (n + 1) ≤ B)
    (htgt : posTgtHH n p + K₁ (2 ^ n) ≤ B)
    (hmask : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) ≤ B)
    (hN : 2 ^ n ≤ B) (hBn : Bn (hhE n p) ≤ B)
    (hk : k + hhDiagLen n p ≤ B) :
    (hhDiagBranchC n p lay hlay.hN z0 z1 κ acc k).cost ≤ 5 * hhDiagLen n p * cN B B := by
  have hrows_eq :
      ((List.finRange lay.N).map fun x => (x.val, (κ (Fin.cast hlay.hN x)).val)) =
      (List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val) :=
    map_finRange_cast hlay.hN fun x => (x.val, (κ x).val)
  have hcost_eq :
      (∑ x : Fin lay.N, (0 + cN (x.val + 1) 1)) = ∑ x : Fin (2 ^ n), cN (x.val + 1) 1 := by
    have h1 := sum_fin_cast hlay.hN fun x => cN (x.val + 1) 1
    simpa only [zero_add, Fin.val_cast] using h1
  unfold hhDiagBranchC
  dsimp only
  rw [buildListC_val, buildListC_cost]
  change (eqGtC z0 z1 lay.posStep lay.n1 0 k).cost +
      (hhDiagLoopC lay z0 z1 ((List.finRange lay.N).map fun x => (x.val, (κ (Fin.cast hlay.hN x)).val))
        (k + 2 * lay.n1 + 1) (k + 2 * lay.n1 + 1 + 1)).cost +
      (cN 2 lay.n1 + cN k (2 * lay.n1) + cN (k + 2 * lay.n1) 1 + cN (k + 2 * lay.n1 + 1) 1 +
       cN lay.N lay.diagRow + cN (k + 2 * lay.n1 + 1 + 1) (lay.N * lay.diagRow) +
       cN (k + 2 * lay.n1 + 1 + 1 + lay.N * lay.diagRow) 1 +
       (∑ x : Fin lay.N, (0 + cN (x.val + 1) 1))) ≤ 5 * hhDiagLen n p * cN B B
  rw [hrows_eq, hcost_eq, hlay.hposStep, hlay.hn1, hlay.hN, hlay.hdiagRow]
  have hdl : hhDiagLen n p = (2 * (n + 1) + 1) + 1 + 2 ^ n * hhDiagRowLen n p + 2 := rfl
  have hNpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hrl_pos : 1 ≤ hhDiagRowLen n p := by unfold hhDiagRowLen; omega
  have hrl_le : hhDiagRowLen n p ≤ 2 ^ n * hhDiagRowLen n p := Nat.le_mul_of_pos_left _ hNpos
  have heq := eqGtC_cost_le z0 z1 (posStepHH n p) (n + 1) 0 k B hB hstep (by omega) (by omega)
  have hrows : ∀ r ∈ ((List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val)), r.1 ≤ B ∧ r.2 ≤ B := by
    intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
    exact ⟨le_trans (le_of_lt x.2) hN, le_trans (le_of_lt (κ x).2) hBn⟩
  have hlen_rows : ((List.finRange (2 ^ n)).map fun x => (x.val, (κ x).val)).length = 2 ^ n := by
    simp
  have hloop := hhDiagLoopC_cost_le n p lay hlay z0 z1 _ (k + 2 * (n + 1) + 1) (k + 2 * (n + 1) + 1 + 1) B
    hB htgt hmask hrows (by rw [hlen_rows]; omega)
  rw [hlen_rows] at hloop
  have hcIdx7 :
      cN 2 (n + 1) + cN k (2 * (n + 1)) + cN (k + 2 * (n + 1)) 1 +
      cN (k + 2 * (n + 1) + 1) 1 + cN (2 ^ n) (hhDiagRowLen n p) +
      cN (k + 2 * (n + 1) + 1 + 1) (2 ^ n * hhDiagRowLen n p) +
      cN (k + 2 * (n + 1) + 1 + 1 + 2 ^ n * hhDiagRowLen n p) 1 ≤ 7 * cN B B := by
    repeat refine sum_cN_step ?_ (by omega) (by omega)
    exact one_mul_cN hB (by omega)
  have hcSum : (∑ x : Fin (2 ^ n), cN (x.val + 1) 1) ≤ 2 ^ n * cN B B := by
    calc ∑ x : Fin (2 ^ n), cN (x.val + 1) 1
        ≤ ∑ _x : Fin (2 ^ n), cN B B := Finset.sum_le_sum fun x _ => cN_mono (le_trans x.2 hN) (by omega)
      _ = 2 ^ n * cN B B := by simp
  have hN_le_dr : 2 ^ n ≤ 2 ^ n * hhDiagRowLen n p := Nat.le_mul_of_pos_right _ hrl_pos
  have htot :
      (7 * (n + 1) + 1) * cN B B + 2 ^ n * (4 * hhDiagRowLen n p) * cN B B + (7 * cN B B + 2 ^ n * cN B B) ≤
      5 * hhDiagLen n p * cN B B := by
    have e1 :
        (7 * (n + 1) + 1) * cN B B + 2 ^ n * (4 * hhDiagRowLen n p) * cN B B + (7 * cN B B + 2 ^ n * cN B B) =
        (7 * (n + 1) + 8 + 4 * (2 ^ n * hhDiagRowLen n p) + 2 ^ n) * cN B B := by ring
    rw [e1, hdl]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Counted constructor for `hhReflBranch`, reading all layout offsets from `lay : HHLayout` and
the carried row count `m`. -/
def hhReflBranchC (lay : HHLayout) (z0 z1 σ : ℕ) (vd : Bool)
    (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m acc k : ℕ) : Cnt (List SLC.Gt) :=
  let gEq := eqGtC z0 z1 lay.posStep lay.n1 σ k
  let n2 := 2 * lay.n1
  let wEq := k + n2
  let k1 := wEq + 1
  let gDense := denseCircCoreC lay k1 lay.posMask lay.posTag lay.posLab lay.posOff vd rows m
  let k2 := k1 + lay.denseCirc
  let wDense := k2 - 1
  let cIdx :=
    cN 2 lay.n1 + cN k n2 + cN wEq 1 + cN k1 lay.denseCirc + cN k2 1
  ⟨gEq.val ++ gDense.val ++ [Gt.and wEq wDense, Gt.xor acc k2],
   gEq.cost + gDense.cost + cIdx⟩

theorem hhReflBranchC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 σ : ℕ) (vd : Bool) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m acc k : ℕ)
    (hm : m = rows.length) :
    (hhReflBranchC lay z0 z1 σ vd rows m acc k).val = hhReflBranch n p z0 z1 σ vd rows acc k := by
  simp only [hhReflBranchC, hhReflBranch, eqGtC_val,
    hlay.hposStep, hlay.hn1, hlay.hposMask, hlay.hposTag, hlay.hposLab, hlay.hposOff, hlay.hdenseCirc,
    denseCircCoreC_val n p lay hlay _ _ _ _ _ _ _ _ hm]

theorem hhReflBranchC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 σ : ℕ) (vd : Bool) (rows : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (m acc k B : ℕ)
    (hm_eq : m = rows.length)
    (hB : 6 ≤ B) (hlen : rows.length = 2 ^ n) (hds : denseStepLen (2 ^ n) (hhE n p) ≤ B)
    (hstep : posStepHH n p + (n + 1) ≤ B)
    (hm : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ B)
    (hl : posLabHH n p + K₁ (2 ^ n) ≤ B) (ho : posOffHH n p + q (2 ^ n) (hhE n p) ≤ B)
    (hq : 2 ^ q (2 ^ n) (hhE n p) ≤ B) (hσ : σ ≤ B)
    (hrows : ∀ r ∈ rows, r.1 ≤ B ∧ r.2.1 ≤ B ∧ r.2.2.1 ≤ B ∧ r.2.2.2.1 ≤ B ∧ r.2.2.2.2.1 ≤ B ∧ r.2.2.2.2.2 ≤ B)
    (hk : k + hhReflBranchLen n p ≤ B) :
    (hhReflBranchC lay z0 z1 σ vd rows m acc k).cost ≤ 5 * hhReflBranchLen n p * cN B B := by
  unfold hhReflBranchC
  rw [hlay.hposStep, hlay.hn1, hlay.hposMask, hlay.hposTag, hlay.hposLab, hlay.hposOff, hlay.hdenseCirc]
  have hrb : hhReflBranchLen n p = (2 * (n + 1) + 1) + denseCircLen (2 ^ n) (hhE n p) + 2 := rfl
  have hdcl : denseCircLen (2 ^ n) (hhE n p) = 5 + 2 ^ n * denseStepLen (2 ^ n) (hhE n p) + 8 := rfl
  have heq := eqGtC_cost_le z0 z1 (posStepHH n p) (n + 1) σ k B (by omega) hstep hσ (by omega)
  have hd := denseCircCoreC_cost_le n p lay hlay (k + 2 * (n + 1) + 1)
    posMaskHH (posTagHH n p) (posLabHH n p) (posOffHH n p) vd rows m B hm_eq
    hB hds hm hl ho hq hrows (by rw [hlen, ← hdcl]; omega)
  rw [hlen, ← hdcl] at hd
  dsimp only
  have hcIdx :
      cN 2 (n + 1) + cN k (2 * (n + 1)) + cN (k + 2 * (n + 1)) 1 +
      cN (k + 2 * (n + 1) + 1) (denseCircLen (2 ^ n) (hhE n p)) +
      cN (k + 2 * (n + 1) + 1 + denseCircLen (2 ^ n) (hhE n p)) 1 ≤ 5 * cN B B := by
    refine sum_cN_step ?_ (by omega) (by omega)
    refine sum_cN_step ?_ (by omega) (by omega)
    refine sum_cN_step ?_ (by omega) (by omega)
    refine sum_cN_step ?_ (by omega) (by omega)
    exact one_mul_cN (by omega) (by omega)
  have htot : (7 * (n + 1) + 1) * cN B B + 5 * denseCircLen (2 ^ n) (hhE n p) * cN B B + 5 * cN B B ≤
      5 * hhReflBranchLen n p * cN B B := by
    have e1 : (7 * (n + 1) + 1) * cN B B + 5 * denseCircLen (2 ^ n) (hhE n p) * cN B B + 5 * cN B B =
        (7 * (n + 1) + 6 + 5 * denseCircLen (2 ^ n) (hhE n p)) * cN B B := by ring
    rw [e1, hrb]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- Counted constructor for `hhReflLoop`, using precomputed `lay.reflBranch` and carried row counts. -/
def hhReflLoopC (lay : HHLayout) (z0 z1 : ℕ) :
    List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) → ℕ → ℕ → Cnt (List SLC.Gt)
  | [], _, _ => ⟨[], 0⟩
  | (σ, vd, rows, m) :: rs, acc, k =>
      let kNext := k + lay.reflBranch
      let br := hhReflBranchC lay z0 z1 σ vd rows m acc k
      let rest := hhReflLoopC lay z0 z1 rs (kNext - 1) kNext
      ⟨br.val ++ rest.val, br.cost + cN k lay.reflBranch + cN kNext 1 + rest.cost⟩

theorem hhReflLoopC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 : ℕ) (rs : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)) (acc k : ℕ)
    (hcnt : ∀ r ∈ rs, r.2.2.2 = r.2.2.1.length) :
    (hhReflLoopC lay z0 z1 rs acc k).val =
      hhReflLoop n p z0 z1 (rs.map fun r => (r.1, r.2.1, r.2.2.1)) acc k := by
  induction rs generalizing acc k with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨σ, vd, rows, m⟩
    have hm : m = rows.length := hcnt _ List.mem_cons_self
    simp only [List.map_cons, hhReflLoopC, hhReflLoop,
      hhReflBranchC_val n p lay hlay _ _ _ _ _ _ _ _ hm, hlay.hreflBranch]
    rw [ih _ _ (fun r' hr' => hcnt r' (List.mem_cons_of_mem _ hr'))]

theorem hhReflLoopC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (z0 z1 : ℕ) (rs : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ)) (acc k B : ℕ)
    (hB : 6 ≤ B) (hds : denseStepLen (2 ^ n) (hhE n p) ≤ B)
    (hstep : posStepHH n p + (n + 1) ≤ B)
    (hm : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ B)
    (hl : posLabHH n p + K₁ (2 ^ n) ≤ B) (ho : posOffHH n p + q (2 ^ n) (hhE n p) ≤ B)
    (hq : 2 ^ q (2 ^ n) (hhE n p) ≤ B)
    (hrs : ∀ r ∈ rs, r.1 ≤ B ∧ r.2.2.2 = r.2.2.1.length ∧ r.2.2.1.length = 2 ^ n ∧
      ∀ row ∈ r.2.2.1, row.1 ≤ B ∧ row.2.1 ≤ B ∧ row.2.2.1 ≤ B ∧ row.2.2.2.1 ≤ B ∧ row.2.2.2.2.1 ≤ B ∧ row.2.2.2.2.2 ≤ B)
    (hk : k + rs.length * hhReflBranchLen n p ≤ B) :
    (hhReflLoopC lay z0 z1 rs acc k).cost ≤ rs.length * (6 * hhReflBranchLen n p) * cN B B := by
  induction rs generalizing acc k with
  | nil => simp [hhReflLoopC]
  | cons r rs ih =>
    rcases r with ⟨σ, vd, rows, m⟩
    simp only [hhReflLoopC, List.length_cons] at hk ⊢
    rw [Nat.succ_mul] at hk
    rw [hlay.hreflBranch]
    have hrb2 : 2 ≤ hhReflBranchLen n p := by unfold hhReflBranchLen; omega
    obtain ⟨hσ, hm_eq, hlen, hrows⟩ := hrs _ List.mem_cons_self
    have hbr := hhReflBranchC_cost_le n p lay hlay z0 z1 σ vd rows m acc k B hm_eq hB hlen hds hstep hm hl ho hq hσ hrows (by omega)
    have hrest := ih (k + hhReflBranchLen n p - 1) (k + hhReflBranchLen n p)
      (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')) (by omega)
    have c1 : cN k (hhReflBranchLen n p) ≤ cN B B := cN_mono (by omega) (by omega)
    have c2 : cN (k + hhReflBranchLen n p) 1 ≤ cN B B := cN_mono (by omega) (by omega)
    have h56 : 5 * hhReflBranchLen n p * cN B B + 2 * cN B B ≤ 6 * hhReflBranchLen n p * cN B B := by
      have e1 : 5 * hhReflBranchLen n p * cN B B + 2 * cN B B = (5 * hhReflBranchLen n p + 2) * cN B B := by ring
      rw [e1]; exact Nat.mul_le_mul_right _ (by omega)
    have e2 : (rs.length + 1) * (6 * hhReflBranchLen n p) * cN B B =
        6 * hhReflBranchLen n p * cN B B + rs.length * (6 * hhReflBranchLen n p) * cN B B := by ring
    omega

/-- **Counted flat-circuit gate assembler** taking precomputed layout `lay : HHLayout` and
pre-scanned reflection records `refls` (each carrying its own validity bit, row records, and
row count), charging `Exec.cN` for every loop counter, power, parity test, and wire-index step. -/
def hhBoolCircFromRowsC (n p : ℕ) (lay : HHLayout) (hN : lay.N = 2 ^ n)
    (refls : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) : Cnt (List SLC.Gt) :=
  let z0 := lay.nRaw
  let z1 := lay.nRaw + 1
  let z2 := lay.nRaw + 2
  let kDiag := lay.nRaw + 3
  let kRefl := kDiag + lay.diagLen
  let accRefl := kRefl - 1
  let gDiag := hhDiagBranchC n p lay hN z0 z1 κ z2 kDiag
  let gRefl := hhReflLoopC lay z0 z1 refls accRefl kRefl
  let cTop :=
    cN lay.nRaw 1 + cN lay.nRaw 2 + cN lay.nRaw 3 +
    cN kDiag lay.diagLen + cN kRefl 1
  ⟨[Gt.const 0, Gt.const 1, Gt.const 0] ++ gDiag.val ++ gRefl.val,
   cTop + gDiag.cost + gRefl.cost⟩

theorem hhBoolCircFromRowsC_val (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    (refls : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
    (hrefls : refls = (List.finRange (2 ^ n)).map fun j =>
      (j.val + 1, valid (2 ^ n) (hhE n p) (y j.succ), denseRows (2 ^ n) (hhE n p) (y j.succ), 2 ^ n)) :
    (hhBoolCircFromRowsC n p lay hlay.hN refls κ).val = hhBoolCircOf n p y κ := by
  have hcnt : ∀ r ∈ refls, r.2.2.2 = r.2.2.1.length := by
    intro r hr; rw [hrefls] at hr
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hr
    exact (denseRows_length (2 ^ n) (hhE n p) (y j.succ)).symm
  simp only [hhBoolCircFromRowsC, hhBoolCircOf, hhDiagBranchC_val n p lay hlay,
    hhReflLoopC_val n p lay hlay _ _ _ _ _ hcnt, hlay.hnRaw, hlay.hdiagLen]
  rw [hrefls, List.map_map]
  rfl

private theorem denseRow_fields_le_B (n p B : ℕ)
    (h2K2 : 2 ^ K₂ (2 ^ n) (hhE n p) ≤ B)
    (z : Fin (2 ^ n) → QC) :
    ∀ row ∈ denseRows (2 ^ n) (hhE n p) z,
      row.1 ≤ B ∧ row.2.1 ≤ B ∧ row.2.2.1 ≤ B ∧ row.2.2.2.1 ≤ B ∧ row.2.2.2.2.1 ≤ B ∧ row.2.2.2.2.2 ≤ B := by
  let N := 2 ^ n
  let e := hhE n p
  have hclogN : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hq_le_K2 : q N e ≤ K₂ N e := by dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; omega
  have hbF_le_K2 : bF e ≤ K₂ N e := by dsimp only [N, e]; unfold K₂ q bP bF hhE; rw [hclogN]; omega
  have hn_le_q : n ≤ q N e := by dsimp only [N, e]; unfold q hhE; rw [hclogN]; omega
  have hqB : 2 ^ q N e ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) hq_le_K2) h2K2
  have hNB : N ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) hn_le_q) hqB
  have hbFB : 2 ^ bF e ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) hbF_le_K2) h2K2
  intro row hrow
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨hlo, hhi⟩ := recs_lo_hi_le N e z x
  have hdx : (recs N e z).len x ≤ Qn N e := by unfold Qn; omega
  have hkx : (recs N e z).ph x < Bn e := by
    change angleIdx (prec e) (bP e) (z x) < 2 ^ bP e; unfold angleIdx; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hrec_lt : recIdxOf N e (lo N e z x) ((recs N e z).len x) ((recs N e z).ph x) < 2 ^ K₂ N e := by
    have hfits := rec_fits N e
    unfold recIdxOf
    have hmul : (Qn N e + 1) * lo N e z x ≤ (Qn N e + 1) * Qn N e := Nat.mul_le_mul_left _ hlo
    have hsq : (Qn N e + 1) * (Qn N e + 1) = (Qn N e + 1) * Qn N e + (Qn N e + 1) := Nat.mul_succ _ _
    have h1 : (recs N e z).ph x + Bn e * ((recs N e z).len x + (Qn N e + 1) * lo N e z x) <
        ((recs N e z).len x + (Qn N e + 1) * lo N e z x + 1) * Bn e := by
      set t0 := (recs N e z).len x + (Qn N e + 1) * lo N e z x
      rw [Nat.add_mul, one_mul, Nat.mul_comm (Bn e)]; omega
    have h2 : ((recs N e z).len x + (Qn N e + 1) * lo N e z x + 1) * Bn e ≤
        (Qn N e + 1) * (Qn N e + 1) * Bn e := Nat.mul_le_mul_right _ (by omega)
    exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) hfits
  have hfh : flagH ((recs N e z).len x) ≤ B := by
    have hpos : 0 < 2 ^ q N e := Nat.two_pow_pos _
    have : flagH ((recs N e z).len x) ≤ q N e := by
      unfold flagH
      exact Nat.size_le.2 (by unfold Qn at hdx; omega)
    exact le_trans this (le_trans (le_of_lt Nat.lt_two_pow_self) hqB)
  have hfr : flagRes (bF e) ((recs N e z).len x) ≤ B :=
    le_trans (le_of_lt (flagRes_lt (bF e) _)) hbFB
  exact ⟨le_trans (le_of_lt x.2) hNB, le_trans hlo hqB, le_trans hhi hqB,
    le_trans (le_of_lt hrec_lt) h2K2, hfh, hfr⟩

private theorem cN_B_hh_le (n p : ℕ) :
    let B := max (2 ^ K₂ (2 ^ n) (hhE n p)) (2 * (nRawHH n p + hhCircLen n p + 1))
    cN B B ≤ 46000 * (n + p + 1) ^ 2 := by
  let M := n + p + 1
  let e := hhE n p
  let N := 2 ^ n
  let B := max (2 ^ K₂ N e) (2 * (nRawHH n p + hhCircLen n p + 1))
  have hM1 : 1 ≤ M := by omega
  have hclogN : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hK2_eq : K₂ N e = 7 * n + 5 * p + 52 := by
    dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; ring
  have hK2_lt : 2 ^ K₂ N e < 2 ^ (53 * M) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hW_lt : 2 * (nRawHH n p + hhCircLen n p + 1) < 2 ^ (53 * M) := by
    have hw1 : nRawHH n p + hhCircLen n p + 1 ≤ 2 ^ (hhWidth n p) := by
      have hcl := Nat.le_pow_clog (b := 2) (by norm_num) (nRawHH n p + hhCircLen n p + 1)
      have hle : Nat.clog 2 (nRawHH n p + hhCircLen n p + 1) ≤ hhWidth n p := by
        unfold hhWidth RandomSubcubic.EvaluateBit.width; omega
      exact le_trans hcl (Nat.pow_le_pow_right (by norm_num) hle)
    have hw2 : 2 * (nRawHH n p + hhCircLen n p + 1) ≤ 2 ^ (hhWidth n p + 1) := by
      rw [pow_succ']; exact Nat.mul_le_mul_left 2 hw1
    have hwle := hhWidth_le n p
    have hpow : 2 ^ (hhWidth n p + 1) < 2 ^ (53 * M) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact lt_of_le_of_lt hw2 hpow
  have hB_lt : B < 2 ^ (53 * M) := max_lt hK2_lt hW_lt
  have hB_sz : B.size ≤ 53 * M := Nat.size_le.2 hB_lt
  unfold cN
  have h1 : B.size + B.size + 1 ≤ 107 * M := by omega
  calc 4 * (B.size + B.size + 1) ^ 2
      ≤ 4 * (107 * M) ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left h1 2)
    _ = 45796 * M ^ 2 := by ring
    _ ≤ 46000 * M ^ 2 := Nat.mul_le_mul_right _ (by norm_num)

theorem hhBoolCircFromRowsC_cost_le (n p : ℕ) (lay : HHLayout) (hlay : HHLayoutSpec n p lay)
    (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p)))
    (refls : List (ℕ × Bool × List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ))
    (hrefls : refls = (List.finRange (2 ^ n)).map fun j =>
      (j.val + 1, valid (2 ^ n) (hhE n p) (y j.succ), denseRows (2 ^ n) (hhE n p) (y j.succ), 2 ^ n)) :
    (hhBoolCircFromRowsC n p lay hlay.hN refls κ).cost ≤ 2 ^ 33 * (2 ^ n) ^ 2 * (n + p + 1) ^ 3 := by
  let e := hhE n p
  let M := n + p + 1
  let N := 2 ^ n
  let B := max (2 ^ K₂ N e) (2 * (nRawHH n p + hhCircLen n p + 1))
  have hM1 : 1 ≤ M := by omega
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hclogN : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hK2_eq : K₂ N e = 7 * n + 5 * p + 52 := by
    dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; ring
  have hq_le_K2 : q N e ≤ K₂ N e := by dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; omega
  have hbP_le_K2 : bP e ≤ K₂ N e := by dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; omega
  have hn_le_q : n ≤ q N e := by dsimp only [N, e]; unfold q hhE; rw [hclogN]; omega
  have h2K2_le_B : 2 ^ K₂ N e ≤ B := le_max_left _ _
  have hRawLen_le_B : nRawHH n p + hhCircLen n p ≤ B := by
    have : 2 * (nRawHH n p + hhCircLen n p + 1) ≤ B := le_max_right _ _
    omega
  have hB6 : 6 ≤ B := le_trans (by norm_num : 6 ≤ 2 ^ 52)
    (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega : 52 ≤ K₂ N e)) h2K2_le_B)
  have hqB : 2 ^ q N e ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) hq_le_K2) h2K2_le_B
  have hNB : N ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) hn_le_q) hqB
  have hBnB : Bn e ≤ B := le_trans (Nat.pow_le_pow_right (by norm_num) hbP_le_K2) h2K2_le_B
  have hstepB : posStepHH n p + (n + 1) ≤ B := by
    have : posStepHH n p + (n + 1) ≤ nRawHH n p := by unfold posStepHH nRawHH; omega
    omega
  have htgtB : posTgtHH n p + K₁ (2 ^ n) ≤ B := by
    have : posTgtHH n p + K₁ (2 ^ n) ≤ nRawHH n p := by unfold posTgtHH nRawHH; omega
    omega
  have hmaskB : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ B := by
    have : posMaskHH + K₁ (2 ^ n) + K₂ (2 ^ n) (hhE n p) + Kh (2 ^ n) (hhE n p) + bF (hhE n p) ≤ nRawHH n p := by
      unfold posMaskHH nRawHH KD Kx; omega
    omega
  have hlabB : posLabHH n p + K₁ (2 ^ n) ≤ B := by
    have : posLabHH n p + K₁ (2 ^ n) ≤ nRawHH n p := by unfold posLabHH nRawHH; omega
    omega
  have hoffB : posOffHH n p + q (2 ^ n) (hhE n p) ≤ B := by
    have : posOffHH n p + q (2 ^ n) (hhE n p) ≤ nRawHH n p := by unfold posOffHH nRawHH; omega
    omega
  have hcl_def : hhCircLen n p = 3 + hhDiagLen n p + N * hhReflBranchLen n p := rfl
  have hdsB : denseStepLen (2 ^ n) (hhE n p) ≤ B := by
    have h1 : denseStepLen (2 ^ n) (hhE n p) ≤ 2 ^ n * denseStepLen (2 ^ n) (hhE n p) :=
      Nat.le_mul_of_pos_left _ hN1
    have h2 : 2 ^ n * denseStepLen (2 ^ n) (hhE n p) ≤ denseCircLen (2 ^ n) (hhE n p) := by
      unfold denseCircLen; omega
    have h3 : denseCircLen (2 ^ n) (hhE n p) ≤ hhReflBranchLen n p := by unfold hhReflBranchLen; omega
    have h4 : hhReflBranchLen n p ≤ N * hhReflBranchLen n p := Nat.le_mul_of_pos_left _ hN1
    omega
  unfold hhBoolCircFromRowsC
  rw [hlay.hnRaw, hlay.hdiagLen]
  dsimp only
  have hdiag := hhDiagBranchC_cost_le n p lay hlay (nRawHH n p) (nRawHH n p + 1) κ
    (nRawHH n p + 2) (nRawHH n p + 3) B (by omega) hstepB htgtB (by omega) hNB hBnB (by omega)
  have hrefls_len : refls.length = N := by rw [hrefls]; simp [N]
  have hrefl := hhReflLoopC_cost_le n p lay hlay (nRawHH n p) (nRawHH n p + 1) refls
    (nRawHH n p + 3 + hhDiagLen n p - 1) (nRawHH n p + 3 + hhDiagLen n p) B
    hB6 hdsB hstepB hmaskB hlabB hoffB hqB
    (fun r hr => by
      rw [hrefls] at hr
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hr
      exact ⟨le_trans j.2 hNB, (denseRows_length ..).symm, denseRows_length ..,
        denseRow_fields_le_B n p B h2K2_le_B (y j.succ)⟩)
    (by rw [hrefls_len]; omega)
  rw [hrefls_len] at hrefl
  have hcTop5 :
      cN (nRawHH n p) 1 + cN (nRawHH n p) 2 + cN (nRawHH n p) 3 +
      cN (nRawHH n p + 3) (hhDiagLen n p) + cN (nRawHH n p + 3 + hhDiagLen n p) 1 ≤ 5 * cN B B := by
    refine sum_cN_step ?_ (by omega) (by omega)
    refine sum_cN_step ?_ (by omega) (by omega)
    refine sum_cN_step ?_ (by omega) (by omega)
    refine sum_cN_step ?_ (by omega) (by omega)
    exact one_mul_cN (by omega) (by omega)
  have h7 : 5 * cN B B + 5 * hhDiagLen n p * cN B B +
      N * (6 * hhReflBranchLen n p) * cN B B ≤ 7 * hhCircLen n p * cN B B := by
    have e1 : 5 * cN B B + 5 * hhDiagLen n p * cN B B + N * (6 * hhReflBranchLen n p) * cN B B =
        (5 + 5 * hhDiagLen n p + 6 * (N * hhReflBranchLen n p)) * cN B B := by ring
    rw [e1, hcl_def]
    exact Nat.mul_le_mul_right _ (by omega)
  have hcN_le : cN B B ≤ 46000 * M ^ 2 := cN_B_hh_le n p
  change _ ≤ 2 ^ 33 * N ^ 2 * M ^ 3
  calc _
      ≤ 7 * hhCircLen n p * cN B B :=
        le_trans (Nat.add_le_add (Nat.add_le_add hcTop5 hdiag) hrefl) h7
    _ ≤ (7 * (20000 * N ^ 2 * M)) * (46000 * M ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 7 (hhCircLen_le n p)) hcN_le
    _ = 140000 * 46000 * N ^ 2 * M ^ 3 := by ring
    _ ≤ 2 ^ 33 * N ^ 2 * M ^ 3 := by
        have : 140000 * 46000 ≤ 2 ^ 33 := by norm_num
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)

/-- **Counted flat straight-line Boolean circuit constructor** for `hhBoolCircOf n p y κ`:
computes layout/width once via `hhLayoutC` and flag powers once via `flagPowsC`, scans all
`lay.val.N` reflections in one fused counted traversal (`buildListC` + `denseScanC`),
and feeds those scanned records directly into `hhBoolCircFromRowsC`. -/
def hhBoolCircOfC (n p : ℕ) (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) : Cnt (List SLC.Gt) :=
  let lay := hhLayoutC n p
  let hlay := hhLayoutC_spec n p
  let fp := flagPowsC lay.val.bFE
  letI : NeZero lay.val.N := ⟨by rw [hlay.hN]; exact (Nat.two_pow_pos n).ne'⟩
  let reflsC := buildListC lay.val.N fun j =>
    let σ := j.val + 1
    let j' : Fin (2 ^ n) := Fin.cast hlay.hN j
    let sc := denseScanC lay.val.N lay.val.QnN lay.val.Qn1 lay.val.BnE
      fp.val lay.val.precE lay.val.bPE (fun i => y j'.succ (Fin.cast hlay.hN i))
    ⟨(σ, sc.val.1, sc.val.2.1, sc.val.2.2), cN j.val 1 + sc.cost⟩
  let circ := hhBoolCircFromRowsC n p lay.val hlay.hN reflsC.val κ
  ⟨circ.val, lay.cost + fp.cost + reflsC.cost + circ.cost⟩

theorem hhBoolCircOfC_val (n p : ℕ) (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) :
    (hhBoolCircOfC n p y κ).val = hhBoolCircOf n p y κ := by
  have hlay := hhLayoutC_spec n p
  have hfp : FlagPowsSpec (bF (hhE n p)) (flagPowsC (hhLayoutC n p).val.bFE).val := by
    rw [hlay.hbFE]; exact flagPowsC_spec _
  have : NeZero (hhLayoutC n p).val.N := ⟨by rw [hlay.hN]; exact (Nat.two_pow_pos n).ne'⟩
  have h1 : ∀ j : Fin (hhLayoutC n p).val.N,
      denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
        (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
        (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
        (fun i => y (Fin.cast hlay.hN j).succ (Fin.cast hlay.hN i)) =
      denseScanC (2 ^ n) (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
        (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
        (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE (y (Fin.cast hlay.hN j).succ) :=
    fun j => denseScanC_cast hlay.hN _ _ _ _ _ _ (y (Fin.cast hlay.hN j).succ)
  unfold hhBoolCircOfC
  dsimp only
  refine hhBoolCircFromRowsC_val n p (hhLayoutC n p).val hlay y κ _ ?_
  rw [buildListC_val]
  simp only [h1]
  exact map_finRange_cast' hlay.hN _ _ fun j => by
    rw [hlay.hQnN, hlay.hQn1, hlay.hBnE, hlay.hprecE, hlay.hbPE, denseScanC_val _ _ _ hfp]
    rfl

theorem hhBoolCircOfC_cost_le (n p bi : ℕ) (y : Fin (2 ^ n + 1) → Fin (2 ^ n) → QC)
    (hy : ∀ j : Fin (2 ^ n), ∀ x, Bd (2 ^ bi) 2 (y j.succ x))
    (κ : Fin (2 ^ n) → Fin (Bn (hhE n p))) :
    (hhBoolCircOfC n p y κ).cost ≤
      (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 34) * (2 ^ n) ^ 2 * (n + p + bi + 1) ^ 5 := by
  let N := 2 ^ n
  let e := hhE n p
  let M := n + p + 1
  let K := n + p + bi + 1
  let B := max (2 ^ K₂ N e) (2 * (nRawHH n p + hhCircLen n p + 1))
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hM1 : 1 ≤ M := by omega
  have hK1 : 1 ≤ K := by omega
  have hMK : M ≤ K := by omega
  have hN_le_N2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
  have h1_le_N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
  have hM3_le_K5 : M ^ 3 ≤ K ^ 5 :=
    le_trans (Nat.pow_le_pow_left hMK 3) (Nat.pow_le_pow_right hK1 (by norm_num))
  have hclogN : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hlay := hhLayoutC_spec n p
  have hfp : FlagPowsSpec (bF e) (flagPowsC (hhLayoutC n p).val.bFE).val := by
    rw [hlay.hbFE]; exact flagPowsC_spec _
  have hcN_le : cN B B ≤ 2 ^ 16 * M ^ 2 :=
    (cN_B_hh_le n p).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hlay_cost : (hhLayoutC n p).cost ≤ 2 ^ 25 * N ^ 2 * K ^ 5 := by
    have h1 := hhLayoutC_cost_le n p B (le_max_left _ _) (le_max_right _ _)
    calc (hhLayoutC n p).cost
        ≤ 400 * M * (2 ^ 16 * M ^ 2) := h1.trans (Nat.mul_le_mul_left _ hcN_le)
      _ = 400 * 2 ^ 16 * M ^ 3 := by ring
      _ ≤ 2 ^ 25 * M ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ 25 * (N ^ 2 * K ^ 5) :=
          Nat.mul_le_mul_left _ (le_trans hM3_le_K5 (Nat.le_mul_of_pos_left _ h1_le_N2))
      _ = 2 ^ 25 * N ^ 2 * K ^ 5 := by ring
  have hfp_cost : (flagPowsC (hhLayoutC n p).val.bFE).cost ≤ 2 ^ 21 * N ^ 2 * K ^ 5 := by
    rw [hlay.hbFE]
    have hbF_le : bF e ≤ 12 * M := by dsimp only [e, M]; unfold bF hhE; omega
    calc (flagPowsC (bF e)).cost ≤ 2 ^ 21 * M ^ 3 := flagPowsC_cost_le (bF e) M hM1 hbF_le
      _ ≤ 2 ^ 21 * (N ^ 2 * K ^ 5) :=
          Nat.mul_le_mul_left _ (le_trans hM3_le_K5 (Nat.le_mul_of_pos_left _ h1_le_N2))
      _ = 2 ^ 21 * N ^ 2 * K ^ 5 := by ring
  have hNB : N ≤ B := by
    have h1 : n ≤ K₂ N e := by dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; omega
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (le_max_left _ _)
  have hB1 : 1 ≤ B := le_trans hN1 hNB
  have : NeZero (hhLayoutC n p).val.N := ⟨by rw [hlay.hN]; exact (Nat.two_pow_pos n).ne'⟩
  have hscan_cast : ∀ j : Fin (hhLayoutC n p).val.N,
      denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
        (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
        (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
        (fun i => y (Fin.cast hlay.hN j).succ (Fin.cast hlay.hN i)) =
      denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
        (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
        (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE (y (Fin.cast hlay.hN j).succ) :=
    fun j => denseScanC_cast hlay.hN _ _ _ _ _ _ (y (Fin.cast hlay.hN j).succ)
  have hscan_sum :
      (∑ j : Fin N, (cN j.val 1 +
        (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
          (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
          (y j.succ)).cost + cN (j.val + 1) 1)) ≤
      (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N ^ 2 * K ^ 5 := by
    have heach : ∀ j : Fin N,
        cN j.val 1 +
          (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
            (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
            (y j.succ)).cost + cN (j.val + 1) 1 ≤
        (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N * K ^ 5 := by
      intro j
      rw [hlay.hQnN, hlay.hQn1, hlay.hBnE, hlay.hprecE, hlay.hbPE]
      have hsc := denseScanC_cost_le N e bi _ hfp (y j.succ) (hy j)
      rw [hclogN] at hsc
      have hW : n + e + bi + 1 ≤ 7 * K := by dsimp only [e, K]; unfold hhE; omega
      have hsc2 : (denseScanC N (Qn N e) (Qn N e + 1) (Bn e) (flagPowsC (hhLayoutC n p).val.bFE).val
          (prec e) (bP e) (y j.succ)).cost ≤
          2 * 7 ^ 5 * Dense.cGenX * N * K ^ 5 := by
        calc _ ≤ 2 * Dense.cGenX * N * (n + e + bi + 1) ^ 5 := hsc
          _ ≤ 2 * Dense.cGenX * N * (7 * K) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 5)
          _ = 2 * 7 ^ 5 * Dense.cGenX * N * K ^ 5 := by ring
      have hc12 : cN j.val 1 + cN (j.val + 1) 1 ≤ 2 ^ 17 * N * K ^ 5 := by
        have hM2_K5 : M ^ 2 ≤ K ^ 5 :=
          le_trans (Nat.pow_le_pow_left hMK 2) (Nat.pow_le_pow_right hK1 (by norm_num))
        have h1 : cN j.val 1 ≤ 2 ^ 16 * M ^ 2 :=
          (cN_mono (le_trans (le_of_lt j.2) hNB) hB1).trans hcN_le
        have h2 : cN (j.val + 1) 1 ≤ 2 ^ 16 * M ^ 2 :=
          (cN_mono (le_trans j.2 hNB) hB1).trans hcN_le
        calc cN j.val 1 + cN (j.val + 1) 1
            ≤ 2 ^ 16 * M ^ 2 + 2 ^ 16 * M ^ 2 := Nat.add_le_add h1 h2
          _ = 2 ^ 17 * M ^ 2 := by ring
          _ ≤ 2 ^ 17 * (N * K ^ 5) :=
              Nat.mul_le_mul_left _ (le_trans hM2_K5 (Nat.le_mul_of_pos_left _ hN1))
          _ = 2 ^ 17 * N * K ^ 5 := by ring
      have e1 : 2 * 7 ^ 5 * Dense.cGenX * N * K ^ 5 + 2 ^ 17 * N * K ^ 5 =
          (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N * K ^ 5 := by ring
      have e2 : cN j.val 1 +
          (denseScanC N (Qn N e) (Qn N e + 1) (Bn e) (flagPowsC (hhLayoutC n p).val.bFE).val
            (prec e) (bP e) (y j.succ)).cost + cN (j.val + 1) 1 =
          (denseScanC N (Qn N e) (Qn N e + 1) (Bn e) (flagPowsC (hhLayoutC n p).val.bFE).val
            (prec e) (bP e) (y j.succ)).cost + (cN j.val 1 + cN (j.val + 1) 1) := by ring
      rw [e2]
      exact (Nat.add_le_add hsc2 hc12).trans_eq e1
    calc _ ≤ ∑ _j : Fin N, ((2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N * K ^ 5) :=
            Finset.sum_le_sum fun j _ => heach j
      _ = (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N ^ 2 * K ^ 5 := by simp [sq]; ring
  have hrefls_eq :
      (buildListC (hhLayoutC n p).val.N fun j =>
        let sc := denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
          (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
          (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
          (fun i => y (Fin.cast hlay.hN j).succ (Fin.cast hlay.hN i))
        ⟨(j.val + 1, sc.val.1, sc.val.2.1, sc.val.2.2), cN j.val 1 + sc.cost⟩).val =
      (List.finRange N).map fun j =>
        (j.val + 1, valid N e (y j.succ), denseRows N e (y j.succ), N) := by
    rw [buildListC_val]
    simp only [hscan_cast]
    exact map_finRange_cast' hlay.hN _ _ fun j => by
      rw [hlay.hQnN, hlay.hQn1, hlay.hBnE, hlay.hprecE, hlay.hbPE, denseScanC_val _ _ _ hfp]
      rfl
  have hrefls_cost_eq :
      (buildListC (hhLayoutC n p).val.N fun j =>
        let sc := denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
          (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
          (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
          (fun i => y (Fin.cast hlay.hN j).succ (Fin.cast hlay.hN i))
        ⟨(j.val + 1, sc.val.1, sc.val.2.1, sc.val.2.2), cN j.val 1 + sc.cost⟩).cost =
      ∑ j : Fin N, (cN j.val 1 +
        (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
          (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
          (y j.succ)).cost + cN (j.val + 1) 1) := by
    rw [buildListC_cost]
    dsimp only
    simp only [hscan_cast]
    have h1 := sum_fin_cast hlay.hN fun j : Fin N => cN j.val 1 +
      (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
        (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
        (y j.succ)).cost + cN (j.val + 1) 1
    simpa only [Fin.val_cast] using h1
  have hcirc_cost :
      (hhBoolCircFromRowsC n p (hhLayoutC n p).val hlay.hN _ κ).cost ≤ 2 ^ 33 * N ^ 2 * K ^ 5 :=
    (hhBoolCircFromRowsC_cost_le n p (hhLayoutC n p).val hlay y κ _ hrefls_eq).trans
      (Nat.mul_le_mul_left _ hM3_le_K5)
  unfold hhBoolCircOfC
  dsimp only
  rw [hrefls_cost_eq]
  have hsum_num : 2 ^ 25 + 2 ^ 21 + 2 ^ 17 + 2 ^ 33 ≤ 2 ^ 34 := by norm_num
  have e1 : (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 34) * N ^ 2 * K ^ 5 =
      2 * 7 ^ 5 * Dense.cGenX * N ^ 2 * K ^ 5 + 2 ^ 34 * (N ^ 2 * K ^ 5) := by ring
  have e2 : 2 ^ 25 * N ^ 2 * K ^ 5 + 2 ^ 21 * N ^ 2 * K ^ 5 +
      (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N ^ 2 * K ^ 5 + 2 ^ 33 * N ^ 2 * K ^ 5 =
      2 * 7 ^ 5 * Dense.cGenX * N ^ 2 * K ^ 5 +
        (2 ^ 25 + 2 ^ 21 + 2 ^ 17 + 2 ^ 33) * (N ^ 2 * K ^ 5) := by ring
  have hle : (2 ^ 25 + 2 ^ 21 + 2 ^ 17 + 2 ^ 33) * (N ^ 2 * K ^ 5) ≤ 2 ^ 34 * (N ^ 2 * K ^ 5) :=
    Nat.mul_le_mul_right _ hsum_num
  calc _ ≤ 2 ^ 25 * N ^ 2 * K ^ 5 + 2 ^ 21 * N ^ 2 * K ^ 5 +
          (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 17) * N ^ 2 * K ^ 5 + 2 ^ 33 * N ^ 2 * K ^ 5 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlay_cost hfp_cost) hscan_sum) hcirc_cost
    _ = 2 * 7 ^ 5 * Dense.cGenX * N ^ 2 * K ^ 5 +
          (2 ^ 25 + 2 ^ 21 + 2 ^ 17 + 2 ^ 33) * (N ^ 2 * K ^ 5) := e2
    _ ≤ 2 * 7 ^ 5 * Dense.cGenX * N ^ 2 * K ^ 5 + 2 ^ 34 * (N ^ 2 * K ^ 5) := Nat.add_le_add_left hle _
    _ = (2 * 7 ^ 5 * Dense.cGenX + 2 ^ 34) * N ^ 2 * K ^ 5 := e1.symm

private theorem qrRunC_cast {D N : ℕ} (h : D = N) (t : ℕ) (U : Matrix (Fin N) (Fin N) QC) :
    (qrRunC t (fun i j : Fin D => U (Fin.cast h i) (Fin.cast h j))).val.V =
      (fun i j : Fin D => (qrRunC t U).val.V (Fin.cast h i) (Fin.cast h j)) ∧
    (qrRunC t (fun i j : Fin D => U (Fin.cast h i) (Fin.cast h j))).val.M =
      (fun i j : Fin D => (qrRunC t U).val.M (Fin.cast h i) (Fin.cast h j)) ∧
    (qrRunC t (fun i j : Fin D => U (Fin.cast h i) (Fin.cast h j))).cost =
      (qrRunC t U).cost := by
  subst h; exact ⟨rfl, rfl, rfl⟩

/-- **Full counted classical compiler** from `Uin` to the serialized raw-wire Boolean circuit
`IBC.serial (hhWidth n p) (hhBoolCirc n p Uin)`: computes all layout offsets, the matrix dimension
`lay.val.N`, and the serialization field width once (`hhLayoutC`), precomputes flag powers once
(`flagPowsC`), reindexes `Uin` to `Fin lay.val.N` before running `qrRunC`, computes and
materializes all `lay.val.N` bounded diagonal phase indices in one counted array traversal
(`hhPhasesWithC`), normalizes and single-pass scans all `lay.val.N` reflection columns in exact
order `σ = 1 .. lay.val.N` in one fused counted traversal (`buildListC` + `normColWithC` +
`denseScanC`), assembles the flat straight-line Boolean circuit from the scanned rows and carried
counts (`hhBoolCircFromRowsC`), and serializes every gate at width `lay.val.width` with explicit
counter-decrement and low-bit comparison charges (`emitLocalC`). -/
def hhCompileC (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) : Cnt (List Bool) :=
  let lay := hhLayoutC n p
  let hlay := hhLayoutC_spec n p
  let fp := flagPowsC lay.val.bFE
  letI : NeZero lay.val.N := ⟨by rw [hlay.hN]; exact (Nat.two_pow_pos n).ne'⟩
  let Ulay : Matrix (Fin lay.val.N) (Fin lay.val.N) QC :=
    fun i j => Uin (Fin.cast hlay.hN i) (Fin.cast hlay.hN j)
  let qr := qrRunC lay.val.t Ulay
  let ph := hhPhasesWithC n p lay.val hlay.hN hlay.hbPE qr.val.M
  let reflsC := buildListC lay.val.N fun j =>
    let σ := j.val + 1
    let colIdx : Fin lay.val.N := ⟨lay.val.N - σ, by have := j.2; omega⟩
    let col := normColWithC lay.val.b (fun i : Fin lay.val.N => qr.val.V i colIdx)
    let sc := denseScanC lay.val.N lay.val.QnN lay.val.Qn1 lay.val.BnE
      fp.val lay.val.precE lay.val.bPE col.val
    ⟨(σ, sc.val.1, sc.val.2.1, sc.val.2.2),
     cN j.val 1 + cN lay.val.N σ + col.cost + sc.cost⟩
  let circ := hhBoolCircFromRowsC n p lay.val hlay.hN reflsC.val ph.val
  let ser := emitLocalC lay.val.width circ.val
  ⟨ser.val,
    lay.cost + fp.cost + qr.cost + ph.cost + reflsC.cost + circ.cost + ser.cost⟩

private theorem hh_col_cast (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (j : Fin (hhLayoutC n p).val.N) :
    (normColWithC (hhLayoutC n p).val.b
      (fun i : Fin (hhLayoutC n p).val.N =>
        (qrRunC (hhLayoutC n p).val.t
          (fun a b : Fin (hhLayoutC n p).val.N =>
            Uin (Fin.cast (hhLayoutC_spec n p).hN a) (Fin.cast (hhLayoutC_spec n p).hN b))).val.V
          i ⟨(hhLayoutC n p).val.N - (j.val + 1), by have := j.2; omega⟩)).val =
      (fun i => (normColWithC (hhLayoutC n p).val.b
        (fun k => (qrRunC (hhLayoutC n p).val.t Uin).val.V k
          ⟨2 ^ n - ((Fin.cast (hhLayoutC_spec n p).hN j).val + 1),
           by have := (Fin.cast (hhLayoutC_spec n p).hN j).2; omega⟩)).val
        (Fin.cast (hhLayoutC_spec n p).hN i)) ∧
    (normColWithC (hhLayoutC n p).val.b
      (fun i : Fin (hhLayoutC n p).val.N =>
        (qrRunC (hhLayoutC n p).val.t
          (fun a b : Fin (hhLayoutC n p).val.N =>
            Uin (Fin.cast (hhLayoutC_spec n p).hN a) (Fin.cast (hhLayoutC_spec n p).hN b))).val.V
          i ⟨(hhLayoutC n p).val.N - (j.val + 1), by have := j.2; omega⟩)).cost =
      (normColWithC (hhLayoutC n p).val.b
        (fun k => (qrRunC (hhLayoutC n p).val.t Uin).val.V k
          ⟨2 ^ n - ((Fin.cast (hhLayoutC_spec n p).hN j).val + 1),
           by have := (Fin.cast (hhLayoutC_spec n p).hN j).2; omega⟩)).cost := by
  have hlay := hhLayoutC_spec n p
  have hidx : (Fin.cast hlay.hN ⟨(hhLayoutC n p).val.N - (j.val + 1), by have := j.2; omega⟩ : Fin (2 ^ n)) =
      ⟨2 ^ n - ((Fin.cast hlay.hN j).val + 1), by have := (Fin.cast hlay.hN j).2; omega⟩ := by
    apply Fin.ext; simp [hlay.hN]
  have hqrV :
      (fun i : Fin (hhLayoutC n p).val.N =>
        (qrRunC (hhLayoutC n p).val.t
          (fun a b : Fin (hhLayoutC n p).val.N =>
            Uin (Fin.cast hlay.hN a) (Fin.cast hlay.hN b))).val.V
          i ⟨(hhLayoutC n p).val.N - (j.val + 1), by have := j.2; omega⟩) =
      (fun i : Fin (hhLayoutC n p).val.N =>
        (qrRunC (hhLayoutC n p).val.t Uin).val.V (Fin.cast hlay.hN i)
          ⟨2 ^ n - ((Fin.cast hlay.hN j).val + 1),
           by have := (Fin.cast hlay.hN j).2; omega⟩) := by
    funext i
    have hV := congrFun (congrFun (qrRunC_cast hlay.hN (hhLayoutC n p).val.t Uin).1 i)
      ⟨(hhLayoutC n p).val.N - (j.val + 1), by have := j.2; omega⟩
    rw [hV, hidx]
  rw [hqrV]
  exact normColWithC_cast hlay.hN (hhLayoutC n p).val.b
    (fun k => (qrRunC (hhLayoutC n p).val.t Uin).val.V k
      ⟨2 ^ n - ((Fin.cast hlay.hN j).val + 1), by have := (Fin.cast hlay.hN j).2; omega⟩)

private theorem hh_scan_cast (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    [NeZero (hhLayoutC n p).val.N] (j : Fin (hhLayoutC n p).val.N) :
    denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
      (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
      (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
      (normColWithC (hhLayoutC n p).val.b
        (fun i : Fin (hhLayoutC n p).val.N =>
          (qrRunC (hhLayoutC n p).val.t
            (fun a b : Fin (hhLayoutC n p).val.N =>
              Uin (Fin.cast (hhLayoutC_spec n p).hN a) (Fin.cast (hhLayoutC_spec n p).hN b))).val.V
            i ⟨(hhLayoutC n p).val.N - (j.val + 1), by have := j.2; omega⟩)).val =
    denseScanC (2 ^ n) (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
      (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
      (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
      (normColWithC (hhLayoutC n p).val.b
        (fun k => (qrRunC (hhLayoutC n p).val.t Uin).val.V k
          ⟨2 ^ n - ((Fin.cast (hhLayoutC_spec n p).hN j).val + 1),
           by have := (Fin.cast (hhLayoutC_spec n p).hN j).2; omega⟩)).val := by
  rw [(hh_col_cast n p Uin j).1]
  exact denseScanC_cast (hhLayoutC_spec n p).hN _ _ _ _ _ _ _

theorem hhCompileC_val (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) :
    (hhCompileC n p Uin).val = IBC.serial (hhWidth n p) (hhBoolCirc n p Uin) := by
  have hlay := hhLayoutC_spec n p
  have hfp : FlagPowsSpec (bF (hhE n p)) (flagPowsC (hhLayoutC n p).val.bFE).val := by
    rw [hlay.hbFE]; exact flagPowsC_spec _
  have : NeZero (hhLayoutC n p).val.N := ⟨by rw [hlay.hN]; exact (Nat.two_pow_pos n).ne'⟩
  let Ulay : Matrix (Fin (hhLayoutC n p).val.N) (Fin (hhLayoutC n p).val.N) QC :=
    fun i j => Uin (Fin.cast hlay.hN i) (Fin.cast hlay.hN j)
  unfold hhCompileC hhBoolCirc
  dsimp only
  rw [emitLocalC_val, hlay.hwidth]
  have hqr : (qrRunC (hhLayoutC n p).val.t Uin).val = qrRun (hhT n p) Uin := by
    rw [hlay.ht]; exact qrRunC_val _ _
  have hqrM : ∀ x : Fin (hhLayoutC n p).val.N,
      (qrRunC (hhLayoutC n p).val.t Ulay).val.M x x =
        (qrRun (hhT n p) Uin).M (Fin.cast hlay.hN x) (Fin.cast hlay.hN x) := by
    intro x
    rw [(qrRunC_cast hlay.hN (hhLayoutC n p).val.t Uin).2.1, hqr]
  have hph : (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
      (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val = hhPhases n p Uin :=
    hhPhasesWithC_val n p _ hlay Uin _ hqrM
  have hcol : ∀ j : Fin (2 ^ n),
      (normColWithC (hhLayoutC n p).val.b
        (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
          ⟨2 ^ n - (j.val + 1), by have := j.2; omega⟩)).val =
      hhVecsComp n p Uin j.succ := by
    intro j
    funext x
    rw [hlay.hb, hqr, normColWithC_val]
    simp only [hhVecsComp, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
  have hrefls :
      (buildListC (hhLayoutC n p).val.N fun j =>
        let σ := j.val + 1
        let colIdx : Fin (hhLayoutC n p).val.N := ⟨(hhLayoutC n p).val.N - σ, by have := j.2; omega⟩
        let col := normColWithC (hhLayoutC n p).val.b
          (fun i : Fin (hhLayoutC n p).val.N => (qrRunC (hhLayoutC n p).val.t Ulay).val.V i colIdx)
        let sc := denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
          (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
          (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE col.val
        ⟨(σ, sc.val.1, sc.val.2.1, sc.val.2.2),
         cN j.val 1 + cN (hhLayoutC n p).val.N σ + col.cost + sc.cost⟩).val =
      (List.finRange (2 ^ n)).map fun j =>
        (j.val + 1, valid (2 ^ n) (hhE n p) (hhVecsComp n p Uin j.succ),
          denseRows (2 ^ n) (hhE n p) (hhVecsComp n p Uin j.succ), 2 ^ n) := by
    rw [buildListC_val]
    dsimp only [Ulay]
    simp only [hh_scan_cast n p Uin]
    exact map_finRange_cast' hlay.hN _ _ fun j => by
      rw [hcol (Fin.cast hlay.hN j), hlay.hQnN, hlay.hQn1, hlay.hBnE, hlay.hprecE, hlay.hbPE,
        denseScanC_val _ _ _ hfp]
      rfl
  rw [hph,
    hhBoolCircFromRowsC_val n p (hhLayoutC n p).val hlay (hhVecsComp n p Uin) (hhPhases n p Uin) _ hrefls]

/-- Explicit constant for the `N^3 poly(n + p)` classical compilation bound of `hhCompileC`
(independent of `n`, `p`, `U`, and `Uin`). -/
def cHHCompile : ℕ := 2 ^ 45 + 2 ^ 25 * Dense.cGenX

set_option maxHeartbeats 600000 in
/-- **Classical compilation cost bound `N^3 poly(n + p)`** for `hhCompileC n p Uin`:
under the exact input-accuracy and grid hypotheses of `householder_qr_classical_cost`,
`(hhCompileC n p Uin).cost ≤ cHHCompile * (2^n)^3 * (n + p + 1)^5`. -/
theorem hhCompileC_cost_le (n p : ℕ)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hU : U ∈ unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hin : ∀ i j, ‖QC.toC (Uin i j) - U i j‖ ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2)
    (hgrid : ∀ i j, ∃ a b : ℤ, (Uin i j).re = a / 2 ^ hhT n p ∧ (Uin i j).im = b / 2 ^ hhT n p) :
    (hhCompileC n p Uin).cost ≤ cHHCompile * (2 ^ n) ^ 3 * (n + p + 1) ^ 5 := by
  let t := hhT n p
  let e := hhE n p
  let b := hhNormB n p
  let M := n + p + 1
  let N := 2 ^ n
  let B := max (2 ^ K₂ N e) (2 * (nRawHH n p + hhCircLen n p + 1))
  have hlay := hhLayoutC_spec n p
  have hfp : FlagPowsSpec (bF e) (flagPowsC (hhLayoutC n p).val.bFE).val := by
    rw [hlay.hbFE]; exact flagPowsC_spec _
  let Ulay : Matrix (Fin (hhLayoutC n p).val.N) (Fin (hhLayoutC n p).val.N) QC :=
    fun i j => Uin (Fin.cast hlay.hN i) (Fin.cast hlay.hN j)
  have hN1 : 1 ≤ N := Nat.one_le_two_pow
  have hM1 : 1 ≤ M := by omega
  have hbt : b ≤ t + 2 := by dsimp only [b, t]; unfold hhNormB hhT hhE; omega
  have ht16 : 16 ≤ t := by dsimp only [t]; unfold hhT; omega
  have hclogN : Nat.clog 2 (2 ^ n) = n := Nat.clog_pow 2 n (by norm_num)
  have hN_le_N3 : N ≤ N ^ 3 := by
    have h1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
    have h2 : N ^ 3 = N * N ^ 2 := by ring
    rw [h2]; exact Nat.le_mul_of_pos_right N h1
  have hN2_le_N3 : N ^ 2 ≤ N ^ 3 := by
    have : N ^ 3 = N ^ 2 * N := by ring
    rw [this]; exact Nat.le_mul_of_pos_right _ hN1
  have h1_le_N3 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N hN1
  have hM2_le_M5 : M ^ 2 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
  have hM3_le_M5 : M ^ 3 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
  have hM4_le_M5 : M ^ 4 ≤ M ^ 5 := Nat.pow_le_pow_right hM1 (by norm_num)
  have hcN_le : cN B B ≤ 2 ^ 16 * M ^ 2 :=
    (cN_B_hh_le n p).trans (Nat.mul_le_mul_right _ (by norm_num))
  have hNB : N ≤ B := by
    have h1 : n ≤ K₂ N e := by dsimp only [N, e]; unfold K₂ q bP hhE; rw [hclogN]; omega
    exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (le_max_left _ _)
  have hB1 : 1 ≤ B := le_trans hN1 hNB
  -- 0. Layout, width, and flag powers cost
  have hlay_cost : (hhLayoutC n p).cost ≤ 2 ^ 25 * N ^ 3 * M ^ 5 := by
    have h1 := hhLayoutC_cost_le n p B (le_max_left _ _) (le_max_right _ _)
    calc (hhLayoutC n p).cost
        ≤ 400 * M * (2 ^ 16 * M ^ 2) := h1.trans (Nat.mul_le_mul_left _ hcN_le)
      _ = 400 * 2 ^ 16 * M ^ 3 := by ring
      _ ≤ 2 ^ 25 * M ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ 2 ^ 25 * (N ^ 3 * M ^ 5) :=
          Nat.mul_le_mul_left _ (le_trans hM3_le_M5 (Nat.le_mul_of_pos_left _ h1_le_N3))
      _ = 2 ^ 25 * N ^ 3 * M ^ 5 := by ring
  have hfp_cost : (flagPowsC (hhLayoutC n p).val.bFE).cost ≤ 2 ^ 21 * N ^ 3 * M ^ 5 := by
    rw [hlay.hbFE]
    have hbF_le : bF e ≤ 12 * M := by dsimp only [e, M]; unfold bF hhE; omega
    calc (flagPowsC (bF e)).cost ≤ 2 ^ 21 * M ^ 3 := flagPowsC_cost_le (bF e) M hM1 hbF_le
      _ ≤ 2 ^ 21 * (N ^ 3 * M ^ 5) :=
          Nat.mul_le_mul_left _ (le_trans hM3_le_M5 (Nat.le_mul_of_pos_left _ h1_le_N3))
      _ = 2 ^ 21 * N ^ 3 * M ^ 5 := by ring
  -- 1. QR stage cost + output bounds
  have hqr_cost0 := (householder_qr_classical_cost n p U hU Uin hin hgrid).2
  have hqr_cost : (qrRunC (hhLayoutC n p).val.t Ulay).cost ≤ 2 ^ 43 * N ^ 3 * M ^ 5 := by
    rw [(qrRunC_cast hlay.hN (hhLayoutC n p).val.t Uin).2.2, hlay.ht]
    exact hqr_cost0.trans (Nat.mul_le_mul_left _ hM3_le_M5)
  have hqr_val : (qrRunC (hhLayoutC n p).val.t Uin).val = qrRun t Uin := by
    rw [hlay.ht]; exact qrRunC_val t Uin
  have hqrM : ∀ x : Fin (hhLayoutC n p).val.N,
      (qrRunC (hhLayoutC n p).val.t Ulay).val.M x x =
        (qrRun t Uin).M (Fin.cast hlay.hN x) (Fin.cast hlay.hN x) := by
    intro x
    rw [(qrRunC_cast hlay.hN (hhLayoutC n p).val.t Uin).2.1, hqr_val]
  -- Reconstruct `hδ`, `hδ4`, `ht` for `qrRun_spec` and `qrRun_words`
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh0 : (0 : ℝ) ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hδ : ‖cm Uin - U‖ ≤ (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) := by
    have h := frobenius_entry_bound (X := cm Uin - U) hh0 (fun i j => by
      rw [Matrix.sub_apply, cm_apply]; exact hin i j)
    refine h.trans (le_of_eq ?_); rw [Fintype.card_fin]; push_cast; ring
  have hδ4 : (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) ≤ 1 / 4 := by
    have e1 : (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) =
        (1 / 64) * (1 / 2 : ℝ) ^ p / 2 ^ n := by field_simp
    rw [e1, div_le_iff₀ h2n]; nlinarith only [h2n1, hp1]
  have ht : 2 ^ 10 * ((2 ^ n : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ t ≤ 1 / 4 := by
    dsimp only [t]; unfold hhT; push_cast
    rw [_root_.one_div_pow, ← pow_mul, mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ 10 * 2 ^ (n * 2) * 4 = 2 ^ (n * 2 + 12) := by ring
    have h2 : (2 : ℝ) ^ (n * 2 + 12) ≤ 2 ^ (p + 3 * n + 16) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [h1, h2]
  obtain ⟨_, hVspec, _⟩ := qrRun_spec Uin hU hδ hδ4 ht
  have hwords := qrRun_words Uin hU hδ hδ4 ht hgrid
  have hBdV : ∀ i j, Bd (2 ^ t) 4 ((qrRun t Uin).V i j) := fun i j => by
    obtain ⟨h1, _, hgV, _⟩ := hwords i j
    exact ⟨Householder.OnGrid.denC hgV, h1⟩
  have hBdM : ∀ i j, Bd (2 ^ t) 2 ((qrRun t Uin).M i j) := fun i j => by
    obtain ⟨_, h2, _, hgM⟩ := hwords i j
    exact ⟨Householder.OnGrid.denC hgM, h2⟩
  have hcol_val : ∀ j : Fin N,
      (normColWithC (hhLayoutC n p).val.b
        (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
          ⟨N - (j.val + 1), by have := j.2; omega⟩)).val =
      hhVecsComp n p Uin j.succ := by
    intro j
    funext x
    rw [hlay.hb, hqr_val, normColWithC_val]
    simp only [hhVecsComp, Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
    rfl
  -- 2. Phase computation cost (with counted array loop control): `≤ (25^5 * cGenX + 2^18) * N^3 * M^5`
  have hcAng_le : cAngW 422 20 5 + 135000 ≤ Dense.cGenX := by
    have h1 : cAngW 422 20 5 + 135000 ≤ Dense.cGen := by
      unfold Dense.cGen
      rw [Nat.add_comm]
      exact Nat.add_le_add_right (by norm_num) _
    unfold Dense.cGenX
    exact le_trans h1 (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hph_cost :
      (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
        (qrRunC (hhLayoutC n p).val.t Ulay).val.M).cost ≤
      (25 ^ 5 * Dense.cGenX + 2 ^ 18) * N ^ 3 * M ^ 5 := by
    rw [hhPhasesWithC_cost_eq n p _ hlay (qrRun t Uin).M _ hqrM]
    have heach : ∀ x : Fin N, (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost ≤
        25 ^ 5 * Dense.cGenX * M ^ 5 := by
      intro x
      have hloc := angleIdxLocalC_cost_le (prec e) (bP e) (by unfold prec; omega) ((qrRun t Uin).M x x)
      have hc := angleIdxC_cost (prec := prec e) (b := bP e) (Dz := 2 ^ t) (Mz := 2)
        (by unfold prec; omega) (Nat.two_pow_pos t) le_rfl (by simpa using hBdM x x)
      have ha := Dense.angCost_dense (D := N) (e := e) t
      rw [hclogN] at ha
      have hex := angleIdxLocalC_extra_dense e (n + e + t + 1) (by omega)
      have hW : n + e + t + 1 ≤ 25 * M := by dsimp only [e, t, M]; unfold hhE hhT; omega
      have hsum1 : (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost ≤
          (cAngW 422 20 5 + 135000) * (n + e + t + 1) ^ 5 := by
        have e1 : cAngW 422 20 5 * (n + e + t + 1) ^ 5 + 135000 * (n + e + t + 1) ^ 5 =
            (cAngW 422 20 5 + 135000) * (n + e + t + 1) ^ 5 := by ring
        omega
      calc (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost
          ≤ (cAngW 422 20 5 + 135000) * (n + e + t + 1) ^ 5 := hsum1
        _ ≤ Dense.cGenX * (25 * M) ^ 5 := Nat.mul_le_mul hcAng_le (Nat.pow_le_pow_left hW 5)
        _ = 25 ^ 5 * Dense.cGenX * M ^ 5 := by ring
    have hph_ang :
        (∑ x : Fin N, (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost) ≤
        25 ^ 5 * Dense.cGenX * N ^ 3 * M ^ 5 := by
      calc ∑ x : Fin N, (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost
          ≤ ∑ _x : Fin N, (25 ^ 5 * Dense.cGenX * M ^ 5) := Finset.sum_le_sum fun x _ => heach x
        _ = N * (25 ^ 5 * Dense.cGenX * M ^ 5) := by simp
        _ ≤ N ^ 3 * (25 ^ 5 * Dense.cGenX * M ^ 5) := Nat.mul_le_mul_right _ hN_le_N3
        _ = 25 ^ 5 * Dense.cGenX * N ^ 3 * M ^ 5 := by ring
    have hph_idx :
        cN N N + ∑ x : Fin N, (cN x.val N + cN x.val 1) ≤ 2 ^ 18 * N ^ 3 * M ^ 5 := by
      have h0 : cN N N ≤ 2 ^ 16 * M ^ 2 := (cN_mono hNB hNB).trans hcN_le
      have hsum_i : (∑ x : Fin N, (cN x.val N + cN x.val 1)) ≤ 2 * N * (2 ^ 16 * M ^ 2) := by
        calc ∑ x : Fin N, (cN x.val N + cN x.val 1)
            ≤ ∑ _x : Fin N, (2 ^ 16 * M ^ 2 + 2 ^ 16 * M ^ 2) :=
              Finset.sum_le_sum fun x _ => Nat.add_le_add
                ((cN_mono (le_trans (le_of_lt x.2) hNB) hNB).trans hcN_le)
                ((cN_mono (le_trans (le_of_lt x.2) hNB) hB1).trans hcN_le)
          _ = 2 * N * (2 ^ 16 * M ^ 2) := by simp; ring
      have h3N : (2 * N + 1) * (2 ^ 16 * M ^ 2) ≤ 3 * 2 ^ 16 * (N * M ^ 2) := by
        have h1 : 2 * N + 1 ≤ 3 * N := by omega
        calc (2 * N + 1) * (2 ^ 16 * M ^ 2)
            ≤ (3 * N) * (2 ^ 16 * M ^ 2) := Nat.mul_le_mul_right _ h1
          _ = 3 * 2 ^ 16 * (N * M ^ 2) := by ring
      calc cN N N + ∑ x : Fin N, (cN x.val N + cN x.val 1)
          ≤ 2 ^ 16 * M ^ 2 + 2 * N * (2 ^ 16 * M ^ 2) := Nat.add_le_add h0 hsum_i
        _ = (2 * N + 1) * (2 ^ 16 * M ^ 2) := by ring
        _ ≤ 3 * 2 ^ 16 * (N * M ^ 2) := h3N
        _ ≤ 2 ^ 18 * (N * M ^ 2) := Nat.mul_le_mul_right _ (by norm_num)
        _ ≤ 2 ^ 18 * (N ^ 3 * M ^ 5) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hN_le_N3 hM2_le_M5)
        _ = 2 ^ 18 * N ^ 3 * M ^ 5 := by ring
    have hsplit :
        cN N N +
          ∑ x : Fin N, ((angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost +
            cN x.val N + cN x.val 1) =
        (∑ x : Fin N, (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost) +
          (cN N N + ∑ x : Fin N, (cN x.val N + cN x.val 1)) := by
      have h1 : (∑ x : Fin N, ((angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost +
            cN x.val N + cN x.val 1)) =
          (∑ x : Fin N, (angleIdxLocalC (prec e) (bP e) ((qrRun t Uin).M x x)).cost) +
            ∑ x : Fin N, (cN x.val N + cN x.val 1) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by omega
      rw [h1]; omega
    have erhs : 25 ^ 5 * Dense.cGenX * N ^ 3 * M ^ 5 + 2 ^ 18 * N ^ 3 * M ^ 5 =
        (25 ^ 5 * Dense.cGenX + 2 ^ 18) * N ^ 3 * M ^ 5 := by ring
    rw [hsplit]
    exact (Nat.add_le_add hph_ang hph_idx).trans_eq erhs
  -- 3. Reflection column index + normalization + single-pass prefix scan cost
  have hcol_each : ∀ j : Fin N,
      (normColWithC b (fun i => (qrRun t Uin).V i j)).cost ≤ 2 ^ 43 * N ^ 2 * M ^ 3 := by
    intro j
    have hMm : (qMm N : ℝ) = 4096 * N := by unfold qMm; push_cast; ring
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hZ_ge := qZ_ge t N
    have hstep_le : stepB t N ≤ 2 ^ 43 * N ^ 2 * M ^ 3 := by
      have h1 := stepB_le t N hN1
      rw [show N.size = n + 1 from size_two_pow n] at h1
      have hY : t + (n + 1) + 1 ≤ 18 * M := by dsimp only [t, M]; unfold hhT; omega
      calc stepB t N ≤ 2 ^ 30 * N ^ 2 * (t + (n + 1) + 1) ^ 3 := h1
        _ ≤ 2 ^ 30 * N ^ 2 * (18 * M) ^ 3 := by gcongr
        _ = 2 ^ 30 * 5832 * N ^ 2 * M ^ 3 := by ring
        _ ≤ 2 ^ 43 * N ^ 2 * M ^ 3 := by gcongr; norm_num
    refine le_trans ?_ hstep_le
    set v : Fin N → QC := fun i => (qrRun t Uin).V i j
    have hv : ∀ i, Bd (2 ^ t) 4 (v i) := fun i => hBdV i j
    have hv6 : ∀ i, Bd (2 ^ t) 6 (v i) := fun i => (hv i).mono dvd_rfl (by norm_num)
    have hcNN : cN N N ≤ qK t N := by
      have h1 := size_le_qZ t N
      unfold cN qK cU
      exact (Nat.mul_le_mul_right _ (by norm_num : 4 ≤ 16)).trans
        (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2))
    have hel : ∀ q ∈ (List.finRange N).map fun i => QC.normSq (v i),
        q.den ∣ 2 ^ (2 * t) ∧ |(q : ℝ)| ≤ 16 := by
      intro q hq
      obtain ⟨i, rfl⟩ := mem_map_finRange hq
      have h := normSq_bd (hv i)
      exact ⟨h.1, by have := h.2.1; norm_num at this; exact this⟩
    have c1 : (∑ i : Fin N, ((normSqC (v i)).cost + cN (i.val + 1) 1)) ≤ 4 * N * qK t N := by
      have h := finset_sum_le (fun i : Fin N => (normSqC (v i)).cost + cN (i.val + 1) 1) (4 * qK t N)
        fun i => by
          have ha := normSqC_cost_le hN1 (hv6 i) le_rfl
          have hb : cN (i.val + 1) 1 ≤ qK t N := (cN_mono i.2 hN1).trans hcNN
          omega
      have e1 : N * (4 * qK t N) = 4 * N * qK t N := by ring
      simpa [e1] using h
    have c2 : (Householder.sumQC ((List.finRange N).map fun i => QC.normSq (v i))).cost ≤
        N * qK t N := by
      have h := sumC_cost (Mm := qMm N) (b := t) (pow_dvd_pow 2 (by omega : 2 * t ≤ 3 * t))
        (by positivity : 0 < 2 ^ (3 * t)) (by norm_num : (0 : ℝ) ≤ 16)
        (((List.finRange N).map fun i => QC.normSq (v i)).map QC.ofQ) 0 0
        Bd.zero_acc
        (fun y hy => by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
          exact bd_ofQ (hel z hz).1 (hel z hz).2)
        (by simp only [List.length_map, List.length_finRange, zero_add]; rw [hMm]; linarith only [hNr])
      simp only [List.length_map, List.length_finRange] at h
      exact h.trans (Nat.mul_le_mul_left _ (cU_mono (by unfold Householder.qZ; omega)))
    set Sval : ℚ := (Householder.sumQC ((List.finRange N).map fun i => QC.normSq (v i))).val
    have hS_bd : Sval.den ∣ 2 ^ (2 * t) ∧ |(Sval : ℝ)| ≤ (N : ℝ) * 16 := by
      have hs := list_sum_bd hel
      rw [List.length_map, List.length_finRange] at hs
      have hEq : Sval = ((List.finRange N).map fun i => QC.normSq (v i)).sum := by
        dsimp only [Sval]; rw [Householder.sumQC_val]
      rwa [hEq]
    have hS_sz : szQ Sval ≤ Householder.qZ t N :=
      szQ_qZ (t := t) (N := N) (by omega : 2 * t ≤ 3 * t) hS_bd.1 hS_bd.2 (by rw [hMm]; linarith only [hNr])
    have c3 : (sqrtGC b Sval).cost ≤ sqB (qW t N) := by
      refine (sqrtGC_cost_le b Sval le_rfl).trans (sqB_mono ?_)
      unfold qW; omega
    set uval : ℚ := (sqrtGC b Sval).val
    have hu_sz : szQ uval ≤ 2 * Householder.qZ t N + 3 := by
      have h1 : uval = sqrtG b Sval := sqrtGC_val b Sval
      rw [h1]
      have h2 := szQ_sqrtG_le b Sval
      omega
    have c4 : cQ uval 0 ≤ qK t N := cQ_qK (by omega) (by rw [szQ_zero]; omega)
    have c5 : cQ 1 uval ≤ qK t N := cQ_qK (by rw [szQ_one]; omega) (by omega)
    have hinv_sz : szC (QC.ofQ (1 / uval)) ≤ 2 * Householder.qZ t N + 7 := by
      rw [szC_ofQ_hh]
      have h1 := szQ_div_le 1 uval
      rw [szQ_one] at h1
      omega
    have c6 : ∑ x : Fin N, (cMul (v x) (QC.ofQ (1 / uval)) + cRnd b (v x * QC.ofQ (1 / uval)) +
        cN x.val N + cN x.val 1) ≤ 4 * N * qK t N := by
      have h := finset_sum_le
        (fun x : Fin N => cMul (v x) (QC.ofQ (1 / uval)) + cRnd b (v x * QC.ofQ (1 / uval)) +
          cN x.val N + cN x.val 1)
        (4 * qK t N) fun x => by
          have hvx_sz : szC (v x) ≤ Householder.qZ t N :=
            szC_qZ (by omega) (hv x) (by rw [hMm]; linarith only [hNr])
          have hm : cMul (v x) (QC.ofQ (1 / uval)) ≤ qK t N := cMul_qK (by omega) (by omega)
          have hmul_sz : szC (v x * QC.ofQ (1 / uval)) ≤ 30 * Householder.qZ t N + 77 := by
            have h1 := szC_mul_le_hh (v x) (QC.ofQ (1 / uval))
            omega
          have hr : cRnd b (v x * QC.ofQ (1 / uval)) ≤ qK t N := by
            unfold cRnd qK cU
            exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
          have hi1 : cN x.val N ≤ qK t N := (cN_mono (le_of_lt x.2) le_rfl).trans hcNN
          have hi2 : cN x.val 1 ≤ qK t N := (cN_mono (le_of_lt x.2) hN1).trans hcNN
          omega
      simpa [mul_comm, mul_left_comm, mul_assoc] using h
    have hnorm : (normColWithC b v).cost ≤ (9 * N + 3) * qK t N + sqB (qW t N) := by
      have hfull := normColWithC_cost_le_full b v
      change (normColWithC b v).cost ≤
        (∑ i : Fin N, ((normSqC (v i)).cost + cN (i.val + 1) 1)) +
        (Householder.sumQC ((List.finRange N).map fun i => QC.normSq (v i))).cost +
        (sqrtGC b Sval).cost + cQ uval 0 + cQ 1 uval + cN N N +
        ∑ x : Fin N, (cMul (v x) (QC.ofQ (1 / uval)) + cRnd b (v x * QC.ofQ (1 / uval)) +
          cN x.val N + cN x.val 1) at hfull
      have e1 : (9 * N + 3) * qK t N =
          4 * N * qK t N + N * qK t N + qK t N + qK t N + qK t N + 4 * N * qK t N := by ring
      omega
    refine hnorm.trans ?_
    unfold stepB
    have hNle : 9 * N + 3 ≤ 10 * N ^ 2 + 14 * N + 20 := by omega
    have h1 : (9 * N + 3) * qK t N ≤ (10 * N ^ 2 + 14 * N + 20) * qK t N :=
      Nat.mul_le_mul_right _ hNle
    omega
  have : NeZero (hhLayoutC n p).val.N := ⟨by rw [hlay.hN]; exact (Nat.two_pow_pos n).ne'⟩
  have hrefl_sum :
      (∑ j : Fin N,
        (cN j.val 1 + cN (hhLayoutC n p).val.N (j.val + 1) +
         (normColWithC (hhLayoutC n p).val.b
           (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
             ⟨N - (j.val + 1), by have := j.2; omega⟩)).cost +
         (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
           (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
           (normColWithC (hhLayoutC n p).val.b
             (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
               ⟨N - (j.val + 1), by have := j.2; omega⟩)).val).cost +
         cN (j.val + 1) 1)) ≤
      (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * N ^ 3 * M ^ 5 := by
    have heach : ∀ j : Fin N,
        cN j.val 1 + cN (hhLayoutC n p).val.N (j.val + 1) +
         (normColWithC (hhLayoutC n p).val.b
           (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
             ⟨N - (j.val + 1), by have := j.2; omega⟩)).cost +
         (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
           (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
           (normColWithC (hhLayoutC n p).val.b
             (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
               ⟨N - (j.val + 1), by have := j.2; omega⟩)).val).cost +
         cN (j.val + 1) 1 ≤
        (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * N ^ 2 * M ^ 5 := by
      intro j
      have hc1 : cN j.val 1 ≤ 2 ^ 16 * M ^ 2 :=
        (cN_mono (le_trans (le_of_lt j.2) hNB) hB1).trans hcN_le
      have hc2 : cN (hhLayoutC n p).val.N (j.val + 1) ≤ 2 ^ 16 * M ^ 2 := by
        rw [hlay.hN]
        exact (cN_mono hNB (le_trans j.2 hNB)).trans hcN_le
      have hc3 : cN (j.val + 1) 1 ≤ 2 ^ 16 * M ^ 2 :=
        (cN_mono (le_trans j.2 hNB) hB1).trans hcN_le
      have hidx : cN j.val 1 + cN (hhLayoutC n p).val.N (j.val + 1) + cN (j.val + 1) 1 ≤
          2 ^ 18 * N ^ 2 * M ^ 5 := by
        have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
        calc cN j.val 1 + cN (hhLayoutC n p).val.N (j.val + 1) + cN (j.val + 1) 1
            ≤ 2 ^ 16 * M ^ 2 + 2 ^ 16 * M ^ 2 + 2 ^ 16 * M ^ 2 :=
              Nat.add_le_add (Nat.add_le_add hc1 hc2) hc3
          _ = 3 * 2 ^ 16 * M ^ 2 := by ring
          _ ≤ 2 ^ 18 * M ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
          _ ≤ 2 ^ 18 * (N ^ 2 * M ^ 5) :=
              Nat.mul_le_mul_left _ (le_trans hM2_le_M5 (Nat.le_mul_of_pos_left _ h1N2))
          _ = 2 ^ 18 * N ^ 2 * M ^ 5 := by ring
      have hcol : (normColWithC (hhLayoutC n p).val.b
            (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
              ⟨N - (j.val + 1), by have := j.2; omega⟩)).cost ≤ 2 ^ 43 * N ^ 2 * M ^ 5 := by
        rw [hlay.hb, hqr_val]
        exact (hcol_each ⟨N - (j.val + 1), by have := j.2; omega⟩).trans
          (Nat.mul_le_mul_left _ hM3_le_M5)
      have hsc :
          (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
            (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
            (normColWithC (hhLayoutC n p).val.b
              (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
                ⟨N - (j.val + 1), by have := j.2; omega⟩)).val).cost ≤
          2 * 25 ^ 5 * Dense.cGenX * N ^ 2 * M ^ 5 := by
        rw [hcol_val j, hlay.hQnN, hlay.hQn1, hlay.hBnE, hlay.hprecE, hlay.hbPE]
        have hbd := (hhVecsComp_approx_of_bounds n p Uin hVspec (σ := j.succ) (Fin.succ_ne_zero j)).2
        have h1 := denseScanC_cost_le N e b _ hfp (hhVecsComp n p Uin j.succ) hbd
        rw [hclogN] at h1
        have hW : n + e + b + 1 ≤ 25 * M := by dsimp only [e, b, M]; unfold hhNormB hhE; omega
        have hN_le_N2 : N ≤ N ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right N hN1
        calc _ ≤ 2 * Dense.cGenX * N * (n + e + b + 1) ^ 5 := h1
          _ ≤ 2 * Dense.cGenX * N * (25 * M) ^ 5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 5)
          _ = 2 * 25 ^ 5 * Dense.cGenX * N * M ^ 5 := by ring
          _ ≤ 2 * 25 ^ 5 * Dense.cGenX * N ^ 2 * M ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN_le_N2)
      have esum : (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * N ^ 2 * M ^ 5 =
          2 ^ 18 * N ^ 2 * M ^ 5 + 2 ^ 43 * N ^ 2 * M ^ 5 + 2 * 25 ^ 5 * Dense.cGenX * N ^ 2 * M ^ 5 := by ring
      omega
    calc _ ≤ ∑ _j : Fin N, ((2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * N ^ 2 * M ^ 5) :=
            Finset.sum_le_sum fun j _ => heach j
      _ = (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * N ^ 3 * M ^ 5 := by simp; ring
  -- 4. Gate-assembly cost: `≤ 2^33 * N^3 * M^5`
  let reflsC := buildListC (hhLayoutC n p).val.N fun j =>
    let σ := j.val + 1
    let colIdx : Fin (hhLayoutC n p).val.N := ⟨(hhLayoutC n p).val.N - σ, by have := j.2; omega⟩
    let col := normColWithC (hhLayoutC n p).val.b
      (fun i : Fin (hhLayoutC n p).val.N => (qrRunC (hhLayoutC n p).val.t Ulay).val.V i colIdx)
    let sc := denseScanC (hhLayoutC n p).val.N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1
      (hhLayoutC n p).val.BnE (flagPowsC (hhLayoutC n p).val.bFE).val
      (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE col.val
    ⟨(σ, sc.val.1, sc.val.2.1, sc.val.2.2),
     cN j.val 1 + cN (hhLayoutC n p).val.N σ + col.cost + sc.cost⟩
  have hrefls_cost_eq :
      reflsC.cost =
      ∑ j : Fin N,
        (cN j.val 1 + cN (hhLayoutC n p).val.N (j.val + 1) +
         (normColWithC (hhLayoutC n p).val.b
           (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
             ⟨N - (j.val + 1), by have := j.2; omega⟩)).cost +
         (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
           (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
           (normColWithC (hhLayoutC n p).val.b
             (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
               ⟨N - (j.val + 1), by have := j.2; omega⟩)).val).cost +
         cN (j.val + 1) 1) := by
    dsimp only [reflsC]
    rw [buildListC_cost]
    dsimp only [Ulay]
    simp only [(hh_col_cast n p Uin _).2, hh_scan_cast n p Uin]
    have h1 := sum_fin_cast hlay.hN fun j : Fin N =>
      cN j.val 1 + cN (hhLayoutC n p).val.N (j.val + 1) +
      (normColWithC (hhLayoutC n p).val.b
        (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
          ⟨N - (j.val + 1), by have := j.2; omega⟩)).cost +
      (denseScanC N (hhLayoutC n p).val.QnN (hhLayoutC n p).val.Qn1 (hhLayoutC n p).val.BnE
        (flagPowsC (hhLayoutC n p).val.bFE).val (hhLayoutC n p).val.precE (hhLayoutC n p).val.bPE
        (normColWithC (hhLayoutC n p).val.b
          (fun i => (qrRunC (hhLayoutC n p).val.t Uin).val.V i
            ⟨N - (j.val + 1), by have := j.2; omega⟩)).val).cost +
      cN (j.val + 1) 1
    simpa only [Fin.val_cast] using h1
  have hrefls_eq :
      reflsC.val = (List.finRange N).map fun j =>
        (j.val + 1, valid N e (hhVecsComp n p Uin j.succ),
          denseRows N e (hhVecsComp n p Uin j.succ), N) := by
    dsimp only [reflsC]
    rw [buildListC_val]
    dsimp only [Ulay]
    simp only [hh_scan_cast n p Uin]
    exact map_finRange_cast' hlay.hN _ _ fun j => by
      rw [hcol_val (Fin.cast hlay.hN j), hlay.hQnN, hlay.hQn1, hlay.hBnE, hlay.hprecE, hlay.hbPE,
        denseScanC_val _ _ _ hfp]
      rfl
  have hcirc_cost :
      (hhBoolCircFromRowsC n p (hhLayoutC n p).val hlay.hN reflsC.val
        (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
          (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val).cost ≤ 2 ^ 33 * N ^ 3 * M ^ 5 :=
    (hhBoolCircFromRowsC_cost_le n p (hhLayoutC n p).val hlay (hhVecsComp n p Uin) _ reflsC.val hrefls_eq).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hN2_le_N3) hM3_le_M5)
  -- 5. Serialization cost with explicit counter-decrement and low-bit comparison charges: `≤ 2^37 * N^3 * M^5`
  have hcirc_val :
      (hhBoolCircFromRowsC n p (hhLayoutC n p).val hlay.hN reflsC.val
        (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
          (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val).val =
      hhBoolCircOf n p (hhVecsComp n p Uin)
        (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
          (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val :=
    hhBoolCircFromRowsC_val n p (hhLayoutC n p).val hlay (hhVecsComp n p Uin) _ reflsC.val hrefls_eq
  have hser_cost :
      (emitLocalC (hhLayoutC n p).val.width
        (hhBoolCircFromRowsC n p (hhLayoutC n p).val hlay.hN reflsC.val
          (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
            (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val).val).cost ≤
      2 ^ 37 * N ^ 3 * M ^ 5 := by
    rw [hlay.hwidth, hcirc_val]
    set v := hhWidth n p
    have hv3 : 3 ≤ v := by unfold v hhWidth RandomSubcubic.EvaluateBit.width; omega
    have hfit : nRawHH n p + hhCircLen n p < 2 ^ v := by
      have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (nRawHH n p + hhCircLen n p + 1)
      have h2 : 2 ^ Nat.clog 2 (nRawHH n p + hhCircLen n p + 1) ≤ 2 ^ v :=
        Nat.pow_le_pow_right (by norm_num) (by unfold v hhWidth RandomSubcubic.EvaluateBit.width; omega)
      omega
    set gs := hhBoolCircOf n p (hhVecsComp n p Uin)
      (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
        (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val
    have hlen : gs.length = hhCircLen n p := hhBoolCircOf_length n p _ _
    have hreads : ∀ g ∈ gs, g.Reads (2 ^ v) := by
      intro g hg
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hg
      have hw := hhBoolCircOf_wf n p (hhVecsComp n p Uin) _ j hj
      have hlt : nRawHH n p + j < 2 ^ v := by rw [hlen] at hj; omega
      cases hgx : gs[j] with
      | const _ => trivial
      | not a => rw [hgx] at hw; exact lt_trans hw hlt
      | and a b => rw [hgx] at hw; exact ⟨lt_trans hw.1 hlt, lt_trans hw.2 hlt⟩
      | xor a b => rw [hgx] at hw; exact ⟨lt_trans hw.1 hlt, lt_trans hw.2 hlt⟩
    have hser := emitLocalC_cost_le v hv3 gs hreads
    rw [hlen] at hser
    have hvL : v ≤ 30 * M := by have := hhWidth_le n p; omega
    have hcBv : Gen.cB v ≤ 14884 * M ^ 2 := by
      unfold Gen.cB
      have h1 : 2 * v + 1 ≤ 61 * M := by omega
      calc 4 * (2 * v + 1) ^ 2 ≤ 4 * (61 * M) ^ 2 := by gcongr
        _ = 14884 * M ^ 2 := by ring
    have hgc : 2 * v * (4 * Gen.cB v + 3) + 3 * (4 * Gen.cB 3 + 3) ≤ 2 ^ 22 * M ^ 3 := by
      have hc3 : 3 * (4 * Gen.cB 3 + 3) = 2361 := by unfold Gen.cB; norm_num
      have h1 : 2 * v * (4 * Gen.cB v + 3) ≤ (60 * M) * (59539 * M ^ 2) := by
        apply Nat.mul_le_mul (by omega)
        have hM2 : 1 ≤ M ^ 2 := Nat.one_le_pow 2 M hM1
        omega
      have hM3 : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hM1
      calc 2 * v * (4 * Gen.cB v + 3) + 3 * (4 * Gen.cB 3 + 3)
          ≤ (60 * M) * (59539 * M ^ 2) + 2361 := by rw [hc3]; omega
        _ = 3572340 * M ^ 3 + 2361 := by ring
        _ ≤ 3574701 * M ^ 3 := by omega
        _ ≤ 2 ^ 22 * M ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
    calc (emitLocalC v gs).cost
        ≤ hhCircLen n p * (2 * v * (4 * Gen.cB v + 3) + 3 * (4 * Gen.cB 3 + 3)) := hser
      _ ≤ (20000 * N ^ 2 * M) * (2 ^ 22 * M ^ 3) := Nat.mul_le_mul (hhCircLen_le n p) hgc
      _ = 20000 * 2 ^ 22 * N ^ 2 * M ^ 4 := by ring
      _ ≤ 2 ^ 37 * N ^ 2 * M ^ 4 := by
          have : 20000 * 2 ^ 22 ≤ 2 ^ 37 := by norm_num
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
      _ ≤ 2 ^ 37 * N ^ 3 * M ^ 5 := by
          have h1 : 2 ^ 37 * N ^ 2 ≤ 2 ^ 37 * N ^ 3 := Nat.mul_le_mul_left _ hN2_le_N3
          exact Nat.mul_le_mul h1 hM4_le_M5
  -- Combine all seven stages into `cHHCompile * N^3 * M^5`
  unfold hhCompileC
  dsimp only
  change (hhLayoutC n p).cost + (flagPowsC (hhLayoutC n p).val.bFE).cost +
      (qrRunC (hhLayoutC n p).val.t Ulay).cost +
      (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
        (qrRunC (hhLayoutC n p).val.t Ulay).val.M).cost +
      reflsC.cost +
      (hhBoolCircFromRowsC n p (hhLayoutC n p).val hlay.hN reflsC.val
        (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
          (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val).cost +
      (emitLocalC (hhLayoutC n p).val.width
        (hhBoolCircFromRowsC n p (hhLayoutC n p).val hlay.hN reflsC.val
          (hhPhasesWithC n p (hhLayoutC n p).val hlay.hN hlay.hbPE
            (qrRunC (hhLayoutC n p).val.t Ulay).val.M).val).val).cost ≤
      cHHCompile * N ^ 3 * M ^ 5
  rw [hrefls_cost_eq]
  have hsum_num : 2 ^ 25 + 2 ^ 21 + 2 ^ 43 + 2 ^ 18 + 2 ^ 43 + 2 ^ 18 + 2 ^ 33 + 2 ^ 37 ≤ 2 ^ 45 := by
    norm_num
  have hsum_gx : 25 ^ 5 + 2 * 25 ^ 5 ≤ 2 ^ 25 := by norm_num
  set K := N ^ 3 * M ^ 5
  have htot :
      2 ^ 25 * K + 2 ^ 21 * K + 2 ^ 43 * K + (25 ^ 5 * Dense.cGenX + 2 ^ 18) * K +
        (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * K + 2 ^ 33 * K + 2 ^ 37 * K ≤
      cHHCompile * K := by
    have hlhs :
        2 ^ 25 * K + 2 ^ 21 * K + 2 ^ 43 * K + (25 ^ 5 * Dense.cGenX + 2 ^ 18) * K +
          (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * K + 2 ^ 33 * K + 2 ^ 37 * K =
        ((2 ^ 25 + 2 ^ 21 + 2 ^ 43 + 2 ^ 18 + 2 ^ 43 + 2 ^ 18 + 2 ^ 33 + 2 ^ 37) +
          (25 ^ 5 + 2 * 25 ^ 5) * Dense.cGenX) * K := by ring
    rw [hlhs]
    refine Nat.mul_le_mul_right K ?_
    unfold cHHCompile
    have h1 := Nat.mul_le_mul_right Dense.cGenX hsum_gx
    exact Nat.add_le_add hsum_num h1
  have h0 : 2 ^ 25 * N ^ 3 * M ^ 5 = 2 ^ 25 * K := by dsimp only [K]; ring
  have h0b : 2 ^ 21 * N ^ 3 * M ^ 5 = 2 ^ 21 * K := by dsimp only [K]; ring
  have h1 : 2 ^ 43 * N ^ 3 * M ^ 5 = 2 ^ 43 * K := by dsimp only [K]; ring
  have h2 : (25 ^ 5 * Dense.cGenX + 2 ^ 18) * N ^ 3 * M ^ 5 =
      (25 ^ 5 * Dense.cGenX + 2 ^ 18) * K := by dsimp only [K]; ring
  have h3 : (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * N ^ 3 * M ^ 5 =
      (2 ^ 43 + 2 ^ 18 + 2 * 25 ^ 5 * Dense.cGenX) * K := by dsimp only [K]; ring
  have h4 : 2 ^ 33 * N ^ 3 * M ^ 5 = 2 ^ 33 * K := by dsimp only [K]; ring
  have h5 : 2 ^ 37 * N ^ 3 * M ^ 5 = 2 ^ 37 * K := by dsimp only [K]; ring
  have h6 : cHHCompile * N ^ 3 * M ^ 5 = cHHCompile * K := by dsimp only [K]; ring
  have hsum7 := Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add hlay_cost hfp_cost) hqr_cost)
          hph_cost)
        hrefl_sum)
      hcirc_cost)
    hser_cost
  rw [h0, h0b, h1, h2, h3, h4, h5] at hsum7
  rw [h6]
  exact hsum7.trans htot

/-- **Complete elementary-gate Householder synthesis theorem (Proposition G.1)**:
unifies the target-independent elementary-gate (`H, T, T†, CNOT`) oracle circuit (`4 * 2^n + 2`
queries, `O(n + p)` qubits, `O(2^n * (n + p + 1) * (ℓ_w + 1))` elementary gates, accuracy `2^{-p}`
under input error `2^{-p}/(64 N^2)` on the `2^{-hhT n p}` grid), its raw-wire flat straight-line
Boolean oracle circuit `hhBoolCirc n p Uin` (`O(N^2 (n + p + 1))` gates), its indexed bit-cost
evaluator (`Refined.BitEval.evalBits`, `≤ 10^8 N^2 (n + p + 1)^2` bit ops), and its counted
classical compiler `hhCompileC n p Uin` (`≤ cHHCompile * N^3 * (n + p + 1)^5` operand-length-weighted `Exec.Cnt` arithmetic cost), all acting
on the EXACT SAME quantum circuit and raw-wire Boolean oracle `wordFn (gHH n p (hhVecsComp n p Uin) (hhPhases n p Uin))`. -/
theorem householder_elementary_complete (hRz : RzSynth) :
    ∃ (c : ℝ) (k : ℕ), ∀ (n p : ℕ), 1 ≤ p →
      ∃ circ : List (EOp Unit 1 (WHH n p)),
        EOps.looks circ = 4 * 2 ^ n + 2 ∧
        (∀ t tgt, EOp.look t tgt ∈ circ →
          tgt = respEmb (WDL (2 ^ n) (hhE n p) ⊕ PRef (2 ^ n) (hhE n p))
            (KD (2 ^ n) (hhE n p)) (Fin (n + 2))) ∧
        Fintype.card (WHH n p) ≤ 500000 * (n + p + 1) ∧
        EOps.gates circ ≤
          4 * 10 ^ 7 * 2 ^ n * K₂ (2 ^ n) (hhE n p) *
            (⌈c * (Real.logb 2 (10 * (8 * hhE n p + 44) * 2 ^ hhE n p) + 1) ^ k⌉₊ + 1) ∧
        ∀ (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ), U ∈ unitaryGroup (Fin (2 ^ n)) ℂ →
          ∀ (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC),
            (∀ i j, ‖QC.toC (Uin i j) - U i j‖ ≤
              (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) →
            (∀ i j, ∃ a b : ℤ, (Uin i j).re = a / 2 ^ hhT n p ∧ (Uin i j).im = b / 2 ^ hhT n p) →
          let oracleFn := wordFn (gHH n p (hhVecsComp n p Uin) (hhPhases n p Uin))
          let v := hhWidth n p
          let compiled := hhCompileC n p Uin
          ‖EOps.eval (qWord oracleFn) circ * hhEmbL n p - hhEmbL n p * U‖ ≤ (1 / 2 : ℝ) ^ p ∧
          compiled.val = IBC.serial v (hhBoolCirc n p Uin) ∧
          compiled.cost ≤ cHHCompile * (2 ^ n) ^ 3 * (n + p + 1) ^ 5 ∧
          (hhBoolCirc n p Uin).length ≤ 20000 * (2 ^ n) ^ 2 * (n + p + 1) ∧
          ∀ q_in,
            let ev := Refined.BitEval.evalBits v (hhCircLen n p)
              (List.ofFn (rawBitsHH n p q_in)) compiled.val
            ev.val = oracleFn q_in ∧
            ev.cost ≤ 10 ^ 8 * (2 ^ n) ^ 2 * (n + p + 1) ^ 2 := by
  obtain ⟨c, k, hSyn⟩ := householder_elementary_synthesis hRz
  refine ⟨c, k, fun n p hp => ?_⟩
  obtain ⟨circ, hLooks, hTgt, hCard, hGates, hAcc⟩ := hSyn n p hp
  refine ⟨circ, hLooks, hTgt, hCard, hGates, fun U hU Uin hin hgrid => ?_⟩
  -- Reconstruct `hVspec` for `hhVecsComp_approx_of_bounds`
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have h2n1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hp1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hh0 : (0 : ℝ) ≤ (1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2 := by positivity
  have hδ : ‖cm Uin - U‖ ≤ (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) := by
    have h := frobenius_entry_bound (X := cm Uin - U) hh0 (fun i j => by
      rw [Matrix.sub_apply, cm_apply]; exact hin i j)
    refine h.trans (le_of_eq ?_); rw [Fintype.card_fin]; push_cast; ring
  have hδ4 : (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) ≤ 1 / 4 := by
    have e1 : (2 : ℝ) ^ n * ((1 / 64) * (1 / 2 : ℝ) ^ p / ((2 : ℝ) ^ n) ^ 2) =
        (1 / 64) * (1 / 2 : ℝ) ^ p / 2 ^ n := by field_simp
    rw [e1, div_le_iff₀ h2n]; nlinarith
  have ht : 2 ^ 10 * ((2 ^ n : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ hhT n p ≤ 1 / 4 := by
    unfold hhT; push_cast
    rw [_root_.one_div_pow, ← pow_mul, mul_one_div, div_le_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ 10 * 2 ^ (n * 2) * 4 = 2 ^ (n * 2 + 12) := by ring
    have h2 : (2 : ℝ) ^ (n * 2 + 12) ≤ 2 ^ (p + 3 * n + 16) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨_, hVspec, _⟩ := qrRun_spec Uin hU hδ hδ4 ht
  have hy_approx : ∀ σ, σ ≠ 0 →
      ∑ x, ‖QC.toC (hhVecsComp n p Uin σ x) - hhNormVecs n p Uin σ x‖ ^ 2 ≤
        ((1 / 2 : ℝ) ^ hhE n p / 10) ^ 2 :=
    fun σ hσ => (hhVecsComp_approx_of_bounds n p Uin hVspec (σ := σ) hσ).1
  refine ⟨hAcc U hU Uin hin (hhVecsComp n p Uin) hy_approx,
    hhCompileC_val n p Uin,
    hhCompileC_cost_le n p U hU Uin hin hgrid,
    by rw [hhBoolCirc, hhBoolCircOf_length]; exact hhCircLen_le n p,
    fun q_in => by
      dsimp only
      rw [hhCompileC_val n p Uin]
      exact hhBoolCircOf_bitEval n p (hhVecsComp n p Uin) (hhPhases n p Uin) q_in⟩

end CompileCost

end MinorCov

end LinearQuerySynthesis
