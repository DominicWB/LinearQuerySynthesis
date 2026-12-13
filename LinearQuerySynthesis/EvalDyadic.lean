/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.EvalMain
import LinearQuerySynthesis.Exec.QEval

/-!
# Equal-register synthesis with the executable dyadic evaluator

The precision parameters of the executable evaluator `qTree` are fixed in terms of `n` and `p`
(with `D`, `λ`, `K_M` of `Prm`):

* the angle search runs with `prec = 2D + 20` bits and returns residues modulo `B = 2^{b_B}`,
  `b_B = D + 3`;
* the phase tables `Z̃(z)` inside the column records use `b_Z = D + n + 2K_M + 2λ + 20` bits;
* the path rows inside the column records are rounded to `b_R = D + n + 2λ + 16` bits;
* the child matrices of level `i + 1` are rounded to `2^{-(D_τ + 5(i+1))}`, `D_τ = D + 2λ + 13`,
  so that `τ₀ = 2^{-D_τ}` is the input tolerance of the terminal.

With these, the record budgets of `qTree_good` hold at every level (`theta_budget`,
`sqrt_budget`, `phase_budget`, `round_budget`): every record error is at most
`(π/8 + 1/1024 + 1/64)·2^{-D} + δ/2 + 2(L+1)²τ₀ ≤ η/8`, and the terminal error at most `ν`.

* `Prm.qEval`: the executable evaluator for `n` qubits and precision `p`, on a supplied
  Gaussian-rational matrix.
* **`qEval_goodTop`**: if every entry of the supplied matrix is within `2^{-800(n+p+1)}` of the
  corresponding entry of the unitary `U`, the output of `qEval` meets the tolerances for `U`.
* **`oracle_synthesis_dyadic`**: the circuit `C` and the map `F` of `oracle_synthesis_good`, fed
  with the output of the executable evaluator, implement `U` to diamond-norm error `2^{-p}`.
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis

open Matrix Exec

section Budget

/-- **The phase term of the records**: with `b_B = D + 3` and `prec = 2D + 20`,
`π/2^{b_B} + 2(b_B - 1)·π·28·2^{-prec} ≤ (π/8)·2^{-D} + 2^{-D}/1024`. -/
theorem theta_budget (D : ℕ) :
    Real.pi / 2 ^ (D + 3) + 2 * ((D + 3 - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20))) ≤
      Real.pi / 8 * (1 / 2) ^ D + (1 / 2) ^ D / 1024 := by
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ D := by positivity
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_lt_d2
  have e1 : Real.pi / 2 ^ (D + 3) = Real.pi / 8 * (1 / 2) ^ D := by
    rw [_root_.one_div_pow, pow_add]
    field_simp
    norm_num
  have hDn : D + 2 ≤ 2 ^ (D + 1) := by
    have := Nat.lt_two_pow_self (n := D)
    have e : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
    omega
  have hDr : ((D + 3 - 1 : ℕ) : ℝ) ≤ 2 ^ (D + 1) := by
    rw [show D + 3 - 1 = D + 2 by omega]
    exact_mod_cast hDn
  have e3 : (2 : ℝ) ^ (D + 1) * (1 / 2 : ℝ) ^ (2 * D + 20) = (1 / 2) ^ D / 524288 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
    field_simp
    ring
  have h2 : 2 * ((D + 3 - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20))) ≤
      56 * (Real.pi * ((1 / 2) ^ D / 524288)) := by
    rw [← e3]
    have : (0 : ℝ) ≤ Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20)) := by positivity
    nlinarith
  have h4 : Real.pi * (1 / 2) ^ D ≤ 3.15 * (1 / 2) ^ D := mul_le_mul_of_nonneg_right hpi3.le hu0
  rw [e1]
  linarith

/-- **The angle search parameters**: with `b_B = D + 3` and `prec = 2D + 20`,
`(b_B - 1)·π·28·2^{-prec} ≤ π/8` and `28·2^{-prec} ≤ 1/2`. -/
theorem angle_budget (D : ℕ) :
    ((D + 3 - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20))) ≤ Real.pi / 8 ∧
      28 * (1 / 2 : ℝ) ^ (2 * D + 20) ≤ 1 / 2 := by
  have hpi := Real.pi_pos
  have hu1 : (1 / 2 : ℝ) ^ D ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ D := by positivity
  have hDn : D + 2 ≤ 2 ^ (D + 1) := by
    have := Nat.lt_two_pow_self (n := D)
    have e : 2 ^ (D + 1) = 2 * 2 ^ D := by ring
    omega
  have hDr : ((D + 3 - 1 : ℕ) : ℝ) ≤ 2 ^ (D + 1) := by
    rw [show D + 3 - 1 = D + 2 by omega]
    exact_mod_cast hDn
  have e3 : (2 : ℝ) ^ (D + 1) * (1 / 2 : ℝ) ^ (2 * D + 20) = (1 / 2) ^ D / 524288 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
    field_simp
    ring
  have hv0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * D + 20) := by positivity
  have h1 : (1 : ℝ) ≤ 2 ^ (D + 1) := one_le_pow₀ (by norm_num)
  have hv : (1 / 2 : ℝ) ^ (2 * D + 20) ≤ 1 / 524288 := by
    have : (1 / 2 : ℝ) ^ (2 * D + 20) ≤ 2 ^ (D + 1) * (1 / 2 : ℝ) ^ (2 * D + 20) :=
      le_mul_of_one_le_left hv0 h1
    rw [e3] at this
    linarith
  refine ⟨?_, by linarith⟩
  have h2 : ((D + 3 - 1 : ℕ) : ℝ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20))) ≤
      2 ^ (D + 1) * (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20))) :=
    mul_le_mul_of_nonneg_right hDr (by positivity)
  have e4 : (2 : ℝ) ^ (D + 1) * (Real.pi * (28 * (1 / 2 : ℝ) ^ (2 * D + 20))) =
      28 * Real.pi * ((1 / 2) ^ D / 524288) := by
    rw [← e3]; ring
  have h5 : Real.pi * (1 / 2) ^ D ≤ Real.pi := by nlinarith
  rw [e4] at h2
  linarith

/-- **The interval term of the records**: for `c ≤ 2^{K₁}` and `Q ≥ 8·2^{K₁}/δ²`,
`√(2c/Q) ≤ δ/2`. -/
theorem sqrt_budget {c K₁ Q : ℕ} {δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 2 ^ K₁)
    (hQ : 8 * (2 ^ K₁ : ℝ) / δ ^ 2 ≤ Q) : Real.sqrt (2 * c / Q) ≤ δ / 2 := by
  have hQ0 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hQ
  rw [Real.sqrt_le_left (by positivity), div_le_iff₀ hQ0]
  have hc' : (c : ℝ) ≤ 2 ^ K₁ := by exact_mod_cast hc
  have h8 : 8 * (2 ^ K₁ : ℝ) ≤ Q * δ ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hQ
  nlinarith

theorem sq_le_pow_of_succ_le {L a : ℕ} (hL : L + 1 ≤ 2 ^ (a + 4)) :
    ((L : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ (2 * a + 8) := by
  have : ((L : ℝ) + 1) ≤ 2 ^ (a + 4) := by exact_mod_cast hL
  calc ((L : ℝ) + 1) ^ 2 ≤ (2 ^ (a + 4)) ^ 2 := pow_le_pow_left₀ (by positivity) this 2
    _ = 2 ^ (2 * a + 8) := by ring

/-- **The phase-table term of the records**: with `b_Z = D + n + 2K + 2a + 20` and
`L + 1 ≤ 2^{a+4}`, `(L+1)²·2^n·4^K·30·2^{-b_Z} ≤ 2^{-D}/128`. -/
theorem phase_budget {a n K D L : ℕ} (hL : L + 1 ≤ 2 ^ (a + 4)) :
    ((L : ℝ) + 1) ^ 2 *
        ((2 : ℝ) ^ n * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ (D + n + 2 * K + 2 * a + 20)))) ≤
      (1 / 2) ^ D / 128 := by
  have hL' := sq_le_pow_of_succ_le hL
  have e : (2 : ℝ) ^ (2 * a + 8) *
      ((2 : ℝ) ^ n * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ (D + n + 2 * K + 2 * a + 20)))) =
      30 / 4096 * (1 / 2) ^ D := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow,
      show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring
  have h0 : (0 : ℝ) ≤
      (2 : ℝ) ^ n * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ (D + n + 2 * K + 2 * a + 20))) := by
    positivity
  have hu0 : (0 : ℝ) ≤ (1 / 2) ^ D := by positivity
  calc _ ≤ (2 : ℝ) ^ (2 * a + 8) *
        ((2 : ℝ) ^ n * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ (D + n + 2 * K + 2 * a + 20)))) :=
        mul_le_mul_of_nonneg_right hL' h0
    _ = 30 / 4096 * (1 / 2) ^ D := e
    _ ≤ (1 / 2) ^ D / 128 := by linarith

/-- The phase-table parameters meet the hypotheses of `phaseQ_err`. -/
theorem phase_bits {a n K D : ℕ} :
    9 ≤ D + n + 2 * K + 2 * a + 20 ∧
      (4 : ℝ) ^ K * (30 * (1 / 2) ^ (D + n + 2 * K + 2 * a + 20)) ≤ 1 / 8 := by
  refine ⟨by omega, ?_⟩
  have e : (4 : ℝ) ^ K * (30 * (1 / 2) ^ (D + n + 2 * K + 2 * a + 20)) =
      30 * (1 / 2) ^ (D + n + 2 * a + 20) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow,
      show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
    ring
  rw [e]
  have : (1 / 2 : ℝ) ^ (D + n + 2 * a + 20) ≤ (1 / 2) ^ 20 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  norm_num at this ⊢
  linarith

/-- **The rounding term of the path rows**: with `b_R = D + n + 2a + 16`, `L + 1 ≤ 2^{a+4}` and
`x + y ≤ 2^n`, `(L+1)²·(1 + x + y)·2^{-b_R} ≤ 2^{-D}/128`. -/
theorem round_budget {a n D L x y : ℕ} (hL : L + 1 ≤ 2 ^ (a + 4)) (hxy : x + y ≤ 2 ^ n) :
    ((L : ℝ) + 1) ^ 2 * ((1 + (x : ℝ) + y) * (1 / 2 : ℝ) ^ (D + n + 2 * a + 16)) ≤
      (1 / 2) ^ D / 128 := by
  have hL' := sq_le_pow_of_succ_le hL
  have hc : 1 + (x : ℝ) + y ≤ 2 ^ (n + 1) := by
    have : (x : ℝ) + y ≤ 2 ^ n := by exact_mod_cast hxy
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  have e : (2 : ℝ) ^ (2 * a + 8) * ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (D + n + 2 * a + 16)) =
      (1 / 2) ^ D / 128 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
    field_simp
    ring
  have hv0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (D + n + 2 * a + 16) := by positivity
  have hx0 : (0 : ℝ) ≤ 1 + (x : ℝ) + y := by positivity
  calc _ ≤ (2 : ℝ) ^ (2 * a + 8) * ((2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (D + n + 2 * a + 16)) :=
        mul_le_mul hL' (mul_le_mul_of_nonneg_right hc hv0) (mul_nonneg hx0 hv0) (by positivity)
    _ = _ := e

end Budget


namespace Prm

variable (n p : ℕ)

/-- The precision of the angle search. -/
def prec : ℕ := 2 * D n p + 20

/-- The phase bits of the records, `2^{b_B} = B`. -/
def bB : ℕ := D n p + 3

/-- The bits of the phase tables `Z̃(z)` inside the column records. -/
def bZ : ℕ := D n p + n + 2 * KM n p + 2 * lam n p + 20

/-- The bits of the path rows inside the column records. -/
def bR : ℕ := D n p + n + 2 * lam n p + 16

/-- The exponent of the terminal tolerance, `τ₀ = 2^{-D_τ}`. -/
def Dτ : ℕ := D n p + 2 * lam n p + 13

/-- The supplied matrix seen at the top level. -/
def toTopQ (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) :
    Matrix (Fin (dimR (d₀ n) (s n) (J n))) (Fin (dimR (d₀ n) (s n) (J n))) QC :=
  Uq.submatrix (topEquiv n) (topEquiv n)

/-- **The dyadic evaluator** for `n` qubits and precision `p`: `qTree` with the parameters of
`Prm` on a supplied Gaussian-rational matrix. Executable. -/
def qEval (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) : Tree n p :=
  qTree (L := L n p) (Q n p) (prec n p) (bB n p) (bR n p) (bZ n p) (KM n p) (P n p) (Dτ n p)
    (d₀ n) (ok n p).hd0 (s n) (J n) (toTopQ n Uq)

end Prm


section Main

/-- **The dyadic evaluator meets the tolerances**: for a unitary `U` on `n` qubits and a supplied
Gaussian-rational matrix `Uq` whose entries are within `2^{-800(n+p+1)}` of those of `U`, the
output of the executable evaluator `qEval` is good for `U`. -/
theorem qEval_goodTop (n p : ℕ) (U : unitaryGroup (Fin (2 ^ n)) ℂ)
    (Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (hU' : ∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
      (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    Prm.GoodTop n p (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (Prm.qEval n p Uq) := by
  have h := Prm.ok n p
  -- the input at the top
  have hnorm : ‖cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      (1 / 2 : ℝ) ^ (799 * (n + p + 1)) :=
    entry_tol fun i j => by rw [Matrix.sub_apply]; exact hU' i j
  have htop : cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) =
      (cm Uq - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)).submatrix (Prm.topEquiv n)
        (Prm.topEquiv n) := by
    ext i j; rfl
  have hnorm' : ‖cm (Prm.toTopQ n Uq) - Prm.toTop n (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤
      Prm.τ₀ n p * (1 / 17) ^ Prm.J n := by
    rw [htop]
    exact ((norm_submatrix_le _ (Prm.topEquiv n).injective (Prm.topEquiv n).injective).trans
      hnorm).trans h.htol17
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
  have hτ0 := h.hτ₀
  have hLτ0 : 0 ≤ 2 * ((Prm.L n p : ℝ) + 1) ^ 2 * Prm.τ₀ n p := mul_nonneg (by positivity) hτ0
  have hδτ := h.hδτ
  have hδD := h.hδD
  have hτL := h.hτL
  have hδη := h.hδη
  have hη1 := h.hη1
  have hδ := h.hδ
  obtain ⟨hbZ9, hbZK⟩ := phase_bits (a := Prm.lam n p) (n := n) (K := Prm.KM n p) (D := Prm.D n p)
  refine qTree_good (L := Prm.L n p) (Q := Prm.Q n p) (prec := Prm.prec n p) (bB := Prm.bB n p)
    (bR := Prm.bR n p) (bZ := Prm.bZ n p) (K := Prm.KM n p) (P := Prm.P n p) (Dτ := Prm.Dτ n p)
    (εZ := (2 : ℝ) ^ n * ((4 : ℝ) ^ Prm.KM n p * (30 * (1 / 2) ^ Prm.bZ n p)))
    (τ₀ := Prm.τ₀ n p) (η := Prm.η n p) (ν := Prm.ν n p)
    h.hd0 h.hstep (by unfold Prm.prec; omega) (by unfold Prm.bB; omega)
    (angle_budget (Prm.D n p)).1 (angle_budget (Prm.D n p)).2 ?_ ?_ rfl h.hτ1 ?_ ?_ ?_ ?_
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
    have := h.hτ3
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
    linarith

/-- **Equal-register synthesis with the executable dyadic evaluator**. The oracle circuit `C`
and the map `F` of `oracle_synthesis_good` (at most `4680 n + 106` Boolean queries, register in
`464500 (n + 1) ℓ (n + ⌈log₂(ℓ + 1)⌉)` bits), fed with the output of the executable evaluator
`Prm.qEval n p Uq` on a Gaussian-rational matrix `Uq` whose entries are within `2^{-800(n+p+1)}`
of those of the unitary `U`, implement `ρ ↦ U ρ U†` to diamond-norm error `2^{-p}`. -/
theorem oracle_synthesis_dyadic (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ, ∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
        (∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
          (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
        Channels.HasDiscardedWorkspaceError
          ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
            basisEmb fun u => (u, w₀))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := oracle_synthesis_good n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U Uq hU' =>
    hC U _ (qEval_goodTop n p U Uq hU')⟩

/-- **One circuit for both evaluators**: the same circuit `C` and map `F` serve the exact
evaluator `exEval` on a complex matrix and the executable evaluator `qEval` on a
Gaussian-rational matrix, each with entries within `2^{-800(n+p+1)}` of those of `U`. -/
theorem oracle_synthesis_evaluators (n p : ℕ) :
    ∃ (A Wk : Type) (_ : Fintype A) (_ : DecidableEq A) (_ : Fintype Wk) (_ : DecidableEq Wk)
      (w₀ : Wk) (eR : (A × ZMod 2) × Unit ≃ Fin (2 ^ n) × Wk) (C : OCirc A Unit)
      (F : Prm.Tree n p → A → ZMod 2),
      C.IsUnitary ∧ C.queries ≤ 4680 * n + 106 ∧
      Fintype.card ((A × ZMod 2) × Unit) ≤
        2 ^ (464500 * ((n + 1) * ellN n p * (n + Nat.clog 2 (ellN n p + 1)))) ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
        (∀ U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
          (∀ i j, ‖U' i j - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.exEval n p U'))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) ∧
        (∀ Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC,
          (∀ i j, ‖QC.toC (Uq i j) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) i j‖ ≤
            (1 / 2 : ℝ) ^ (800 * (n + p + 1))) →
          Channels.HasDiscardedWorkspaceError
            ((C.eval (F (Prm.qEval n p Uq))).submatrix eR.symm eR.symm *
              basisEmb fun u => (u, w₀))
            (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ((1 / 2 : ℝ) ^ p)) := by
  obtain ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, hC⟩ := oracle_synthesis_good n p
  exact ⟨A, Wk, iA, jA, iW, jW, w₀, eR, C, F, hCU, hCq, hCw, fun U =>
    ⟨fun U' hU' => hC U _ (exEval_goodTop n p U U' hU'),
      fun Uq hU' => hC U _ (qEval_goodTop n p U Uq hU')⟩⟩

end Main

end LinearQuerySynthesis
