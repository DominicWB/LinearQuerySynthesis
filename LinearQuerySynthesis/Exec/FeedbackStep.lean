/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Phase

/-!
# The executable reduction step

One step of the classical point evaluation: from a supplied dyadic matrix `V'` and a phase point
`z`, compute the row permutation and the rounded child matrix `F̃ ≈ F_{V'}(Z(z))`.

* `permRowsQ π V'`: the rows of `V'` permuted, `cm (permRowsQ π V') = P_π⁻¹ V'`.
* `neuIter b C X n`: the rounded iteration `H ← C + X H` from `H = 0`.
* `feedbackQ b n W Z̃ = rnd(A' + B' Z̃ H_n)` with `X = D' Z̃`, `C = C'`.
* `childQ`: the rounded child matrix of a supplied matrix at a phase point, with the precision
  parameters chosen from the target accuracy `2^{-t}`.
* `feedbackQ_err`: the computed update is within `20‖Z̃ - Z‖ + (17/16)²((5/8)^n·3 + (8/3)ω) + ω'`
  of `F_{W'}(Z)` (phase rounding, truncation and rounding).
* **`reduceStep_spec`**: for every unitary `U` with `‖V' - U‖ ≤ e ≤ 1/16` (`d ≥ 256`,
  `s = ⌊d/128⌋`, phase grid `M = 2^K`), the executable permutation `π` of `V'` satisfies
  `‖D(P_π⁻¹ U)‖ ≤ 1/2`, and the rounded child matrix satisfies
  `‖F̃ - F_{P_π⁻¹ U}(Z(z))‖ ≤ 16e + 2^{-t}`.

The comparison follows the permutation the evaluator actually chose: it is proved to
give a contracting block for the exact matrix, and nothing is claimed about what an exact row
selection would choose.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

variable {k s : ℕ}

/-- The rows of `V'` permuted by `π`. -/
def permRowsQ (π : Equiv.Perm (Fin k ⊕ Fin s)) (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC :=
  fun x y => V' (π x) y

theorem cm_permRowsQ (π : Equiv.Perm (Fin k ⊕ Fin s))
    (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    cm (permRowsQ π V') = permMat π⁻¹ * cm V' := by
  ext x y
  rw [permMat_mul_apply, inv_inv]
  rfl

/-- The rounded iteration `H ← C + X H` from `H = 0`. -/
def neuIter (b : ℕ) (C : QArr s k) (X : QArr s s) : ℕ → QArr s k
  | 0 => QArr.ofMat 0
  | n + 1 =>
    let H := neuIter b C X n
    QArr.ofMat (rndM b (C.get + X.get * H.get))

theorem neuIter_err {C : QArr s k} {X : QArr s s}
    {Hs : Matrix (Fin s) (Fin k) ℂ} (hX : ‖cm X.get‖ ≤ 5 / 8) (hH : Hs = cm C.get + cm X.get * Hs)
    (b : ℕ) :
    ∀ n, ‖cm (neuIter b C X n).get - Hs‖ ≤
      (5 / 8 : ℝ) ^ n * ‖Hs‖ + 8 / 3 * ((s + k) * (1 / 2) ^ b) := by
  set ω : ℝ := (s + k) * (1 / 2) ^ b
  have hω : 0 ≤ ω := by positivity
  intro n
  induction n with
  | zero =>
    have : cm (neuIter b C X 0).get = 0 := by
      simp only [neuIter, QArr.get_ofMat]; exact cm_zero
    rw [this, zero_sub, norm_neg, pow_zero, one_mul]
    linarith
  | succ n ih =>
    set Hn := (neuIter b C X n).get
    have hstep : (neuIter b C X (n + 1)).get = rndM b (C.get + X.get * Hn) := by
      simp only [neuIter, QArr.get_ofMat, Hn]
    rw [hstep]
    have hr := rndM_err b (C.get + X.get * Hn)
    simp only [Fintype.card_fin] at hr
    have e : cm (C.get + X.get * Hn) - Hs = cm X.get * (cm Hn - Hs) := by
      rw [cm_add, cm_mul]
      conv_lhs => rw [hH]
      rw [Matrix.mul_sub]; abel
    calc ‖cm (rndM b (C.get + X.get * Hn)) - Hs‖
        ≤ ‖cm (rndM b (C.get + X.get * Hn)) - cm (C.get + X.get * Hn)‖ +
            ‖cm (C.get + X.get * Hn) - Hs‖ := by
          have := norm_add_le (cm (rndM b (C.get + X.get * Hn)) - cm (C.get + X.get * Hn))
            (cm (C.get + X.get * Hn) - Hs)
          rwa [sub_add_sub_cancel] at this
      _ ≤ ω + 5 / 8 * ((5 / 8 : ℝ) ^ n * ‖Hs‖ + 8 / 3 * ω) := by
          refine add_le_add hr ?_
          rw [e]
          refine (norm_mul_le' _ _).trans ?_
          exact mul_le_mul hX ih (norm_nonneg _) (by norm_num)
      _ = (5 / 8 : ℝ) ^ (n + 1) * ‖Hs‖ + 8 / 3 * ω := by ring

/-- The rounded feedback update `F̃ = rnd(A' + B' Z̃ H_n)`, `H ← C' + D' Z̃ H`. -/
def feedbackQ (b n : ℕ) (W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC)
    (Zt : QArr s s) : QArr k k :=
  let X := QArr.ofMat (W.toBlocks₂₂ * Zt.get)
  let H := neuIter b (QArr.ofMat W.toBlocks₂₁) X n
  let BZ := QArr.ofMat (W.toBlocks₁₂ * Zt.get)
  QArr.ofMat (rndM b (W.toBlocks₁₁ + BZ.get * H.get))

/-- **The rounded feedback update is accurate**. -/
theorem feedbackQ_err {W : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC}
    {Zt : QArr s s} {Z : Matrix (Fin s) (Fin s) ℂ} (hZ : ‖Z‖ ≤ 1)
    (hB : ‖blkB (cm W)‖ ≤ 17 / 16) (hC : ‖blkC (cm W)‖ ≤ 17 / 16) (hD : ‖blkD (cm W)‖ ≤ 9 / 16)
    (hZt : ‖cm Zt.get - Z‖ ≤ 1 / 16) (b n : ℕ) :
    ‖cm (feedbackQ b n W Zt).get - feedback (cm W) Z‖ ≤
      20 * ‖cm Zt.get - Z‖ + (17 / 16) ^ 2 * ((5 / 8 : ℝ) ^ n * 3 + 8 / 3 * ((s + k) * (1 / 2) ^ b)) +
        (k + k) * (1 / 2) ^ b := by
  set A := blkA (cm W)
  set Bc := blkB (cm W)
  set Cc := blkC (cm W)
  set Dc := blkD (cm W)
  set Zc := cm Zt.get
  have hZc : ‖Zc‖ ≤ 17 / 16 := by have := norm_sub_norm_le Zc Z; linarith
  have hX : ‖Dc * Zc‖ ≤ 5 / 8 := by
    refine (norm_mul_le' _ _).trans ?_
    nlinarith [norm_nonneg Dc, norm_nonneg Zc]
  have hX1 : ‖Dc * Zc‖ < 1 := by linarith
  set Hs := (1 - Dc * Zc)⁻¹ * Cc with hHs
  have hfix : Hs = Cc + (Dc * Zc) * Hs := by
    conv_lhs => rw [hHs, inv_one_sub_eq hX1]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hHn : ‖Hs‖ ≤ 3 := by
    have h1 := norm_inv_one_sub_le hX1
    have h2 : (1 - ‖Dc * Zc‖)⁻¹ ≤ 8 / 3 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖Hs‖ ≤ ‖(1 - Dc * Zc)⁻¹‖ * ‖Cc‖ := norm_mul_le' _ _
      _ ≤ 8 / 3 * (17 / 16) := by
          apply mul_le_mul (h1.trans h2) hC (norm_nonneg _) (by norm_num)
      _ ≤ 3 := by norm_num
  -- the iteration
  have hXc : cm (QArr.ofMat (W.toBlocks₂₂ * Zt.get)).get = Dc * Zc := by
    rw [QArr.get_ofMat, cm_mul]; rfl
  have hCc : cm (QArr.ofMat W.toBlocks₂₁).get = Cc := by rw [QArr.get_ofMat]; rfl
  have hit := neuIter_err (C := QArr.ofMat W.toBlocks₂₁) (X := QArr.ofMat (W.toBlocks₂₂ * Zt.get))
    (Hs := Hs) (by rw [hXc]; exact hX) (by rw [hXc, hCc]; exact hfix) b n
  set H := (neuIter b (QArr.ofMat W.toBlocks₂₁) (QArr.ofMat (W.toBlocks₂₂ * Zt.get)) n).get
  -- the final product and rounding
  have hfin : (feedbackQ b n W Zt).get = rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H) := by
    simp only [feedbackQ, QArr.get_ofMat, H]
  rw [hfin]
  have hr := rndM_err b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H)
  simp only [Fintype.card_fin] at hr
  have hval : cm (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H) = A + Bc * Zc * cm H := by
    rw [cm_add, cm_mul, cm_mul]; rfl
  have hFt : A + Bc * Zc * Hs = A + Bc * Zc * (1 - Dc * Zc)⁻¹ * Cc := by
    rw [hHs, Matrix.mul_assoc (Bc * Zc)]
  have hBZ : ‖Bc * Zc‖ ≤ (17 / 16) ^ 2 := by
    refine (norm_mul_le' _ _).trans ?_
    rw [sq]; exact mul_le_mul hB hZc (norm_nonneg _) (by norm_num)
  have hph := phase_rounding_bound hZ hB hC hD hZt
  -- assemble
  have hω : (0 : ℝ) ≤ 8 / 3 * ((s + k) * (1 / 2) ^ b) := by positivity
  have hit' : ‖cm H - Hs‖ ≤ (5 / 8 : ℝ) ^ n * 3 + 8 / 3 * ((s + k) * (1 / 2) ^ b) := by
    refine hit.trans ?_
    have : (5 / 8 : ℝ) ^ n * ‖Hs‖ ≤ (5 / 8) ^ n * 3 :=
      mul_le_mul_of_nonneg_left hHn (by positivity)
    linarith
  have hmid : ‖(A + Bc * Zc * cm H) - (A + Bc * Zc * Hs)‖ ≤
      (17 / 16) ^ 2 * ((5 / 8 : ℝ) ^ n * 3 + 8 / 3 * ((s + k) * (1 / 2) ^ b)) := by
    rw [add_sub_add_left_eq_sub, ← Matrix.mul_sub]
    exact (norm_mul_le' _ _).trans (mul_le_mul hBZ hit' (norm_nonneg _) (by positivity))
  have hfb : feedback (cm W) Z = A + Bc * Z * (1 - Dc * Z)⁻¹ * Cc := rfl
  have hfb' : ‖(A + Bc * Zc * Hs) - feedback (cm W) Z‖ ≤ 20 * ‖Zc - Z‖ := by
    rw [hFt, hfb, add_sub_add_left_eq_sub]
    exact hph
  calc ‖cm (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H)) - feedback (cm W) Z‖
      ≤ ‖cm (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H)) -
            cm (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H)‖ +
          (‖(A + Bc * Zc * cm H) - (A + Bc * Zc * Hs)‖ +
            ‖(A + Bc * Zc * Hs) - feedback (cm W) Z‖) := by
        rw [hval]
        have h1 := norm_add_le (cm (rndM b (W.toBlocks₁₁ + (W.toBlocks₁₂ * Zt.get) * H)) -
          (A + Bc * Zc * cm H)) ((A + Bc * Zc * cm H) - feedback (cm W) Z)
        have h2 := norm_add_le ((A + Bc * Zc * cm H) - (A + Bc * Zc * Hs))
          ((A + Bc * Zc * Hs) - feedback (cm W) Z)
        rw [sub_add_sub_cancel] at h1 h2
        linarith
    _ ≤ (k + k) * (1 / 2) ^ b + ((17 / 16) ^ 2 * ((5 / 8 : ℝ) ^ n * 3 +
          8 / 3 * ((s + k) * (1 / 2) ^ b)) + 20 * ‖Zc - Z‖) := by
        gcongr
    _ = _ := by ring

/-- The precision parameters of one reduction step for the target accuracy `2^{-t}`. -/
def stepBits (k s t : ℕ) : ℕ := t + 5 + Nat.clog 2 (k + s)

def stepIters (t : ℕ) : ℕ := 2 * (t + 4)

def phaseBits (s K t : ℕ) : ℕ := t + 2 * K + 11 + Nat.clog 2 s

variable {L : ℕ}

/-- A matrix on `Fin k ⊕ Fin s`, stored through `Fin (k + s)`. -/
def sumArr (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) : QArr (k + s) (k + s) :=
  QArr.ofMat (Matrix.of fun i j => M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))

/-- The view of a stored matrix on `Fin k ⊕ Fin s`. -/
def sumView (A : QArr (k + s) (k + s)) : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC :=
  fun x y => A.get (finSumFinEquiv x) (finSumFinEquiv y)

@[simp] theorem sumView_sumArr (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) :
    sumView (sumArr M) = M := by
  funext x y
  simp [sumView, sumArr]

/-- **The rounded child matrix** of a supplied matrix `V'` with row permutation `π` at the
phase point `z` of the grid `M = 2^K`, to accuracy `2^{-t}`. -/
def childQ (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (π : Equiv.Perm (Fin k ⊕ Fin s))
    (K P t : ℕ) (z : Grid (2 ^ K) L) : QArr k k :=
  let W := sumArr (permRowsQ π V')
  feedbackQ (stepBits k s t) (stepIters t) (sumView W) (phaseQ (phaseBits s K t) K P z)

theorem step_params (k s K t : ℕ) :
    9 ≤ phaseBits s K t ∧
    (4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t) ≤ 1 / 8 ∧
    20 * (s * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t))) +
      (17 / 16) ^ 2 * ((5 / 8 : ℝ) ^ stepIters t * 3 +
        8 / 3 * ((s + k) * (1 / 2) ^ stepBits k s t)) +
      (k + k) * (1 / 2) ^ stepBits k s t ≤ (1 / 2) ^ t ∧
    s * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t)) ≤ 1 / 16 := by
  set cs := Nat.clog 2 s
  set cd := Nat.clog 2 (k + s)
  have hs : (s : ℝ) ≤ 2 ^ cs := by exact_mod_cast Nat.le_pow_clog (by norm_num) s
  have hd : ((k + s : ℕ) : ℝ) ≤ 2 ^ cd := by exact_mod_cast Nat.le_pow_clog (by norm_num) (k + s)
  have hks : (k : ℝ) + s ≤ 2 ^ cd := by push_cast at hd; exact hd
  have hpb : phaseBits s K t = t + 2 * K + 11 + cs := rfl
  have hsb : stepBits k s t = t + 5 + cd := rfl
  have h2t : (0 : ℝ) < (1 / 2) ^ t := by positivity
  -- the phase term: `s 4^K 30 2^{-(t + 2K + 11 + cs)} ≤ 2^{-t}/64`
  have hph : (s : ℝ) * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t)) ≤ (1 / 2) ^ t / 64 := by
    rw [hpb]
    have e : (2 ^ cs : ℝ) * (4 ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs))) =
        30 / 2048 * (1 / 2) ^ t := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow,
        show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
      ring
    calc (s : ℝ) * ((4 : ℝ) ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs)))
        ≤ 2 ^ cs * (4 ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs))) := by gcongr
      _ = 30 / 2048 * (1 / 2) ^ t := e
      _ ≤ (1 / 2) ^ t / 64 := by nlinarith
  have hph1 : (4 : ℝ) ^ K * (30 * (1 / 2) ^ phaseBits s K t) ≤ 1 / 8 := by
    rw [hpb]
    have e : (4 : ℝ) ^ K * (30 * (1 / 2) ^ (t + 2 * K + 11 + cs)) =
        30 / 2048 * ((1 / 2) ^ t * (1 / 2) ^ cs) := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow, inv_pow,
        show (4 : ℝ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      field_simp
      ring
    rw [e]
    have h1 : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ cs ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : (0 : ℝ) ≤ (1 / 2) ^ cs := by positivity
    nlinarith [mul_le_mul h1 h2 h3 (by norm_num : (0 : ℝ) ≤ 1)]
  -- the truncation term: `(5/8)^{2(t+4)} ≤ 2^{-(t+4)}`
  have htr : (5 / 8 : ℝ) ^ stepIters t ≤ (1 / 2) ^ t / 16 := by
    rw [stepIters, pow_mul]
    have : (5 / 8 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num
    calc ((5 / 8 : ℝ) ^ 2) ^ (t + 4) ≤ (1 / 2) ^ (t + 4) := pow_le_pow_left₀ (by norm_num) this _
      _ = (1 / 2) ^ t / 16 := by rw [pow_add]; norm_num; ring
  -- the rounding terms: `(k + s) 2^{-(t + 5 + cd)} ≤ 2^{-t}/32`
  have hro : ((k : ℝ) + s) * (1 / 2) ^ stepBits k s t ≤ (1 / 2) ^ t / 32 := by
    rw [hsb]
    have e : (2 ^ cd : ℝ) * (1 / 2) ^ (t + 5 + cd) = (1 / 2) ^ t / 32 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, inv_pow]
      field_simp
      ring
    calc ((k : ℝ) + s) * (1 / 2) ^ (t + 5 + cd) ≤ 2 ^ cd * (1 / 2) ^ (t + 5 + cd) := by gcongr
      _ = _ := e
  have hro' : ((k : ℝ) + k) * (1 / 2) ^ stepBits k s t ≤ 2 * ((1 / 2) ^ t / 32) := by
    have : ((k : ℝ) + k) ≤ 2 * ((k : ℝ) + s) := by
      have : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      linarith
    have h0 : (0 : ℝ) ≤ (1 / 2) ^ stepBits k s t := by positivity
    nlinarith
  have hro'' : ((s : ℝ) + k) * (1 / 2) ^ stepBits k s t ≤ (1 / 2) ^ t / 32 := by
    rw [add_comm (s : ℝ)]; exact hro
  refine ⟨by rw [hpb]; omega, hph1, ?_, ?_⟩
  · nlinarith
  · refine hph.trans ?_
    have : (1 / 2 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-- **One executable reduction step**. Let `V'` be a supplied Gaussian rational
matrix on `Fin k ⊕ Fin s` with `d = k + s ≥ 256` and `s = ⌊d/128⌋`, `U` a unitary with
`‖V' - U‖ ≤ e ≤ 1/16`, `π` the executable row permutation of `V'`, and `z` a point of the
phase grid `M = 2^K`. Then the exact block contracts, `‖D(P_π⁻¹ U)‖ ≤ 1/2`, and the rounded child
matrix is within `16e + 2^{-t}` of the exact child target `F_{P_π⁻¹ U}(Z(z))`. -/
theorem reduceStep_spec (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s)
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : U ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ) {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16)
    (K P t : ℕ) (z : Grid (2 ^ K) L) :
    ‖blkD (permMat (execPerm V' dflt)⁻¹ * U)‖ ≤ 1 / 2 ∧
      ‖cm (childQ V' (execPerm V' dflt) K P t z).get -
          feedback (permMat (execPerm V' dflt)⁻¹ * U) (gridPhase P z)‖ ≤ 16 * e + (1 / 2) ^ t := by
  set π := execPerm V' dflt
  have hD := execPerm_spec V' dflt hd hs (norm_le_one_of_mem_unitaryGroup hU) hUe he1
  refine ⟨hD, ?_⟩
  set W := permMat π⁻¹ * U
  have hW : W ∈ unitaryGroup (Fin k ⊕ Fin s) ℂ := Submonoid.mul_mem _ (permMat_mem_unitaryGroup _) hU
  have hW1 : ‖W‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hW
  have hWe : ‖cm (permRowsQ π V') - W‖ ≤ e := by
    rw [cm_permRowsQ, ← Matrix.mul_sub]
    exact norm_mul_le_of_norm_le_one
      (norm_le_one_of_mem_unitaryGroup (permMat_mem_unitaryGroup _)) hUe
  have hZ : gridPhase P z ∈ unitaryGroup (Fin s) ℂ := gridPhase_mem_unitaryGroup P z
  have hZ1 : ‖gridPhase (s := s) P z‖ ≤ 1 := norm_le_one_of_mem_unitaryGroup hZ
  -- the blocks of the computed matrix
  have hWn : ‖cm (permRowsQ π V')‖ ≤ 17 / 16 := by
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
  obtain ⟨hpb, hph1, htot, hph16⟩ := step_params k s K t
  have hZt := phaseQ_err (s := s) hpb hph1 P z
  have hcomp := feedbackQ_err (W := permRowsQ π V') hZ1 hB hC hDn (hZt.trans hph16)
    (stepBits k s t) (stepIters t)
  have hpert := feedback_perturbation hW hD hZ hWe he1
  have hchild : childQ V' π K P t z = feedbackQ (stepBits k s t) (stepIters t) (permRowsQ π V')
      (phaseQ (phaseBits s K t) K P z) := by
    simp only [childQ, sumView_sumArr]
  have hcomp' : ‖cm (childQ V' π K P t z).get - feedback (cm (permRowsQ π V')) (gridPhase P z)‖ ≤
      (1 / 2) ^ t := by
    rw [hchild]
    refine hcomp.trans (le_trans ?_ htot)
    have := mul_le_mul_of_nonneg_left hZt (by norm_num : (0 : ℝ) ≤ 20)
    linarith
  calc ‖cm (childQ V' π K P t z).get - feedback W (gridPhase P z)‖
      ≤ ‖cm (childQ V' π K P t z).get - feedback (cm (permRowsQ π V')) (gridPhase P z)‖ +
          ‖feedback (cm (permRowsQ π V')) (gridPhase P z) - feedback W (gridPhase P z)‖ := by
        have := norm_add_le (cm (childQ V' π K P t z).get -
          feedback (cm (permRowsQ π V')) (gridPhase P z))
          (feedback (cm (permRowsQ π V')) (gridPhase P z) - feedback W (gridPhase P z))
        rwa [sub_add_sub_cancel] at this
    _ ≤ (1 / 2) ^ t + 16 * e := add_le_add hcomp' hpert
    _ = 16 * e + (1 / 2) ^ t := by ring

end Exec

end LinearQuerySynthesis
