import LinearQuerySynthesis.CircuitSynthesis
import LinearQuerySynthesis.Consistency.InputPromiseCore

/-! # Theorem A.1: the manuscript's input tolerance and the 16-recurrence -/

/-! ## Declarations -/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

open Matrix Exec

/-- The level tolerance `a 16^{-i} + r 32^{-i}/16`. -/
noncomputable def sT (a r : ℝ) (i : ℕ) : ℝ := a * (1 / 16) ^ i + r * (1 / 32) ^ i / 16

theorem sT_nonneg {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (i : ℕ) : 0 ≤ sT a r i := by
  unfold sT; positivity

theorem sT_le_cap {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (i : ℕ) : sT a r i ≤ a + r / 16 := by
  unfold sT
  have h1 : ((1 : ℝ) / 16) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) / 32) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : a * (1 / 16) ^ i ≤ a := mul_le_of_le_one_right ha h1
  have h4 : r * (1 / 32) ^ i ≤ r := mul_le_of_le_one_right hr h2
  linarith

/-- **One step of the recursion**: `16 · sT (i+1) + 2^{-(Dτ + 5(i+1))} ≤ sT i` when
`2^{-Dτ} ≤ r`. -/
theorem sT_step {a r : ℝ} {Dτ : ℕ} (hr : (1 / 2 : ℝ) ^ Dτ ≤ r) (i : ℕ) :
    16 * sT a r (i + 1) + (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) ≤ sT a r i := by
  have e : (1 / 2 : ℝ) ^ (Dτ + 5 * (i + 1)) = (1 / 2 : ℝ) ^ Dτ * (1 / 32) ^ (i + 1) := by
    rw [pow_add, pow_mul]; norm_num
  have h0 : (0 : ℝ) ≤ (1 / 32) ^ (i + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h0
  rw [e]
  unfold sT
  rw [pow_succ, pow_succ] at *
  linarith

/-- The package's level tolerance `r 17^{-i}` is within `sT (15r/16) r i`. -/
theorem sT_17_le {r : ℝ} (hr : 0 ≤ r) (i : ℕ) : r * (1 / 17) ^ i ≤ sT (15 / 16 * r) r i := by
  have key : ((1 : ℝ) / 17) ^ i ≤ 15 / 16 * (1 / 16) ^ i + (1 / 32) ^ i / 16 := by
    induction i with
    | zero => norm_num
    | succ i ih =>
      have hx : (0 : ℝ) ≤ (1 / 16) ^ i := by positivity
      have hy : (0 : ℝ) ≤ (1 / 32) ^ i := by positivity
      have hxy : ((1 : ℝ) / 32) ^ i ≤ (1 / 16) ^ i :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) i
      rw [pow_succ, pow_succ, pow_succ]
      linarith
  have := mul_le_mul_of_nonneg_left key hr
  unfold sT
  linarith

namespace Prm

variable (n p : ℕ)

/-- The input allowance `a = δ/(16 (L+1)²)`. -/
noncomputable def aW : ℝ := δ n p / (16 * ((L n p : ℝ) + 1) ^ 2)

/-- The largest level error: `capW = aW + τ₀/16`. -/
noncomputable def capW : ℝ := aW n p + τ₀ n p / 16

/-- **The operator-norm input tolerance** `aW 16^{-J} + τ₀ 32^{-J}/16`. -/
noncomputable def tolW : ℝ := sT (aW n p) (τ₀ n p) (J n)

/-- The manuscript's local block-error allowance `η = 2^{-p}/(128 (J+1))`
(Eq. `localtolerancechoice`). -/
noncomputable def etaMs : ℝ := (1 / 2 : ℝ) ^ p / (128 * ((J n : ℝ) + 1))

/-- The manuscript's visit cutoff `L = max{1, ⌈log₂(1/η)/2⌉}` (Eq. `visitcutoffchoice`). -/
noncomputable def LMs : ℕ := max 1 ⌈Real.logb 2 (1 / etaMs n p) / 2⌉₊

/-- The manuscript's matrix allowance `e_mat = min{1/16, η/(2¹² (L+1)² max{1, L_q})}` with the
manuscript's `η`, `L` and `q = 26` (Eq. `matrixallowance`). -/
noncomputable def eMat : ℝ :=
  min (1 / 16) (etaMs n p / (2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 * max 1 (ampLip 26)))

/-- The manuscript's input tolerance `τ = 16^{-(J+1)} e_mat` (Eq. `uniformroundoff`). -/
noncomputable def tauMs : ℝ := (1 / 16) ^ (J n + 1) * eMat n p

theorem L1sq_pos : (0 : ℝ) < ((L n p : ℝ) + 1) ^ 2 := by positivity

theorem one_le_L1sq : (1 : ℝ) ≤ ((L n p : ℝ) + 1) ^ 2 := by
  have : (0 : ℝ) ≤ L n p := Nat.cast_nonneg _
  nlinarith

theorem aW_nonneg : 0 ≤ aW n p := by
  have := (ok n p).hδ
  unfold aW; positivity

/-- `2 (L+1)² aW = δ/8`. -/
theorem aW_budget : 2 * ((L n p : ℝ) + 1) ^ 2 * aW n p = δ n p / 8 := by
  have := L1sq_pos n p
  unfold aW; field_simp; ring

/-- `τ₀ ≤ aW / 2`. -/
theorem τ₀_le_aW : τ₀ n p ≤ aW n p / 2 := by
  have h := (ok n p).hτL
  have hp := L1sq_pos n p
  unfold aW
  rw [div_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem aW_le : aW n p ≤ δ n p / 16 := by
  have h1 := one_le_L1sq n p
  have hδ := (ok n p).hδ
  unfold aW
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem capW_nonneg : 0 ≤ capW n p := by
  have := aW_nonneg n p; have := (ok n p).hτ₀; unfold capW; linarith

/-- `2 (L+1)² capW ≤ δ/8 + δ/256`. -/
theorem capW_budget : 2 * ((L n p : ℝ) + 1) ^ 2 * capW n p ≤ δ n p / 8 + δ n p / 256 := by
  have h1 := aW_budget n p
  have h2 := (ok n p).hτL
  unfold capW
  nlinarith

theorem capW_le_δ : capW n p ≤ δ n p / 8 := by
  have h1 := aW_le n p
  have h2 := τ₀_le_aW n p
  have := aW_nonneg n p
  unfold capW; linarith

theorem capW_le : capW n p ≤ 1 / 16 := by
  have h := ok n p
  have := capW_le_δ n p
  have := h.hδη; have := h.hη1; have := h.hδ
  linarith

/-- The record budget at the level error `capW`: `δ + 2 (L+1)² capW ≤ η/8`. -/
theorem capW_δτ : δ n p + 2 * ((L n p : ℝ) + 1) ^ 2 * capW n p ≤ η n p / 8 := by
  have h := ok n p
  have := capW_budget n p
  have := h.hδη; have := h.hδ
  linarith

theorem capW_3 : 2 * ((L n p : ℝ) + 1) ^ 2 * capW n p ≤ 1 / 3 := by
  have h := ok n p
  have := capW_budget n p
  have := h.hδη; have := h.hδ; have := h.hη1
  linarith

theorem tolW_pos : 0 < tolW n p := by
  have h1 := aW_nonneg n p
  have h2 : 0 < τ₀ n p := by unfold τ₀; positivity
  unfold tolW sT
  positivity

theorem sT_le_capW (i : ℕ) : sT (aW n p) (τ₀ n p) i ≤ capW n p :=
  sT_le_cap (aW_nonneg n p) (ok n p).hτ₀ i

theorem sT_le_sixteenth (i : ℕ) : sT (aW n p) (τ₀ n p) i ≤ 1 / 16 :=
  (sT_le_capW n p i).trans (capW_le n p)

/-- The level tolerances at the parameters of `Prm`: `16 · sT (c+1) + 2^{-(Dτ + 5(c+1))} ≤ sT c`. -/
theorem sT_stepW (c : ℕ) :
    16 * sT (aW n p) (τ₀ n p) (c + 1) + (1 / 2 : ℝ) ^ (D n p + 2 * lam n p + 13 + 5 * (c + 1)) ≤
      sT (aW n p) (τ₀ n p) c :=
  sT_step (Dτ := D n p + 2 * lam n p + 13) (le_refl _) c

/-- The package's operator tolerance `τ₀ 17^{-J}` is within `tolW`. -/
theorem tolIn_le_tolW : tolIn n p ≤ tolW n p := by
  have h0 := (ok n p).hτ₀
  have h1 := sT_17_le h0 (J n)
  have h2 := τ₀_le_aW n p
  have h3 : (0 : ℝ) ≤ (1 / 16) ^ J n := by positivity
  have h4 : 15 / 16 * τ₀ n p * (1 / 16) ^ J n ≤ aW n p * (1 / 16) ^ J n :=
    mul_le_mul_of_nonneg_right (by linarith [aW_nonneg n p]) h3
  unfold tolIn tolW
  unfold sT at h1 ⊢
  linarith

/-- The entrywise promise of the package: `2^{-799(n+p+1)} ≤ tolW`. -/
theorem pow_le_tolW : (1 / 2 : ℝ) ^ (799 * (n + p + 1)) ≤ tolW n p :=
  (pow_le_tolIn n p).trans (tolIn_le_tolW n p)

theorem etaMs_pos : 0 < etaMs n p := by unfold etaMs; positivity

/-- The package's `η = 2^{-(p+1)}/(256 (J+1))` is a quarter of the manuscript's. -/
theorem η_eq : η n p = etaMs n p / 4 := by
  unfold η ε etaMs
  rw [pow_succ]
  field_simp
  ring

/-- `4^L ≥ 1/η` for the manuscript's `L` (as used after Eq. `visitcutoffchoice`), in integers. -/
theorem four_pow_LMs : 128 * (J n + 1) * 2 ^ p ≤ 4 ^ LMs n p := by
  have hη := etaMs_pos n p
  have hinv : 1 / etaMs n p = ((128 * (J n + 1) * 2 ^ p : ℕ) : ℝ) := by
    unfold etaMs
    rw [one_div_div, _root_.one_div_pow, div_div_eq_mul_div, div_one]
    push_cast
    ring
  have hx : Real.logb 2 (1 / etaMs n p) ≤ (2 * LMs n p : ℕ) := by
    have h1 := Nat.le_ceil (Real.logb 2 (1 / etaMs n p) / 2)
    have h2 : (⌈Real.logb 2 (1 / etaMs n p) / 2⌉₊ : ℝ) ≤ LMs n p := by
      exact_mod_cast le_max_right 1 _
    push_cast
    linarith
  have h3 : (2 : ℝ) ^ Real.logb 2 (1 / etaMs n p) ≤ (2 : ℝ) ^ ((2 * LMs n p : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast, hinv] at h3
  have h4 : ((128 * (J n + 1) * 2 ^ p : ℕ) : ℝ) ≤ ((4 ^ LMs n p : ℕ) : ℝ) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact_mod_cast h3
  exact_mod_cast h4

/-- The package's `L` is at most `2 (L_ms + 1) - 1`. -/
theorem L_succ_le : L n p + 1 ≤ 2 * (LMs n p + 1) := by
  have h4 := four_pow_LMs n p
  have e4 : 4 ^ LMs n p = 2 ^ (2 * LMs n p) := by rw [pow_mul]; norm_num
  rw [e4] at h4
  have hJ : J n + 1 ≤ 2 ^ (2 * LMs n p) := by
    have : 1 ≤ 128 * 2 ^ p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc J n + 1 ≤ 128 * (J n + 1) * 2 ^ p := by nlinarith
      _ ≤ _ := h4
  have hp : 2 ^ (p + 7) ≤ 2 ^ (2 * LMs n p) := by
    have : 1 ≤ J n + 1 := by omega
    calc 2 ^ (p + 7) = 128 * 1 * 2 ^ p := by ring
      _ ≤ 128 * (J n + 1) * 2 ^ p := by gcongr
      _ ≤ _ := h4
  have hc : cJ n ≤ 2 * LMs n p := Nat.clog_le_of_le_pow hJ
  have hp' : p + 7 ≤ 2 * LMs n p := (Nat.pow_le_pow_iff_right (by norm_num)).1 hp
  have hL : L n p = (p + 10 + cJ n) / 2 := rfl
  omega

theorem eMat_pos : 0 < eMat n p := by
  have := etaMs_pos n p
  unfold eMat
  refine lt_min (by norm_num) ?_
  have : (0 : ℝ) < max 1 (ampLip 26) := lt_of_lt_of_le one_pos (le_max_left _ _)
  positivity

theorem tauMs_pos : 0 < tauMs n p := by
  have := eMat_pos n p
  unfold tauMs; positivity

/-- `e_mat ≤ 16 aW`: the manuscript's matrix allowance is within the allowance proved here. -/
theorem eMat_le : eMat n p ≤ 16 * aW n p := by
  have hA0 : 0 ≤ ampLip 26 := Finset.sum_nonneg fun m _ => by positivity
  set A := ampLip 26 with hA
  set m := max 1 A with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmA : A ≤ m := le_max_right _ _
  have he := etaMs_pos n p
  set e := etaMs n p with he_def
  have hLL : ((L n p : ℝ) + 1) ≤ 2 * ((LMs n p : ℝ) + 1) := by exact_mod_cast L_succ_le n p
  have hL0 : (0 : ℝ) < (L n p : ℝ) + 1 := by positivity
  have hM0 : (0 : ℝ) < (LMs n p : ℝ) + 1 := by positivity
  have hsq : ((L n p : ℝ) + 1) ^ 2 ≤ 4 * ((LMs n p : ℝ) + 1) ^ 2 := by nlinarith
  have hη : η n p = e / 4 := η_eq n p
  have e2 : 16 * aW n p = δ n p / ((L n p : ℝ) + 1) ^ 2 := by
    unfold aW; field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  unfold eMat
  rw [← hA, ← hm]
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
  -- `e/(2^12 (L'+1)² m) (L+1)² ≤ δ = min(η/16, 8η/(A+1))`
  have hX : e / (2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 * m) * ((L n p : ℝ) + 1) ^ 2 ≤
      e / (2 ^ 10 * m) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : e * ((L n p : ℝ) + 1) ^ 2 * (2 ^ 10 * m) ≤ e * (4 * ((LMs n p : ℝ) + 1) ^ 2) * (2 ^ 10 * m) := by
      gcongr
    nlinarith
  refine hX.trans ?_
  unfold δ
  rw [← hA, hη]
  refine le_min ?_ ?_
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **The manuscript's `τ = 16^{-(J+1)} e_mat` is within the tolerance proved here.** -/
theorem tauMs_le_tolW : tauMs n p ≤ tolW n p := by
  have h1 := eMat_le n p
  have h0 := (ok n p).hτ₀
  have h3 : (0 : ℝ) ≤ (1 / 16) ^ J n := by positivity
  have h4 : (0 : ℝ) ≤ τ₀ n p * (1 / 32) ^ J n / 16 := by positivity
  have h5 := mul_le_mul_of_nonneg_left h1 h3
  unfold tauMs tolW sT
  rw [pow_succ]
  linarith

/-- The operator promise `tolW` from the promise in the entries of the package. -/
theorem tolW_of_entry (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hU : ∀ i j, ‖(Uin i j).toC - U i j‖ ≤ (1 / 2 : ℝ) ^ (800 * (n + p + 1))) :
    ‖Exec.cm (inQC n p Uin) - U‖ ≤ tolW n p :=
  (tolIn_of_entry n p U Uin hU).trans (tolIn_le_tolW n p)

/-- The operator promise `tolW` from the manuscript's promise `‖U_in - U‖ ≤ τ`. -/
theorem tolW_of_tauMs {U Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hU : ‖Uq - U‖ ≤ tauMs n p) : ‖Uq - U‖ ≤ tolW n p :=
  hU.trans (tauMs_le_tolW n p)

/-- The operator promise `tolW` from the manuscript's promise in the coordinates: errors at most
`τ/(2N)` in each real and imaginary coordinate. -/
theorem tolW_of_coord (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p)))
    (hU : ∀ i j, |((Uin i j).toC - U i j).re| ≤ tauMs n p / (2 * 2 ^ n) ∧
      |((Uin i j).toC - U i j).im| ≤ tauMs n p / (2 * 2 ^ n)) :
    ‖Exec.cm (inQC n p Uin) - U‖ ≤ tolW n p :=
  (norm_le_of_coord_le (tauMs_pos n p).le fun i j => by
    have := hU i j
    rw [Matrix.sub_apply]
    push_cast
    exact this).trans (tauMs_le_tolW n p)

/-- The top-level form of the promise. -/
theorem top_norm_tolW {Uq : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC}
    {U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hU : ‖cm Uq - U‖ ≤ tolW n p) :
    ‖cm (toTopQ n Uq) - toTop n U‖ ≤ sT (aW n p) (τ₀ n p) (J n) := by
  have htop : cm (toTopQ n Uq) - toTop n U = (cm Uq - U).submatrix (topEquiv n) (topEquiv n) := by
    ext i j; rfl
  rw [htop]
  exact (norm_submatrix_le _ (topEquiv n).injective (topEquiv n).injective).trans hU

end Prm

end LinearQuerySynthesis
