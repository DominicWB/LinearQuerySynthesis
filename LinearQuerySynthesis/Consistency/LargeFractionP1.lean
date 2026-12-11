/-
* `lfAccept_num`: the test of Eq. (H.13) is the sign of the two integers `x1N`, `x2N`.
* `lfStep_G_num`: `G_{j+1} = G_j - x x†` in numerators (scale `2^{2c}`).
* `lfStep_num`: the rounded update of Eq. (H.2) in numerators of `15 R` (scale `2^b`), each a floor
  quotient by `15 D`, `D = 120·2^{b+2c} + σ̂ l̃`, `σ̂ = 1 - 8 acc`.
* `lfInit_num`: `15 R₀ = 128 I`, `G₀ = I`.
* `lfTruth`, `lfAcc_truth`: the values `RrT`, `GrT`, `accT` of the program are the numerators and
  the test of the scan `lfScan`.
-/
import LinearQuerySynthesis.Consistency.LargeFractionDefs

/-! # Appendix H.2: the numerators of one step of the larger-fraction scan -/

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Refined

namespace LFC

open SLC XC Exec Exec.OnePass Exec.LargeFraction

/-! ### Auxiliary identities -/

section P1Aux

variable {s b c : ℕ} {Rr Ri Gr Gi : ℕ → ℕ → ℤ} {Yr Yi : ℕ → ℤ}
  {R Rt G' : Matrix (Fin s) (Fin s) QC} {r : Matrix Unit (Fin s) QC}

/-- Cancelling the factor `15`. -/
theorem lfP1_ofQ15_cancel {z : QC} {x y : ℚ} (h : QC.ofQ 15 * z = ⟨x, y⟩) :
    z = ⟨x / 15, y / 15⟩ := by
  have h1 := congrArg QC.re h
  have h2 := congrArg QC.im h
  simp only [QC.ofQ, QC.mul_re, QC.mul_im] at h1 h2
  apply QC.ext
  · show z.re = x / 15
    rw [← h1]; ring
  · show z.im = y / 15
    rw [← h2]; ring

theorem lfP1_re_ofQ_smul {m n : Type*} (q : ℚ) (M : Matrix m n QC) (i : m) (j : n) :
    ((QC.ofQ q • M) i j).re = q * (M i j).re := by
  simp [Matrix.smul_apply, QC.ofQ]

theorem lfP1_opL_smul (q : ℚ) (M : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    opL (QC.ofQ q • M) r = q * opL M r := by
  rw [opL, opL, Matrix.mul_smul, Matrix.smul_mul, lfP1_re_ofQ_smul]

theorem lfP1_lfT_smul (q : ℚ) (M G : Matrix (Fin s) (Fin s) QC) (r : Matrix Unit (Fin s) QC) :
    lfT (QC.ofQ q • M) G r =
      q * q * (1 / 1024 * opQ M r + 7 / 64 * ((r * M * G * (M * rᴴ)) () ()).re) := by
  rw [lfT, opQ]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, smul_add, smul_smul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, QC.add_re, QC.mul_re, QC.mul_im,
    QC.ofQ]
  rw [Matrix.one_mul, Matrix.mul_assoc (r * M) G]
  ring

theorem lfP1_R_eq (M : Matrix (Fin s) (Fin s) QC) : M = QC.ofQ (1 / 15) • (QC.ofQ 15 • M) := by
  rw [smul_smul]
  have : QC.ofQ (1 / 15) * QC.ofQ 15 = 1 := by
    apply QC.ext <;> norm_num [QC.ofQ]
  rw [this, one_smul]

theorem lfP1_numQ_div (b : ℕ) (n : ℤ) : numQ b ((n : ℚ) / 2 ^ b) = n := by
  rw [numQ, div_mul_cancel₀ _ (by positivity : (2 : ℚ) ^ b ≠ 0), Int.floor_intCast]

theorem lfP1_rr_apply (r : Matrix Unit (Fin s) QC) (a j : Fin s) :
    (rᴴ * r) a j = star (r () a) * r () j := by
  rw [Matrix.mul_apply, Fintype.sum_unique]
  rfl

/-- `R` from the numerators of `15 R`. -/
theorem lfP1_R_apply (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (a j : Fin s) :
    R a j = ⟨(Rr a j : ℚ) / 2 ^ b / 15, (Ri a j : ℚ) / 2 ^ b / 15⟩ := by
  apply lfP1_ofQ15_cancel
  rw [← hR a j, Matrix.smul_apply, smul_eq_mul]

/-- `R r†` from the numerators of `15 R`. -/
theorem lfP1_v_apply (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    (a : Fin s) :
    (R * rᴴ) a () = ⟨(SelC.vrN s Rr Ri Yr Yi a : ℚ) / 2 ^ (b + c) / 15,
      (SelC.viN s Rr Ri Yr Yi a : ℚ) / 2 ^ (b + c) / 15⟩ := by
  apply lfP1_ofQ15_cancel
  rw [← SelC.v_eq hR hY a, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

/-- `l = r R r†` from the numerators of `15 R`. -/
theorem lfP1_opL_eq (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi) :
    opL R r = (SelC.lN s Rr Ri Yr Yi : ℚ) / 2 ^ (b + 2 * c) / 15 := by
  have h := SelC.opL_eq hR hY
  rw [lfP1_opL_smul] at h
  rw [← h]; ring

/-- `z = G' (R̃ r†)` in numerators at scale `2^{b+3c}`. -/
theorem lfP1_gv_apply (hR : SelC.RNum s b Rt Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    (hG : SelC.RNum s (2 * c) G' Gr Gi) (a : Fin s) :
    (G' * (Rt * rᴴ)) a () = ⟨(zrN s Rr Ri Gr Gi Yr Yi a : ℚ) / 2 ^ (b + 3 * c),
      (ziN s Rr Ri Gr Gi Yr Yi a : ℚ) / 2 ^ (b + 3 * c)⟩ := by
  apply QC.ext
  · rw [Matrix.mul_apply, ChildC.re_sum, zrN, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG, SelC.v_eq hR hY]
    simp only [QC.mul_re]
    rw [show (2 : ℚ) ^ (b + 3 * c) = 2 ^ (2 * c) * 2 ^ (b + c) by ring]
    field_simp
  · rw [Matrix.mul_apply, ChildC.im_sum, ziN, ← Fin.sum_univ_eq_sum_range]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hG, SelC.v_eq hR hY]
    simp only [QC.mul_im]
    rw [show (2 : ℚ) ^ (b + 3 * c) = 2 ^ (2 * c) * 2 ^ (b + c) by ring]
    field_simp

/-- `t̃ = Re (r R̃) G' (R̃ r†)` in numerators at scale `2^{2b+4c}`. -/
theorem lfP1_t_eq (hR : SelC.RNum s b Rt Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    (hG : SelC.RNum s (2 * c) G' Gr Gi) :
    ((r * Rt * G' * (Rt * rᴴ)) () ()).re = (tN s Rr Ri Gr Gi Yr Yi : ℚ) / 2 ^ (2 * b + 4 * c) := by
  rw [Matrix.mul_assoc (r * Rt), Matrix.mul_apply, ChildC.re_sum, tN,
    ← Fin.sum_univ_eq_sum_range]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [SelC.p_eq hR hY, lfP1_gv_apply hR hY hG]
  simp only [QC.mul_re]
  rw [show (2 : ℚ) ^ (2 * b + 4 * c) = 2 ^ (b + c) * 2 ^ (b + 3 * c) by ring]
  field_simp

/-- `y†(cI + vG')y` in numerators: `(2^{2c} q̃ + 112 t̃) / (230400·2^{2b+4c})`. -/
theorem lfP1_lfT_eq (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    (hG : SelC.RNum s (2 * c) G' Gr Gi) :
    lfT R G' r = (2 ^ (2 * c) * (SelC.qN s Rr Ri Yr Yi : ℚ) + 112 * (tN s Rr Ri Gr Gi Yr Yi : ℚ)) /
      (230400 * 2 ^ (2 * b + 4 * c)) := by
  rw [lfP1_R_eq R, lfP1_lfT_smul, SelC.opQ_eq hR hY, lfP1_t_eq hR hY hG]
  rw [show (2 : ℚ) ^ (2 * b + 4 * c) = 2 ^ (2 * b + 2 * c) * 2 ^ (2 * c) by ring]
  field_simp
  ring

/-- The first test: `D₋ > 1/64` iff `x1N ≥ 0`. -/
theorem lfP1_test1 (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi) :
    (1 / 64 : ℚ) < lfDm R r ↔ 0 ≤ x1N s b c Rr Ri Yr Yi := by
  have e : lfDm R r - 1 / 64 =
      7 * ((x1N s b c Rr Ri Yr Yi : ℚ) + 1) / (960 * 2 ^ (b + 2 * c)) := by
    rw [lfDm, lfP1_opL_eq hR hY, x1N]
    push_cast
    field_simp
    ring
  rw [← sub_pos, e, div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro h
    have h1 : (0 : ℚ) < (x1N s b c Rr Ri Yr Yi : ℚ) + 1 := by linarith
    have h2 : (0 : ℤ) < x1N s b c Rr Ri Yr Yi + 1 := by exact_mod_cast h1
    omega
  · intro h
    have h1 : (0 : ℚ) ≤ (x1N s b c Rr Ri Yr Yi : ℚ) := by exact_mod_cast h
    linarith

/-- The second test: `y†(cI + vG')y ≤ D₊ D₋` iff `x2N ≥ 0`. -/
theorem lfP1_test2 (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    (hG : SelC.RNum s (2 * c) G' Gr Gi) :
    lfT R G' r ≤ lfDp R r * lfDm R r ↔ 0 ≤ x2N s b c Rr Ri Gr Gi Yr Yi := by
  have hpos : (0 : ℚ) < 230400 * 2 ^ (2 * b + 4 * c) := by positivity
  have e : lfDp R r * lfDm R r - lfT R G' r =
      (x2N s b c Rr Ri Gr Gi Yr Yi : ℚ) / (230400 * 2 ^ (2 * b + 4 * c)) := by
    rw [lfDp, lfDm, lfP1_opL_eq hR hY, lfP1_lfT_eq hR hY hG, x2N]
    push_cast
    rw [show (2 : ℚ) ^ (2 * b + 4 * c) = 2 ^ (b + 2 * c) * 2 ^ (b + 2 * c) by ring]
    field_simp
    ring
  rw [← sub_nonneg, e, le_div_iff₀ hpos, zero_mul]
  exact_mod_cast Iff.rfl

/-- The coefficient of Eq. (H.2): `σ/(1 + σ l) = 15 σ̂ 2^{b+2c} / D`. -/
theorem lfP1_coef_eq (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    {A : Bool} {acc : ℤ} (hacc : acc = if A then 1 else 0) (hD : 0 < DN s b c Rr Ri Yr Yi acc) :
    lfSg A / (1 + lfSg A * opL R r) =
      15 * (1 - 8 * (acc : ℚ)) * 2 ^ (b + 2 * c) / (DN s b c Rr Ri Yr Yi acc : ℚ) := by
  have hD' : (DN s b c Rr Ri Yr Yi acc : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsg : lfSg A = (1 - 8 * (acc : ℚ)) / 8 := by
    rw [hacc]; cases A <;> norm_num [lfSg]
  have h1 : 1 + (1 - 8 * (acc : ℚ)) / 8 * ((SelC.lN s Rr Ri Yr Yi : ℚ) / 2 ^ (b + 2 * c) / 15) =
      (DN s b c Rr Ri Yr Yi acc : ℚ) / (120 * 2 ^ (b + 2 * c)) := by
    rw [DN]; push_cast; field_simp; ring
  rw [hsg, lfP1_opL_eq hR hY, h1]
  field_simp
  ring

/-- The real part of the exact update at scale `2^b`: `(R̃ D - σ̂ P) / (15 D)`. -/
theorem lfP1_pre_re (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    {A : Bool} {acc : ℤ} (hacc : acc = if A then 1 else 0) (hD : 0 < DN s b c Rr Ri Yr Yi acc)
    (lo hi : Fin s) :
    (lfPre R r A lo hi).re * 2 ^ b =
      ((Rr lo hi * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.pN s Rr Ri Yr Yi lo hi : ℤ) : ℚ) /
        ((15 * DN s b c Rr Ri Yr Yi acc : ℤ) : ℚ) := by
  have hD' : (DN s b c Rr Ri Yr Yi acc : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [lfPre, Matrix.sub_apply, QC.sub_re, Matrix.smul_apply, smul_eq_mul, SelC.vv_apply, QC.mul_re,
    lfP1_v_apply hR hY, lfP1_v_apply hR hY, lfP1_R_apply hR, lfP1_coef_eq hR hY hacc hD]
  simp only [QC.ofQ, QC.mul_re, QC.mul_im, QC.star_re, QC.star_im, SelC.pN]
  push_cast
  rw [show (2 : ℚ) ^ (b + 2 * c) = 2 ^ b * 2 ^ c * 2 ^ c by ring,
    show (2 : ℚ) ^ (b + c) = 2 ^ b * 2 ^ c by ring]
  field_simp
  ring

/-- The imaginary part of the exact update at scale `2^b`. -/
theorem lfP1_pre_im (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    {A : Bool} {acc : ℤ} (hacc : acc = if A then 1 else 0) (hD : 0 < DN s b c Rr Ri Yr Yi acc)
    (lo hi : Fin s) :
    (lfPre R r A lo hi).im * 2 ^ b =
      ((Ri lo hi * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.qiN s Rr Ri Yr Yi lo hi : ℤ) :
        ℚ) / ((15 * DN s b c Rr Ri Yr Yi acc : ℤ) : ℚ) := by
  have hD' : (DN s b c Rr Ri Yr Yi acc : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [lfPre, Matrix.sub_apply, QC.sub_im, Matrix.smul_apply, smul_eq_mul, SelC.vv_apply, QC.mul_im,
    lfP1_v_apply hR hY, lfP1_v_apply hR hY, lfP1_R_apply hR, lfP1_coef_eq hR hY hacc hD]
  simp only [QC.ofQ, QC.mul_re, QC.mul_im, QC.star_re, QC.star_im, SelC.qiN]
  push_cast
  rw [show (2 : ℚ) ^ (b + 2 * c) = 2 ^ b * 2 ^ c * 2 ^ c by ring,
    show (2 : ℚ) ^ (b + c) = 2 ^ b * 2 ^ c by ring]
  field_simp
  ring

theorem lfP1_floor_re (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    {A : Bool} {acc : ℤ} (hacc : acc = if A then 1 else 0) (hD : 0 < DN s b c Rr Ri Yr Yi acc)
    (lo hi : Fin s) :
    ⌊(lfPre R r A lo hi).re * 2 ^ b⌋ =
      (Rr lo hi * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.pN s Rr Ri Yr Yi lo hi) /
        (15 * DN s b c Rr Ri Yr Yi acc) := by
  rw [lfP1_pre_re hR hY hacc hD, SelC.floor_div_int _ _ (by omega)]

theorem lfP1_floor_im (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    {A : Bool} {acc : ℤ} (hacc : acc = if A then 1 else 0) (hD : 0 < DN s b c Rr Ri Yr Yi acc)
    (lo hi : Fin s) :
    ⌊(lfPre R r A lo hi).im * 2 ^ b⌋ =
      (Ri lo hi * DN s b c Rr Ri Yr Yi acc - (1 - 8 * acc) * SelC.qiN s Rr Ri Yr Yi lo hi) /
        (15 * DN s b c Rr Ri Yr Yi acc) := by
  rw [lfP1_pre_im hR hY hacc hD, SelC.floor_div_int _ _ (by omega)]

end P1Aux

/-! ## Section definitions (`lfAccept_num`, `lfStep_G_num`, `lfStep_num`, `lfInit_num`) -/

section P1

variable {s b c : ℕ} {R G' : Matrix (Fin s) (Fin s) QC} {r : Matrix Unit (Fin s) QC}
  {Rr Ri Gr Gi : ℕ → ℕ → ℤ} {Yr Yi : ℕ → ℤ}

/-- **Eq. (H.13) is the sign of two integers.** Appendix H, `subsec:fraction`: "accept
`x_j` iff `D_- > β` and `y†(cI + ωG_{j+1})y ≤ D_+ D_-`" with `β = 1/64`, `c = 1/1024`,
`v = α(1-α) = 7/64`, `α = 1/8`. With `15 R`, `G'`, `r` in numerators at scales `2^b`, `2^{2c}`,
`2^c`, the test holds iff `x1N ≥ 0` and `x2N ≥ 0`. No hypothesis beyond the numerator forms. -/
theorem lfAccept_num (hR : SelC.RNum s b (QC.ofQ 15 • R) Rr Ri) (hY : SelC.YNum s c r Yr Yi)
    (hG : SelC.RNum s (2 * c) G' Gr Gi) :
    lfAccept R G' r = true ↔ 0 ≤ x1N s b c Rr Ri Yr Yi ∧ 0 ≤ x2N s b c Rr Ri Gr Gi Yr Yi := by
  rw [lfAccept, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact and_congr (lfP1_test1 hR hY) (lfP1_test2 hR hY hG)

/-- **The update of `G_j` in numerators.** Larger-fraction scan: "`G_{j+1} = G_j - x x†`" (scale `2^{2c}`). -/
theorem lfStep_G_num {ρ : Type*} {X : Matrix ρ (Fin s) QC} {st : LFState ρ s} {i : ρ}
    (hG : SelC.RNum s (2 * c) st.G Gr Gi) (hY : SelC.YNum s c (qrow X i) Yr Yi) :
    SelC.RNum s (2 * c) (lfStep b X st i).G (fun a j => Gr a j - (Yr a * Yr j + Yi a * Yi j))
      (fun a j => Gi a j - (Yr a * Yi j - Yi a * Yr j)) := by
  intro a j
  have h2c : (2 : ℚ) ^ (2 * c) = 2 ^ c * 2 ^ c := by rw [← pow_add, two_mul]
  rw [lfStep_G, Matrix.sub_apply, hG a j, lfP1_rr_apply, hY a, hY j]
  apply QC.ext
  · simp only [QC.sub_re, QC.mul_re, QC.star_re, QC.star_im]
    push_cast
    rw [h2c]
    field_simp
    ring
  · simp only [QC.sub_im, QC.mul_im, QC.star_re, QC.star_im]
    push_cast
    rw [h2c]
    field_simp
    ring

/-- **The rounded update of `R` in numerators of `15 R`.** ms Eq. (H.2) (`eq:stream-update`) with
the downward rounding specified after Eq. (H.13): after the step on row `i` with acceptance bit `acc`, `15 R`
has the numerators `nRe15`, `nIm15` at scale `2^b`. `hD`: the floor quotient is by `15 D`, `D > 0`
(always true in the scan, `lfBounds_copy`). -/
theorem lfStep_num {ρ : Type*} {X : Matrix ρ (Fin s) QC} {st : LFState ρ s} {i : ρ}
    (hR : SelC.RNum s b (QC.ofQ 15 • st.R) Rr Ri) (hY : SelC.YNum s c (qrow X i) Yr Yi) {acc : ℤ}
    (hacc : acc = if lfAccept st.R (st.G - (qrow X i)ᴴ * qrow X i) (qrow X i) then 1 else 0)
    (hD : 0 < DN s b c Rr Ri Yr Yi acc) :
    SelC.RNum s b (QC.ofQ 15 • (lfStep b X st i).R) (nRe15 s b c Rr Ri Yr Yi acc)
      (nIm15 s b c Rr Ri Yr Yi acc) := by
  intro a j
  have hRst : (lfStep b X st i).R =
      hround b (lfPre st.R (qrow X i) (lfAccept st.R (st.G - (qrow X i)ᴴ * qrow X i) (qrow X i))) -
        QC.ofQ (opShift s b) • (1 : Matrix (Fin s) (Fin s) QC) := by
    simp only [lfStep, QArr.get_ofMat]
  have hre := fun lo hi => lfP1_floor_re hR hY hacc hD lo hi
  have him := fun lo hi => lfP1_floor_im hR hY hacc hD lo hi
  rw [hRst, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    QC.ofQ_mul]
  simp only [hround, Matrix.of_apply]
  rcases lt_trichotomy (a : ℕ) (j : ℕ) with h | h | h
  · have hf : a < j := h
    rw [ite_eq_left hf, Matrix.one_apply_ne (Fin.ne_of_lt hf), nRe15, nIm15, ite_eq_left h,
      ite_eq_left h]
    apply QC.ext
    · simp only [rndC, mul_zero, sub_zero]
      rw [SelC.rndQ_num (hre a j)]
      push_cast
      ring
    · simp only [rndC, mul_zero, sub_zero]
      rw [SelC.rndQ_num (him a j)]
      push_cast
      ring
  · have hf : a = j := Fin.ext h
    subst hf
    rw [ite_eq_right (lt_irrefl a), ite_eq_right (lt_irrefl a), Matrix.one_apply_eq, nRe15, nIm15,
      ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _),
      ite_eq_right (lt_irrefl _)]
    apply QC.ext
    · simp only [QC.sub_re, mul_one, QC.ofQ]
      rw [SelC.rndQ_num (hre a a), opShift, div_pow, one_pow]
      push_cast
      field_simp
    · simp only [QC.sub_im, mul_one, QC.ofQ]
      simp
  · have hf : j < a := h
    rw [ite_eq_right (not_lt.2 hf.le), ite_eq_left hf, Matrix.one_apply_ne (Fin.ne_of_gt hf), nRe15,
      nIm15, ite_eq_right (not_lt.2 h.le), ite_eq_left h, ite_eq_right (not_lt.2 h.le),
      ite_eq_left h]
    apply QC.ext
    · simp only [rndC, QC.star_re, mul_zero, sub_zero]
      rw [SelC.rndQ_num (hre j a)]
      push_cast
      ring
    · simp only [rndC, QC.star_im, mul_zero, sub_zero]
      rw [SelC.rndQ_num (him j a)]
      push_cast
      ring

/-- **The start in numerators.** Larger-fraction scan: "Start with `R = b₀⁻¹ I` and `G₀ = I`",
`b₀ = 15/128`: `15 R₀ = 128 I` at scale `2^b`, `G₀ = I` at scale `2^{2c}`. -/
theorem lfInit_num {ρ : Type*} :
    SelC.RNum s b (QC.ofQ 15 • (lfInit : LFState ρ s).R)
        (fun a j => if a = j then 128 * 2 ^ b else 0) (fun _ _ => 0) ∧
      SelC.RNum s (2 * c) (lfInit : LFState ρ s).G (fun a j => if a = j then 2 ^ (2 * c) else 0)
        (fun _ _ => 0) := by
  constructor
  · intro a j
    simp only [lfInit, Matrix.smul_apply, smul_eq_mul]
    by_cases h : a = j
    · subst h
      rw [Matrix.one_apply_eq]
      apply QC.ext <;> simp [QC.ofQ]
      norm_num
    · have h' : (a : ℕ) ≠ j := fun e => h (Fin.ext e)
      rw [Matrix.one_apply_ne h]
      apply QC.ext <;> simp [QC.ofQ, h']
  · intro a j
    simp only [lfInit]
    by_cases h : a = j
    · subst h
      rw [Matrix.one_apply_eq]
      apply QC.ext <;> simp
    · have h' : (a : ℕ) ≠ j := fun e => h (Fin.ext e)
      rw [Matrix.one_apply_ne h]
      apply QC.ext <;> simp [h']

end P1

/-! ### Converting numerators to the value functions `RrT`, `GrT` -/

section P1Truth

variable {ρ : Type*} {s b c : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ}

theorem lfP1_RNum_T {u : ℕ} {Rr' Ri' : ℕ → ℕ → ℤ}
    (h : SelC.RNum s b (QC.ofQ 15 • (stAt s b X rows u).R) Rr' Ri') :
    SelC.RNum s b (QC.ofQ 15 • (stAt s b X rows u).R) (RrT s b X rows u) (RiT s b X rows u) := by
  intro a j
  have e := h a j
  have hre : 15 * ((stAt s b X rows u).R a j).re = (Rr' a j : ℚ) / 2 ^ b := by
    rw [← lfP1_re_ofQ_smul, e]
  have him : 15 * ((stAt s b X rows u).R a j).im = (Ri' a j : ℚ) / 2 ^ b := by
    have := congrArg QC.im e
    simpa [Matrix.smul_apply, QC.ofQ] using this
  rw [e, RrT, RiT, dite_eq_left ⟨a.2, j.2⟩, dite_eq_left ⟨a.2, j.2⟩]
  simp only [Fin.eta, hre, him, lfP1_numQ_div]

theorem lfP1_GNum_T {u : ℕ} {Gr' Gi' : ℕ → ℕ → ℤ}
    (h : SelC.RNum s (2 * c) (stAt s b X rows u).G Gr' Gi') :
    SelC.RNum s (2 * c) (stAt s b X rows u).G (GrT s c b X rows u) (GiT s c b X rows u) := by
  intro a j
  have e := h a j
  have hre : ((stAt s b X rows u).G a j).re = (Gr' a j : ℚ) / 2 ^ (2 * c) := by rw [e]
  have him : ((stAt s b X rows u).G a j).im = (Gi' a j : ℚ) / 2 ^ (2 * c) := by rw [e]
  rw [e, GrT, GiT, dite_eq_left ⟨a.2, j.2⟩, dite_eq_left ⟨a.2, j.2⟩]
  simp only [Fin.eta, hre, him, lfP1_numQ_div]

theorem lfP1_stAt_succ {u : ℕ} (hu : u < rows.length) :
    stAt s b X rows (u + 1) = lfStep b X (stAt s b X rows u) (rows.get ⟨u, hu⟩) := by
  rw [stAt, stAt, List.take_add_one, List.getElem?_eq_getElem hu, Option.toList_some, lfScan_append]
  rfl

end P1Truth

section P1

variable {s b c : ℕ} {R G' : Matrix (Fin s) (Fin s) QC} {r : Matrix Unit (Fin s) QC}
  {Rr Ri Gr Gi : ℕ → ℕ → ℤ} {Yr Yi : ℕ → ℤ}

variable {ρ : Type*} {m B : ℕ} {X : Matrix ρ (Fin s) QC} {rows : List ρ} {x : ℕ → ℤ}

/-- **The acceptance bit of the program is the test of the scan** (from `lfAccept_num`). -/
theorem lfAcc_truth {u : ℕ} (hu : u < rows.length)
    (hYu : SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    (hRu : SelC.RNum s b (QC.ofQ 15 • (stAt s b X rows u).R) (RrT s b X rows u) (RiT s b X rows u))
    (hGu : SelC.RNum s (2 * c) (stAt s b X rows (u + 1)).G (GrT s c b X rows (u + 1))
      (GiT s c b X rows (u + 1))) :
    accT m s c b X rows x u = if lfAccept (stAt s b X rows u).R (stAt s b X rows (u + 1)).G
      (qrow X (rows.get ⟨u, hu⟩)) then 1 else 0 := by
  have h := lfAccept_num hRu hYu hGu
  rw [accT]
  by_cases hA : lfAccept (stAt s b X rows u).R (stAt s b X rows (u + 1)).G
      (qrow X (rows.get ⟨u, hu⟩)) = true
  · rw [ite_eq_left hA, ite_eq_left (show 0 ≤ x1U m s c b X rows x u ∧
      0 ≤ x2U m s c b X rows x u from h.1 hA)]
  · rw [ite_eq_right hA, ite_eq_right (show ¬(0 ≤ x1U m s c b X rows x u ∧
      0 ≤ x2U m s c b X rows x u) from fun h' => hA (h.2 h'))]

/-- **The values `RrT`, `GrT` are the numerators of the scan state** at every prefix (induction
on `lfStep_num`, `lfStep_G_num`, `lfInit_num`). `hD` only for the steps before `u`. -/
theorem lfTruth
    (hY : ∀ (u : ℕ) (hu : u < rows.length), u < m →
      SelC.YNum s c (qrow X (rows.get ⟨u, hu⟩)) (YrT s x u) (YiT m s x u))
    {u : ℕ} (hum : u ≤ m) (hul : u ≤ rows.length)
    (hD : ∀ v < u, 0 < dU m s c b X rows x v) :
    SelC.RNum s b (QC.ofQ 15 • (stAt s b X rows u).R) (RrT s b X rows u) (RiT s b X rows u) ∧
      SelC.RNum s (2 * c) (stAt s b X rows u).G (GrT s c b X rows u) (GiT s c b X rows u) := by
  induction u with
  | zero =>
    obtain ⟨h1, h2⟩ := lfInit_num (s := s) (b := b) (c := c) (ρ := ρ)
    have h0 : stAt s b X rows 0 = lfInit := rfl
    rw [← h0] at h1 h2
    exact ⟨lfP1_RNum_T h1, lfP1_GNum_T h2⟩
  | succ u ih =>
    have hu : u < rows.length := by omega
    obtain ⟨hRu, hGu⟩ := ih (by omega) (by omega) (fun v hv => hD v (by omega))
    have hYu := hY u hu (by omega)
    have hst := lfP1_stAt_succ (b := b) (X := X) hu
    have hG1 := lfStep_G_num (b := b) hGu hYu
    rw [← hst] at hG1
    have hG1' := lfP1_GNum_T hG1
    have hacc := lfAcc_truth hu hYu hRu hG1'
    have hGeq : (stAt s b X rows (u + 1)).G =
        (stAt s b X rows u).G - (qrow X (rows.get ⟨u, hu⟩))ᴴ * qrow X (rows.get ⟨u, hu⟩) := by
      rw [hst, lfStep_G]
    rw [hGeq] at hacc
    have hR1 := lfStep_num hRu hYu hacc (hD u (by omega))
    rw [← hst] at hR1
    exact ⟨lfP1_RNum_T hR1, hG1'⟩

end P1

end LFC

end Refined

end LinearQuerySynthesis
