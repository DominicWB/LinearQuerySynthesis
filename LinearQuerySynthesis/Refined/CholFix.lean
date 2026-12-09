/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Cholesky

/-!
# The fixed-point Cholesky solve: roundings and integer forms

The circuit of the feedback solve works with integer numerators: the entries of `G` and of the
right-hand sides `B` at scale `4^f`, the factor and the solutions at scale `2^f`.

* `rqF f`: rounding of a complex number to the mesh `2^{-f}` by truncation of both parts
  (`rqF_err`: error at most `2·2^{-f}`); `rsF f`: the square root `⌊√(⌊x 4^f⌋)⌋ / 2^f`
  (`rsF_err`).
* `tq a b`: the truncated quotient; `rtrunc_div`: it is the truncation of `a / b`.
* `IsDy f z`: `z` lies on the mesh `2^{-f}`, with integer parts `dre f z`, `dim f z`. Every entry
  of the factor `fac (rqF f) (rsF f) G` and of both substitutions lies on the mesh.
* **`pivot_int`, `below_int`, `fwd_int`, `bwd_int`**: for `G` and `B` given by integer numerators
  at scale `4^f`, the integer parts of the pivots are the integer square roots of
  `G_jj 4^f - ∑_{m<j}|L_jm|² 4^f`, and the integer parts of the other entries are truncated
  quotients of integer dot products by the pivots: the computation the circuit performs.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace CholC

open Chol Matrix

/-! ### Truncation -/

/-- Truncation toward zero. -/
noncomputable def rtrunc (x : ℝ) : ℤ := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

theorem abs_rtrunc_sub_lt (x : ℝ) : |(rtrunc x : ℝ) - x| < 1 := by
  unfold rtrunc
  split_ifs with h
  · rw [abs_lt]; constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x]
  · push_cast
    rw [abs_lt]; constructor <;> linarith [Int.floor_le (-x), Int.lt_floor_add_one (-x)]

/-- The truncated integer quotient of `a` by `b > 0`. -/
def tq (a b : ℤ) : ℤ := if 0 ≤ a then a / b else -((-a) / b)

theorem rtrunc_div (a b : ℤ) (hb : 0 < b) : rtrunc ((a : ℝ) / b) = tq a b := by
  unfold rtrunc tq
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  by_cases ha : 0 ≤ a
  · have h : (0 : ℝ) ≤ (a : ℝ) / b := div_nonneg (by exact_mod_cast ha) hb'.le
    rw [ite_eq_left h, ite_eq_left ha, Int.floor_div_cast_of_nonneg hb.le, Int.floor_intCast]
  · have h : ¬ (0 : ℝ) ≤ (a : ℝ) / b := by
      rw [not_le]
      exact div_neg_of_neg_of_pos (by exact_mod_cast (not_le.1 ha)) hb'
    rw [ite_eq_right h, ite_eq_right ha, ← neg_div, ← Int.cast_neg,
      Int.floor_div_cast_of_nonneg hb.le, Int.floor_intCast]

theorem tq_zero_left (b : ℤ) : tq 0 b = 0 := by simp [tq]

theorem abs_tq_le (a b : ℤ) (hb : 0 < b) : |tq a b| ≤ |a| := by
  unfold tq
  split_ifs with ha
  · rw [abs_of_nonneg (Int.ediv_nonneg ha hb.le), abs_of_nonneg ha]
    exact Int.ediv_le_self _ ha
  · have h1 : 0 ≤ -a := by omega
    rw [abs_neg, abs_of_nonneg (Int.ediv_nonneg h1 hb.le), abs_of_neg (by omega)]
    exact Int.ediv_le_self _ h1

/-! ### The fixed-point roundings -/

/-- **Rounding to the mesh `2^{-f}`** by truncating both parts. -/
noncomputable def rqF (f : ℕ) (z : ℂ) : ℂ :=
  ⟨(rtrunc (2 ^ f * z.re) : ℝ) / 2 ^ f, (rtrunc (2 ^ f * z.im) : ℝ) / 2 ^ f⟩

theorem trunc_mesh_err (f : ℕ) (x : ℝ) : |(rtrunc (2 ^ f * x) : ℝ) / 2 ^ f - x| ≤ 1 / 2 ^ f := by
  have hp : (0 : ℝ) < 2 ^ f := by positivity
  have h := abs_rtrunc_sub_lt (2 ^ f * x)
  have e : (rtrunc (2 ^ f * x) : ℝ) / 2 ^ f - x = ((rtrunc (2 ^ f * x) : ℝ) - 2 ^ f * x) / 2 ^ f := by
    field_simp
  rw [e, abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right h.le hp.le

theorem rqF_err (f : ℕ) (z : ℂ) : ‖rqF f z - z‖ ≤ 2 / 2 ^ f := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := trunc_mesh_err f z.re
  have h2 := trunc_mesh_err f z.im
  simp only [rqF, Complex.sub_re, Complex.sub_im]
  have : (2 : ℝ) / 2 ^ f = 1 / 2 ^ f + 1 / 2 ^ f := by ring
  rw [this]
  exact add_le_add h1 h2

/-- **The fixed-point square root**: `⌊√⌊x 4^f⌋⌋ / 2^f`. -/
noncomputable def rsF (f : ℕ) (x : ℝ) : ℝ := (Nat.sqrt ⌊x * 4 ^ f⌋.toNat : ℝ) / 2 ^ f

theorem rsF_err (f : ℕ) (x : ℝ) (hx : 0 ≤ x) : |rsF f x - Real.sqrt x| ≤ 2 / 2 ^ f := by
  have hp : (0 : ℝ) < 2 ^ f := by positivity
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hy : 0 ≤ x * 4 ^ f := by positivity
  set N := ⌊x * 4 ^ f⌋.toNat with hN
  have hNz : ((N : ℤ) : ℝ) = (⌊x * 4 ^ f⌋ : ℝ) := by
    rw [hN, Int.toNat_of_nonneg (Int.floor_nonneg.2 hy)]
  have hN1 : (N : ℝ) ≤ x * 4 ^ f := by
    have := Int.floor_le (x * 4 ^ f)
    rw [← hNz] at this; exact_mod_cast this
  have hN2 : x * 4 ^ f < N + 1 := by
    have := Int.lt_floor_add_one (x * 4 ^ f)
    rw [← hNz] at this; exact_mod_cast this
  set s := Nat.sqrt N with hs
  have hs1 : s * s ≤ N := Nat.sqrt_le N
  have hs2 : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
  have hs1' : (s : ℝ) * s ≤ x * 4 ^ f := le_trans (by exact_mod_cast hs1) hN1
  have hs2' : x * 4 ^ f < ((s : ℝ) + 1) * (s + 1) := by
    have : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) * (s + 1) := by exact_mod_cast hs2
    linarith
  have hsq : Real.sqrt (x * 4 ^ f) = Real.sqrt x * 2 ^ f := by
    rw [h4, Real.sqrt_mul hx, Real.sqrt_sq hp.le]
  have hlo : (s : ℝ) ≤ Real.sqrt x * 2 ^ f := by
    rw [← hsq]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hhi : Real.sqrt x * 2 ^ f < s + 1 := by
    rw [← hsq, Real.sqrt_lt' (by positivity)]; nlinarith
  have e : rsF f x - Real.sqrt x = ((s : ℝ) - Real.sqrt x * 2 ^ f) / 2 ^ f := by
    rw [rsF, ← hN, ← hs]; field_simp
  rw [e, abs_div, abs_of_pos hp]
  have : |(s : ℝ) - Real.sqrt x * 2 ^ f| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  exact div_le_div_of_nonneg_right this hp.le

/-! ### The mesh -/

/-- `z` lies on the mesh `2^{-f}`. -/
def IsDy (f : ℕ) (z : ℂ) : Prop :=
  (2 : ℝ) ^ f * z.re = (⌊(2 : ℝ) ^ f * z.re⌋ : ℝ) ∧ (2 : ℝ) ^ f * z.im = (⌊(2 : ℝ) ^ f * z.im⌋ : ℝ)

/-- The integer real part at scale `2^f`. -/
noncomputable def dre (f : ℕ) (z : ℂ) : ℤ := ⌊(2 : ℝ) ^ f * z.re⌋

/-- The integer imaginary part at scale `2^f`. -/
noncomputable def dim (f : ℕ) (z : ℂ) : ℤ := ⌊(2 : ℝ) ^ f * z.im⌋

theorem IsDy.re {f : ℕ} {z : ℂ} (h : IsDy f z) : z.re = (dre f z : ℝ) / 2 ^ f := by
  rw [dre, ← h.1]; field_simp

theorem IsDy.im {f : ℕ} {z : ℂ} (h : IsDy f z) : z.im = (dim f z : ℝ) / 2 ^ f := by
  rw [dim, ← h.2]; field_simp

theorem IsDy.eq {f : ℕ} {z : ℂ} (h : IsDy f z) : z = ⟨(dre f z : ℝ) / 2 ^ f, (dim f z : ℝ) / 2 ^ f⟩ :=
  Complex.ext h.re h.im

theorem isDy_zero (f : ℕ) : IsDy f 0 := by simp [IsDy]

theorem isDy_rqF (f : ℕ) (z : ℂ) : IsDy f (rqF f z) := by
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  constructor
  · simp only [rqF]
    rw [mul_div_cancel₀ _ hp, Int.floor_intCast]
  · simp only [rqF]
    rw [mul_div_cancel₀ _ hp, Int.floor_intCast]

theorem isDy_rsF (f : ℕ) (x : ℝ) : IsDy f ((rsF f x : ℝ) : ℂ) := by
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  constructor
  · simp only [Complex.ofReal_re, rsF]
    rw [mul_div_cancel₀ _ hp]
    exact_mod_cast (Int.floor_natCast (R := ℝ) _).symm
  · simp

theorem dre_rqF (f : ℕ) (z : ℂ) : dre f (rqF f z) = rtrunc (2 ^ f * z.re) := by
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  simp only [dre, rqF]
  rw [mul_div_cancel₀ _ hp, Int.floor_intCast]

theorem dim_rqF (f : ℕ) (z : ℂ) : dim f (rqF f z) = rtrunc (2 ^ f * z.im) := by
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  simp only [dim, rqF]
  rw [mul_div_cancel₀ _ hp, Int.floor_intCast]

theorem dre_rsF (f : ℕ) (x : ℝ) : dre f ((rsF f x : ℝ) : ℂ) = Nat.sqrt ⌊x * 4 ^ f⌋.toNat := by
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  simp only [dre, Complex.ofReal_re, rsF]
  rw [mul_div_cancel₀ _ hp]
  exact_mod_cast Int.floor_natCast (R := ℝ) _

theorem dim_rsF (f : ℕ) (x : ℝ) : dim f ((rsF f x : ℝ) : ℂ) = 0 := by simp [dim]

theorem dre_zero (f : ℕ) : dre f 0 = 0 := by simp [dre]

theorem dim_zero (f : ℕ) : dim f 0 = 0 := by simp [dim]

/-! ### Integer inputs -/

variable {d k : ℕ}

/-- A complex matrix from integer numerators at scale `4^f`. -/
noncomputable def ofNum {m n : Type*} (f : ℕ) (re im : m → n → ℤ) : Matrix m n ℂ :=
  fun i j => ⟨(re i j : ℝ) / 4 ^ f, (im i j : ℝ) / 4 ^ f⟩

section Factor

variable (f : ℕ) (gr gi : Fin d → Fin d → ℤ)

/-- The factor of the fixed-point Cholesky decomposition. -/
noncomputable abbrev LF : Matrix (Fin d) (Fin d) ℂ := fac (rqF f) (rsF f) (ofNum f gr gi)

theorem LF_isDy (i j : Fin d) : IsDy f (LF f gr gi i j) := by
  rw [LF, fac_col]
  split_ifs
  · exact isDy_rsF f _
  · exact isDy_rqF f _
  · exact isDy_zero f

/-- The integer argument of the square root of pivot `j`. -/
noncomputable def xN (j : Fin d) : ℤ :=
  gr j j - ∑ m : Fin d,
    if m < j then dre f (LF f gr gi j m) ^ 2 + dim f (LF f gr gi j m) ^ 2 else 0

/-- The integer real part of the numerator of entry `(i, j)`. -/
noncomputable def nRe (i j : Fin d) : ℤ :=
  gr i j - ∑ m : Fin d, if m < j then
    dre f (LF f gr gi i m) * dre f (LF f gr gi j m) + dim f (LF f gr gi i m) * dim f (LF f gr gi j m)
    else 0

/-- The integer imaginary part of the numerator of entry `(i, j)`. -/
noncomputable def nIm (i j : Fin d) : ℤ :=
  gi i j - ∑ m : Fin d, if m < j then
    dim f (LF f gr gi i m) * dre f (LF f gr gi j m) - dre f (LF f gr gi i m) * dim f (LF f gr gi j m)
    else 0

theorem norm_sq_of_isDy {z : ℂ} (h : IsDy f z) :
    ‖z‖ ^ 2 = ((dre f z : ℝ) ^ 2 + (dim f z : ℝ) ^ 2) / 4 ^ f := by
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h.re, h.im, h4]
  field_simp

theorem xs_mul (j : Fin d) :
    xs (ofNum f gr gi) (LF f gr gi) j * 4 ^ f = (xN f gr gi j : ℝ) := by
  have h4 : (4 : ℝ) ^ f ≠ 0 := by positivity
  rw [xs, xN]
  push_cast
  rw [sub_mul, Finset.sum_mul]
  congr 1
  · simp only [ofNum]; field_simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [norm_sq_of_isDy f (LF_isDy f gr gi j m)]; field_simp
    · simp

theorem num_mul_re (i j : Fin d) :
    (num (ofNum f gr gi) (LF f gr gi) i j).re * 4 ^ f = (nRe f gr gi i j : ℝ) := by
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  rw [num, nRe]
  push_cast
  rw [Complex.sub_re, Complex.re_sum, sub_mul, Finset.sum_mul]
  congr 1
  · simp only [ofNum]; field_simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        (LF_isDy f gr gi i m).re, (LF_isDy f gr gi i m).im, (LF_isDy f gr gi j m).re,
        (LF_isDy f gr gi j m).im, h4]
      field_simp
      ring
    · simp

theorem num_mul_im (i j : Fin d) :
    (num (ofNum f gr gi) (LF f gr gi) i j).im * 4 ^ f = (nIm f gr gi i j : ℝ) := by
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  rw [num, nIm]
  push_cast
  rw [Complex.sub_im, Complex.im_sum, sub_mul, Finset.sum_mul]
  congr 1
  · simp only [ofNum]; field_simp
  · refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        (LF_isDy f gr gi i m).re, (LF_isDy f gr gi i m).im, (LF_isDy f gr gi j m).re,
        (LF_isDy f gr gi j m).im, h4]
      field_simp
      ring
    · simp

/-- **The pivots**: the integer part of `L_jj` is the integer square root of `xN j`. -/
theorem pivot_int (j : Fin d) :
    dre f (LF f gr gi j j) = Nat.sqrt (xN f gr gi j).toNat ∧ dim f (LF f gr gi j j) = 0 := by
  have hcol := fac_col (rq := rqF f) (rs := rsF f) (G := ofNum f gr gi) j j
  rw [ite_eq_left rfl] at hcol
  rw [LF, hcol, dre_rsF, dim_rsF, xs_mul]
  exact ⟨by rw [Int.floor_intCast], rfl⟩

/-- **The entries below the diagonal**: truncated quotients of the integer numerators by the
integer pivot. -/
theorem below_int {i j : Fin d} (hij : j < i) (hp : 0 < dre f (LF f gr gi j j)) :
    dre f (LF f gr gi i j) = tq (nRe f gr gi i j) (dre f (LF f gr gi j j)) ∧
      dim f (LF f gr gi i j) = tq (nIm f gr gi i j) (dre f (LF f gr gi j j)) := by
  have hcol := fac_col (rq := rqF f) (rs := rsF f) (G := ofNum f gr gi) i j
  rw [ite_eq_right (fun h : i = j => absurd (h ▸ hij) (lt_irrefl _)), ite_eq_left hij] at hcol
  have hdiag := fac_col (rq := rqF f) (rs := rsF f) (G := ofNum f gr gi) j j
  rw [ite_eq_left rfl] at hdiag
  set P := dre f (LF f gr gi j j) with hP
  have hPr : ((rsF f (xs (ofNum f gr gi) (fac (rqF f) (rsF f) (ofNum f gr gi)) j)) : ℝ) =
      (P : ℝ) / 2 ^ f := by
    have h := (LF_isDy f gr gi j j).re
    rw [LF, hdiag, Complex.ofReal_re] at h
    rw [h, hP, LF, hdiag]
  have hp2 : (0 : ℝ) < 2 ^ f := by positivity
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hp
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hre := num_mul_re f gr gi i j
  have him := num_mul_im f gr gi i j
  set z := num (ofNum f gr gi) (LF f gr gi) i j with hz
  have key : ∀ y : ℝ, y * 4 ^ f = (2 ^ f * (y / (P / 2 ^ f))) * P := by
    intro y; rw [h4]; field_simp
  rw [LF, hcol, dre_rqF, dim_rqF, hPr]
  constructor
  · have : (2 : ℝ) ^ f * ((z / (((P : ℝ) / 2 ^ f : ℝ) : ℂ)).re) = (nRe f gr gi i j : ℝ) / P := by
      rw [Complex.div_ofReal_re, ← hre, key z.re]; field_simp
    rw [this, rtrunc_div _ _ hp]
  · have : (2 : ℝ) ^ f * ((z / (((P : ℝ) / 2 ^ f : ℝ) : ℂ)).im) = (nIm f gr gi i j : ℝ) / P := by
      rw [Complex.div_ofReal_im, ← him, key z.im]; field_simp
    rw [this, rtrunc_div _ _ hp]

theorem above_int {i j : Fin d} (hij : i < j) :
    dre f (LF f gr gi i j) = 0 ∧ dim f (LF f gr gi i j) = 0 := by
  rw [LF, fac_above hij]
  exact ⟨dre_zero f, dim_zero f⟩

end Factor

/-- Rounding a quotient by a mesh pivot `P / 2^f` gives truncated integer quotients. -/
theorem rqF_div_int (f : ℕ) (z : ℂ) {P N M : ℤ} (hP : 0 < P) (hN : z.re * 4 ^ f = N)
    (hM : z.im * 4 ^ f = M) :
    dre f (rqF f (z / (((P : ℝ) / 2 ^ f : ℝ) : ℂ))) = tq N P ∧
      dim f (rqF f (z / (((P : ℝ) / 2 ^ f : ℝ) : ℂ))) = tq M P := by
  have hp2 : (0 : ℝ) < 2 ^ f := by positivity
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have key : ∀ y : ℝ, y * 4 ^ f = (2 ^ f * (y / (P / 2 ^ f))) * P := by
    intro y; rw [h4]; field_simp
  rw [dre_rqF, dim_rqF]
  constructor
  · have : (2 : ℝ) ^ f * ((z / (((P : ℝ) / 2 ^ f : ℝ) : ℂ)).re) = (N : ℝ) / P := by
      rw [Complex.div_ofReal_re, ← hN, key z.re]; field_simp
    rw [this, rtrunc_div _ _ hP]
  · have : (2 : ℝ) ^ f * ((z / (((P : ℝ) / 2 ^ f : ℝ) : ℂ)).im) = (M : ℝ) / P := by
      rw [Complex.div_ofReal_im, ← hM, key z.im]; field_simp
    rw [this, rtrunc_div _ _ hP]

theorem rqF_div_int' (f : ℕ) (z D : ℂ) {P N M : ℤ} (hD : D = (((P : ℝ) / 2 ^ f : ℝ) : ℂ))
    (hP : 0 < P) (hN : z.re * 4 ^ f = N) (hM : z.im * 4 ^ f = M) :
    dre f (rqF f (z / D)) = tq N P ∧ dim f (rqF f (z / D)) = tq M P := by
  subst hD; exact rqF_div_int f z hP hN hM

/-- The diagonal entry of the factor as a mesh real. -/
theorem LF_diag (f : ℕ) (gr gi : Fin d → Fin d → ℤ) (j : Fin d) :
    LF f gr gi j j = (((dre f (LF f gr gi j j) : ℝ) / 2 ^ f : ℝ) : ℂ) := by
  have hdiag := fac_col (rq := rqF f) (rs := rsF f) (G := ofNum f gr gi) j j
  rw [ite_eq_left rfl] at hdiag
  have h := (LF_isDy f gr gi j j).re
  apply Complex.ext
  · rw [Complex.ofReal_re]; exact h
  · rw [Complex.ofReal_im]
    show (fac (rqF f) (rsF f) (ofNum f gr gi) j j).im = 0
    rw [hdiag, Complex.ofReal_im]

section Solve

variable (f : ℕ) (gr gi : Fin d → Fin d → ℤ) (br bi : Fin d → Fin k → ℤ)

/-- The forward substitution of the fixed-point solve. -/
noncomputable abbrev YF : Matrix (Fin d) (Fin k) ℂ := fwd (rqF f) (LF f gr gi) (ofNum f br bi)

/-- The back substitution of the fixed-point solve. -/
noncomputable abbrev XF : Matrix (Fin d) (Fin k) ℂ :=
  bwd (rqF f) (LF f gr gi) (YF f gr gi br bi)

theorem YF_isDy (i : Fin d) (c : Fin k) : IsDy f (YF f gr gi br bi i c) := by
  rw [YF, fwd_row]; exact isDy_rqF f _

theorem XF_isDy (i : Fin d) (c : Fin k) : IsDy f (XF f gr gi br bi i c) := by
  rw [XF, bwd_row]; exact isDy_rqF f _

/-- The integer real part of the forward numerator of `(i, c)`. -/
noncomputable def yRe (i : Fin d) (c : Fin k) : ℤ :=
  br i c - ∑ m : Fin d, if m < i then
    dre f (LF f gr gi i m) * dre f (YF f gr gi br bi m c) -
      dim f (LF f gr gi i m) * dim f (YF f gr gi br bi m c) else 0

/-- The integer imaginary part of the forward numerator of `(i, c)`. -/
noncomputable def yIm (i : Fin d) (c : Fin k) : ℤ :=
  bi i c - ∑ m : Fin d, if m < i then
    dre f (LF f gr gi i m) * dim f (YF f gr gi br bi m c) +
      dim f (LF f gr gi i m) * dre f (YF f gr gi br bi m c) else 0

/-- The integer real part of the back numerator of `(i, c)`. -/
noncomputable def xRe (i : Fin d) (c : Fin k) : ℤ :=
  2 ^ f * dre f (YF f gr gi br bi i c) - ∑ m : Fin d, if i < m then
    dre f (LF f gr gi m i) * dre f (XF f gr gi br bi m c) +
      dim f (LF f gr gi m i) * dim f (XF f gr gi br bi m c) else 0

/-- The integer imaginary part of the back numerator of `(i, c)`. -/
noncomputable def xIm (i : Fin d) (c : Fin k) : ℤ :=
  2 ^ f * dim f (YF f gr gi br bi i c) - ∑ m : Fin d, if i < m then
    dre f (LF f gr gi m i) * dim f (XF f gr gi br bi m c) -
      dim f (LF f gr gi m i) * dre f (XF f gr gi br bi m c) else 0

theorem fwd_num (i : Fin d) (c : Fin k) :
    (ofNum f br bi i c - ∑ m : Fin d, if m < i then
        LF f gr gi i m * YF f gr gi br bi m c else 0).re * 4 ^ f = (yRe f gr gi br bi i c : ℝ) ∧
      (ofNum f br bi i c - ∑ m : Fin d, if m < i then
        LF f gr gi i m * YF f gr gi br bi m c else 0).im * 4 ^ f = (yIm f gr gi br bi i c : ℝ) := by
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  constructor
  · rw [yRe]
    push_cast
    rw [Complex.sub_re, Complex.re_sum, sub_mul, Finset.sum_mul]
    congr 1
    · simp only [ofNum]; field_simp
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [Complex.mul_re, (LF_isDy f gr gi i m).re, (LF_isDy f gr gi i m).im,
          (YF_isDy f gr gi br bi m c).re, (YF_isDy f gr gi br bi m c).im, h4]
        field_simp
      · simp
  · rw [yIm]
    push_cast
    rw [Complex.sub_im, Complex.im_sum, sub_mul, Finset.sum_mul]
    congr 1
    · simp only [ofNum]; field_simp
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [Complex.mul_im, (LF_isDy f gr gi i m).re, (LF_isDy f gr gi i m).im,
          (YF_isDy f gr gi br bi m c).re, (YF_isDy f gr gi br bi m c).im, h4]
        field_simp
      · simp

theorem bwd_num (i : Fin d) (c : Fin k) :
    (YF f gr gi br bi i c - ∑ m : Fin d, if i < m then
        star (LF f gr gi m i) * XF f gr gi br bi m c else 0).re * 4 ^ f =
        (xRe f gr gi br bi i c : ℝ) ∧
      (YF f gr gi br bi i c - ∑ m : Fin d, if i < m then
        star (LF f gr gi m i) * XF f gr gi br bi m c else 0).im * 4 ^ f =
        (xIm f gr gi br bi i c : ℝ) := by
  have h4 : (4 : ℝ) ^ f = (2 ^ f) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hp : (2 : ℝ) ^ f ≠ 0 := by positivity
  constructor
  · rw [xRe]
    push_cast
    rw [Complex.sub_re, Complex.re_sum, sub_mul, Finset.sum_mul]
    congr 1
    · rw [(YF_isDy f gr gi br bi i c).re, h4]; field_simp
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          (LF_isDy f gr gi m i).re, (LF_isDy f gr gi m i).im,
          (XF_isDy f gr gi br bi m c).re, (XF_isDy f gr gi br bi m c).im, h4]
        field_simp
        ring
      · simp
  · rw [xIm]
    push_cast
    rw [Complex.sub_im, Complex.im_sum, sub_mul, Finset.sum_mul]
    congr 1
    · rw [(YF_isDy f gr gi br bi i c).im, h4]; field_simp
    · refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs
      · rw [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
          (LF_isDy f gr gi m i).re, (LF_isDy f gr gi m i).im,
          (XF_isDy f gr gi br bi m c).re, (XF_isDy f gr gi br bi m c).im, h4]
        field_simp
        ring
      · simp

/-- **The forward substitution in integers.** -/
theorem fwd_int (i : Fin d) (c : Fin k) (hp : 0 < dre f (LF f gr gi i i)) :
    dre f (YF f gr gi br bi i c) = tq (yRe f gr gi br bi i c) (dre f (LF f gr gi i i)) ∧
      dim f (YF f gr gi br bi i c) = tq (yIm f gr gi br bi i c) (dre f (LF f gr gi i i)) := by
  have hrow := fwd_row (rq := rqF f) (L := LF f gr gi) (B := ofNum f br bi) i c
  obtain ⟨h1, h2⟩ := fwd_num f gr gi br bi i c
  rw [YF, hrow]
  exact rqF_div_int' f _ _ (LF_diag f gr gi i) hp h1 h2

/-- **The back substitution in integers.** -/
theorem bwd_int (i : Fin d) (c : Fin k) (hp : 0 < dre f (LF f gr gi i i)) :
    dre f (XF f gr gi br bi i c) = tq (xRe f gr gi br bi i c) (dre f (LF f gr gi i i)) ∧
      dim f (XF f gr gi br bi i c) = tq (xIm f gr gi br bi i c) (dre f (LF f gr gi i i)) := by
  have hrow := bwd_row (rq := rqF f) (L := LF f gr gi) (Y := YF f gr gi br bi) i c
  obtain ⟨h1, h2⟩ := bwd_num f gr gi br bi i c
  have hD : star (LF f gr gi i i) = (((dre f (LF f gr gi i i) : ℝ) / 2 ^ f : ℝ) : ℂ) :=
    calc star (LF f gr gi i i) = star ((((dre f (LF f gr gi i i) : ℝ) / 2 ^ f : ℝ) : ℂ)) :=
          congrArg star (LF_diag f gr gi i)
      _ = _ := by rw [Complex.star_def, Complex.conj_ofReal]
  rw [XF, hrow]
  exact rqF_div_int' f _ _ hD hp h1 h2

end Solve

end CholC

end Refined

end LinearQuerySynthesis
