/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.ScalarReduction

/-!
# Executable arithmetic: Gaussian rationals, dyadic rounding and their complex images

The classical evaluator of Appendix E.6 works with dyadic numbers. This file provides its exact
arithmetic and its rounding, together with the bridge to the complex matrices of the circuit
proof.

* `QC`: Gaussian rationals `a + bi` with `a, b : ℚ`, an executable commutative ring with
  conjugation; `QC.toC : QC → ℂ` is an injective ring homomorphism (`QC.toCHom`).
* `cm M = M.map toC`: the complex image of a matrix of Gaussian rationals; it commutes with sums,
  products, conjugate transposes, submatrices and blocks.
* `rndQ b x = ⌊2^b x⌋ / 2^b`, `rndC`, `rndM`: rounding to `b` fractional bits, with
  `|rndQ b x - x| ≤ 2^{-b}`, `|rndC b a - a| ≤ 2·2^{-b}` and
  `‖cm (rndM b M) - cm M‖ ≤ (|m| + |n|) 2^{-b}` in operator norm (via the Frobenius norm).
* `QArr a b`: a matrix stored as an array of rows; `QArr.ofMat` evaluates every entry once and
  `QArr.get` reads it back (`QArr.get_ofMat`). The evaluator passes `QArr` values between its steps,
  so that iterated products are evaluated once per entry (a function-valued matrix would be
  re-evaluated at every access).

Everything except the complex images is computable: no definition in this file is
`noncomputable`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

/-- Gaussian rationals `re + im·i`. -/
@[ext] structure QC where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr, Inhabited

namespace QC

instance : Zero QC := ⟨⟨0, 0⟩⟩
instance : One QC := ⟨⟨1, 0⟩⟩
instance : Add QC := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg QC := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub QC := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul QC := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : SMul ℕ QC := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩
instance : SMul ℤ QC := ⟨fun n a => ⟨n * a.re, n * a.im⟩⟩
instance : NatCast QC := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast QC := ⟨fun n => ⟨n, 0⟩⟩
instance : Pow QC ℕ := ⟨fun a n => npowRec n a⟩
instance : Star QC := ⟨fun a => ⟨a.re, -a.im⟩⟩

@[simp] theorem zero_re : (0 : QC).re = 0 := rfl
@[simp] theorem zero_im : (0 : QC).im = 0 := rfl
@[simp] theorem one_re : (1 : QC).re = 1 := rfl
@[simp] theorem one_im : (1 : QC).im = 0 := rfl
@[simp] theorem add_re (a b : QC) : (a + b).re = a.re + b.re := rfl
@[simp] theorem add_im (a b : QC) : (a + b).im = a.im + b.im := rfl
@[simp] theorem neg_re (a : QC) : (-a).re = -a.re := rfl
@[simp] theorem neg_im (a : QC) : (-a).im = -a.im := rfl
@[simp] theorem sub_re (a b : QC) : (a - b).re = a.re - b.re := rfl
@[simp] theorem sub_im (a b : QC) : (a - b).im = a.im - b.im := rfl
@[simp] theorem mul_re (a b : QC) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] theorem mul_im (a b : QC) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] theorem star_re (a : QC) : (star a).re = a.re := rfl
@[simp] theorem star_im (a : QC) : (star a).im = -a.im := rfl
@[simp] theorem nsmul_re (n : ℕ) (a : QC) : (n • a).re = n * a.re := rfl
@[simp] theorem nsmul_im (n : ℕ) (a : QC) : (n • a).im = n * a.im := rfl
@[simp] theorem zsmul_re (n : ℤ) (a : QC) : (n • a).re = n * a.re := rfl
@[simp] theorem zsmul_im (n : ℤ) (a : QC) : (n • a).im = n * a.im := rfl
@[simp] theorem natCast_re (n : ℕ) : (n : QC).re = n := rfl
@[simp] theorem natCast_im (n : ℕ) : (n : QC).im = 0 := rfl
@[simp] theorem intCast_re (n : ℤ) : (n : QC).re = n := rfl
@[simp] theorem intCast_im (n : ℤ) : (n : QC).im = 0 := rfl

/-- The complex number of a Gaussian rational. -/
def toC (a : QC) : ℂ := ⟨a.re, a.im⟩

@[simp] theorem toC_re (a : QC) : (toC a).re = a.re := rfl
@[simp] theorem toC_im (a : QC) : (toC a).im = a.im := rfl

theorem toC_injective : Function.Injective toC := by
  intro a b h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [toC_re, toC_im, Rat.cast_inj] at h1 h2
  exact QC.ext h1 h2

theorem toC_zero : toC 0 = 0 := by apply Complex.ext <;> simp
theorem toC_one : toC 1 = 1 := by apply Complex.ext <;> simp
theorem toC_add (a b : QC) : toC (a + b) = toC a + toC b := by apply Complex.ext <;> simp
theorem toC_neg (a : QC) : toC (-a) = -toC a := by apply Complex.ext <;> simp
theorem toC_sub (a b : QC) : toC (a - b) = toC a - toC b := by apply Complex.ext <;> simp
theorem toC_mul (a b : QC) : toC (a * b) = toC a * toC b := by apply Complex.ext <;> simp
theorem toC_star (a : QC) : toC (star a) = star (toC a) := by
  apply Complex.ext <;> simp [Complex.conj_re, Complex.conj_im]
theorem toC_nsmul (n : ℕ) (a : QC) : toC (n • a) = n • toC a := by
  rw [nsmul_eq_mul]
  apply Complex.ext <;> simp
theorem toC_zsmul (n : ℤ) (a : QC) : toC (n • a) = n • toC a := by
  rw [zsmul_eq_mul]
  apply Complex.ext <;> simp
theorem toC_natCast (n : ℕ) : toC n = n := by apply Complex.ext <;> simp
theorem toC_intCast (n : ℤ) : toC n = n := by apply Complex.ext <;> simp
theorem toC_npow (a : QC) (n : ℕ) : toC (a ^ n) = toC a ^ n := by
  induction n with
  | zero => exact toC_one
  | succ n ih =>
    change toC (npowRec n a * a) = _
    rw [toC_mul, pow_succ]
    exact congrArg (· * toC a) ih

instance : CommRing QC :=
  Function.Injective.commRing toC toC_injective toC_zero toC_one toC_add toC_mul toC_neg toC_sub
    toC_nsmul toC_zsmul toC_npow toC_natCast toC_intCast

/-- `toC` as a ring homomorphism. -/
def toCHom : QC →+* ℂ where
  toFun := toC
  map_one' := toC_one
  map_mul' := toC_mul
  map_zero' := toC_zero
  map_add' := toC_add

@[simp] theorem toCHom_apply (a : QC) : toCHom a = toC a := rfl

theorem toC_sum {ι : Type*} (s : Finset ι) (f : ι → QC) : toC (∑ i ∈ s, f i) = ∑ i ∈ s, toC (f i) :=
  map_sum toCHom f s

theorem toC_ratCast (q : ℚ) : toC ⟨q, 0⟩ = (q : ℂ) := by apply Complex.ext <;> simp

/-- The embedding of a rational number. -/
def ofQ (q : ℚ) : QC := ⟨q, 0⟩

theorem toC_ofQ (q : ℚ) : toC (ofQ q) = (q : ℂ) := toC_ratCast q

theorem ofQ_mul (q : ℚ) (a : QC) : ofQ q * a = ⟨q * a.re, q * a.im⟩ := by
  ext <;> simp [ofQ]

/-- `|a|² = re² + im²`, exactly. -/
def normSq (a : QC) : ℚ := a.re * a.re + a.im * a.im

theorem normSq_eq (a : QC) : ((normSq a : ℚ) : ℝ) = ‖toC a‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [normSq]

end QC

open QC

section Images

variable {m n l : Type*}

/-- The complex image of a matrix of Gaussian rationals. -/
def cm (M : Matrix m n QC) : Matrix m n ℂ := M.map toC

@[simp] theorem cm_apply (M : Matrix m n QC) (i : m) (j : n) : cm M i j = toC (M i j) := rfl

theorem cm_add (M N : Matrix m n QC) : cm (M + N) = cm M + cm N := by
  ext i j; simp [toC_add]

theorem cm_sub (M N : Matrix m n QC) : cm (M - N) = cm M - cm N := by
  ext i j; simp [toC_sub]

theorem cm_neg (M : Matrix m n QC) : cm (-M) = -cm M := by
  ext i j; simp [toC_neg]

theorem cm_zero : cm (0 : Matrix m n QC) = 0 := by
  ext i j; simp [toC_zero]

theorem cm_mul [Fintype n] (M : Matrix m n QC) (N : Matrix n l QC) : cm (M * N) = cm M * cm N := by
  ext i j
  simp only [cm_apply, Matrix.mul_apply, toC_sum, toC_mul]

theorem cm_one [DecidableEq n] : cm (1 : Matrix n n QC) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [toC_one]
  · simp [Matrix.one_apply_ne h, toC_zero]

theorem cm_conjTranspose (M : Matrix m n QC) : cm Mᴴ = (cm M)ᴴ := by
  ext i j; simp [toC_star]

theorem cm_submatrix {m' n' : Type*} (M : Matrix m n QC) (f : m' → m) (g : n' → n) :
    cm (M.submatrix f g) = (cm M).submatrix f g := rfl

theorem cm_diagonal [DecidableEq n] (v : n → QC) : cm (diagonal v) = diagonal fun i => toC (v i) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [diagonal_apply_ne _ h, toC_zero]

theorem cm_smul_ofQ (q : ℚ) (M : Matrix m n QC) :
    cm (fun i j => ofQ q * M i j) = (q : ℂ) • cm M := by
  ext i j
  show toC (ofQ q * M i j) = ((q : ℂ) • cm M) i j
  rw [toC_mul, toC_ofQ]
  simp [Matrix.smul_apply]

end Images

section Rounding

/-- Rounding down to `b` fractional bits. -/
def rndQ (b : ℕ) (x : ℚ) : ℚ := (⌊x * 2 ^ b⌋ : ℚ) / 2 ^ b

theorem rndQ_err (b : ℕ) (x : ℚ) : |((rndQ b x : ℚ) : ℝ) - x| ≤ (1 / 2 : ℝ) ^ b := by
  have h2 : (0 : ℚ) < 2 ^ b := by positivity
  have hq : |rndQ b x - x| ≤ (1 / 2 : ℚ) ^ b := by
    have h1 := Int.floor_le (x * 2 ^ b)
    have h3 := Int.lt_floor_add_one (x * 2 ^ b)
    have e : rndQ b x - x = ((⌊x * 2 ^ b⌋ : ℚ) - x * 2 ^ b) / 2 ^ b := by
      rw [rndQ]; field_simp
    rw [e, abs_div, abs_of_pos h2, div_le_iff₀ h2, _root_.one_div_pow, one_div, inv_mul_cancel₀ h2.ne']
    rw [abs_le]; constructor <;> linarith
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this
  exact this

/-- Rounding of a Gaussian rational, coordinatewise. -/
def rndC (b : ℕ) (a : QC) : QC := ⟨rndQ b a.re, rndQ b a.im⟩

theorem rndC_err (b : ℕ) (a : QC) : ‖toC (rndC b a) - toC a‖ ≤ 2 * (1 / 2 : ℝ) ^ b := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := rndQ_err b a.re
  have h2 := rndQ_err b a.im
  simp only [Complex.sub_re, Complex.sub_im, toC_re, toC_im, rndC]
  linarith

/-- Rounding of a matrix, entrywise. -/
def rndM {m n : Type*} (b : ℕ) (M : Matrix m n QC) : Matrix m n QC := fun i j => rndC b (M i j)

theorem frobenius_entry_bound {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {X : Matrix m n ℂ} {h : ℝ} (hh : 0 ≤ h) (hX : ∀ i j, ‖X i j‖ ≤ h) :
    ‖X‖ ≤ (Fintype.card m + Fintype.card n) / 2 * h := by
  refine (norm_le_frobenius X).trans ?_
  have hs : ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ (Fintype.card m * Fintype.card n : ℝ) * h ^ 2 := by
    calc ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ ∑ _i : m, ∑ _j : n, h ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hX i j) 2
      _ = _ := by simp [Finset.card_univ]; ring
  have hm : (0 : ℝ) ≤ Fintype.card m := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ Fintype.card n := Nat.cast_nonneg _
  have hamgm : (Fintype.card m * Fintype.card n : ℝ) * h ^ 2 ≤
      ((Fintype.card m + Fintype.card n) / 2 * h) ^ 2 := by
    have : (Fintype.card m * Fintype.card n : ℝ) ≤ ((Fintype.card m + Fintype.card n) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((Fintype.card m : ℝ) - Fintype.card n)]
    calc (Fintype.card m * Fintype.card n : ℝ) * h ^ 2
        ≤ ((Fintype.card m + Fintype.card n) / 2) ^ 2 * h ^ 2 := by gcongr
      _ = _ := by ring
  calc Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)
      ≤ Real.sqrt (((Fintype.card m + Fintype.card n) / 2 * h) ^ 2) :=
        Real.sqrt_le_sqrt (hs.trans hamgm)
    _ = _ := Real.sqrt_sq (by positivity)

theorem rndM_err {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] (b : ℕ)
    (M : Matrix m n QC) :
    ‖cm (rndM b M) - cm M‖ ≤ (Fintype.card m + Fintype.card n) * (1 / 2 : ℝ) ^ b := by
  have h := frobenius_entry_bound (X := cm (rndM b M) - cm M) (h := 2 * (1 / 2 : ℝ) ^ b)
    (by positivity) (fun i j => by simpa [rndM] using rndC_err b (M i j))
  calc _ ≤ _ := h
    _ = _ := by ring

end Rounding

section Memo

/-- A matrix stored as an array of rows. -/
structure QArr (a b : ℕ) where
  data : Array (Array QC)

namespace QArr

variable {a b : ℕ}

/-- The entries of a stored matrix (with default `0` outside the stored range). -/
def get (A : QArr a b) : Matrix (Fin a) (Fin b) QC := fun i j => (A.data.getD i.1 #[]).getD j.1 0

/-- Store a matrix: every entry is evaluated once. -/
def ofMat (M : Matrix (Fin a) (Fin b) QC) : QArr a b :=
  ⟨Array.ofFn fun i => Array.ofFn fun j => M i j⟩

@[simp] theorem get_ofMat (M : Matrix (Fin a) (Fin b) QC) : (ofMat M).get = M := by
  funext i j
  simp [get, ofMat, Array.getD, i.2, j.2]

@[simp] theorem get_ofMat_apply (M : Matrix (Fin a) (Fin b) QC) (i : Fin a) (j : Fin b) :
    (ofMat M).get i j = M i j := by
  rw [get_ofMat]

end QArr

end Memo

end Exec

end LinearQuerySynthesis
