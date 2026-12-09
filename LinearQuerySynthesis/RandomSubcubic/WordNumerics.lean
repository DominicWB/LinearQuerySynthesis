import LinearQuerySynthesis.Exec.Phase

/-! # Exact sparse H/T/permutation application and certified final conversion

A stored coefficient is a pair of Gaussian rationals representing a+b/√2.
Multiplication by 1/√2 sends (a,b) to (b/2,a). H butterfly, phase and
permutation rows therefore need at most two input entries. T† is available
as the negative imaginary sign. Starting each stage with dyadic coordinates
preserves dyadicity. Only the final conversion needs an approximate root.

This is a row-kernel interface, not a gate-location decoder or gate emitter.
-/
namespace LinearQuerySynthesis.RandomSubcubic.WordNumerics
open Matrix Exec QC
open scoped Matrix Matrix.Norms.L2Operator

noncomputable def c : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
private theorem csq : c*c = (1/2 : ℂ) := by
  unfold c
  have hr : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1/2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  rw [← Complex.ofReal_mul, hr]; norm_num

abbrev Coeff := QC × QC

noncomputable def val (x : Coeff) : ℂ := toC x.1 + c*toC x.2

inductive Row (d : ℕ) where
  | copy (i : Fin d)
  | phase (i : Fin d) (adjoint : Bool)
  | butterfly (i j : Fin d) (subtract : Bool)

def sign (b : Bool) : QC := if b then ⟨1,-1⟩ else ⟨1,1⟩

def execRow {d : ℕ} (get : Fin d → Coeff) : Row d → Coeff
  | .copy i => get i
  | .phase i adj => (ofQ (1/2) * (sign adj * (get i).2), sign adj * (get i).1)
  | .butterfly i j minus =>
    let x := get i
    let y := get j
    if minus then (ofQ (1/2) * (x.2 - y.2), x.1 - y.1)
    else (ofQ (1/2) * (x.2 + y.2), x.1 + y.1)

noncomputable def refRow {d : ℕ} (get : Fin d → ℂ) : Row d → ℂ
  | .copy i => get i
  | .phase i adj => toC (sign adj) * c * get i
  | .butterfly i j minus => if minus then c*(get i-get j) else c*(get i+get j)

theorem row_spec {d : ℕ} (get : Fin d → Coeff) (r : Row d) :
    val (execRow get r) = refRow (fun i => val (get i)) r := by
  cases r with
  | copy i => rfl
  | phase i a =>
    simp only [execRow, refRow, val, toC_mul, toC_ofQ, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
    linear_combination -(toC (sign a) * toC (get i).2) * csq
  | butterfly i j m =>
    cases m <;> simp only [execRow, refRow, Bool.false_eq_true, ite_false, ite_true,
      val, toC_mul, toC_add, toC_sub, toC_ofQ, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    · linear_combination -(toC (get i).2 + toC (get j).2) * csq
    · linear_combination -(toC (get i).2 - toC (get j).2) * csq

abbrev ArrayPair (d k : ℕ) := QArr d k × QArr d k

def atEntry {d k : ℕ} (X : ArrayPair d k) (i : Fin d) (j : Fin k) : Coeff :=
  (X.1.get i j, X.2.get i j)

def step {d k : ℕ} (r : Fin d → Row d) (X : ArrayPair d k) : ArrayPair d k :=
  let x i j := execRow (fun a => atEntry X a j) (r i)
  (QArr.ofMat (Matrix.of fun i j => (x i j).1), QArr.ofMat (Matrix.of fun i j => (x i j).2))

noncomputable def value {d k : ℕ} (X : ArrayPair d k) : Matrix (Fin d) (Fin k) ℂ :=
  fun i j => val (atEntry X i j)

def run {d k : ℕ} : List (Fin d → Row d) → ArrayPair d k → ArrayPair d k
  | [], X => X
  | r :: rs, X => run rs (step r X)

noncomputable def runRef {d k : ℕ} :
    List (Fin d → Row d) → Matrix (Fin d) (Fin k) ℂ → Matrix (Fin d) (Fin k) ℂ
  | [], X => X
  | r :: rs, X => runRef rs (fun i j => refRow (fun a => X a j) (r i))

theorem run_spec {d k : ℕ} (rs : List (Fin d → Row d)) (X : ArrayPair d k) :
    value (run rs X) = runRef rs (value X) := by
  induction rs generalizing X with
  | nil => rfl
  | cons r rs ih =>
    rw [run, runRef, ih]
    congr 1
    funext i j
    change val (atEntry (step r X) i j) = _
    have hstep : atEntry (step r X) i j = execRow (fun a => atEntry X a j) (r i) := by
      unfold atEntry step
      dsimp only
      simp only [QArr.get_ofMat, Matrix.of_apply, Prod.mk.eta]
      rfl
    rw [hstep]
    exact row_spec _ _

/-- A uniform coefficient envelope, including on failing test paths. -/
def Bounded {d k : ℕ} (X : ArrayPair d k) (B : ℝ) : Prop :=
  ∀ i j, ‖toC (X.1.get i j)‖ ≤ B ∧ ‖toC (X.2.get i j)‖ ≤ B

private theorem boundRow {d : ℕ} (f : Fin d → Coeff) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i, ‖toC (f i).1‖ ≤ B ∧ ‖toC (f i).2‖ ≤ B) (r : Row d) :
    ‖toC (execRow f r).1‖ ≤ 2*B ∧ ‖toC (execRow f r).2‖ ≤ 2*B := by
  have half (x : QC) : ‖toC (ofQ (1/2) * x)‖ ≤ ‖toC x‖ := by
    rw [toC_mul, norm_mul, toC_ofQ]
    norm_num
    linarith [norm_nonneg (toC x)]
  cases r with
  | copy i => obtain ⟨h₁,h₂⟩ := hf i; constructor <;> dsimp [execRow] <;> linarith
  | phase i a =>
    have hsign : ‖toC (sign a)‖ ≤ 2 := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      cases a <;> norm_num [sign]
    have hmul (q : QC) (hq : ‖toC q‖ ≤ B) : ‖toC (sign a * q)‖ ≤ 2*B := by
      rw [toC_mul, norm_mul]
      exact mul_le_mul hsign hq (norm_nonneg _) (by norm_num)
    exact ⟨(half _).trans (hmul _ (hf i).2), hmul _ (hf i).1⟩
  | butterfly i j minus =>
    have addB (x y : QC) (hx : ‖toC x‖ ≤ B) (hy : ‖toC y‖ ≤ B) :
        ‖toC (x+y)‖ ≤ 2*B := by
      rw [toC_add]; linarith [norm_add_le (toC x) (toC y)]
    have subB (x y : QC) (hx : ‖toC x‖ ≤ B) (hy : ‖toC y‖ ≤ B) :
        ‖toC (x-y)‖ ≤ 2*B := by
      rw [toC_sub]; linarith [norm_sub_le (toC x) (toC y)]
    cases minus
    · exact ⟨(half _).trans (addB _ _ (hf i).2 (hf j).2), addB _ _ (hf i).1 (hf j).1⟩
    · exact ⟨(half _).trans (subB _ _ (hf i).2 (hf j).2), subB _ _ (hf i).1 (hf j).1⟩

theorem run_bound {d k : ℕ} (rs : List (Fin d → Row d)) (X : ArrayPair d k)
    {B : ℝ} (hB : 0 ≤ B) (hin : Bounded X B) :
    Bounded (run rs X) (2^(rs.length) * B) := by
  induction rs generalizing X B with
  | nil => simpa [run] using hin
  | cons r rs ih =>
    have hmid : Bounded (step r X) (2*B) := by
      intro i j
      simpa only [step, QArr.get_ofMat, Matrix.of_apply] using
        boundRow (fun a => atEntry X a j) hB (fun a => hin a j) (r i)
    have h := ih _ (by positivity) hmid
    simpa only [run, List.length_cons, pow_succ, mul_assoc] using h

private theorem root_re (b : ℕ) (hb : 7 ≤ b) :
    ‖((rootQ b 3).re : ℂ) - c‖ ≤ 28*(1/2:ℝ)^b := by
  have hh := rootQ_err hb 3
  have hr := Complex.abs_re_le_norm
    (toC (rootQ b 3) - Complex.exp (2*Real.pi*Complex.I/2^3))
  have hc : (Complex.exp (2*Real.pi*Complex.I/2^3)).re = Real.sqrt 2 / 2 := by
    rw [exp_two_pi_div_pow 3 (by norm_num)]
    have e : thetaN (3-2) = Real.pi/4 := by unfold thetaN; norm_num; ring
    rw [e, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero,
      Real.cos_pi_div_four]
  change ‖((rootQ b 3).re : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ)‖ ≤ _
  rw [show ((rootQ b 3).re : ℂ) = ((((rootQ b 3).re : ℝ)) : ℂ) by norm_cast, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.sub_re, toC_re, hc] using hr.trans hh

/-- One final conversion and rounding for each matrix entry. -/
def finish {d k : ℕ} (b : ℕ) (X : ArrayPair d k) : QArr d k :=
  QArr.ofMat (rndM b (fun i j => X.1.get i j + ofQ (rootQ b 3).re * X.2.get i j))

theorem conversion_error {d k : ℕ} (b : ℕ) (hb : 7 ≤ b) (X : ArrayPair d k)
    {B : ℝ} (hB : 0 ≤ B) (hcoef : ∀ i j, ‖toC (X.2.get i j)‖ ≤ B) :
    ‖cm (finish b X).get - value X‖ ≤ ((d+k : ℕ):ℝ)/2 * ((2+28*B)*(1/2:ℝ)^b) := by
  have hh := root_re b hb
  have hh' := frobenius_entry_bound (X := cm (finish b X).get - value X)
    (h := (2+28*B)*(1/2:ℝ)^b) (by positivity) (by
      intro i j
      let pre := X.1.get i j + ofQ (rootQ b 3).re * X.2.get i j
      have hround := rndC_err b pre
      have he : toC pre - val (atEntry X i j) =
          (((rootQ b 3).re : ℂ)-c)*toC (X.2.get i j) := by
        simp [pre, atEntry, val, toC_add, toC_mul, toC_ofQ]
        ring
      have hpair := norm_add_le (toC (rndC b pre)-toC pre) (toC pre-val (atEntry X i j))
      rw [sub_add_sub_cancel, he, norm_mul] at hpair
      have hm := mul_le_mul hh (hcoef i j) (norm_nonneg _) (by positivity)
      change ‖cm (finish b X).get i j - val (atEntry X i j)‖ ≤ _
      simp only [finish, QArr.get_ofMat_apply, cm_apply, rndM]
      change ‖toC (rndC b pre) - val (atEntry X i j)‖ ≤ _
      linarith)
  simpa only [Fintype.card_fin, Nat.cast_add] using hh'

/-- Conversion error relative to the ideal word; the single uniform input
bound B propagates through the computed exact word without intermediate
rounding. Thus only O(word length) extra precision bits are needed. -/
theorem word_error {d k : ℕ} (b : ℕ) (hb : 7 ≤ b) (rs : List (Fin d → Row d))
    (X : ArrayPair d k) {B : ℝ} (hB : 0 ≤ B) (hin : Bounded X B) :
    ‖cm (finish b (run rs X)).get - runRef rs (value X)‖ ≤
      ((d+k : ℕ):ℝ)/2 * ((2+28*(2^rs.length * B))*(1/2:ℝ)^b) := by
  rw [← run_spec]
  exact conversion_error b hb _ (by positivity) (fun i j => (run_bound rs X hB hin i j).2)

end LinearQuerySynthesis.RandomSubcubic.WordNumerics
