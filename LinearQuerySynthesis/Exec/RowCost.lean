/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Size
import LinearQuerySynthesis.Exec.RowPerm
import LinearQuerySynthesis.ScalarReduction

/-!
# The bit cost of one row-selection stage

A counted implementation of the greedy row choice of `RowSelect.lean`: the same
computation, step by step, with a bit cost attached to every arithmetic operation, and a bound on
the total cost.

**The cost model.** A value of `Cnt α` is a value with its cost. Numbers are Gaussian rationals in
lowest terms; an operation is charged by the bit lengths `szC` of its operands (numerators and
denominators), quadratically, as for schoolbook multiplication and Euclid's algorithm:
`cAdd a b = 4 (|a| + |b| + 1)²` for a sum, `cMul a b = 16 (|a| + |b| + 1)²` for a product,
`cRnd b a = 16 (|a| + b + 1)²` for a rounding to `b` fractional bits, `cQ x y = 4 (|x| + |y| + 1)²` for
a rational sum, quotient or comparison, and `cIdx d = 2 (size d + 1)` for a comparison of two row
indices. Reading and writing stored entries is free (a random-access machine). The cost is that of
one run of the algorithm as written, each `let` evaluated once; it is a cost model of the
algorithm and does not describe the Lean runtime.

**The counted stage** (`gramC`, `neuDoubleC`, `neuInvC`, `scoreDataC`, `apxScoreC`, `testC`,
`findC`, `selStepC`, `selRowsC`): at each of the `s` steps the Gram matrix of the selected rows,
the two rounded Neumann inverses and `R̃²` and `b̃` are computed **once**, and the candidate rows are
then scanned in order; a candidate costs a scan of the selected list, two quadratic forms and three
rational operations.

* `selRowsC_val`: the counted stage computes the rows of `selRows`.
* **`selRowsC_cost`**: for a frame `X` with `‖X‖ ≤ 1`, `128 s ≤ d` and entries with denominators
  dividing `D_X`, the cost of the `s` steps is at most
  `s · (8 + 6s³ + 6s² + 2s + 2k(4s³ + 3s²) + r(6s² + 3s + 3)) · cU`, where `k = selDbl d` is the
  number of doublings, `r` the number of candidate rows and `cU = 16 (6Z + b + 8)²` the cost of one
  operation on numbers of at most `Z` bits, `Z = 2 (size(M D) + size D)`,
  `D = d² D_X⁴ 2^{2b}`, `M = 16 s³ (2^k + s + 4)²`, `b = selBits d`.
* **`selRowsC_cost_le`**: the same cost is at most
  `2²⁰ d⁴ (⌈log₂ d⌉ + 1) (6Z + b + 8)²`, that is `O(d⁴ log d (log d + log D_X)²)`: for
  `d ≤ 2^n` and `log D_X = poly(n + p)`, `O(d⁴ poly(n + p))`.

The bound holds under the hypotheses of `selRows_spec` (the run keeps the barrier invariant),
which bound every number of the run: the entries of the rounded Neumann iterates by `2` and
`2^k + 1` (`neuDouble_err`), the denominators by `d² D_X⁴ 2^{2b}`.
-/

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace LinearQuerySynthesis

namespace Exec

open Matrix

/-! ### Bit lengths -/

section Sizes

/-- The bit length of a rational: of its numerator and of its denominator. -/
def szQ (q : ℚ) : ℕ := q.num.natAbs.size + q.den.size

/-- The bit length of a Gaussian rational. -/
def szC (a : QC) : ℕ := szQ a.re + szQ a.im

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_add_le (a b : ℕ) : (a + b).size ≤ max a.size b.size + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 : a < 2 ^ max a.size b.size := (Nat.lt_size_self a).trans_le
    (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have h2 : b < 2 ^ max a.size b.size := (Nat.lt_size_self b).trans_le
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  omega

/-- **A rational with denominator dividing `D` and absolute value at most `M` has at most
`size(M D) + size D` bits.** -/
theorem szQ_le {q : ℚ} {D M : ℕ} (hD : q.den ∣ D) (hD0 : 0 < D) (hM : |(q : ℝ)| ≤ M) :
    szQ q ≤ (M * D).size + D.size := by
  unfold szQ
  have hden : q.den ≤ D := Nat.le_of_dvd hD0 hD
  have hnum : q.num.natAbs ≤ M * D := by
    have h1 : ((q.num.natAbs : ℕ) : ℝ) = |(q : ℝ)| * q.den := by
      have e : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
      have e2 : ((q.num.natAbs : ℕ) : ℝ) = |(q.num : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [e2, ← e, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ q.den from Nat.cast_nonneg _)]
    have h2 : |(q : ℝ)| * q.den ≤ M * D :=
      mul_le_mul hM (by exact_mod_cast hden) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [← h1] at h2
    exact_mod_cast h2
  exact Nat.add_le_add (Nat.size_le_size hnum) (Nat.size_le_size hden)

/-- A size bound for a quotient. -/
theorem szQ_divInt_le (a b : ℤ) (hb : b ≠ 0) :
    szQ (Rat.divInt a b) ≤ a.natAbs.size + b.natAbs.size := by
  unfold szQ
  have h1 : (Rat.divInt a b).num.natAbs ≤ a.natAbs := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    exact Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a hb))
  have h2 : (Rat.divInt a b).den ≤ b.natAbs := by
    have := Rat.den_dvd a b
    have h3 : ((Rat.divInt a b).den : ℤ) ∣ (b.natAbs : ℤ) := by
      rw [Int.natCast_natAbs]; exact (dvd_abs _ _).2 this
    exact Nat.le_of_dvd (Int.natAbs_pos.2 hb) (by exact_mod_cast h3)
  exact Nat.add_le_add (Nat.size_le_size h1) (Nat.size_le_size h2)

theorem szQ_div_le (x y : ℚ) : szQ (x / y) ≤ szQ x + szQ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [div_zero]
    exact Nat.le_add_left _ _
  have hy' : y.num ≠ 0 := Rat.num_ne_zero.2 hy
  have e : x / y = Rat.divInt (x.num * y.den) (x.den * y.num) := by
    rw [Rat.divInt_eq_div]
    push_cast
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    have : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    have : (y.num : ℚ) ≠ 0 := by exact_mod_cast hy'
    field_simp
  rw [e]
  refine (szQ_divInt_le _ _ (mul_ne_zero (by exact_mod_cast x.den_pos.ne') hy')).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have := size_mul_le x.num.natAbs y.den
  have := size_mul_le x.den y.num.natAbs
  unfold szQ
  omega

theorem szQ_add_le (x y : ℚ) : szQ (x + y) ≤ 2 * (szQ x + szQ y) + 1 := by
  have e : x + y = Rat.divInt (x.num * y.den + y.num * x.den) (x.den * y.den) := by
    rw [Rat.divInt_eq_div]
    push_cast
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    have : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    field_simp
  rw [e]
  refine (szQ_divInt_le _ _ (by positivity)).trans ?_
  have h1 : (x.num * y.den + y.num * x.den).natAbs ≤
      x.num.natAbs * y.den + y.num.natAbs * x.den := by
    refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have h2 := Nat.size_le_size h1
  have h3 := size_add_le (x.num.natAbs * y.den) (y.num.natAbs * x.den)
  have h4 := size_mul_le x.num.natAbs y.den
  have h5 := size_mul_le y.num.natAbs x.den
  have h6 : ((x.den : ℤ) * y.den).natAbs = x.den * y.den := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  rw [h6]
  have h7 := size_mul_le x.den y.den
  unfold szQ
  omega

/-- Denominators dividing `D`, for both parts of a Gaussian rational. -/
def DenC (D : ℕ) (a : QC) : Prop := a.re.den ∣ D ∧ a.im.den ∣ D

theorem DenC.mono {D E : ℕ} {a : QC} (h : DenC D a) (hDE : D ∣ E) : DenC E a :=
  ⟨h.1.trans hDE, h.2.trans hDE⟩

theorem DenC.add {D : ℕ} {a b : QC} (ha : DenC D a) (hb : DenC D b) : DenC D (a + b) :=
  ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha.1 hb.1),
    (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha.2 hb.2)⟩

theorem DenC.sub {D : ℕ} {a b : QC} (ha : DenC D a) (hb : DenC D b) : DenC D (a - b) :=
  ⟨(Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha.1 hb.1),
    (Rat.sub_den_dvd_lcm _ _).trans (Nat.lcm_dvd ha.2 hb.2)⟩

theorem den_mul_dvd' {D E : ℕ} {x y : ℚ} (hx : x.den ∣ D) (hy : y.den ∣ E) :
    (x * y).den ∣ D * E :=
  (Rat.mul_den_dvd x y).trans (Nat.mul_dvd_mul hx hy)

theorem DenC.mul {D E : ℕ} {a b : QC} (ha : DenC D a) (hb : DenC E b) : DenC (D * E) (a * b) :=
  ⟨(Rat.sub_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (den_mul_dvd' ha.1 hb.1) (den_mul_dvd' ha.2 hb.2)),
    (Rat.add_den_dvd_lcm _ _).trans
      (Nat.lcm_dvd (den_mul_dvd' ha.1 hb.2) (den_mul_dvd' ha.2 hb.1))⟩

theorem DenC.star {D : ℕ} {a : QC} (ha : DenC D a) : DenC D (star a) :=
  ⟨ha.1, by show (-a.im).den ∣ D; rw [Rat.neg_den]; exact ha.2⟩

theorem DenC.zero (D : ℕ) : DenC D 0 := ⟨by simp, by simp⟩

theorem DenC.one (D : ℕ) : DenC D 1 := ⟨by simp, by simp⟩

theorem DenC.ofQ {D : ℕ} {q : ℚ} (h : q.den ∣ D) : DenC D (QC.ofQ q) := ⟨h, by simp [QC.ofQ]⟩

theorem den_intDiv_dvd (z : ℤ) (n : ℕ) : ((z : ℚ) / n).den ∣ n := by
  have h := Rat.den_dvd z n
  rw [Rat.divInt_eq_div] at h
  push_cast at h
  exact_mod_cast h

theorem den_rndQ_dvd (b : ℕ) (x : ℚ) : (rndQ b x).den ∣ 2 ^ b := by
  have h := den_intDiv_dvd ⌊x * 2 ^ b⌋ (2 ^ b)
  push_cast at h
  exact h

theorem DenC.rnd (b : ℕ) (a : QC) : DenC (2 ^ b) (rndC b a) :=
  ⟨den_rndQ_dvd b a.re, den_rndQ_dvd b a.im⟩

theorem DenC.sum {D : ℕ} : ∀ {l : List QC}, (∀ x ∈ l, DenC D x) → DenC D l.sum
  | [], _ => DenC.zero D
  | x :: l, h => by
    rw [List.sum_cons]
    exact (h x (List.mem_cons_self ..)).add (DenC.sum fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The uniform size bound for denominators dividing `Dm` and norms at most `Mm`. -/
def Zof (Mm Dm : ℕ) : ℕ := 2 * ((Mm * Dm).size + Dm.size)

/-- **The size of a Gaussian rational** with denominators dividing `D ∣ Dm` and norm at most
`Mm`. -/
theorem szC_le {a : QC} {D Dm Mm : ℕ} (hD : DenC D a) (hDD : D ∣ Dm) (hDm : 0 < Dm)
    (hM : ‖QC.toC a‖ ≤ Mm) : szC a ≤ Zof Mm Dm := by
  have h1 := szQ_le (hD.1.trans hDD) hDm ((Complex.abs_re_le_norm (QC.toC a)).trans hM)
  have h2 := szQ_le (hD.2.trans hDD) hDm ((Complex.abs_im_le_norm (QC.toC a)).trans hM)
  unfold szC Zof
  omega

theorem szQ_le_Z {q : ℚ} {D Dm Mm : ℕ} (hD : q.den ∣ D) (hDD : D ∣ Dm) (hDm : 0 < Dm)
    (hM : |(q : ℝ)| ≤ Mm) : szQ q ≤ Zof Mm Dm := by
  have := szQ_le (hD.trans hDD) hDm hM
  unfold Zof
  omega

end Sizes

/-! ### Counted computations -/

/-- A value together with the bit cost of computing it. -/
structure Cnt (α : Type*) where
  val : α
  cost : ℕ

/-- The cost of a sum (or difference) of Gaussian rationals. -/
def cAdd (a b : QC) : ℕ := 4 * (szC a + szC b + 1) ^ 2

/-- The cost of a product of Gaussian rationals. -/
def cMul (a b : QC) : ℕ := 16 * (szC a + szC b + 1) ^ 2

/-- The cost of rounding a Gaussian rational to `b` fractional bits. -/
def cRnd (b : ℕ) (a : QC) : ℕ := 16 * (szC a + b + 1) ^ 2

/-- The cost of a rational sum, quotient or comparison. -/
def cQ (x y : ℚ) : ℕ := 4 * (szQ x + szQ y + 1) ^ 2

/-- The cost of comparing two row indices below `d`. -/
def cIdx (d : ℕ) : ℕ := 2 * (d.size + 1)

section Counted

variable {s : ℕ}

/-- The counted sum of a list, from the left, starting at `acc`. -/
def sumC : List QC → QC → Cnt QC
  | [], acc => ⟨acc, 0⟩
  | x :: l, acc =>
    let r := sumC l (acc + x)
    ⟨r.val, cAdd acc x + r.cost⟩

/-- The counted dot product `∑ₖ uₖ vₖ`. -/
def dotC (u v : Fin s → QC) : Cnt QC :=
  let r := sumC ((List.finRange s).map fun k => u k * v k) 0
  ⟨r.val, ((List.finRange s).map fun k => cMul (u k) (v k)).sum + r.cost⟩

/-- The counted matrix product. -/
def mulMC (A B : Matrix (Fin s) (Fin s) QC) : Cnt (Matrix (Fin s) (Fin s) QC) :=
  ⟨fun i j => (dotC (fun k => A i k) (fun k => B k j)).val,
    ∑ i, ∑ j, (dotC (fun k => A i k) (fun k => B k j)).cost⟩

/-- The counted entrywise sum. -/
def addMC (A B : Matrix (Fin s) (Fin s) QC) : Cnt (Matrix (Fin s) (Fin s) QC) :=
  ⟨A + B, ∑ i, ∑ j, cAdd (A i j) (B i j)⟩

/-- The counted entrywise difference. -/
def subMC (A B : Matrix (Fin s) (Fin s) QC) : Cnt (Matrix (Fin s) (Fin s) QC) :=
  ⟨A - B, ∑ i, ∑ j, cAdd (A i j) (B i j)⟩

/-- The counted entrywise rounding. -/
def rndMC (b : ℕ) (A : Matrix (Fin s) (Fin s) QC) : Cnt (Matrix (Fin s) (Fin s) QC) :=
  ⟨rndM b A, ∑ i, ∑ j, cRnd b (A i j)⟩

/-- The counted rounded Neumann doubling. -/
def neuDoubleC (b : ℕ) (E : Matrix (Fin s) (Fin s) QC) : ℕ → Cnt (QArr s s × QArr s s)
  | 0 => ⟨(QArr.ofMat E, QArr.ofMat 1), 0⟩
  | k + 1 =>
    let p := neuDoubleC b E k
    let P := p.val.1.get
    let S := p.val.2.get
    let m₁ := mulMC P P
    let r₁ := rndMC b m₁.val
    let m₂ := mulMC P S
    let a₂ := addMC S m₂.val
    let r₂ := rndMC b a₂.val
    ⟨(QArr.ofMat r₁.val, QArr.ofMat r₂.val),
      p.cost + m₁.cost + r₁.cost + m₂.cost + a₂.cost + r₂.cost⟩

/-- The counted approximate inverse. -/
def neuInvC (b k : ℕ) (Q : Matrix (Fin s) (Fin s) QC) : Cnt (QArr s s) :=
  let e := subMC 1 Q
  let r := neuDoubleC b e.val k
  ⟨r.val.2, e.cost + r.cost⟩

/-- The counted real part of the trace. -/
def trC (M : Matrix (Fin s) (Fin s) QC) : Cnt ℚ :=
  let r := sumC ((List.finRange s).map fun a => M a a) 0
  ⟨r.val.re, r.cost⟩

/-- The counted row of a quadratic form: `∑_c v_a M_{ac} v̄_c`. -/
def quadRowC (v : Fin s → QC) (M : Matrix (Fin s) (Fin s) QC) (a : Fin s) : Cnt QC :=
  let r := sumC ((List.finRange s).map fun c => v a * M a c * star (v c)) 0
  ⟨r.val, ((List.finRange s).map fun c => cMul (v a) (M a c) + cMul (v a * M a c) (star (v c))).sum +
    r.cost⟩

/-- The counted real part of `v M v†`. -/
def quadC (v : Fin s → QC) (M : Matrix (Fin s) (Fin s) QC) : Cnt ℚ :=
  let r := sumC ((List.finRange s).map fun a => (quadRowC v M a).val) 0
  ⟨r.val.re, ((List.finRange s).map fun a => (quadRowC v M a).cost).sum + r.cost⟩

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- The counted Gram matrix of the selected rows. -/
def gramEntryC (X : Matrix ρ (Fin s) QC) (I : List ρ) (a c : Fin s) : Cnt QC :=
  let r := sumC (I.map fun i => star (X i a) * X i c) 0
  ⟨r.val, (I.map fun i => cMul (star (X i a)) (X i c)).sum + r.cost⟩

def gramC (X : Matrix ρ (Fin s) QC) (I : List ρ) : Cnt (QArr s s) :=
  ⟨QArr.ofMat fun a c => (gramEntryC X I a c).val, ∑ a, ∑ c, (gramEntryC X I a c).cost⟩

/-- **The counted data of one step**, computed once: the Gram matrix, the two approximate
inverses, `R̃²` and `b̃`. -/
def scoreDataC (X : Matrix ρ (Fin s) QC) (d bits dbl : ℕ) (I : List ρ) : Cnt (ScoreData s) :=
  let u : ℚ := (4 * s + 4 * I.length) / d
  let T := gramC X I
  let Q₁ := subMC (scalarQ u) T.val.get
  let At := neuInvC bits dbl Q₁.val
  let Q₂ := subMC (scalarQ (u + 4 / d)) T.val.get
  let Rt := neuInvC bits dbl Q₂.val
  let R2 := mulMC Rt.val.get Rt.val.get
  let tA := trC At.val.get
  let tR := trC Rt.val.get
  ⟨⟨At.val, Rt.val, QArr.ofMat R2.val, tA.val - tR.val⟩,
    4 * cQ (4 * s + 4 * I.length) d + T.cost + Q₁.cost + At.cost + 2 * cQ u (4 / d) + Q₂.cost +
      Rt.cost + R2.cost + tA.cost + tR.cost + cQ tA.val tR.val⟩

/-- The counted approximate score of a row. -/
def apxScoreC (D : ScoreData s) (v : Fin s → QC) : Cnt ℚ :=
  let q₁ := quadC v D.Rt.get
  let q₂ := quadC v D.R2.get
  ⟨q₁.val + q₂.val / D.bt, q₁.cost + q₂.cost + cQ q₂.val D.bt + cQ q₁.val (q₂.val / D.bt)⟩

/-- The counted test of one candidate row: a scan of the selected list, then (for an unused row)
the score and its comparison with `3/4`. -/
def testC (D : ScoreData s) (X : Matrix ρ (Fin s) QC) (d : ℕ) (I : List ρ) (i : ρ) : Cnt Bool :=
  if I.contains i then ⟨false, I.length * cIdx d⟩
  else
    let g := apxScoreC D (X i)
    ⟨decide (g.val < 3 / 4), I.length * cIdx d + g.cost + cQ g.val (3 / 4)⟩

/-- The counted scan: the first element passing a counted test. -/
def findC {α : Type*} (p : α → Cnt Bool) : List α → Cnt (Option α)
  | [] => ⟨none, 0⟩
  | x :: l =>
    let r := p x
    if r.val then ⟨some x, r.cost⟩
    else
      let t := findC p l
      ⟨t.val, r.cost + t.cost⟩

/-- **One counted greedy step**: the step data once, then the scan. -/
def selStepC (X : Matrix ρ (Fin s) QC) (rows : List ρ) (dflt : ρ) (d : ℕ) (I : List ρ) :
    Cnt ρ :=
  let D := scoreDataC X d (selBits d) (selDbl d) I
  let f := findC (testC D.val X d I) rows
  ⟨match f.val with
    | some i => i
    | none => dflt, D.cost + f.cost⟩

/-- **The counted row-selection stage**: `j` counted greedy steps. -/
def selRowsC (X : Matrix ρ (Fin s) QC) (rows : List ρ) (dflt : ρ) (d : ℕ) : ℕ → Cnt (List ρ)
  | 0 => ⟨[], 0⟩
  | j + 1 =>
    let I := selRowsC X rows dflt d j
    let st := selStepC X rows dflt d I.val
    ⟨I.val ++ [st.val], I.cost + st.cost⟩

end Counted

/-! ### The counted stage computes the specified rows -/

section Values

variable {s : ℕ}

theorem sumC_val : ∀ (l : List QC) (acc : QC), (sumC l acc).val = acc + l.sum
  | [], acc => by simp [sumC]
  | x :: l, acc => by
    simp only [sumC, List.sum_cons]
    rw [sumC_val l (acc + x)]
    ring

theorem dotC_val (u v : Fin s → QC) : (dotC u v).val = ∑ k, u k * v k := by
  simp only [dotC, sumC_val, zero_add]
  rw [Fin.sum_univ_def]

theorem mulMC_val (A B : Matrix (Fin s) (Fin s) QC) : (mulMC A B).val = A * B := by
  funext i j
  simp only [mulMC, dotC_val, Matrix.mul_apply]

theorem addMC_val (A B : Matrix (Fin s) (Fin s) QC) : (addMC A B).val = A + B := rfl

theorem subMC_val (A B : Matrix (Fin s) (Fin s) QC) : (subMC A B).val = A - B := rfl

theorem rndMC_val (b : ℕ) (A : Matrix (Fin s) (Fin s) QC) : (rndMC b A).val = rndM b A := rfl

theorem neuDoubleC_val (b : ℕ) (E : Matrix (Fin s) (Fin s) QC) :
    ∀ k, (neuDoubleC b E k).val = neuDouble b E k
  | 0 => rfl
  | k + 1 => by
    simp only [neuDoubleC, neuDouble, mulMC_val, rndMC, addMC]
    rw [neuDoubleC_val b E k]

theorem neuInvC_val (b k : ℕ) (Q : Matrix (Fin s) (Fin s) QC) :
    (neuInvC b k Q).val = neuInv b k Q := by
  simp only [neuInvC, neuInv, subMC, neuDoubleC_val]

theorem trC_val (M : Matrix (Fin s) (Fin s) QC) : (trC M).val = trQ M := by
  simp only [trC, trQ, sumC_val, zero_add]
  rw [Fin.sum_univ_def]

theorem quadRowC_val (v : Fin s → QC) (M : Matrix (Fin s) (Fin s) QC) (a : Fin s) :
    (quadRowC v M a).val = ∑ c, v a * M a c * star (v c) := by
  simp only [quadRowC, sumC_val, zero_add]
  rw [Fin.sum_univ_def]

theorem quadC_val (v : Fin s → QC) (M : Matrix (Fin s) (Fin s) QC) :
    (quadC v M).val = quadQ v M := by
  simp only [quadC, quadQ, sumC_val, zero_add, quadRowC_val]
  rw [Fin.sum_univ_def]

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

theorem gramC_val (X : Matrix ρ (Fin s) QC) (I : List ρ) : (gramC X I).val = gramQ X I := by
  simp only [gramC, gramEntryC, gramQ, sumC_val, zero_add]

theorem scoreDataC_val (X : Matrix ρ (Fin s) QC) (d bits dbl : ℕ) (I : List ρ) :
    (scoreDataC X d bits dbl I).val = scoreData X d bits dbl I := by
  simp only [scoreDataC, scoreData, gramC_val, subMC, neuInvC_val, mulMC_val, trC_val]

theorem apxScoreC_val (D : ScoreData s) (v : Fin s → QC) :
    (apxScoreC D v).val = apxScore D v := by
  simp only [apxScoreC, apxScore, quadC_val]

theorem testC_val (D : ScoreData s) (X : Matrix ρ (Fin s) QC) (d : ℕ) (I : List ρ) (i : ρ) :
    (testC D X d I i).val = (!(I.contains i) && decide (apxScore D (X i) < 3 / 4)) := by
  unfold testC
  split_ifs with hc
  · have h' : I.contains i = true := by simpa using hc
    rw [h']; rfl
  · have h' : I.contains i = false := by simpa using hc
    rw [h']
    show decide ((apxScoreC D (X i)).val < 3 / 4) = _
    rw [apxScoreC_val]; rfl

theorem findC_val {α : Type*} (p : α → Cnt Bool) :
    ∀ l : List α, (findC p l).val = l.find? fun x => (p x).val
  | [] => rfl
  | x :: l => by
    rw [List.find?_cons]
    unfold findC
    by_cases h : (p x).val
    · simp [h]
    · simp [h, findC_val p l]

theorem selStepC_val (X : Matrix ρ (Fin s) QC) (rows : List ρ) (dflt : ρ) (d : ℕ)
    (I : List ρ) : (selStepC X rows dflt d I).val = selStep X rows dflt d I := by
  simp only [selStepC, selStep]
  rw [findC_val]
  simp only [testC_val, scoreDataC_val]
  rfl

/-- **The counted stage computes the rows of `selRows`.** -/
theorem selRowsC_val (X : Matrix ρ (Fin s) QC) (rows : List ρ) (dflt : ρ) (d : ℕ) :
    ∀ j, (selRowsC X rows dflt d j).val = selRows X rows dflt d j
  | 0 => rfl
  | j + 1 => by
    simp only [selRowsC, selRows, selStepC_val]
    rw [selRowsC_val X rows dflt d j]

end Values

/-! ### Cost bounds for the counted building blocks -/

section Bounds

/-- `a` has denominators dividing `D` and norm at most `M`. -/
def Bd (D : ℕ) (M : ℝ) (a : QC) : Prop := DenC D a ∧ ‖QC.toC a‖ ≤ M

/-- The cost bound of one operation on numbers of at most `Z` bits (a rounding to `b` bits). -/
def cU (Z b : ℕ) : ℕ := 16 * (6 * Z + b + 8) ^ 2

theorem sq_bound {x y c : ℕ} (h : x ≤ y) (hc : c ≤ 16) : c * x ^ 2 ≤ 16 * y ^ 2 :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_left h 2)

theorem cAdd_le {a c : QC} {Z b : ℕ} (ha : szC a ≤ Z) (hc : szC c ≤ Z) : cAdd a c ≤ cU Z b :=
  sq_bound (by omega) (by norm_num)

theorem cMul_le {a c : QC} {Z b : ℕ} (ha : szC a ≤ Z) (hc : szC c ≤ Z) : cMul a c ≤ cU Z b :=
  sq_bound (by omega) le_rfl

theorem cRnd_le {a : QC} {Z b : ℕ} (ha : szC a ≤ Z) : cRnd b a ≤ cU Z b :=
  sq_bound (by omega) le_rfl

theorem cQ_le {x y : ℚ} {Z b : ℕ} (h : szQ x + szQ y ≤ 6 * Z + 7) : cQ x y ≤ cU Z b :=
  sq_bound (by omega) (by norm_num)

theorem Bd.sz {D Dm Mm : ℕ} {M : ℝ} {a : QC} (h : Bd D M a) (hD : D ∣ Dm) (hDm : 0 < Dm)
    (hM : M ≤ Mm) : szC a ≤ Zof Mm Dm :=
  szC_le h.1 hD hDm (h.2.trans hM)

theorem Bd.mono {D D' : ℕ} {M M' : ℝ} {a : QC} (h : Bd D M a) (hD : D ∣ D') (hM : M ≤ M') :
    Bd D' M' a :=
  ⟨h.1.mono hD, h.2.trans hM⟩

theorem Bd.add {D : ℕ} {M M' : ℝ} {a c : QC} (ha : Bd D M a) (hc : Bd D M' c) :
    Bd D (M + M') (a + c) :=
  ⟨ha.1.add hc.1, by rw [QC.toC_add]; exact (norm_add_le _ _).trans (add_le_add ha.2 hc.2)⟩

theorem Bd.sub {D : ℕ} {M M' : ℝ} {a c : QC} (ha : Bd D M a) (hc : Bd D M' c) :
    Bd D (M + M') (a - c) :=
  ⟨ha.1.sub hc.1, by rw [QC.toC_sub]; exact (norm_sub_le _ _).trans (add_le_add ha.2 hc.2)⟩

theorem Bd.mul {D D' : ℕ} {M M' : ℝ} {a c : QC} (ha : Bd D M a) (hc : Bd D' M' c) :
    Bd (D * D') (M * M') (a * c) :=
  ⟨ha.1.mul hc.1, by
    rw [QC.toC_mul, norm_mul]
    exact mul_le_mul ha.2 hc.2 (norm_nonneg _) ((norm_nonneg _).trans ha.2)⟩

theorem Bd.star {D : ℕ} {M : ℝ} {a : QC} (ha : Bd D M a) : Bd D M (star a) :=
  ⟨ha.1.star, by rw [QC.toC_star, norm_star]; exact ha.2⟩

theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (c : ℕ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [Nat.succ_mul]
    omega

theorem finset_sum_le {ι : Type*} [Fintype ι] (f : ι → ℕ) (c : ℕ) (h : ∀ i, f i ≤ c) :
    ∑ i, f i ≤ Fintype.card ι * c := by
  have := Finset.sum_le_card_nsmul Finset.univ f c fun i _ => h i
  simpa [Finset.card_univ] using this

/-- **The counted sum**: one addition per element, on numbers of at most `Z` bits. -/
theorem sumC_cost {D Dm Mm b : ℕ} (hD : D ∣ Dm) (hDm : 0 < Dm) {M : ℝ} (hM0 : 0 ≤ M) :
    ∀ (l : List QC) (acc : QC) (m : ℕ), Bd D (m * M) acc → (∀ x ∈ l, Bd D M x) →
      ((m + l.length : ℕ) : ℝ) * M ≤ Mm → (sumC l acc).cost ≤ l.length * cU (Zof Mm Dm) b
  | [], _, _, _, _, _ => by simp [sumC]
  | x :: l, acc, m, hacc, hl, hM => by
    simp only [sumC, List.length_cons]
    simp only [List.length_cons] at hM
    have hx := hl x (List.mem_cons_self ..)
    have hMm1 : (m : ℝ) * M ≤ Mm := by
      refine le_trans ?_ hM
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m ≤ m + (l.length + 1))) hM0
    have hMm2 : M ≤ Mm := by
      refine le_trans ?_ hM
      have : (1 : ℝ) ≤ ((m + (l.length + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith
    have h1 := cAdd_le (b := b) (hacc.sz hD hDm hMm1) (hx.sz hD hDm hMm2)
    have hacc' : Bd D ((m + 1 : ℕ) * M) (acc + x) := by
      have := hacc.add hx
      refine this.mono dvd_rfl (le_of_eq ?_)
      push_cast; ring
    have h2 := sumC_cost (b := b) hD hDm hM0 l (acc + x) (m + 1) hacc'
      (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by
        refine le_trans (le_of_eq ?_) hM
        push_cast; ring)
    have e : (l.length + 1) * cU (Zof Mm Dm) b = l.length * cU (Zof Mm Dm) b + cU (Zof Mm Dm) b :=
      Nat.add_one_mul _ _
    rw [e]
    omega

theorem Bd.zero_acc {D : ℕ} {M : ℝ} : Bd D ((0 : ℕ) * M) 0 :=
  ⟨DenC.zero D, by simp [QC.toC_zero]⟩

variable {s : ℕ}

theorem mem_map_finRange {α : Type*} {f : Fin s → α} {x : α}
    (h : x ∈ (List.finRange s).map f) : ∃ k, x = f k := by
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 h
  exact ⟨k, rfl⟩

/-- **The counted dot product**: `s` products and `s` additions. -/
theorem dotC_cost {Du Dv Dm Mm b : ℕ} (hDuv : Du * Dv ∣ Dm) (hDu : Du ∣ Dm) (hDv : Dv ∣ Dm)
    (hDm : 0 < Dm) {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hMu' : Mu ≤ Mm) (hMv' : Mv ≤ Mm)
    (hs : s * (Mu * Mv) ≤ Mm) {u v : Fin s → QC} (hu : ∀ k, Bd Du Mu (u k))
    (hv : ∀ k, Bd Dv Mv (v k)) : (dotC u v).cost ≤ 2 * s * cU (Zof Mm Dm) b := by
  simp only [dotC]
  have h1 : ((List.finRange s).map fun k => cMul (u k) (v k)).sum ≤ s * cU (Zof Mm Dm) b := by
    have := list_sum_map_le (List.finRange s) (fun k => cMul (u k) (v k)) (cU (Zof Mm Dm) b)
      fun k _ => cMul_le ((hu k).sz hDu hDm hMu') ((hv k).sz hDv hDm hMv')
    simpa using this
  have h2 := sumC_cost (b := b) hDuv hDm (mul_nonneg hMu hMv)
    ((List.finRange s).map fun k => u k * v k) 0 0 Bd.zero_acc
    (fun x hx => by
      obtain ⟨k, rfl⟩ := mem_map_finRange hx
      exact (hu k).mul (hv k)) (by simpa using hs)
  simp only [List.length_map, List.length_finRange] at h2
  rw [Nat.mul_assoc, Nat.two_mul]
  omega

/-- The entries of a product: denominators `Du Dv` and norms `s Mu Mv`. -/
theorem Bd.matMul {Du Dv : ℕ} {Mu Mv : ℝ}
    {A B : Matrix (Fin s) (Fin s) QC} (hA : ∀ i k, Bd Du Mu (A i k))
    (hB : ∀ k j, Bd Dv Mv (B k j)) (i j : Fin s) : Bd (Du * Dv) (s * (Mu * Mv)) ((A * B) i j) := by
  rw [Matrix.mul_apply]
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_def]
    exact DenC.sum fun x hx => by
      obtain ⟨k, rfl⟩ := mem_map_finRange hx
      exact ((hA i k).mul (hB k j)).1
  · rw [QC.toC_sum]
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ (fun k => ‖QC.toC (A i k * B k j)‖) (Mu * Mv)
      fun k _ => ((hA i k).mul (hB k j)).2
    simpa [Finset.card_univ] using this

/-- **The counted matrix product**: `s³` products and `s³` additions. -/
theorem mulMC_cost {Du Dv Dm Mm b : ℕ} (hDuv : Du * Dv ∣ Dm) (hDu : Du ∣ Dm) (hDv : Dv ∣ Dm)
    (hDm : 0 < Dm) {Mu Mv : ℝ} (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (hMu' : Mu ≤ Mm) (hMv' : Mv ≤ Mm)
    (hs : s * (Mu * Mv) ≤ Mm) {A B : Matrix (Fin s) (Fin s) QC} (hA : ∀ i k, Bd Du Mu (A i k))
    (hB : ∀ k j, Bd Dv Mv (B k j)) : (mulMC A B).cost ≤ 2 * s ^ 3 * cU (Zof Mm Dm) b := by
  simp only [mulMC]
  have h : ∀ i j, (dotC (fun k => A i k) (fun k => B k j)).cost ≤ 2 * s * cU (Zof Mm Dm) b :=
    fun i j => dotC_cost hDuv hDu hDv hDm hMu hMv hMu' hMv' hs (fun k => hA i k) (fun k => hB k j)
  have h2 := finset_sum_le (fun i => ∑ j, (dotC (fun k => A i k) (fun k => B k j)).cost)
    (s * (2 * s * cU (Zof Mm Dm) b)) fun i => by
      have := finset_sum_le _ _ (h i)
      simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem addMC_cost {Z b : ℕ} {A B : Matrix (Fin s) (Fin s) QC} (hA : ∀ i j, szC (A i j) ≤ Z)
    (hB : ∀ i j, szC (B i j) ≤ Z) : (addMC A B).cost ≤ s ^ 2 * cU Z b := by
  simp only [addMC]
  have h2 := finset_sum_le (fun i => ∑ j, cAdd (A i j) (B i j)) (s * cU Z b) fun i => by
    have := finset_sum_le _ _ fun j => cAdd_le (b := b) (hA i j) (hB i j)
    simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem subMC_cost {Z b : ℕ} {A B : Matrix (Fin s) (Fin s) QC} (hA : ∀ i j, szC (A i j) ≤ Z)
    (hB : ∀ i j, szC (B i j) ≤ Z) : (subMC A B).cost ≤ s ^ 2 * cU Z b := by
  simp only [subMC]
  have h2 := finset_sum_le (fun i => ∑ j, cAdd (A i j) (B i j)) (s * cU Z b) fun i => by
    have := finset_sum_le _ _ fun j => cAdd_le (b := b) (hA i j) (hB i j)
    simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem rndMC_cost {Z b : ℕ} {A : Matrix (Fin s) (Fin s) QC} (hA : ∀ i j, szC (A i j) ≤ Z) :
    (rndMC b A).cost ≤ s ^ 2 * cU Z b := by
  simp only [rndMC]
  have h2 := finset_sum_le (fun i => ∑ j, cRnd b (A i j)) (s * cU Z b) fun i => by
    have := finset_sum_le _ _ fun j => cRnd_le (Z := Z) (b := b) (hA i j)
    simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

theorem findC_cost {α : Type*} (p : α → Cnt Bool) (c : ℕ) :
    ∀ l : List α, (∀ x ∈ l, (p x).cost ≤ c) → (findC p l).cost ≤ l.length * c
  | [], _ => by simp [findC]
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have hl := findC_cost p c l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have e : (l.length + 1) * c = l.length * c + c := Nat.add_one_mul _ _
    unfold findC
    simp only [List.length_cons, e]
    split_ifs
    · show (p x).cost ≤ _; omega
    · show (p x).cost + (findC p l).cost ≤ _; omega

end Bounds

/-! ### The rounded Neumann inverse -/

section Neumann

variable {s : ℕ}

theorem entry_le_of_norm {A : Matrix (Fin s) (Fin s) QC} {c : ℝ} (h : ‖cm A‖ ≤ c)
    (i j : Fin s) : ‖QC.toC (A i j)‖ ≤ c :=
  (norm_apply_le_norm (cm A) i j).trans h

theorem one_entry_bd (D : ℕ) (i j : Fin s) : Bd D 1 ((1 : Matrix (Fin s) (Fin s) QC) i j) := by
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq]
    exact ⟨DenC.one D, by rw [QC.toC_one, norm_one]⟩
  · rw [Matrix.one_apply_ne h]
    exact ⟨DenC.zero D, by rw [QC.toC_zero, norm_zero]; norm_num⟩

/-- **The iterates of the rounded Neumann doubling**: denominators dividing `D_E 2^b`, entries of
`P̃_k` of norm at most `2` and of `S̃_k` at most `2^{k₀} + 1`, for `k ≤ k₀` with `6^{k₀} ρ ≤ 1`. -/
theorem neuDouble_bd {b : ℕ} {E : Matrix (Fin s) (Fin s) QC} (hE : ‖cm E‖ ≤ 1) {DE : ℕ}
    (hDE : ∀ i j, DenC DE (E i j)) {k₀ : ℕ} (hρ : (6 : ℝ) ^ k₀ * ((s + s) * (1 / 2) ^ b) ≤ 1)
    {k : ℕ} (hk : k ≤ k₀) (i j : Fin s) :
    Bd (DE * 2 ^ b) 2 ((neuDouble b E k).1.get i j) ∧
      Bd (DE * 2 ^ b) (2 ^ k₀ + 1) ((neuDouble b E k).2.get i j) := by
  set ρ : ℝ := (s + s) * (1 / 2) ^ b with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have h6 : (6 : ℝ) ^ k * ρ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hρ0) hρ
  have h3 : (3 : ℝ) ^ k * ρ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hρ0) h6
  obtain ⟨hP, hS⟩ := neuDouble_err b E hE k h3
  have hden : DenC (DE * 2 ^ b) ((neuDouble b E k).1.get i j) ∧
      DenC (DE * 2 ^ b) ((neuDouble b E k).2.get i j) := by
    cases k with
    | zero =>
      simp only [neuDouble, QArr.get_ofMat]
      exact ⟨(hDE i j).mono (dvd_mul_right _ _), (one_entry_bd _ i j).1⟩
    | succ k =>
      simp only [neuDouble, QArr.get_ofMat, rndM]
      exact ⟨(DenC.rnd b _).mono (dvd_mul_left _ _), (DenC.rnd b _).mono (dvd_mul_left _ _)⟩
  refine ⟨⟨hden.1, ?_⟩, ⟨hden.2, ?_⟩⟩
  · have h1 : ‖cm (neuDouble b E k).1.get‖ ≤ 2 := by
      have hpow := normPow_le_one hE (2 ^ k)
      have := norm_le_insert' (cm (neuDouble b E k).1.get) (cm E ^ (2 ^ k))
      nlinarith
    exact entry_le_of_norm h1 i j
  · have h1 : ‖cm (neuDouble b E k).2.get‖ ≤ 2 ^ k₀ + 1 := by
      have hgeom := norm_geom_le hE (2 ^ k)
      have := norm_le_insert' (cm (neuDouble b E k).2.get)
        (∑ a ∈ Finset.range (2 ^ k), cm E ^ a)
      have h2k : ((2 ^ k : ℕ) : ℝ) ≤ 2 ^ k₀ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
      nlinarith
    exact entry_le_of_norm h1 i j

/-- After `k₀ ≥ 1` doublings the stored sum is rounded: denominators dividing `2^b`. -/
theorem neuDouble_bd_last {b : ℕ} {E : Matrix (Fin s) (Fin s) QC} (hE : ‖cm E‖ ≤ 1) {DE : ℕ}
    (hDE : ∀ i j, DenC DE (E i j)) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (hρ : (6 : ℝ) ^ k₀ * ((s + s) * (1 / 2) ^ b) ≤ 1) (i j : Fin s) :
    Bd (2 ^ b) (2 ^ k₀ + 1) ((neuDouble b E k₀).2.get i j) := by
  refine ⟨?_, (neuDouble_bd hE hDE hρ le_rfl i j).2.2⟩
  obtain ⟨k, rfl⟩ : ∃ k, k₀ = k + 1 := ⟨k₀ - 1, by omega⟩
  simp only [neuDouble, QArr.get_ofMat, rndM]
  exact DenC.rnd b _

/-- **The counted Neumann doubling**: each doubling costs `4s³ + 3s²` operations on numbers of at
most `Z` bits. -/
theorem neuDoubleC_cost {b : ℕ} {E : Matrix (Fin s) (Fin s) QC} (hE : ‖cm E‖ ≤ 1) {DE : ℕ}
    (hDE : ∀ i j, DenC DE (E i j)) {k₀ : ℕ} (hρ : (6 : ℝ) ^ k₀ * ((s + s) * (1 / 2) ^ b) ≤ 1)
    {Dm Mm : ℕ} (hDm : 0 < Dm) (hDc : DE * 2 ^ b * (DE * 2 ^ b) ∣ Dm)
    (hM : (2 ^ k₀ + 1 : ℝ) + s * (2 * (2 ^ k₀ + 1)) ≤ Mm) :
    ∀ k ≤ k₀, (neuDoubleC b E k).cost ≤ k * (4 * s ^ 3 + 3 * s ^ 2) * cU (Zof Mm Dm) b := by
  intro k hk
  induction k with
  | zero => simp [neuDoubleC]
  | succ k ih =>
    have hk' : k ≤ k₀ := by omega
    have hih := ih hk'
    set Dc := DE * 2 ^ b with hDcdef
    have hDc1 : Dc ∣ Dm := (dvd_mul_right Dc Dc).trans hDc
    have hbd := fun i j => neuDouble_bd hE hDE hρ hk' i j
    set P := (neuDouble b E k).1.get with hPdef
    set S := (neuDouble b E k).2.get with hSdef
    have hPb : ∀ i j, Bd Dc 2 (P i j) := fun i j => (hbd i j).1
    have hSb : ∀ i j, Bd Dc (2 ^ k₀ + 1) (S i j) := fun i j => (hbd i j).2
    have hK1 : (1 : ℝ) ≤ 2 ^ k₀ := one_le_pow₀ (by norm_num)
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have m2 : (2 : ℝ) ≤ Mm := by nlinarith
    have mS : (2 ^ k₀ + 1 : ℝ) ≤ Mm := by nlinarith
    have mPP : (s : ℝ) * (2 * 2) ≤ Mm := by nlinarith
    have mPS : (s : ℝ) * (2 * (2 ^ k₀ + 1)) ≤ Mm := by nlinarith
    have c1 := mulMC_cost (b := b) hDc hDc1 hDc1 hDm (by norm_num) (by norm_num) m2 m2 mPP hPb hPb
    have c2 := mulMC_cost (b := b) hDc hDc1 hDc1 hDm (by norm_num) (by positivity) m2 mS mPS hPb
      hSb
    have hPP : ∀ i j, Bd (Dc * Dc) (s * (2 * 2)) ((P * P) i j) := Bd.matMul hPb hPb
    have hPS : ∀ i j, Bd (Dc * Dc) (s * (2 * (2 ^ k₀ + 1))) ((P * S) i j) := Bd.matMul hPb hSb
    have c3 := rndMC_cost (b := b) (A := P * P) fun i j => (hPP i j).sz hDc hDm mPP
    have c4 := addMC_cost (b := b) (A := S) (B := P * S) (fun i j => (hSb i j).sz hDc1 hDm mS)
      fun i j => (hPS i j).sz hDc hDm mPS
    have hSPS : ∀ i j, Bd (Dc * Dc) ((2 ^ k₀ + 1) + s * (2 * (2 ^ k₀ + 1))) ((S + P * S) i j) :=
      fun i j => ((hSb i j).mono (dvd_mul_right _ _) le_rfl).add (hPS i j)
    have c5 := rndMC_cost (b := b) (A := S + P * S) fun i j => (hSPS i j).sz hDc hDm hM
    simp only [neuDoubleC]
    rw [neuDoubleC_val, mulMC_val, mulMC_val, ← hPdef, ← hSdef, addMC_val]
    nlinarith

/-- **The counted approximate inverse** of `Q`: `s²` operations for `1 - Q` and `k₀` doublings. -/
theorem neuInvC_cost {b k₀ : ℕ} {Q : Matrix (Fin s) (Fin s) QC} (hQ : ‖cm (1 - Q)‖ ≤ 1) {DE : ℕ}
    {MQ : ℝ} (hQd : ∀ i j, Bd DE MQ (Q i j)) (hρ : (6 : ℝ) ^ k₀ * ((s + s) * (1 / 2) ^ b) ≤ 1)
    {Dm Mm : ℕ} (hDm : 0 < Dm) (hDc : DE * 2 ^ b * (DE * 2 ^ b) ∣ Dm) (hMQ : MQ ≤ Mm)
    (hM : (2 ^ k₀ + 1 : ℝ) + s * (2 * (2 ^ k₀ + 1)) ≤ Mm) :
    (neuInvC b k₀ Q).cost ≤ (s ^ 2 + k₀ * (4 * s ^ 3 + 3 * s ^ 2)) * cU (Zof Mm Dm) b := by
  have hDE : DE ∣ Dm := (dvd_mul_right DE (2 ^ b)).trans ((dvd_mul_right _ _).trans hDc)
  have hK1 : (1 : ℝ) ≤ 2 ^ k₀ := one_le_pow₀ (by norm_num)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have m1 : (1 : ℝ) ≤ Mm := by nlinarith
  have c1 := subMC_cost (b := b) (A := 1) (B := Q)
    (fun i j => (one_entry_bd 1 i j).sz (one_dvd _) hDm m1) fun i j => (hQd i j).sz hDE hDm hMQ
  have hEd : ∀ i j, DenC DE ((1 - Q) i j) := fun i j => by
    rw [Matrix.sub_apply]; exact (one_entry_bd DE i j).1.sub (hQd i j).1
  have c2 := neuDoubleC_cost (b := b) hQ hEd hρ hDm hDc hM k₀ le_rfl
  simp only [neuInvC]
  rw [subMC_val]
  nlinarith

end Neumann

/-! ### Traces, quadratic forms and the Gram matrix -/

section Forms

variable {s : ℕ}

theorem norm_toC_list_sum_le {M : ℝ} :
    ∀ {l : List QC}, (∀ x ∈ l, ‖QC.toC x‖ ≤ M) → ‖QC.toC l.sum‖ ≤ l.length * M
  | [], _ => by simp [QC.toC_zero]
  | x :: l, h => by
    rw [List.sum_cons, QC.toC_add, List.length_cons]
    have h1 := h x (List.mem_cons_self ..)
    have h2 := norm_toC_list_sum_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    push_cast
    nlinarith [norm_add_le (QC.toC x) (QC.toC l.sum)]

theorem Bd.list_sum {D : ℕ} {M : ℝ} {l : List QC} (h : ∀ x ∈ l, Bd D M x) :
    Bd D (l.length * M) l.sum :=
  ⟨DenC.sum fun x hx => (h x hx).1, norm_toC_list_sum_le fun x hx => (h x hx).2⟩

theorem Bd.fin_sum {D : ℕ} {M : ℝ} {f : Fin s → QC} (h : ∀ k, Bd D M (f k)) :
    Bd D (s * M) (∑ k, f k) := by
  rw [Fin.sum_univ_def]
  have := Bd.list_sum (l := (List.finRange s).map f) (D := D) (M := M) fun x hx => by
    obtain ⟨k, rfl⟩ := mem_map_finRange hx
    exact h k
  simpa using this

/-- The size of the real part. -/
theorem Bd.szQ_re {D Dm Mm : ℕ} {M : ℝ} {a : QC} (h : Bd D M a) (hD : D ∣ Dm) (hDm : 0 < Dm)
    (hM : M ≤ Mm) : szQ a.re ≤ Zof Mm Dm :=
  szQ_le_Z h.1.1 hD hDm ((Complex.abs_re_le_norm (QC.toC a)).trans (h.2.trans hM))

theorem trC_cost {M : Matrix (Fin s) (Fin s) QC} {D Dm Mm b : ℕ} {Mx : ℝ} (hMx : 0 ≤ Mx)
    (hd : ∀ a, Bd D Mx (M a a)) (hD : D ∣ Dm) (hDm : 0 < Dm) (hM : s * Mx ≤ Mm) :
    (trC M).cost ≤ s * cU (Zof Mm Dm) b := by
  have := sumC_cost (b := b) hD hDm hMx ((List.finRange s).map fun a => M a a) 0 0 Bd.zero_acc
    (fun x hx => by obtain ⟨k, rfl⟩ := mem_map_finRange hx; exact hd k) (by simpa using hM)
  simpa [trC] using this

theorem trQ_szQ {M : Matrix (Fin s) (Fin s) QC} {D Dm Mm : ℕ} {Mx : ℝ}
    (hd : ∀ a, Bd D Mx (M a a)) (hD : D ∣ Dm) (hDm : 0 < Dm) (hM : s * Mx ≤ Mm) :
    szQ (trQ M) ≤ Zof Mm Dm :=
  (Bd.fin_sum hd).szQ_re hD hDm hM

theorem quadRowC_cost {v : Fin s → QC} {M : Matrix (Fin s) (Fin s) QC} {Dv DM Dm Mm b : ℕ}
    {MM : ℝ} (hMM : 0 ≤ MM) (hv : ∀ a, Bd Dv 1 (v a)) (hMd : ∀ a c, Bd DM MM (M a c))
    (hDm : 0 < Dm) (hD1 : Dv ∣ Dm) (hD2 : DM ∣ Dm) (hD3 : Dv * DM ∣ Dm) (hD4 : Dv * DM * Dv ∣ Dm)
    (hM1 : 1 ≤ (Mm : ℝ)) (hM2 : MM ≤ Mm) (hM3 : s * MM ≤ Mm) (a : Fin s) :
    (quadRowC v M a).cost ≤ 3 * s * cU (Zof Mm Dm) b := by
  have hvM : ∀ c, Bd (Dv * DM) (1 * MM) (v a * M a c) := fun c => (hv a).mul (hMd a c)
  have hterm : ∀ c, Bd (Dv * DM * Dv) MM (v a * M a c * star (v c)) :=
    fun c => ((hvM c).mul (hv c).star).mono dvd_rfl (le_of_eq (by ring))
  have h1 : ((List.finRange s).map fun c =>
      cMul (v a) (M a c) + cMul (v a * M a c) (star (v c))).sum ≤ s * (2 * cU (Zof Mm Dm) b) := by
    have := list_sum_map_le (List.finRange s)
      (fun c => cMul (v a) (M a c) + cMul (v a * M a c) (star (v c))) (2 * cU (Zof Mm Dm) b)
      fun c _ => by
        have e1 := cMul_le (b := b) ((hv a).sz hD1 hDm hM1) ((hMd a c).sz hD2 hDm hM2)
        have e2 := cMul_le (b := b) ((hvM c).sz hD3 hDm (by simpa using hM2))
          ((hv c).star.sz hD1 hDm hM1)
        omega
    simpa using this
  have h2 := sumC_cost (b := b) hD4 hDm (by positivity)
    ((List.finRange s).map fun c => v a * M a c * star (v c)) 0 0 Bd.zero_acc
    (fun x hx => by obtain ⟨c, rfl⟩ := mem_map_finRange hx; exact hterm c) (by simpa using hM3)
  simp only [List.length_map, List.length_finRange] at h2
  simp only [quadRowC]
  nlinarith

theorem quadRowC_bd {v : Fin s → QC} {M : Matrix (Fin s) (Fin s) QC} {Dv DM : ℕ} {MM : ℝ}
    (hv : ∀ a, Bd Dv 1 (v a)) (hMd : ∀ a c, Bd DM MM (M a c)) (a : Fin s) :
    Bd (Dv * DM * Dv) (s * MM) (quadRowC v M a).val := by
  rw [quadRowC_val]
  exact (Bd.fin_sum fun c => ((hv a).mul (hMd a c)).mul (hv c).star).mono dvd_rfl
    (le_of_eq (by ring))

/-- **The counted quadratic form**: `3s² + s` operations. -/
theorem quadC_cost {v : Fin s → QC} {M : Matrix (Fin s) (Fin s) QC} {Dv DM Dm Mm b : ℕ}
    {MM : ℝ} (hMM : 0 ≤ MM) (hv : ∀ a, Bd Dv 1 (v a)) (hMd : ∀ a c, Bd DM MM (M a c))
    (hDm : 0 < Dm) (hD1 : Dv ∣ Dm) (hD2 : DM ∣ Dm) (hD3 : Dv * DM ∣ Dm) (hD4 : Dv * DM * Dv ∣ Dm)
    (hM1 : 1 ≤ (Mm : ℝ)) (hM2 : MM ≤ Mm) (hM3 : s * (s * MM) ≤ Mm) :
    (quadC v M).cost ≤ (3 * s ^ 2 + s) * cU (Zof Mm Dm) b := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hM3' : s * MM ≤ Mm := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp only [Nat.cast_zero, zero_mul]; exact Nat.cast_nonneg _
    · have : (1 : ℝ) ≤ s := by exact_mod_cast h
      nlinarith
  have h1 : ((List.finRange s).map fun a => (quadRowC v M a).cost).sum ≤
      s * (3 * s * cU (Zof Mm Dm) b) := by
    have := list_sum_map_le (List.finRange s) (fun a => (quadRowC v M a).cost)
      (3 * s * cU (Zof Mm Dm) b) fun a _ =>
        quadRowC_cost (b := b) hMM hv hMd hDm hD1 hD2 hD3 hD4 hM1 hM2 hM3' a
    simpa using this
  have h2 := sumC_cost (b := b) (M := s * MM) hD4 hDm (by positivity)
    ((List.finRange s).map fun a => (quadRowC v M a).val) 0 0 Bd.zero_acc
    (fun x hx => by
      obtain ⟨a, rfl⟩ := mem_map_finRange hx
      exact quadRowC_bd hv hMd a) (by simpa using hM3)
  simp only [List.length_map, List.length_finRange] at h2
  simp only [quadC]
  nlinarith

theorem quadQ_szQ {v : Fin s → QC} {M : Matrix (Fin s) (Fin s) QC} {Dv DM Dm Mm : ℕ}
    {MM : ℝ} (hv : ∀ a, Bd Dv 1 (v a)) (hMd : ∀ a c, Bd DM MM (M a c))
    (hDm : 0 < Dm) (hD4 : Dv * DM * Dv ∣ Dm) (hM3 : s * (s * MM) ≤ Mm) :
    szQ (quadQ v M) ≤ Zof Mm Dm := by
  have h : Bd (Dv * DM * Dv) (s * (s * (1 * MM * 1))) (∑ a, ∑ c, v a * M a c * star (v c)) :=
    Bd.fin_sum fun a => Bd.fin_sum fun c => ((hv a).mul (hMd a c)).mul (hv c).star
  exact h.szQ_re hD4 hDm (by simpa using hM3)

variable {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

theorem gram_bd {X : Matrix ρ (Fin s) QC} {DX : ℕ} (hX : ∀ i a, Bd DX 1 (X i a)) (I : List ρ)
    (a c : Fin s) : Bd (DX * DX) I.length ((gramQ X I).get a c) := by
  have e : (gramQ X I).get a c = (I.map fun i => star (X i a) * X i c).sum := by
    unfold gramQ; exact QArr.get_ofMat_apply _ a c
  rw [e]
  have := Bd.list_sum (l := I.map fun i => star (X i a) * X i c) (D := DX * DX) (M := 1 * 1)
    fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      exact (hX i a).star.mul (hX i c)
  simpa using this

/-- **The counted Gram matrix**: `2 |𝓘| s²` operations. -/
theorem gramC_cost {X : Matrix ρ (Fin s) QC} {DX : ℕ} (hX : ∀ i a, Bd DX 1 (X i a)) (I : List ρ)
    {Dm Mm b : ℕ} (hDm : 0 < Dm) (hDX : DX ∣ Dm) (hDX2 : DX * DX ∣ Dm) (hM1 : 1 ≤ (Mm : ℝ))
    (hM : (I.length : ℝ) ≤ Mm) : (gramC X I).cost ≤ 2 * I.length * s ^ 2 * cU (Zof Mm Dm) b := by
  have he : ∀ a c, (gramEntryC X I a c).cost ≤ 2 * I.length * cU (Zof Mm Dm) b := by
    have e2 : 2 * I.length * cU (Zof Mm Dm) b =
        I.length * cU (Zof Mm Dm) b + I.length * cU (Zof Mm Dm) b := by ring
    rw [e2]
    intro a c
    have h1 : (I.map fun i => cMul (star (X i a)) (X i c)).sum ≤ I.length * cU (Zof Mm Dm) b := by
      have := list_sum_map_le I (fun i => cMul (star (X i a)) (X i c)) (cU (Zof Mm Dm) b)
        fun i _ => cMul_le ((hX i a).star.sz hDX hDm hM1) ((hX i c).sz hDX hDm hM1)
      simpa using this
    have h2 := sumC_cost (b := b) hDX2 hDm (zero_le_one) (I.map fun i => star (X i a) * X i c) 0 0
      Bd.zero_acc (fun x hx => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        simpa using (hX i a).star.mul (hX i c)) (by simpa using hM)
    simp only [List.length_map] at h2
    simp only [gramEntryC]
    omega
  simp only [gramC]
  have h2 := finset_sum_le (fun a => ∑ c, (gramEntryC X I a c).cost)
    (s * (2 * I.length * cU (Zof Mm Dm) b)) fun a => by
      have := finset_sum_le _ _ (he a)
      simpa using this
  simp only [Fintype.card_fin] at h2
  refine h2.trans (le_of_eq ?_)
  ring

end Forms

/-! ### One stage -/

section Stage

variable {s : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

/-- The common denominator `(d D_X² 2^b)²` of the numbers of one stage. -/
def stDen (d DX b : ℕ) : ℕ := (d * DX ^ 2 * 2 ^ b) ^ 2

/-- The bound `16 s³ (2^k + s + 4)²` on the norms of the numbers of one stage. -/
def stMag (s k : ℕ) : ℕ := 16 * s ^ 3 * (2 ^ k + s + 4) ^ 2

/-- The operations of the data of one step: `7 + 4s³ + 2s² + 2s + 2(s² + k(4s³ + 3s²))`. -/
def scoreOps (s k : ℕ) : ℕ :=
  7 + 4 * s ^ 3 + 2 * s ^ 2 + 2 * s + 2 * (s ^ 2 + k * (4 * s ^ 3 + 3 * s ^ 2))

/-- The operations of one step with `r` candidate rows. -/
def stepOps (s k r : ℕ) : ℕ := scoreOps s k + r * (6 * s ^ 2 + 3 * s + 3)

theorem norm_one_sub_le {Q : Matrix (Fin s) (Fin s) QC} {d : ℝ} (hd : 4 ≤ d)
    (hlo : (4 / d) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ cm Q) (hup : cm Q ≤ 1) :
    ‖cm (1 - Q)‖ ≤ 1 := by
  have hd0 : 0 < d := by linarith
  have hE : cm (1 - Q) = 1 - cm Q := by rw [cm_sub, cm_one]
  have h0 : 0 ≤ 1 - cm Q := sub_nonneg.2 hup
  have h1 : 1 - cm Q ≤ (1 - 4 / d) • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [sub_smul, one_smul]
    exact sub_le_sub_left hlo 1
  have hc0 : 0 ≤ 1 - 4 / d := by rw [sub_nonneg, div_le_one hd0]; exact hd
  rw [hE]
  exact (norm_le_of_nonneg_of_le h0 hc0 h1).trans
    (by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hd0.le])

/-- **The barrier matrices of a step** (as in `apxScore_err`): under the barrier invariant, the two
shifted barrier matrices satisfy `(4/d) I ⪯ Q ⪯ I`. -/
theorem step_spectral {X : Matrix ρ (Fin s) QC} (hs1 : 1 ≤ s) (h8 : 8 * s ≤ Fintype.card ρ)
    {I : List ρ} (hI : I.Nodup) (hlen : I.length < s) (hinv : BarrierInv (cm X) I.toFinset) :
    ((4 / Fintype.card ρ : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤
        cm (scalarQ ((4 * s + 4 * I.length) / Fintype.card ρ) - (gramQ X I).get) ∧
      cm (scalarQ ((4 * s + 4 * I.length) / Fintype.card ρ) - (gramQ X I).get) ≤ 1) ∧
    ((4 / Fintype.card ρ : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤
        cm (scalarQ ((4 * s + 4 * I.length) / Fintype.card ρ + 4 / Fintype.card ρ) -
          (gramQ X I).get) ∧
      cm (scalarQ ((4 * s + 4 * I.length) / Fintype.card ρ + 4 / Fintype.card ρ) -
        (gramQ X I).get) ≤ 1) := by
  have : Nonempty (Fin s) := ⟨⟨0, hs1⟩⟩
  set d := Fintype.card ρ with hd
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  set Y := cm X with hY
  set J := I.toFinset with hJdef
  have hJ : J.card = I.length := List.toFinset_card_of_nodup hI
  have hu' : exU (σ := Fin s) J = (4 * s + 4 * I.length) / d := by
    simp only [exU, hJ, Fintype.card_fin]
    rfl
  set Δ : ℝ := 4 / d with hΔ
  have hΔ0 : 0 ≤ Δ := by positivity
  have huΔ : exU (σ := Fin s) J + Δ ≤ 1 := by
    rw [hu', hΔ, ← add_div, div_le_one hd0]
    have h1 : (I.length : ℝ) + 1 ≤ s := by exact_mod_cast hlen
    have h2 : (8 * s : ℝ) ≤ d := by exact_mod_cast h8
    linarith
  have huQR : (((4 * s + 4 * I.length) / d : ℚ) : ℝ) = exU (σ := Fin s) J := by
    rw [hu']; push_cast; ring
  have hT : cm (gramQ X I).get = rowGram Y J := cm_gramQ X hI
  have hA : cm (scalarQ ((4 * s + 4 * I.length) / d) - (gramQ X I).get) = exA Y J := by
    rw [cm_sub, cm_scalarQ, hT, huQR]; rfl
  have hR : cm (scalarQ ((4 * s + 4 * I.length) / d + 4 / d) - (gramQ X I).get) =
      exA Y J + Δ • (1 : Matrix (Fin s) (Fin s) ℂ) := by
    rw [cm_sub, cm_scalarQ, hT]
    have : ((((4 * s + 4 * I.length) / d + 4 / d : ℚ)) : ℝ) = exU (σ := Fin s) J + Δ := by
      rw [hΔ]; push_cast; rw [← huQR]; push_cast; ring
    rw [this, add_smul]
    simp only [exA]; abel
  have hT0 : 0 ≤ rowGram Y J := rowGram_nonneg Y J
  obtain ⟨⟨hloA, hupA⟩, ⟨hloR, hupR⟩, -, -, -⟩ :=
    barrier_bounds hT0 hd0 hΔ0 huΔ hinv.1 hinv.2
  have eR : (exU (σ := Fin s) J + Δ) • (1 : Matrix (Fin s) (Fin s) ℂ) - rowGram Y J =
      exA Y J + Δ • 1 := by
    rw [add_smul]; simp only [exA]; abel
  rw [eR] at hloR hupR
  change (4 / d : ℝ) • (1 : Matrix (Fin s) (Fin s) ℂ) ≤ exA Y J at hloA
  change exA Y J ≤ 1 at hupA
  rw [hA, hR]
  exact ⟨⟨hloA, hupA⟩, ⟨hloR, hupR⟩⟩

theorem selDbl_facts {d : ℕ} (hd : 2 ≤ d) : 1 ≤ selDbl d ∧ d ≤ 2 ^ selDbl d := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (d * (2 * Nat.clog 2 d + 1))
  have h2 : d ≤ d * (2 * Nat.clog 2 d + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : d ≤ 2 ^ selDbl d := h2.trans h
  refine ⟨?_, h3⟩
  by_contra hc
  have : selDbl d = 0 := by omega
  rw [this] at h3
  omega

theorem stMag_ge (s k : ℕ) (hs : 1 ≤ s) :
    s ^ 3 * (2 ^ k + 1) ^ 2 ≤ stMag s k ∧ (2 ^ k + 1) + s * (2 * (2 ^ k + 1)) ≤ stMag s k ∧
      s + 2 ≤ stMag s k ∧ 2 ^ k + 8 * s ≤ stMag s k := by
  have hK : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h1 : 2 ^ k + 1 ≤ 2 ^ k + s + 4 := by omega
  have h2 : (2 ^ k + 1) ^ 2 ≤ (2 ^ k + s + 4) ^ 2 := Nat.pow_le_pow_left h1 2
  have hs3 : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ hs
  have hA : 2 ^ k + s + 4 ≤ (2 ^ k + s + 4) ^ 2 := by nlinarith
  unfold stMag
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc s ^ 3 * (2 ^ k + 1) ^ 2 ≤ s ^ 3 * (2 ^ k + s + 4) ^ 2 := Nat.mul_le_mul_left _ h2
      _ ≤ 16 * s ^ 3 * (2 ^ k + s + 4) ^ 2 := by nlinarith
  · have e1 : (2 ^ k + 1) + s * (2 * (2 ^ k + 1)) ≤ 3 * s * (2 ^ k + s + 4) := by nlinarith
    have hs1 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    have e2 : 3 * s * (2 ^ k + s + 4) ≤ 3 * s ^ 3 * (2 ^ k + s + 4) ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hs1) hA
    have e3 : 3 * s ^ 3 * (2 ^ k + s + 4) ^ 2 ≤ 16 * s ^ 3 * (2 ^ k + s + 4) ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
    omega
  · nlinarith
  · nlinarith

/-- The size bound `Z` of the numbers of a stage of dimension `d` with `s` steps. -/
def stZ (s d DX : ℕ) : ℕ := Zof (stMag s (selDbl d)) (stDen d DX (selBits d))

/-- The cost bound `cU` of one operation in a stage of dimension `d` with `s` steps. -/
def stC (s d DX : ℕ) : ℕ := cU (stZ s d DX) (selBits d)

theorem stDen_dvd (d DX b : ℕ) :
    DX ∣ stDen d DX b ∧ DX * DX ∣ stDen d DX b ∧ d ∣ stDen d DX b ∧
      d * DX ^ 2 ∣ stDen d DX b ∧ d * DX ^ 2 * 2 ^ b * (d * DX ^ 2 * 2 ^ b) ∣ stDen d DX b ∧
      2 ^ b ∣ stDen d DX b ∧ 2 ^ b * 2 ^ b ∣ stDen d DX b ∧ DX * 2 ^ b ∣ stDen d DX b ∧
      DX * 2 ^ b * DX ∣ stDen d DX b ∧ DX * (2 ^ b * 2 ^ b) ∣ stDen d DX b ∧
      DX * (2 ^ b * 2 ^ b) * DX ∣ stDen d DX b := by
  unfold stDen
  refine ⟨⟨d ^ 2 * DX ^ 3 * (2 ^ b) ^ 2, by ring⟩, ⟨d ^ 2 * DX ^ 2 * (2 ^ b) ^ 2, by ring⟩,
    ⟨d * DX ^ 4 * (2 ^ b) ^ 2, by ring⟩, ⟨d * DX ^ 2 * (2 ^ b) ^ 2, by ring⟩, ⟨1, by ring⟩,
    ⟨d ^ 2 * DX ^ 4 * 2 ^ b, by ring⟩, ⟨d ^ 2 * DX ^ 4, by ring⟩,
    ⟨d ^ 2 * DX ^ 3 * 2 ^ b, by ring⟩, ⟨d ^ 2 * DX ^ 2 * 2 ^ b, by ring⟩,
    ⟨d ^ 2 * DX ^ 3, by ring⟩, ⟨d ^ 2 * DX ^ 2, by ring⟩⟩

theorem stDen_pos {d DX b : ℕ} (hd : 0 < d) (hDX : 0 < DX) : 0 < stDen d DX b := by
  unfold stDen; positivity

theorem scalarQ_bd {q : ℚ} {d : ℕ} (hq : q.den ∣ d) {M : ℝ} (hM : |(q : ℝ)| ≤ M) (hM0 : 0 ≤ M)
    (a c : Fin s) : Bd d M ((scalarQ q : Matrix (Fin s) (Fin s) QC) a c) := by
  by_cases h : a = c
  · subst h
    simp only [scalarQ, diagonal_apply_eq]
    refine ⟨DenC.ofQ hq, ?_⟩
    rw [QC.toC_ofQ, show ((q : ℂ)) = (((q : ℝ)) : ℂ) by norm_cast, Complex.norm_real,
      Real.norm_eq_abs]
    exact hM
  · simp only [scalarQ, diagonal_apply_ne _ h]
    exact ⟨DenC.zero d, by rw [QC.toC_zero, norm_zero]; exact hM0⟩

theorem szQ_three_quarters : szQ (3 / 4) ≤ 6 := by
  have h4 : (4 : ℕ).size ≤ 3 := Nat.size_le.2 (by norm_num)
  have hden : (3 / 4 : ℚ).den ∣ 4 := by
    have := den_intDiv_dvd 3 4
    push_cast at this
    exact this
  have := szQ_le hden (by norm_num) (M := 1) (by norm_num [abs_of_pos])
  simp only [one_mul] at this
  omega

theorem szQ_natCast_le {n Dm Mm : ℕ} (hDm : 0 < Dm) (h : n ≤ Mm) :
    szQ (n : ℚ) ≤ Zof Mm Dm :=
  szQ_le_Z (D := 1) (by simp) (one_dvd _) hDm (by
    rw [Rat.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast h)

theorem cIdx_le {d Dm Mm b : ℕ} (hd : 0 < d) (hdD : d ∣ Dm) (hDm : 0 < Dm) :
    cIdx d ≤ cU (Zof Mm Dm) b := by
  have _ := hd  -- not needed by this proof; kept in the statement
  have h1 : d.size ≤ Dm.size := Nat.size_le_size (Nat.le_of_dvd hDm hdD)
  unfold cIdx cU Zof
  have h2 : d.size + 1 ≤ 6 * (2 * ((Mm * Dm).size + Dm.size)) + b + 8 := by omega
  have h3 : 6 * (2 * ((Mm * Dm).size + Dm.size)) + b + 8 ≤
      (6 * (2 * ((Mm * Dm).size + Dm.size)) + b + 8) ^ 2 := Nat.le_self_pow (by norm_num) _
  omega

set_option maxHeartbeats 1000000 in
/-- **The cost of one step**: the data of the step (computed once), and the test of one candidate
row (a scan of the selected list, two quadratic forms and three rational operations), under the
barrier invariant of the run. -/
theorem stepC_cost {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {DX : ℕ} (hDX0 : 0 < DX) (hDX : ∀ i a, DenC DX (X i a))
    {I : List ρ} (hI : I.Nodup) (hlen : I.length < s) (hinv : BarrierInv (cm X) I.toFinset) :
    (scoreDataC X (Fintype.card ρ) (selBits (Fintype.card ρ)) (selDbl (Fintype.card ρ)) I).cost ≤
        scoreOps s (selDbl (Fintype.card ρ)) * stC s (Fintype.card ρ) DX ∧
      ∀ i, (testC (scoreData X (Fintype.card ρ) (selBits (Fintype.card ρ))
        (selDbl (Fintype.card ρ)) I) X (Fintype.card ρ) I i).cost ≤
          (6 * s ^ 2 + 3 * s + 3) * stC s (Fintype.card ρ) DX := by
  set d := Fintype.card ρ with hd
  set b := selBits d with hb
  set k := selDbl d with hk
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast (by omega : 4 ≤ d)
  obtain ⟨hk1, hdK⟩ := selDbl_facts (d := d) (by omega)
  rw [← hk] at hk1 hdK
  have hρ6 : (6 : ℝ) ^ k * ((s + s) * (1 / 2) ^ b) ≤ 1 := by
    obtain ⟨-, h2⟩ := sel_params (d := d) (s := s) (by omega) (by omega)
    have h3 : (0 : ℝ) ≤ d / 4 * Real.exp (-4 * (2 ^ selDbl d : ℕ) / d) := by positivity
    have h4 : (1 : ℝ) / (16 * (d : ℝ) ^ 5) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) ^ 5 := one_le_pow₀ (by linarith)
      linarith
    linarith
  set Dm := stDen d DX b with hDmdef
  set Mm := stMag s k with hMmdef
  have hDm : 0 < Dm := stDen_pos hd0 hDX0
  obtain ⟨dX, dXX, dd, dE, dEE, dB, dBB, dXB, dXBX, dXBB, dXBBX⟩ := stDen_dvd d DX b
  rw [← hDmdef] at dX dXX dd dE dEE dB dBB dXB dXBX dXBB dXBBX
  obtain ⟨m1, m2, m3, m4⟩ := stMag_ge s k hs1
  rw [← hMmdef] at m1 m2 m3 m4
  have hK1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hjR : (I.length : ℝ) ≤ s := by exact_mod_cast hlen.le
  have ns3 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
  have ns23 : s ^ 2 ≤ s ^ 3 := Nat.pow_le_pow_right hs1 (by norm_num)
  have ns31 : 1 ≤ s ^ 3 := Nat.one_le_pow _ _ hs1
  have nKK : 2 ^ k + 1 ≤ (2 ^ k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have nK2 : (2 ^ k + 1) * (2 ^ k + 1) = (2 ^ k + 1) ^ 2 := (sq _).symm
  have n1 : 2 ^ k + 1 ≤ Mm := le_trans (by simpa using Nat.mul_le_mul ns31 nKK) m1
  have n2 : s * (2 ^ k + 1) ≤ Mm := le_trans (Nat.mul_le_mul ns3 nKK) m1
  have n3 : s * ((2 ^ k + 1) * (2 ^ k + 1)) ≤ Mm :=
    le_trans (by rw [nK2]; exact Nat.mul_le_mul_right _ ns3) m1
  have n4 : s * (s * (2 ^ k + 1)) ≤ Mm := le_trans (by
    rw [← Nat.mul_assoc, ← sq]; exact Nat.mul_le_mul ns23 nKK) m1
  have n5 : s * (s * (s * ((2 ^ k + 1) * (2 ^ k + 1)))) ≤ Mm := le_trans (le_of_eq (by ring)) m1
  have n6 : s * (2 ^ k + 1) + s * (2 ^ k + 1) ≤ Mm := le_trans (by nlinarith) m2
  have M3 : (s : ℝ) + 2 ≤ Mm := by exact_mod_cast m3
  have M1 : (1 : ℝ) ≤ Mm := by linarith
  have M2 : (2 : ℝ) ≤ Mm := by linarith
  have r2 : ((2 : ℝ) ^ k + 1) + s * (2 * (2 ^ k + 1)) ≤ Mm := by exact_mod_cast m2
  have MK : (2 : ℝ) ^ k + 1 ≤ Mm := by exact_mod_cast n1
  have MsK : (s : ℝ) * (2 ^ k + 1) ≤ Mm := by exact_mod_cast n2
  have MsKK : (s : ℝ) * ((2 ^ k + 1) * (2 ^ k + 1)) ≤ Mm := by exact_mod_cast n3
  have Ms2K : (s : ℝ) * (s * (2 ^ k + 1)) ≤ Mm := by exact_mod_cast n4
  have Ms3KK : (s : ℝ) * (s * (s * ((2 ^ k + 1) * (2 ^ k + 1)))) ≤ Mm := by exact_mod_cast n5
  have MbT : (s : ℝ) * (2 ^ k + 1) + s * (2 ^ k + 1) ≤ Mm := by exact_mod_cast n6
  have MQ : (2 : ℝ) + I.length ≤ Mm := by linarith
  have Mj : (I.length : ℝ) ≤ Mm := by linarith
  -- the entries of the frame
  have hXb : ∀ i a, Bd DX 1 (X i a) := fun i a =>
    ⟨hDX i a, (norm_apply_le_norm (cm X) i a).trans hX⟩
  -- the barrier matrices
  obtain ⟨⟨hlo1, hup1⟩, ⟨hlo2, hup2⟩⟩ := step_spectral (X := X) hs1 (by omega) hI hlen hinv
  rw [← hd] at hlo1 hup1 hlo2 hup2
  have hE1 := norm_one_sub_le hd4 hlo1 hup1
  have hE2 := norm_one_sub_le hd4 hlo2 hup2
  set T := (gramQ X I).get with hTdef
  have hT : ∀ a c, Bd (DX * DX) I.length (T a c) := gram_bd hXb I
  set u : ℚ := (4 * s + 4 * I.length) / d with hudef
  have hu0 : (0 : ℝ) ≤ u := by rw [hudef]; push_cast; positivity
  have hu1 : (u : ℝ) ≤ 1 := by
    rw [hudef]; push_cast
    rw [div_le_one hdR]
    have : (8 * s : ℝ) ≤ d := by exact_mod_cast (by omega : 8 * s ≤ d)
    linarith
  have hud : u.den ∣ d := by
    have := den_intDiv_dvd (4 * s + 4 * I.length : ℕ) d
    rw [hudef]
    push_cast at this ⊢
    exact this
  have h4d : (4 / d : ℚ).den ∣ d := by
    have := den_intDiv_dvd 4 d
    push_cast at this
    exact this
  have h4d1 : |((4 / d : ℚ) : ℝ)| ≤ 1 := by
    push_cast
    rw [abs_of_nonneg (by positivity), div_le_one hdR]
    exact hd4
  have hu'd : (u + 4 / d).den ∣ d := (Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hud h4d)
  have hu'2 : |((u + 4 / d : ℚ) : ℝ)| ≤ 2 := by
    have h4 : (0 : ℝ) ≤ ((4 / d : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]; positivity
    rw [Rat.cast_add, abs_of_nonneg (by linarith)]
    linarith [(abs_le.1 h4d1).2]
  have hS1 : ∀ a c, Bd d 2 ((scalarQ u : Matrix (Fin s) (Fin s) QC) a c) :=
    scalarQ_bd hud (by rw [abs_of_nonneg hu0]; linarith) (by norm_num)
  have hS2 : ∀ a c, Bd d 2 ((scalarQ (u + 4 / d) : Matrix (Fin s) (Fin s) QC) a c) :=
    scalarQ_bd hu'd hu'2 (by norm_num)
  have hQ1 : ∀ a c, Bd (d * DX ^ 2) (2 + I.length) ((scalarQ u - T : Matrix (Fin s) (Fin s) QC) a c) := fun a c => by
    rw [Matrix.sub_apply]
    exact ((hS1 a c).mono (dvd_mul_right _ _) le_rfl).sub
      ((hT a c).mono ⟨d, by ring⟩ le_rfl)
  have hQ2 : ∀ a c, Bd (d * DX ^ 2) (2 + I.length) ((scalarQ (u + 4 / d) - T : Matrix (Fin s) (Fin s) QC) a c) :=
    fun a c => by
      rw [Matrix.sub_apply]
      exact ((hS2 a c).mono (dvd_mul_right _ _) le_rfl).sub
        ((hT a c).mono ⟨d, by ring⟩ le_rfl)
  -- the approximate inverses and the other data
  have hEd1 : ∀ i j, DenC (d * DX ^ 2) ((1 - (scalarQ u - T) : Matrix (Fin s) (Fin s) QC) i j) := fun i j => by
    rw [Matrix.sub_apply]; exact (one_entry_bd _ i j).1.sub (hQ1 i j).1
  have hEd2 : ∀ i j, DenC (d * DX ^ 2) ((1 - (scalarQ (u + 4 / d) - T) : Matrix (Fin s) (Fin s) QC) i j) := fun i j => by
    rw [Matrix.sub_apply]; exact (one_entry_bd _ i j).1.sub (hQ2 i j).1
  have hAt : ∀ a c, Bd (2 ^ b) (2 ^ k + 1) ((neuInv b k (scalarQ u - T)).get a c) := fun a c => by
    have := neuDouble_bd_last hE1 hEd1 hk1 hρ6 a c
    simpa [neuInv] using this
  have hRt : ∀ a c, Bd (2 ^ b) (2 ^ k + 1) ((neuInv b k (scalarQ (u + 4 / d) - T)).get a c) :=
    fun a c => by
      have := neuDouble_bd_last hE2 hEd2 hk1 hρ6 a c
      simpa [neuInv] using this
  have hR2 : ∀ a c, Bd (2 ^ b * 2 ^ b) (s * ((2 ^ k + 1) * (2 ^ k + 1)))
      (((neuInv b k (scalarQ (u + 4 / d) - T)).get *
        (neuInv b k (scalarQ (u + 4 / d) - T)).get : Matrix (Fin s) (Fin s) QC) a c) :=
    Bd.matMul hRt hRt
  -- the size of `b̃`
  have hbt : szQ (trQ (neuInv b k (scalarQ u - T)).get -
      trQ (neuInv b k (scalarQ (u + 4 / d) - T)).get) ≤ Zof Mm Dm := by
    have h1 := Bd.fin_sum fun a => hAt a a
    have h2 := Bd.fin_sum fun a => hRt a a
    have h3 := h1.sub h2
    have := h3.szQ_re dB hDm MbT
    simpa [trQ] using this
  refine ⟨?_, fun i => ?_⟩
  · -- the costs
    have c0 : 4 * cQ (4 * s + 4 * I.length) d ≤ 4 * cU (Zof Mm Dm) b := by
      have e1 : szQ (4 * s + 4 * I.length) ≤ Zof Mm Dm := by
        have h1 : 4 * s + 4 * I.length ≤ Mm := by omega
        have := szQ_natCast_le (n := 4 * s + 4 * I.length) (Mm := Mm) hDm h1
        push_cast at this
        exact this
      have h2 : d ≤ Mm := by omega
      have e2 : szQ d ≤ Zof Mm Dm := szQ_natCast_le (Mm := Mm) hDm h2
      have := cQ_le (b := b) (show szQ (4 * s + 4 * I.length) + szQ d ≤ 6 * Zof Mm Dm + 7 by omega)
      omega
    have cT := gramC_cost (b := b) hXb I hDm dX dXX M1 Mj
    have cT' : 2 * I.length * s ^ 2 * cU (Zof Mm Dm) b ≤ 2 * s ^ 3 * cU (Zof Mm Dm) b := by
      have : 2 * I.length * s ^ 2 ≤ 2 * s ^ 3 := by
        have := Nat.mul_le_mul_right (s ^ 2) (Nat.mul_le_mul_left 2 hlen.le)
        calc 2 * I.length * s ^ 2 ≤ 2 * s * s ^ 2 := this
          _ = 2 * s ^ 3 := by ring
      exact Nat.mul_le_mul_right _ this
    have cQ1 := subMC_cost (b := b) (A := scalarQ u) (B := T)
      (fun a c => (hS1 a c).sz dd hDm M2) fun a c => (hT a c).sz dXX hDm Mj
    have cQ2 := subMC_cost (b := b) (A := scalarQ (u + 4 / d)) (B := T)
      (fun a c => (hS2 a c).sz dd hDm M2) fun a c => (hT a c).sz dXX hDm Mj
    have cAt := neuInvC_cost (b := b) (k₀ := k) hE1 hQ1 hρ6 hDm dEE MQ r2
    have cRt := neuInvC_cost (b := b) (k₀ := k) hE2 hQ2 hρ6 hDm dEE MQ r2
    have cu' : 2 * cQ u (4 / d) ≤ 2 * cU (Zof Mm Dm) b := by
      have e1 : szQ u ≤ Zof Mm Dm := szQ_le_Z hud dd hDm (by rw [abs_of_nonneg hu0]; linarith)
      have e2 : szQ (4 / d) ≤ Zof Mm Dm := szQ_le_Z h4d dd hDm (by linarith)
      have := cQ_le (b := b) (show szQ u + szQ (4 / d) ≤ 6 * Zof Mm Dm + 7 by omega)
      omega
    have cR2 := mulMC_cost (b := b) dBB dB dB hDm (by positivity) (by positivity) MK MK MsKK hRt hRt
    have ctA := trC_cost (b := b) (M := (neuInv b k (scalarQ u - T)).get) (by positivity)
      (fun a => hAt a a) dB hDm MsK
    have ctR := trC_cost (b := b) (M := (neuInv b k (scalarQ (u + 4 / d) - T)).get)
      (by positivity) (fun a => hRt a a) dB hDm MsK
    have cbt : cQ (trQ (neuInv b k (scalarQ u - T)).get)
        (trQ (neuInv b k (scalarQ (u + 4 / d) - T)).get) ≤ cU (Zof Mm Dm) b := by
      have e1 := trQ_szQ (fun a => hAt a a) dB hDm MsK
      have e2 := trQ_szQ (fun a => hRt a a) dB hDm MsK
      exact cQ_le (by omega)
    simp only [scoreDataC, gramC_val, subMC_val, neuInvC_val, trC_val]
    rw [← hTdef, ← hudef]
    unfold stC stZ
    rw [← hb, ← hk, ← hDmdef, ← hMmdef]
    set c := cU (Zof Mm Dm) b with hc
    set A := s ^ 2 + k * (4 * s ^ 3 + 3 * s ^ 2) with hA
    have e : scoreOps s k * c = 4 * c + 2 * s ^ 3 * c + s ^ 2 * c + A * c + 2 * c + s ^ 2 * c +
        A * c + 2 * s ^ 3 * c + s * c + s * c + c := by
      rw [hA]; unfold scoreOps; ring
    rw [e]
    omega
  · -- one candidate
    set D := scoreData X d b k I with hDdef
    have hDRt : D.Rt.get = (neuInv b k (scalarQ (u + 4 / d) - T)).get := rfl
    have hDR2 : D.R2.get = (neuInv b k (scalarQ (u + 4 / d) - T)).get *
        (neuInv b k (scalarQ (u + 4 / d) - T)).get := by
      rw [hDdef]; simp only [scoreData, QArr.get_ofMat]; rfl
    have hDbt : D.bt = trQ (neuInv b k (scalarQ u - T)).get -
        trQ (neuInv b k (scalarQ (u + 4 / d) - T)).get := rfl
    unfold stC stZ
    rw [← hb, ← hk, ← hDmdef, ← hMmdef]
    have hv : ∀ a, Bd DX 1 (X i a) := fun a => hXb i a
    have hRt' : ∀ a c, Bd (2 ^ b) (2 ^ k + 1) (D.Rt.get a c) := by rw [hDRt]; exact hRt
    have hR2' : ∀ a c, Bd (2 ^ b * 2 ^ b) (s * ((2 ^ k + 1) * (2 ^ k + 1))) (D.R2.get a c) := by
      rw [hDR2]; exact hR2
    have hbt' : szQ D.bt ≤ Zof Mm Dm := by rw [hDbt]; exact hbt
    have cq1 := quadC_cost (b := b) (by positivity) hv hRt' hDm dX dB dXB dXBX M1 MK Ms2K
    have cq2 := quadC_cost (b := b) (by positivity) hv hR2' hDm dX dBB dXBB dXBBX M1 MsKK Ms3KK
    have sq1 := quadQ_szQ hv hRt' hDm dXBX Ms2K
    have sq2 := quadQ_szQ hv hR2' hDm dXBBX Ms3KK
    rw [← quadC_val] at sq1 sq2
    have cI : I.length * cIdx d ≤ s * cU (Zof Mm Dm) b :=
      Nat.mul_le_mul hlen.le (cIdx_le hd0 dd hDm)
    unfold testC
    split_ifs with hcont
    · show I.length * cIdx d ≤ _
      have : s * cU (Zof Mm Dm) b ≤ (6 * s ^ 2 + 3 * s + 3) * cU (Zof Mm Dm) b :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · show I.length * cIdx d + (apxScoreC D (X i)).cost + cQ (apxScoreC D (X i)).val (3 / 4) ≤ _
      have e1 : cQ (quadC (X i) D.R2.get).val D.bt ≤ cU (Zof Mm Dm) b := cQ_le (by omega)
      have hdiv := szQ_div_le (quadC (X i) D.R2.get).val D.bt
      have e2 : cQ (quadC (X i) D.Rt.get).val ((quadC (X i) D.R2.get).val / D.bt) ≤ cU (Zof Mm Dm) b :=
        cQ_le (by omega)
      have hadd := szQ_add_le (quadC (X i) D.Rt.get).val ((quadC (X i) D.R2.get).val / D.bt)
      have e3 : cQ ((quadC (X i) D.Rt.get).val + (quadC (X i) D.R2.get).val / D.bt) (3 / 4) ≤ cU (Zof Mm Dm) b :=
        cQ_le (by have := szQ_three_quarters; omega)
      simp only [apxScoreC]
      have e : (6 * s ^ 2 + 3 * s + 3) * cU (Zof Mm Dm) b =
          s * cU (Zof Mm Dm) b + ((3 * s ^ 2 + s) * cU (Zof Mm Dm) b +
            (3 * s ^ 2 + s) * cU (Zof Mm Dm) b + cU (Zof Mm Dm) b + cU (Zof Mm Dm) b) +
              cU (Zof Mm Dm) b := by ring
      rw [e]
      omega

/-- **The cost of one counted greedy step**: the data once, then at most `r` candidate tests. -/
theorem selStepC_cost {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {DX : ℕ} (hDX0 : 0 < DX) (hDX : ∀ i a, DenC DX (X i a))
    {I : List ρ} (hI : I.Nodup) (hlen : I.length < s) (hinv : BarrierInv (cm X) I.toFinset)
    (rows : List ρ) (dflt : ρ) :
    (selStepC X rows dflt (Fintype.card ρ) I).cost ≤
      stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX := by
  obtain ⟨h1, h2⟩ := stepC_cost hX hs1 h128 hDX0 hDX hI hlen hinv
  have h3 := findC_cost (testC (scoreData X (Fintype.card ρ) (selBits (Fintype.card ρ))
    (selDbl (Fintype.card ρ)) I) X (Fintype.card ρ) I) _ rows fun i _ => h2 i
  simp only [selStepC]
  rw [scoreDataC_val]
  have e : stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX =
      scoreOps s (selDbl (Fintype.card ρ)) * stC s (Fintype.card ρ) DX +
        rows.length * ((6 * s ^ 2 + 3 * s + 3) * stC s (Fintype.card ρ) DX) := by
    unfold stepOps; ring
  rw [e]
  omega

/-- **The bit cost of one row-selection stage.** For a frame `X` with `‖X‖ ≤ 1`, `1 ≤ s`,
`128 s ≤ d` rows, entries with denominators dividing `D_X`, and a scan order `rows` containing
every row, the `s` counted greedy steps cost at most `s · stepOps(s, k, r) · cU` bit operations,
where `k = selDbl d`, `r` is the length of the scan order and `cU = stC s d D_X` the cost of one
operation on the numbers of the stage. The counted stage computes the rows of `selRows`
(`selRowsC_val`). -/
theorem selRowsC_cost {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {rows : List ρ} (hrows : ∀ i, i ∈ rows) (dflt : ρ)
    {DX : ℕ} (hDX0 : 0 < DX) (hDX : ∀ i a, DenC DX (X i a)) :
    (selRowsC X rows dflt (Fintype.card ρ) s).cost ≤
      s * stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX := by
  have key : ∀ j ≤ s, (selRowsC X rows dflt (Fintype.card ρ) j).cost ≤
      j * stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX := by
    intro j
    induction j with
    | zero => intro _; simp [selRowsC]
    | succ j ih =>
      intro hj
      have hih := ih (by omega)
      obtain ⟨hnd, hlen, hinv⟩ := selRows_spec hX hs1 h128 hrows dflt j (by omega)
      have hst := selStepC_cost hX hs1 h128 hDX0 hDX (I := selRows X rows dflt (Fintype.card ρ) j)
        hnd (by omega) hinv rows dflt
      simp only [selRowsC]
      rw [selRowsC_val]
      have e : (j + 1) * stepOps s (selDbl (Fintype.card ρ)) rows.length *
          stC s (Fintype.card ρ) DX =
          j * stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX +
            stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX := by ring
      rw [e]
      omega
  exact key s le_rfl

end Stage

/-! ### The asymptotic bound -/

section Asymptotic

variable {s : ℕ} {ρ : Type*} [Fintype ρ] [DecidableEq ρ]

theorem selDbl_le (d : ℕ) : selDbl d ≤ 2 * Nat.clog 2 d + 1 := by
  apply Nat.clog_le_of_le_pow
  have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) d
  have h2 : 2 * Nat.clog 2 d + 1 ≤ 2 ^ (Nat.clog 2 d + 1) := by
    have := @Nat.lt_two_pow_self (Nat.clog 2 d); rw [pow_succ]; omega
  calc d * (2 * Nat.clog 2 d + 1) ≤ 2 ^ Nat.clog 2 d * 2 ^ (Nat.clog 2 d + 1) :=
        Nat.mul_le_mul h1 h2
    _ = 2 ^ (2 * Nat.clog 2 d + 1) := by rw [← pow_add]; ring_nf

theorem selBits_le (d : ℕ) : selBits d ≤ 12 * Nat.clog 2 d + 9 := by
  have := selDbl_le d
  unfold selBits; omega

/-- **The numbers of a stage have `O(log d + log D_X)` bits.** -/
theorem stZ_le {d DX : ℕ} (hs : s ≤ d) (hd : 2 ≤ d) (hDX : 0 < DX) :
    stZ s d DX ≤ 118 * Nat.clog 2 d + 16 * DX.size + 96 := by
  have _ := hDX  -- not needed by this proof; kept in the statement
  set c := Nat.clog 2 d with hc
  set k := selDbl d with hk
  set b := selBits d with hb
  set e := DX.size with he
  have hdc : d ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) d
  have hdk : d ≤ 2 ^ k := (selDbl_facts hd).2
  have hk2 : k ≤ 2 * c + 1 := selDbl_le d
  have hb2 : b ≤ 12 * c + 9 := selBits_le d
  have hDXe : DX < 2 ^ e := Nat.lt_size_self DX
  have hD : stDen d DX b < 2 ^ (2 * (c + 2 * e + b)) := by
    unfold stDen
    have hDX2 : DX ^ 2 < 2 ^ (2 * e) := by
      rw [pow_mul']; exact Nat.pow_lt_pow_left hDXe (by norm_num)
    have h1 : d * DX ^ 2 * 2 ^ b < 2 ^ (c + 2 * e + b) := by
      calc d * DX ^ 2 * 2 ^ b ≤ 2 ^ c * DX ^ 2 * 2 ^ b :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hdc)
        _ < 2 ^ c * 2 ^ (2 * e) * 2 ^ b :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hDX2 (by positivity))
              (by positivity)
        _ = 2 ^ (c + 2 * e + b) := by rw [← pow_add, ← pow_add]
    calc (d * DX ^ 2 * 2 ^ b) ^ 2 < (2 ^ (c + 2 * e + b)) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      _ = 2 ^ (2 * (c + 2 * e + b)) := by rw [← pow_mul]; ring_nf
  have hM : stMag s k ≤ 2 ^ (3 * c + 2 * k + 10) := by
    unfold stMag
    have h1 : s ^ 3 ≤ 2 ^ (3 * c) := by
      rw [pow_mul']; exact Nat.pow_le_pow_left (hs.trans hdc) 3
    have h2 : 2 ^ k + s + 4 ≤ 2 ^ (k + 3) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have e8 : 2 ^ (k + 3) = 2 ^ k * 8 := by rw [pow_add]; norm_num
      rw [e8]; omega
    have h3 : (2 ^ k + s + 4) ^ 2 ≤ 2 ^ (2 * k + 6) := by
      calc (2 ^ k + s + 4) ^ 2 ≤ (2 ^ (k + 3)) ^ 2 := Nat.pow_le_pow_left h2 2
        _ = 2 ^ (2 * k + 6) := by rw [← pow_mul]; ring_nf
    calc 16 * s ^ 3 * (2 ^ k + s + 4) ^ 2 ≤ 2 ^ 4 * 2 ^ (3 * c) * 2 ^ (2 * k + 6) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h1) h3
      _ = 2 ^ (3 * c + 2 * k + 10) := by rw [← pow_add, ← pow_add]; ring_nf
  have hMD : (stMag s k * stDen d DX b).size ≤ 3 * c + 2 * k + 10 + 2 * (c + 2 * e + b) := by
    rw [Nat.size_le, pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt hM hD (by positivity)
  have hDs : (stDen d DX b).size ≤ 2 * (c + 2 * e + b) := Nat.size_le.2 hD
  unfold stZ Zof
  rw [← hk, ← hb]
  omega

/-- **The cost of one operation is `O((log d + log D_X)²)`.** -/
theorem stC_le {d DX : ℕ} (hs : s ≤ d) (hd : 2 ≤ d) (hDX : 0 < DX) :
    stC s d DX ≤ 16 * 720 ^ 2 * (Nat.clog 2 d + DX.size + 1) ^ 2 := by
  have h1 := stZ_le hs hd hDX
  have h2 := selBits_le d
  unfold stC cU
  have h3 : 6 * stZ s d DX + selBits d + 8 ≤ 720 * (Nat.clog 2 d + DX.size + 1) := by omega
  calc 16 * (6 * stZ s d DX + selBits d + 8) ^ 2 ≤ 16 * (720 * (Nat.clog 2 d + DX.size + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
    _ = 16 * 720 ^ 2 * (Nat.clog 2 d + DX.size + 1) ^ 2 := by ring

/-- **The number of operations of a stage is `O(d⁴ log d)`.** -/
theorem stepOps_le {d r : ℕ} (hs : s ≤ d) (hr : r ≤ d) (hd : 1 ≤ d) :
    s * stepOps s (selDbl d) r ≤ 43 * (Nat.clog 2 d + 1) * d ^ 4 := by
  set k := selDbl d with hk
  set c := Nat.clog 2 d with hc
  have hk2 : k ≤ 2 * c + 1 := selDbl_le d
  have hD1 : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have hs1 : s ≤ d ^ 3 := hs.trans (Nat.le_self_pow (by norm_num) d)
  have hs2 : s ^ 2 ≤ d ^ 3 := (Nat.pow_le_pow_left hs 2).trans (Nat.pow_le_pow_right hd (by norm_num))
  have hs3 : s ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hs 3
  have hq : 4 * s ^ 3 + 3 * s ^ 2 ≤ 7 * d ^ 3 := by omega
  have hkq : k * (4 * s ^ 3 + 3 * s ^ 2) ≤ k * (7 * d ^ 3) := Nat.mul_le_mul_left _ hq
  have hkd : k * (7 * d ^ 3) ≤ (2 * c + 1) * (7 * d ^ 3) := Nat.mul_le_mul_right _ hk2
  have hrq : r * (6 * s ^ 2 + 3 * s + 3) ≤ d * (12 * d ^ 2) := by
    refine Nat.mul_le_mul hr ?_
    have : s ^ 2 ≤ d ^ 2 := Nat.pow_le_pow_left hs 2
    have : s ≤ d ^ 2 := hs.trans (Nat.le_self_pow (by norm_num) d)
    have : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ hd
    omega
  have hd3 : d * (12 * d ^ 2) = 12 * d ^ 3 := by ring
  have hst : stepOps s k r ≤ (43 + 28 * c) * d ^ 3 := by
    unfold stepOps scoreOps
    have e1 : (2 * c + 1) * (7 * d ^ 3) = 14 * (c * d ^ 3) + 7 * d ^ 3 := by ring
    have e2 : (43 + 28 * c) * d ^ 3 = 43 * d ^ 3 + 28 * (c * d ^ 3) := by ring
    rw [e2]
    omega
  calc s * stepOps s k r ≤ d * ((43 + 28 * c) * d ^ 3) := Nat.mul_le_mul hs hst
    _ ≤ d * (43 * (c + 1) * d ^ 3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = 43 * (c + 1) * d ^ 4 := by ring

/-- **One row-selection stage costs `O(d⁴ log d (log d + log D_X)²)` bit operations**: at most
`2²⁹ d⁴ (⌈log₂ d⌉ + 1)(⌈log₂ d⌉ + size D_X + 1)²` for a scan order of at most `d` rows. -/
theorem selRowsC_cost_le {X : Matrix ρ (Fin s) QC} (hX : ‖cm X‖ ≤ 1) (hs1 : 1 ≤ s)
    (h128 : 128 * s ≤ Fintype.card ρ) {rows : List ρ} (hrows : ∀ i, i ∈ rows)
    (hr : rows.length ≤ Fintype.card ρ) (dflt : ρ) {DX : ℕ} (hDX0 : 0 < DX)
    (hDX : ∀ i a, DenC DX (X i a)) :
    (selRowsC X rows dflt (Fintype.card ρ) s).cost ≤
      2 ^ 29 * Fintype.card ρ ^ 4 * (Nat.clog 2 (Fintype.card ρ) + 1) *
        (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2 := by
  have h1 := selRowsC_cost hX hs1 h128 hrows dflt hDX0 hDX
  have hsd : s ≤ Fintype.card ρ := by omega
  have h2 := stepOps_le hsd hr (by omega)
  have h3 := stC_le hsd (by omega : 2 ≤ Fintype.card ρ) hDX0
  calc (selRowsC X rows dflt (Fintype.card ρ) s).cost
      ≤ s * stepOps s (selDbl (Fintype.card ρ)) rows.length * stC s (Fintype.card ρ) DX := h1
    _ ≤ (43 * (Nat.clog 2 (Fintype.card ρ) + 1) * Fintype.card ρ ^ 4) *
          (16 * 720 ^ 2 * (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2) := Nat.mul_le_mul h2 h3
    _ ≤ 2 ^ 29 * Fintype.card ρ ^ 4 * (Nat.clog 2 (Fintype.card ρ) + 1) *
          (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2 := by
      have e : 43 * (Nat.clog 2 (Fintype.card ρ) + 1) * Fintype.card ρ ^ 4 *
          (16 * 720 ^ 2 * (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2) =
          (43 * 16 * 720 ^ 2) * (Fintype.card ρ ^ 4 * (Nat.clog 2 (Fintype.card ρ) + 1) *
            (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2) := by ring
      have e2 : 2 ^ 29 * Fintype.card ρ ^ 4 * (Nat.clog 2 (Fintype.card ρ) + 1) *
          (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2 =
          2 ^ 29 * (Fintype.card ρ ^ 4 * (Nat.clog 2 (Fintype.card ρ) + 1) *
            (Nat.clog 2 (Fintype.card ρ) + DX.size + 1) ^ 2) := by ring
      rw [e, e2]
      exact Nat.mul_le_mul_right _ (by norm_num)

end Asymptotic

/-! ### The row choice of a supplied matrix -/

section Supplied

variable {k s : ℕ}

/-- **The counted row choice of a supplied matrix** (`execRows`): `s` counted greedy steps on the
frame `(16/17) V'_{:,S}`, scanning the rows in the order `allRows`. -/
def execRowsC (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s) :
    Cnt (List (Fin k ⊕ Fin s)) :=
  selRowsC (execFrame V') (allRows k s) dflt (k + s) s

theorem execRowsC_val (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s) :
    (execRowsC V' dflt).val = execRows V' dflt :=
  selRowsC_val _ _ _ _ _

theorem size_mul_two_pow_le (e : ℕ) : (17 * 2 ^ e).size ≤ e + 5 := by
  rw [Nat.size_le, pow_add]
  have : 0 < 2 ^ e := by positivity
  omega

/-- **The row choice of a supplied matrix costs `O(d⁴ log d (log d + e)²)` bit operations**, for
`d = k + s ≥ 256`, `s = ⌊d/128⌋` and a supplied matrix `V'` with entries in `2^{-e}(ℤ + ℤ i)`
within `1/16` of a contraction (the hypotheses of `execPerm_spec`): at most
`2²⁹ d⁴ (⌈log₂ d⌉ + 1)(⌈log₂ d⌉ + e + 6)²`. The counted row choice computes `execRows V'`
(`execRowsC_val`). -/
theorem execRowsC_cost (V' : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC) (dflt : Fin k ⊕ Fin s)
    (hd : 256 ≤ k + s) (hs : s = (k + s) / 128) {U : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ}
    (hU : ‖U‖ ≤ 1) {e : ℝ} (hUe : ‖cm V' - U‖ ≤ e) (he1 : e ≤ 1 / 16) {eV : ℕ}
    (hV : ∀ i j, DenC (2 ^ eV) (V' i j)) :
    (execRowsC V' dflt).cost ≤
      2 ^ 29 * (k + s) ^ 4 * (Nat.clog 2 (k + s) + 1) * (Nat.clog 2 (k + s) + eV + 6) ^ 2 := by
  have hcard : Fintype.card (Fin k ⊕ Fin s) = k + s := by simp
  have hs1 : 1 ≤ s := by omega
  have h128 : 128 * s ≤ k + s := by omega
  have hY : ‖U.submatrix id Sum.inr‖ ≤ 1 :=
    (norm_submatrix_le U Function.injective_id Sum.inr_injective).trans hU
  have hYe : ‖(cm V').submatrix id Sum.inr - U.submatrix id Sum.inr‖ ≤ e := by
    have : (cm V').submatrix id Sum.inr - U.submatrix id Sum.inr =
        (cm V' - U).submatrix id Sum.inr := by ext a b; simp
    rw [this]; exact (norm_submatrix_le _ Function.injective_id Sum.inr_injective).trans hUe
  have hs1' : 1 ≤ Fintype.card (Fin s) := by rw [Fintype.card_fin]; exact hs1
  have h128' : 128 * Fintype.card (Fin s) ≤ Fintype.card (Fin k ⊕ Fin s) := by
    rw [Fintype.card_fin, hcard]; exact h128
  obtain ⟨hframe, -, -⟩ := robust_selection hY hYe he1 hs1' h128'
  have hX : ‖cm (execFrame V')‖ ≤ 1 := by rw [cm_execFrame]; exact hframe
  have hDX : ∀ i a, DenC (17 * 2 ^ eV) (execFrame V' i a) := fun i a => by
    have h17 : (16 / 17 : ℚ).den ∣ 17 := by
      have := den_intDiv_dvd 16 17
      push_cast at this
      exact this
    exact (DenC.ofQ h17).mul (hV i (Sum.inr a))
  have hlen : (allRows k s).length = k + s := by simp [allRows]
  have h := selRowsC_cost_le hX hs1 (by rw [hcard]; exact h128) (rows := allRows k s)
    mem_allRows (by rw [hlen, hcard]) dflt (by positivity) hDX
  rw [hcard] at h
  have hsz := size_mul_two_pow_le eV
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

end Supplied

end Exec

end LinearQuerySynthesis
