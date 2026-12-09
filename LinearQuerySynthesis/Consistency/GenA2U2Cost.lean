import LinearQuerySynthesis.Consistency.GenA2U2Att
import LinearQuerySynthesis.Gen.Basic
import LinearQuerySynthesis.Consistency.GenA2Core

/-! # Theorem A.2, generation: counted computation of the constants -/

/-!
Counted versions (`Exec.Cnt`) of the computed constants in the package's cost model (`Exec.halfAngleC`,
`CoefR.phCNC`): an operation on rationals is charged `cQ` of its operands, an integer square root
`cSqrt`, an operation on natural numbers `cN`. Every value lemma is `rfl` or a rewriting; every cost
bound is a number of operations times the charge `Gen.cB W` of one operation at a width `W`, then a
polynomial, then the same count at a cost interface's `arith W` (`CostIface.cB_le`).

* `pow2C r`, `rndWithScaleC sc x`, `rndC r x`: counted power `2^r` by `r` doublings, rounding
  with a shared scale in `≤ 3 cB (r + szQ x + 6)`, and standalone `rndC` in
  `≤ (2 r + 3) cB (r + szQ x + 6)`.
* `abEC r E j`: `abE r E j` (`abEC_val`); `≤ (112 E (11r + 88) + 9) cB (6r + E + 47)`
  (`abEC_cost_le'`), `≤ 2^27 (r + E + 1)^4` (`abEC_cost_poly`).
* `cosPi106C b`: `cosPi106 b`, the bisection with `T_53` evaluated by its recurrence at every
  midpoint; `≤ (b + 1) · 162 cB (108 b + 1408)` (`cosPi106C_cost_le`): the endpoints can be represented
  over denominator `2000 · 2^j` and the Chebyshev values `T_n` over powers of that denominator
  (`u2Rep`, `u2Rep_den`, `bisectQ_rep`, `chebPair_rep`).
* `attEC r d`: `(attAE r d, attBE r d)` for `d < 256`; `≤ (486 r + 14118) cB (108 r + 3568)`
  (`attEC_cost_le`), `≤ 2^42 (r + 1)^3` (`attEC_cost_poly`).
* `gvEC r d k`: `(gvAE r d k, gvBE r d k)` for `k < d`; `≤ (2W + 11) cB W` with
  `W = 3r + 2 size d + 18` (`gvEC_cost_le`), `≤ 2^18 (r + size d + 1)^3` (`gvEC_cost_poly`).
* `abEC_cost_cm`, `attEC_cost_cm`, `gvEC_cost_cm`: the same counts at `cm.arith W` for any
  `cm: GenQ.CostIface`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

/-! ### Sizes -/

theorem szQ_le_size {q : ℚ} {D M : ℕ} (hD : q.den ∣ D) (hD0 : 0 < D) (hM : |(q : ℝ)| ≤ M) :
    Exec.szQ q ≤ M.size + 2 * D.size := by
  have h1 := Exec.szQ_le hD hD0 hM
  have h2 := Exec.size_mul_le M D
  omega

theorem szQ_mul_le' (x y : ℚ) : Exec.szQ (x * y) ≤ Exec.szQ x + Exec.szQ y := by
  have e : x * y = Rat.divInt (x.num * y.num) ((x.den : ℤ) * y.den) := by
    rw [Rat.divInt_eq_div]
    push_cast
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    have : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    field_simp
  rw [e]
  refine (Exec.szQ_divInt_le _ _ (by positivity)).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have := Exec.size_mul_le x.num.natAbs y.num.natAbs
  have := Exec.size_mul_le x.den y.den
  unfold Exec.szQ
  omega

theorem szQ_natCast' (m : ℕ) : Exec.szQ (m : ℚ) = m.size + 1 := by
  unfold Exec.szQ
  simp only [Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
  rfl

theorem szQ_two_pow (r : ℕ) : Exec.szQ ((2 : ℚ) ^ r) = r + 2 := by
  have e : (2 : ℚ) ^ r = ((2 ^ r : ℕ) : ℚ) := by push_cast; rfl
  rw [e, szQ_natCast', Exec.size_two_pow]

theorem szQ_half : Exec.szQ (1 / 2 : ℚ) = 3 := by
  unfold Exec.szQ
  norm_num [Nat.size]
  rfl

theorem cQ_le_cB {a b : ℚ} {Z : ℕ} (ha : Exec.szQ a ≤ Z) (hb : Exec.szQ b ≤ Z) :
    Exec.cQ a b ≤ Gen.cB Z := by
  unfold Exec.cQ Gen.cB
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

theorem cN_le_cB' {a b Z : ℕ} (ha : a.size ≤ Z) (hb : b.size ≤ Z) : Exec.cN a b ≤ Gen.cB Z := by
  unfold Exec.cN Gen.cB
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

theorem size_le_self'' (x : ℕ) : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

/-! ### Counted rational primitives, power of two, and rounding -/

/-- Counted rational addition. -/
def addQC (x y : ℚ) : Exec.Cnt ℚ := ⟨x + y, Exec.cQ x y⟩
/-- Counted rational subtraction. -/
def subQC (x y : ℚ) : Exec.Cnt ℚ := ⟨x - y, Exec.cQ x y⟩
/-- Counted rational multiplication. -/
def mulQC (x y : ℚ) : Exec.Cnt ℚ := ⟨x * y, Exec.cQ x y⟩
/-- Counted rational division. -/
def divQC (x y : ℚ) : Exec.Cnt ℚ := ⟨x / y, Exec.cQ x y⟩
/-- Counted rational comparison `x ≤ y`. -/
def leQC (x y : ℚ) : Exec.Cnt Bool := ⟨decide (x ≤ y), Exec.cQ x y⟩
/-- Counted scaled integer square root `Exec.qsqrt b x`. -/
def qsqrtC (b : ℕ) (x : ℚ) : Exec.Cnt ℚ := ⟨Exec.qsqrt b x, Exec.cSqrt b x⟩

@[simp] theorem addQC_val (x y : ℚ) : (addQC x y).val = x + y := rfl
@[simp] theorem subQC_val (x y : ℚ) : (subQC x y).val = x - y := rfl
@[simp] theorem mulQC_val (x y : ℚ) : (mulQC x y).val = x * y := rfl
@[simp] theorem divQC_val (x y : ℚ) : (divQC x y).val = x / y := rfl
@[simp] theorem leQC_val (x y : ℚ) : (leQC x y).val = decide (x ≤ y) := rfl
@[simp] theorem qsqrtC_val (b : ℕ) (x : ℚ) : (qsqrtC b x).val = Exec.qsqrt b x := rfl

@[simp] theorem addQC_cost (x y : ℚ) : (addQC x y).cost = Exec.cQ x y := rfl
@[simp] theorem subQC_cost (x y : ℚ) : (subQC x y).cost = Exec.cQ x y := rfl
@[simp] theorem mulQC_cost (x y : ℚ) : (mulQC x y).cost = Exec.cQ x y := rfl
@[simp] theorem divQC_cost (x y : ℚ) : (divQC x y).cost = Exec.cQ x y := rfl
@[simp] theorem leQC_cost (x y : ℚ) : (leQC x y).cost = Exec.cQ x y := rfl
@[simp] theorem qsqrtC_cost (b : ℕ) (x : ℚ) : (qsqrtC b x).cost = Exec.cSqrt b x := rfl

/-- **Counted power of two `2^r`**: `r` doublings starting from `1`, charging each counter
decrement `k + 1 → k` and each doubling `2 * p`. -/
def pow2C : ℕ → Exec.Cnt ℕ
  | 0 => pure 1
  | k + 1 => do
    let _ ← Gen.subN (k + 1) 1
    let p ← pow2C k
    Gen.mulN 2 p

@[simp] theorem pow2C_val : ∀ r : ℕ, (pow2C r).val = 2 ^ r
  | 0 => rfl
  | k + 1 => by
    simp only [pow2C, Gen.val_bind, Gen.mulN_val, pow2C_val k, pow_succ']

theorem pow2C_cost_le_of {Z : ℕ} : ∀ r : ℕ, r + 2 ≤ Z → (pow2C r).cost ≤ 2 * r * Gen.cB Z
  | 0, _ => by simp [pow2C]
  | k + 1, hk => by
    have ih := pow2C_cost_le_of (Z := Z) k (by omega)
    have hks1 : (k + 1).size ≤ k + 1 := size_le_self'' (k + 1)
    have h1 : Exec.cN (k + 1) 1 ≤ Gen.cB Z :=
      cN_le_cB' (by omega) (by rw [Nat.size_one]; omega)
    have h2 : Exec.cN 2 (2 ^ k) ≤ Gen.cB Z := by
      have h2s : (2 : ℕ).size = 2 := by simpa using Exec.size_two_pow 1
      have hks : (2 ^ k).size = k + 1 := Exec.size_two_pow k
      exact cN_le_cB' (by omega) (by omega)
    have hc : (pow2C (k + 1)).cost =
        Exec.cN (k + 1) 1 + ((pow2C k).cost + Exec.cN 2 (2 ^ k)) := by
      simp only [pow2C, Gen.cost_bind, Gen.subN_cost, Gen.mulN_cost, pow2C_val]
    rw [hc]
    have e : 2 * (k + 1) * Gen.cB Z = 2 * k * Gen.cB Z + 2 * Gen.cB Z := by ring
    omega

theorem pow2C_cost_le (r : ℕ) : (pow2C r).cost ≤ 2 * r * Gen.cB (r + 2) :=
  pow2C_cost_le_of r le_rfl

/-- **Counted rounding with a precomputed scale `sc`**: multiplies `sc * x`, adds `1 / 2`, and
takes the integer floor `⌊sc * x + 1 / 2⌋ = round (sc * x)`, charging the product, the half-unit
shift, and the integer floor division. -/
def rndWithScaleC (sc : ℕ) (x : ℚ) : Exec.Cnt ℤ := do
  let prod ← mulQC (sc : ℚ) x
  let shifted ← addQC prod (1 / 2)
  ⟨⌊shifted⌋, Gen.cI shifted.num (shifted.den : ℤ)⟩

@[simp] theorem rndWithScaleC_val (sc : ℕ) (x : ℚ) :
    (rndWithScaleC sc x).val = round ((sc : ℚ) * x) := by
  simp only [rndWithScaleC, Gen.val_bind, mulQC_val, addQC_val, round_eq]

theorem rndWithScaleC_val_pow (r : ℕ) (x : ℚ) :
    (rndWithScaleC (2 ^ r) x).val = rnd r x := by
  simp only [rndWithScaleC_val, rnd, Nat.cast_pow, Nat.cast_ofNat]

theorem rndWithScaleC_cost_le (r : ℕ) (x : ℚ) :
    (rndWithScaleC (2 ^ r) x).cost ≤ 3 * Gen.cB (r + Exec.szQ x + 6) := by
  have hpow : ((2 ^ r : ℕ) : ℚ) = (2 : ℚ) ^ r := by push_cast; rfl
  have hszp : Exec.szQ ((2 : ℚ) ^ r * x) ≤ r + Exec.szQ x + 2 := by
    have := szQ_mul_le' ((2 : ℚ) ^ r) x
    rw [szQ_two_pow] at this
    omega
  have h1 : Exec.cQ ((2 : ℚ) ^ r) x ≤ Gen.cB (r + Exec.szQ x + 6) :=
    cQ_le_cB (by rw [szQ_two_pow]; omega) (by omega)
  have h2 : Exec.cQ ((2 : ℚ) ^ r * x) (1 / 2) ≤ Gen.cB (r + Exec.szQ x + 6) :=
    cQ_le_cB (by omega) (by rw [szQ_half]; omega)
  have h3 : Gen.cI (((2 : ℚ) ^ r * x + 1 / 2).num) ((((2 : ℚ) ^ r * x + 1 / 2).den : ℕ) : ℤ) ≤
      Gen.cB (r + Exec.szQ x + 6) := by
    have hs := Exec.szQ_add_le ((2 : ℚ) ^ r * x) (1 / 2)
    rw [szQ_half] at hs
    unfold Gen.cI Exec.cN Gen.cB
    rw [Int.natAbs_natCast]
    change 4 * (Exec.szQ ((2 : ℚ) ^ r * x + 1 / 2) + 1) ^ 2 ≤ _
    exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
  have hc : (rndWithScaleC (2 ^ r) x).cost =
      Exec.cQ ((2 : ℚ) ^ r) x + (Exec.cQ ((2 : ℚ) ^ r * x) (1 / 2) +
        Gen.cI (((2 : ℚ) ^ r * x + 1 / 2).num) ((((2 : ℚ) ^ r * x + 1 / 2).den : ℕ) : ℤ)) := by
    simp only [rndWithScaleC, Gen.cost_bind, mulQC_val, mulQC_cost,
      addQC_val, addQC_cost, hpow]
  omega

/-- **The counted `rnd r x`**: computes `sc = 2^r` by `pow2C r` and rounds `sc * x`. -/
def rndC (r : ℕ) (x : ℚ) : Exec.Cnt ℤ := do
  let sc ← pow2C r
  rndWithScaleC sc x

@[simp] theorem rndC_val (r : ℕ) (x : ℚ) : (rndC r x).val = rnd r x := by
  simp only [rndC, Gen.val_bind, pow2C_val, rndWithScaleC_val_pow]

theorem rndC_cost_le (r : ℕ) (x : ℚ) :
    (rndC r x).cost ≤ (2 * r + 3) * Gen.cB (r + Exec.szQ x + 6) := by
  have h1 := pow2C_cost_le_of (Z := r + Exec.szQ x + 6) r (by omega)
  have h2 := rndWithScaleC_cost_le r x
  have hc : (rndC r x).cost = (pow2C r).cost + (rndWithScaleC (2 ^ r) x).cost := by
    simp only [rndC, Gen.cost_bind, pow2C_val]
  rw [hc]
  have e : (2 * r + 3) * Gen.cB (r + Exec.szQ x + 6) =
      2 * r * Gen.cB (r + Exec.szQ x + 6) + 3 * Gen.cB (r + Exec.szQ x + 6) := by ring
  omega

/-! ### The phase-reference coefficients -/

/-- **Local counted half-angle chain**: computes `Exec.halfAngle b k` while charging every
arithmetic step and every recurrence counter decrement `k + 1 → k`. -/
def halfAngleLocalC (b : ℕ) : ℕ → Exec.Cnt (ℚ × ℚ)
  | 0 => pure (0, 1)
  | k + 1 => do
    let _ ← Gen.subN (k + 1) 1
    let p ← halfAngleLocalC b k
    let s1 ← addQC 1 p.1
    let x ← divQC s1 2
    let c ← qsqrtC b x
    let twoC ← mulQC 2 c
    let q ← divQC p.2 twoC
    let s ← (⟨Exec.rndQ b q, Exec.cRndQ b q⟩ : Exec.Cnt ℚ)
    pure (c, s)

theorem halfAngleLocalC_val (b : ℕ) : ∀ k : ℕ, (halfAngleLocalC b k).val = Exec.halfAngle b k
  | 0 => rfl
  | k + 1 => by
    simp only [halfAngleLocalC, Gen.val_bind, Gen.val_pure,
      addQC_val, divQC_val, qsqrtC_val, mulQC_val, halfAngleLocalC_val b k, Exec.halfAngle]

theorem halfAngleLocalC_cost_le {b : ℕ} (hb : 6 ≤ b) : ∀ k : ℕ,
    (halfAngleLocalC b k).cost ≤
      k * (96 * (11 * b + 22) ^ 3) + ∑ i ∈ Finset.range k, Exec.cN (i + 1) 1
  | 0 => by simp [halfAngleLocalC]
  | k + 1 => by
    have ih := halfAngleLocalC_cost_le hb k
    obtain ⟨⟨hd1, hm1⟩, ⟨hd2, hm2⟩⟩ := Exec.halfAngle_bd6 hb k
    obtain ⟨⟨hd1', hm1'⟩, -⟩ := Exec.halfAngle_bd6 hb (k + 1)
    have hv := halfAngleLocalC_val b k
    set p := (halfAngleLocalC b k).val with hp
    have s1 : Exec.szQ p.1 ≤ 2 * b + 4 := by rw [hv]; exact Exec.szQ_le_of_bd hd1 hm1
    have s2 : Exec.szQ p.2 ≤ 2 * b + 4 := by rw [hv]; exact Exec.szQ_le_of_bd hd2 hm2
    have hcq : Exec.qsqrt b ((1 + p.1) / 2) = (Exec.halfAngle b (k + 1)).1 := by
      rw [hv]; rfl
    have s3 : Exec.szQ (Exec.qsqrt b ((1 + p.1) / 2)) ≤ 2 * b + 4 := by
      rw [hcq]; exact Exec.szQ_le_of_bd hd1' hm1'
    have s4 : Exec.szQ (1 + p.1) ≤ 4 * b + 13 := by
      have := Exec.szQ_add_le 1 p.1; rw [Exec.szQ_one] at this; omega
    have s5 : Exec.szQ ((1 + p.1) / 2) ≤ 4 * b + 16 := by
      have := Exec.szQ_div_le (1 + p.1) 2; rw [Exec.szQ_two] at this; omega
    have s6 : Exec.szQ (2 * Exec.qsqrt b ((1 + p.1) / 2)) ≤ 8 * b + 17 := by
      have := Exec.szQ_two_mul (Exec.qsqrt b ((1 + p.1) / 2)); omega
    have s7 : Exec.szQ (p.2 / (2 * Exec.qsqrt b ((1 + p.1) / 2))) ≤ 10 * b + 21 := by
      have := Exec.szQ_div_le p.2 (2 * Exec.qsqrt b ((1 + p.1) / 2)); omega
    have hy : 1 ≤ 11 * b + 22 := by omega
    have c1 : Exec.cQ 1 p.1 ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold Exec.cQ; rw [Exec.szQ_one]; exact Exec.sq_le_cube (by omega) (by norm_num) hy
    have c2 : Exec.cQ (1 + p.1) 2 ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold Exec.cQ; rw [Exec.szQ_two]; exact Exec.sq_le_cube (by omega) (by norm_num) hy
    have c3 : Exec.cSqrt b ((1 + p.1) / 2) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold Exec.cSqrt; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)
    have c4 : Exec.cQ 2 (Exec.qsqrt b ((1 + p.1) / 2)) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold Exec.cQ; rw [Exec.szQ_two]; exact Exec.sq_le_cube (by omega) (by norm_num) hy
    have c5 : Exec.cQ p.2 (2 * Exec.qsqrt b ((1 + p.1) / 2)) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold Exec.cQ; exact Exec.sq_le_cube (by omega) (by norm_num) hy
    have c6 : Exec.cRndQ b (p.2 / (2 * Exec.qsqrt b ((1 + p.1) / 2))) ≤ 16 * (11 * b + 22) ^ 3 := by
      unfold Exec.cRndQ; exact Exec.sq_le_cube (by omega) (by norm_num) hy
    have hcost : (halfAngleLocalC b (k + 1)).cost =
        Exec.cN (k + 1) 1 + ((halfAngleLocalC b k).cost + (Exec.cQ 1 p.1 +
          (Exec.cQ (1 + p.1) 2 + (Exec.cSqrt b ((1 + p.1) / 2) +
            (Exec.cQ 2 (Exec.qsqrt b ((1 + p.1) / 2)) +
              (Exec.cQ p.2 (2 * Exec.qsqrt b ((1 + p.1) / 2)) +
                (Exec.cRndQ b (p.2 / (2 * Exec.qsqrt b ((1 + p.1) / 2))) + 0))))))) := by
      simp only [halfAngleLocalC, Gen.cost_bind, Gen.subN_cost, Gen.cost_pure,
        addQC_val, addQC_cost, divQC_val, divQC_cost, qsqrtC_val, qsqrtC_cost,
        mulQC_val, mulQC_cost, hp]
    rw [hcost, Finset.sum_range_succ]
    have e : (k + 1) * (96 * (11 * b + 22) ^ 3) =
        k * (96 * (11 * b + 22) ^ 3) + 96 * (11 * b + 22) ^ 3 := Nat.add_one_mul _ _
    omega

/-- **The counted coefficients `abE r E j`**: computes `b = r + 6`, `k = E - 1 - j`,
`halfAngleLocalC b k` once, shared scale `sc = 2^r` once, two roundings with `sc`, and the
negation of the second coordinate. -/
def abEC (r E : ℕ) (j : Fin E) : Exec.Cnt (ℤ × ℤ) := do
  let b ← Gen.addN r 6
  let em1 ← Gen.subN E 1
  let k ← Gen.subN em1 j.val
  let cs ← halfAngleLocalC b k
  let sc ← pow2C r
  let a ← rndWithScaleC sc cs.1
  let bPos ← rndWithScaleC sc cs.2
  let bNeg ← Gen.subI 0 bPos
  pure (a, bNeg)

theorem abEC_val (r E : ℕ) (j : Fin E) : (abEC r E j).val = abE r E j := by
  simp only [abEC, abE, Gen.val_bind, Gen.addN_val, Gen.subN_val, Gen.subI_val, Gen.val_pure,
    halfAngleLocalC_val, pow2C_val, rndWithScaleC_val_pow, zero_sub]

theorem abEC_cost_le (r E : ℕ) (j : Fin E) :
    (abEC r E j).cost ≤
      E * (96 * (11 * (r + 6) + 22) ^ 3) + (E + 2 * r + 10) * Gen.cB (3 * r + E + 22) := by
  set Z := 3 * r + E + 22 with hZ
  have hEs := size_le_self'' E
  have hrs := size_le_self'' r
  have hh := halfAngleLocalC_cost_le (b := r + 6) (by omega) (E - 1 - j)
  have hhE : (E - 1 - j) * (96 * (11 * (r + 6) + 22) ^ 3) ≤ E * (96 * (11 * (r + 6) + 22) ^ 3) :=
    Nat.mul_le_mul_right _ (by omega)
  have hcnt : ∑ i ∈ Finset.range (E - 1 - j), Exec.cN (i + 1) 1 ≤ E * Gen.cB Z := by
    calc ∑ i ∈ Finset.range (E - 1 - j), Exec.cN (i + 1) 1
        ≤ ∑ _i ∈ Finset.range (E - 1 - j), Gen.cB Z := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          have hs : (i + 1).size ≤ E.size := Nat.size_le_size (by omega)
          exact cN_le_cB' (by omega) (by rw [Nat.size_one]; omega)
      _ = (E - 1 - j) * Gen.cB Z := by simp
      _ ≤ E * Gen.cB Z := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨⟨hd1, hm1⟩, ⟨hd2, hm2⟩⟩ := Exec.halfAngle_bd6 (b := r + 6) (by omega) (E - 1 - j)
  have s1 := Exec.szQ_le_of_bd hd1 hm1
  have s2 := Exec.szQ_le_of_bd hd2 hm2
  have hpow := pow2C_cost_le_of (Z := Z) r (by omega)
  have hr1 : (rndWithScaleC (2 ^ r) (Exec.halfAngle (r + 6) (E - 1 - j)).1).cost ≤ 3 * Gen.cB Z :=
    (rndWithScaleC_cost_le r _).trans (Nat.mul_le_mul_left 3 (Gen.cB_mono (by omega)))
  have hr2 : (rndWithScaleC (2 ^ r) (Exec.halfAngle (r + 6) (E - 1 - j)).2).cost ≤ 3 * Gen.cB Z :=
    (rndWithScaleC_cost_le r _).trans (Nat.mul_le_mul_left 3 (Gen.cB_mono (by omega)))
  have hc0 : Exec.cN r 6 ≤ Gen.cB Z := by
    have h6 : (6 : ℕ).size ≤ 3 := Nat.size_le.2 (by norm_num)
    exact cN_le_cB' (by omega) (by omega)
  have hc1 : Exec.cN E 1 ≤ Gen.cB Z := cN_le_cB' (by omega) (by rw [Nat.size_one]; omega)
  have hc2 : Exec.cN (E - 1) j ≤ Gen.cB Z := by
    have := Nat.size_le_size (show E - 1 ≤ E by omega)
    have := Nat.size_le_size (show (j : ℕ) ≤ E by omega)
    exact cN_le_cB' (by omega) (by omega)
  have hc3 : Gen.cI 0 (rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2) ≤ Gen.cB Z := by
    have hab := (abE_ok r E j).2.1
    have e : (abE r E j).2.natAbs = (rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2).natAbs := by
      simp only [abE, Int.natAbs_neg]
    rw [e] at hab
    unfold Gen.cI
    refine cN_le_cB' (by simp) ?_
    have : (rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2).natAbs < 2 ^ (r + 1) :=
      lt_of_le_of_lt hab (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have := Nat.size_le.2 this
    omega
  have hcost : (abEC r E j).cost =
      Exec.cN r 6 + (Exec.cN E 1 + (Exec.cN (E - 1) j +
        ((halfAngleLocalC (r + 6) (E - 1 - j)).cost + ((pow2C r).cost +
          ((rndWithScaleC (2 ^ r) (Exec.halfAngle (r + 6) (E - 1 - j)).1).cost +
            ((rndWithScaleC (2 ^ r) (Exec.halfAngle (r + 6) (E - 1 - j)).2).cost +
              (Gen.cI 0 (rnd r (Exec.halfAngle (r + 6) (E - 1 - j)).2) + 0))))))) := by
    simp only [abEC, Gen.cost_bind, Gen.addN_val, Gen.addN_cost,
      Gen.subN_val, Gen.subN_cost, Gen.subI_val, Gen.subI_cost, Gen.cost_pure,
      halfAngleLocalC_val, pow2C_val, rndWithScaleC_val_pow]
  rw [hcost]
  have eZ : (E + 2 * r + 10) * Gen.cB Z = E * Gen.cB Z + 2 * r * Gen.cB Z + 10 * Gen.cB Z := by
    ring
  omega

/-- Tighter polynomial bound on `(abEC r E j).cost` leaving headroom for table-enumeration loops. -/
theorem abEC_cost_poly_tight (r E : ℕ) (j : Fin E) :
    (abEC r E j).cost ≤ 66000000 * (r + E + 1) ^ 4 := by
  have h := abEC_cost_le r E j
  set N := r + E + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have h1 : E * (96 * (11 * (r + 6) + 22) ^ 3) ≤ 65421312 * N ^ 4 := by
    have a1 : 11 * (r + 6) + 22 ≤ 88 * N := by omega
    have a2 : (11 * (r + 6) + 22) ^ 3 ≤ (88 * N) ^ 3 := Nat.pow_le_pow_left a1 3
    have a3 : E ≤ N := by omega
    calc E * (96 * (11 * (r + 6) + 22) ^ 3) ≤ N * (96 * (88 * N) ^ 3) :=
          Nat.mul_le_mul a3 (Nat.mul_le_mul_left _ a2)
      _ = 65421312 * N ^ 4 := by ring
  have h2 : (E + 2 * r + 10) * Gen.cB (3 * r + E + 22) ≤ 81000 * N ^ 4 := by
    unfold Gen.cB
    have a0 : E + 2 * r + 10 ≤ 10 * N := by omega
    have a1 : 2 * (3 * r + E + 22) + 1 ≤ 45 * N := by omega
    have a2 : (2 * (3 * r + E + 22) + 1) ^ 2 ≤ (45 * N) ^ 2 := Nat.pow_le_pow_left a1 2
    have a3 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by norm_num)
    calc (E + 2 * r + 10) * (4 * (2 * (3 * r + E + 22) + 1) ^ 2)
          ≤ (10 * N) * (4 * (45 * N) ^ 2) :=
            Nat.mul_le_mul a0 (Nat.mul_le_mul_left _ a2)
      _ = 81000 * N ^ 3 := by ring
      _ ≤ 81000 * N ^ 4 := Nat.mul_le_mul_left _ a3
  have h3 : (65421312 + 81000) * N ^ 4 ≤ 66000000 * N ^ 4 :=
    Nat.mul_le_mul_right _ (by norm_num)
  omega

/-- **The counted phase-reference coefficients cost `O((r + E + 1)^4)`.** -/
theorem abEC_cost_poly (r E : ℕ) (j : Fin E) : (abEC r E j).cost ≤ 2 ^ 27 * (r + E + 1) ^ 4 :=
  (abEC_cost_poly_tight r E j).trans (Nat.mul_le_mul_right _ (by norm_num))

/-! ### The Givens coefficients -/

/-- **The counted `gvAE r d k`**: `b = r + 4`, `d - k`, its reciprocal, the integer square root,
and `rndC r`. -/
def gvAEC (r d k : ℕ) : Exec.Cnt ℤ := do
  let b ← Gen.addN r 4
  let m ← Gen.subN d k
  let ratio ← divQC 1 (m : ℚ)
  let s ← qsqrtC b ratio
  rndC r s

/-- **The counted `gvBE r d k`**: `b = r + 4`, `d - k`, `(d - k - 1)/(d - k)`, the integer square
root, and `rndC r`. -/
def gvBEC (r d k : ℕ) : Exec.Cnt ℤ := do
  let b ← Gen.addN r 4
  let m ← Gen.subN d k
  let mq : ℚ := (m : ℚ)
  let mSub1 ← subQC mq 1
  let ratio ← divQC mSub1 mq
  let s ← qsqrtC b ratio
  rndC r s

theorem gvAEC_val (r d k : ℕ) : (gvAEC r d k).val = gvAE r d k := by
  simp only [gvAEC, gvAE, Gen.val_bind, Gen.addN_val, Gen.subN_val, divQC_val, qsqrtC_val, rndC_val]

theorem gvBEC_val (r d k : ℕ) : (gvBEC r d k).val = gvBE r d k := by
  simp only [gvBEC, gvBE, Gen.val_bind, Gen.addN_val, Gen.subN_val, subQC_val, divQC_val,
    qsqrtC_val, rndC_val]

/-- The square root of a number in `[0, 1]` at `b` bits has at most `2b + 4` bits. -/
theorem szQ_qsqrt_le (b : ℕ) {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Exec.szQ (Exec.qsqrt b x) ≤ 2 * b + 4 := by
  refine Exec.szQ_le_of_bd (Exec.den_qsqrt_dvd b x) ?_
  obtain ⟨h1, -⟩ := Exec.qsqrt_err b hx0
  have h0 : (0 : ℝ) ≤ ((Exec.qsqrt b x : ℚ) : ℝ) := by exact_mod_cast qsqrt_nonneg b x
  have h2 : Real.sqrt ((x : ℚ) : ℝ) ≤ 1 := by
    have := Real.sqrt_le_sqrt (show ((x : ℚ) : ℝ) ≤ 1 by exact_mod_cast hx1)
    rwa [Real.sqrt_one] at this
  rw [abs_of_nonneg h0]
  linarith

/-! ### Small sizes and the square-root charge -/

theorem size_two' : (2 : ℕ).size = 2 := by simpa using Exec.size_two_pow 1

theorem szQ_one' : Exec.szQ (1 : ℚ) = 2 := by
  have h := szQ_natCast' 1
  rw [Nat.cast_one, Nat.size_one] at h
  exact h

theorem szQ_two' : Exec.szQ (2 : ℚ) = 3 := by
  have h := szQ_natCast' 2
  rw [Nat.cast_ofNat, size_two'] at h
  exact h

theorem szQ_zero' : Exec.szQ (0 : ℚ) = 1 := by
  have h := szQ_natCast' 0
  rw [Nat.cast_zero, Nat.size_zero] at h
  exact h

/-- The square-root charge `cSqrt b x = 16 (szQ x + 2b + 2)^3` is at most `W` charged operations at
width `W` once `szQ x + 2b + 2 ≤ W`. -/
theorem cSqrt_le_W {b W : ℕ} {x : ℚ} (h : Exec.szQ x + 2 * b + 2 ≤ W) :
    Exec.cSqrt b x ≤ W * Gen.cB W := by
  unfold Exec.cSqrt Gen.cB
  generalize Exec.szQ x + 2 * b + 2 = s at h ⊢
  calc 16 * s ^ 3 = s * (4 * (2 * s) ^ 2) := by ring
    _ ≤ W * (4 * (2 * W + 1) ^ 2) :=
      Nat.mul_le_mul h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))

theorem size_pow_le' (D : ℕ) : ∀ m : ℕ, (D ^ m).size ≤ m * D.size + 1
  | 0 => by rw [pow_zero, Nat.size_one]; omega
  | m + 1 => by
    have h1 := size_pow_le' D m
    have h2 := Exec.size_mul_le (D ^ m) D
    rw [pow_succ, add_mul, one_mul]
    omega

theorem szQ_div_nat (a m : ℕ) (hm : 0 < m) : Exec.szQ ((a : ℚ) / (m : ℚ)) ≤ a.size + m.size := by
  have e : (a : ℚ) / (m : ℚ) = Rat.divInt (a : ℤ) (m : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
  rw [e]
  refine (Exec.szQ_divInt_le _ _ ?_).trans (le_of_eq ?_)
  · exact_mod_cast hm.ne'
  · rw [Int.natAbs_natCast, Int.natAbs_natCast]

/-! ### Rationals over a fixed denominator -/

/-- `x = z / D` for an integer `z`. -/
abbrev u2Rep (D : ℕ) (x : ℚ) : Prop := ∃ z : ℤ, x = (z : ℚ) / (D : ℚ)

theorem u2Rep_den {D : ℕ} {x : ℚ} (h : u2Rep D x) : x.den ∣ D := by
  obtain ⟨z, rfl⟩ := h
  have e : (z : ℚ) / (D : ℚ) = Rat.divInt z (D : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
  rw [e]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z D)

theorem u2Rep_szQ {D M : ℕ} (hD : 0 < D) {x : ℚ} (h : u2Rep D x) (hM : |(x : ℝ)| ≤ M) :
    Exec.szQ x ≤ M.size + 2 * D.size :=
  szQ_le_size (u2Rep_den h) hD hM

theorem u2Rep_mono {D E : ℕ} {x : ℚ} (h : u2Rep D x) (hDE : D ∣ E) (hE : 0 < E) : u2Rep E x := by
  obtain ⟨z, rfl⟩ := h
  obtain ⟨t, rfl⟩ := hDE
  have ht : (t : ℚ) ≠ 0 := by
    have : t ≠ 0 := fun h0 => by simp [h0] at hE
    exact_mod_cast this
  refine ⟨z * t, ?_⟩
  push_cast
  rw [mul_div_mul_right _ _ ht]

theorem u2Rep_add {D : ℕ} {x y : ℚ} (hx : u2Rep D x) (hy : u2Rep D y) : u2Rep D (x + y) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨z + w, by rw [Int.cast_add, add_div]⟩

theorem u2Rep_sub {D : ℕ} {x y : ℚ} (hx : u2Rep D x) (hy : u2Rep D y) : u2Rep D (x - y) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨z - w, by rw [Int.cast_sub, sub_div]⟩

theorem u2Rep_two_mul {D : ℕ} {x : ℚ} (hx : u2Rep D x) : u2Rep D (2 * x) := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨2 * z, by rw [Int.cast_mul, Int.cast_ofNat, mul_div_assoc]⟩

theorem u2Rep_mul {D E : ℕ} {x y : ℚ} (hx : u2Rep D x) (hy : u2Rep E y) :
    u2Rep (D * E) (x * y) := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨z * w, by rw [div_mul_div_comm, Int.cast_mul, Nat.cast_mul]⟩

theorem u2Rep_one_sub {D : ℕ} (hD : 0 < D) {x : ℚ} (hx : u2Rep D x) : u2Rep D (1 - x) := by
  obtain ⟨z, rfl⟩ := hx
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  exact ⟨(D : ℤ) - z, by push_cast; rw [sub_div, div_self hD']⟩

theorem u2Rep_mid {D0 j : ℕ} {lo hi : ℚ} (hlo : u2Rep (D0 * 2 ^ j) lo)
    (hhi : u2Rep (D0 * 2 ^ j) hi) : u2Rep (D0 * 2 ^ (j + 1)) ((lo + hi) / 2) := by
  obtain ⟨a, rfl⟩ := hlo
  obtain ⟨b, rfl⟩ := hhi
  refine ⟨a + b, ?_⟩
  push_cast
  ring

theorem qsqrt_rep (b : ℕ) (x : ℚ) : u2Rep (2 ^ b) (Exec.qsqrt b x) :=
  ⟨(Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ), by
    unfold Exec.qsqrt
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]⟩

/-! ### The Chebyshev recurrence, counted -/

/-- **The counted Chebyshev pair** `(T_n(x), T_{n+1}(x))`: per step charges the counter decrement
`n + 1 → n`, the products `2 * x` and `(2 * x) * T_{n+1}(x)`, and the difference
`2 * x * T_{n+1}(x) - T_n(x)`. -/
def chebPairC (x : ℚ) : ℕ → Exec.Cnt (ℚ × ℚ)
  | 0 => pure (1, x)
  | n + 1 => do
    let _ ← Gen.subN (n + 1) 1
    let q ← chebPairC x n
    let twoX ← mulQC 2 x
    let prod ← mulQC twoX q.2
    let next ← subQC prod q.1
    pure (q.2, next)

/-- The cost of `chebPairC x n`. -/
def chebCost (x : ℚ) (n : ℕ) : ℕ := (chebPairC x n).cost

theorem chebPairC_val (x : ℚ) : ∀ n : ℕ, (chebPairC x n).val = chebPair x n
  | 0 => rfl
  | n + 1 => by
    simp only [chebPairC, chebPair, Gen.val_bind, Gen.val_pure,
      mulQC_val, subQC_val, chebPairC_val x n]

theorem chebPair_succ' (x : ℚ) (n : ℕ) :
    chebPair x (n + 1) = ((chebPair x n).2, 2 * x * (chebPair x n).2 - (chebPair x n).1) := rfl

/-- `T_n(x)` has denominator dividing `D^n` and `T_{n+1}(x)` one dividing `D^{n+1}` when `x = z/D`. -/
theorem chebPair_rep {D : ℕ} (hD : 0 < D) {x : ℚ} (hx : u2Rep D x) : ∀ n : ℕ,
    u2Rep (D ^ n) (chebPair x n).1 ∧ u2Rep (D ^ (n + 1)) (chebPair x n).2
  | 0 => ⟨⟨1, by simp [chebPair]⟩, by rw [zero_add, pow_one]; exact hx⟩
  | n + 1 => by
    obtain ⟨hq1, hq2⟩ := chebPair_rep hD hx n
    have hprod : u2Rep (D ^ (n + 1 + 1)) (2 * x * (chebPair x n).2) := by
      rw [pow_succ']
      exact u2Rep_mul (u2Rep_two_mul hx) hq2
    have hq1' : u2Rep (D ^ (n + 1 + 1)) (chebPair x n).1 :=
      u2Rep_mono hq1 (pow_dvd_pow D (by omega)) (pow_pos hD _)
    rw [chebPair_succ']
    exact ⟨hq2, u2Rep_sub hprod hq1'⟩

theorem chebPair_abs_le {x : ℚ} (h0 : (-1 : ℝ) ≤ x) (h1 : (x : ℝ) ≤ 1) (n : ℕ) :
    |((chebPair x n).1 : ℝ)| ≤ 1 ∧ |((chebPair x n).2 : ℝ)| ≤ 1 := by
  obtain ⟨e1, e2⟩ := chebPair_cast x n
  rw [e1, e2, ← Real.cos_arccos h0 h1, Polynomial.Chebyshev.T_real_cos,
    Polynomial.Chebyshev.T_real_cos]
  exact ⟨Real.abs_cos_le_one _, Real.abs_cos_le_one _⟩

theorem szQ_rep_le {D m : ℕ} (hD : 0 < D) (hm : m ≤ 54) {v : ℚ} (h : u2Rep (D ^ m) v)
    (hv : |(v : ℝ)| ≤ 2) : Exec.szQ v ≤ 108 * D.size + 4 := by
  have h1 := u2Rep_szQ (M := 2) (pow_pos hD m) h (by exact_mod_cast hv)
  have h2 := size_pow_le' D m
  have h3 : m * D.size ≤ 54 * D.size := Nat.mul_le_mul_right _ hm
  rw [size_two'] at h1
  omega

/-- **The cost of the Chebyshev recurrence** at `x = z/D ∈ [-1, 1]`: total bit cost at most
`3 * cB (108 * D.size + 4)` per step up to `T_54` (the four charged primitives per step, including
each counter decrement, sum to at most `3 * cB (108 * D.size + 4)`). -/
theorem chebCost_le {D : ℕ} (hD : 0 < D) {x : ℚ} (hx : u2Rep D x) (h0 : (-1 : ℝ) ≤ x)
    (h1 : (x : ℝ) ≤ 1) : ∀ n : ℕ, n ≤ 53 → chebCost x n ≤ n * (3 * Gen.cB (108 * D.size + 4))
  | 0, _ => by simp [chebCost, chebPairC]
  | n + 1, hn => by
    have ih := chebCost_le hD hx h0 h1 n (by omega)
    obtain ⟨hq1, hq2⟩ := chebPair_rep hD hx n
    obtain ⟨k1, k2⟩ := chebPair_abs_le h0 h1 n
    have hxa : |(x : ℝ)| ≤ 1 := abs_le.2 ⟨h0, h1⟩
    have hsD : 1 ≤ D.size := Nat.size_pos.2 hD
    have sx1 : Exec.szQ x ≤ 2 * D.size + 1 := by
      have h := u2Rep_szQ (M := 1) hD hx (by rw [Nat.cast_one]; exact hxa)
      rw [Nat.size_one] at h
      omega
    have s2x : Exec.szQ (2 * x) ≤ 108 * D.size + 4 := by
      refine szQ_rep_le hD (m := 1) (by norm_num) (by rw [pow_one]; exact u2Rep_two_mul hx) ?_
      push_cast
      rw [abs_mul, abs_two]
      linarith
    have sq2 : Exec.szQ (chebPair x n).2 ≤ 108 * D.size + 4 :=
      szQ_rep_le hD (m := n + 1) (by omega) hq2 (by linarith)
    have s2xq : Exec.szQ (2 * x * (chebPair x n).2) ≤ 108 * D.size + 4 := by
      refine szQ_rep_le hD (m := n + 1 + 1) (by omega)
        (by rw [pow_succ']; exact u2Rep_mul (u2Rep_two_mul hx) hq2) ?_
      push_cast
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul hxa k2 (abs_nonneg _) zero_le_one
      linarith
    have sq1 : Exec.szQ (chebPair x n).1 ≤ 108 * D.size + 4 :=
      szQ_rep_le hD (m := n) (by omega) hq1 (by linarith)
    have c1 : Exec.cN (n + 1) 1 + Exec.cQ 2 x ≤ Gen.cB (108 * D.size + 4) := by
      have hns : (n + 1).size ≤ 6 := Nat.size_le.2 (by omega)
      have hcN : Exec.cN (n + 1) 1 ≤ 256 := by
        unfold Exec.cN
        rw [Nat.size_one]
        have : (n + 1).size + 1 + 1 ≤ 8 := by omega
        calc 4 * ((n + 1).size + 1 + 1) ^ 2 ≤ 4 * 8 ^ 2 :=
              Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left this 2)
          _ = 256 := by norm_num
      have hcQ : Exec.cQ 2 x ≤ 4 * (2 * D.size + 5) ^ 2 := by
        unfold Exec.cQ
        rw [szQ_two']
        exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
      have eL : 256 + 4 * (2 * D.size + 5) ^ 2 = 16 * D.size ^ 2 + 80 * D.size + 356 := by ring
      have eR : Gen.cB (108 * D.size + 4) = 186624 * D.size ^ 2 + 15552 * D.size + 324 := by
        unfold Gen.cB; ring
      have hsq : 1 ≤ D.size ^ 2 := Nat.one_le_pow 2 D.size hsD
      omega
    have c2 := cQ_le_cB s2x sq2
    have c3 := cQ_le_cB s2xq sq1
    have hcost : chebCost x (n + 1) =
        Exec.cN (n + 1) 1 + (chebCost x n + (Exec.cQ 2 x + (Exec.cQ (2 * x) (chebPair x n).2 +
          (Exec.cQ (2 * x * (chebPair x n).2) (chebPair x n).1 + 0)))) := by
      simp only [chebCost, chebPairC, Gen.cost_bind, Gen.subN_cost, Gen.cost_pure,
        mulQC_val, mulQC_cost, subQC_val, subQC_cost, chebPairC_val]
    rw [hcost, add_mul, one_mul]
    omega

/-! ### The bisection, counted -/

/-- **The counted bisection**: binds `mid = (lo + hi) / 2` once per halving, charges the counter
decrement `k + 1 → k`, midpoint arithmetic, evaluation of `fC mid`, and sign test `fm ≤ 0`, then
carries `mid` directly into the chosen recursive branch. -/
def bisectQC (fC : ℚ → Exec.Cnt ℚ) : ℕ → ℚ → ℚ → Exec.Cnt ℚ
  | 0, lo, _ => pure lo
  | k + 1, lo, hi => do
    let _ ← Gen.subN (k + 1) 1
    let sum ← addQC lo hi
    let mid ← divQC sum 2
    let fm ← fC mid
    let le0 ← leQC fm 0
    if le0 then bisectQC fC k mid hi else bisectQC fC k lo mid

/-- The cost of `bisectQC fC k lo hi`. -/
def bisectCost (fC : ℚ → Exec.Cnt ℚ) (k : ℕ) (lo hi : ℚ) : ℕ := (bisectQC fC k lo hi).cost

theorem bisectQC_val (fC : ℚ → Exec.Cnt ℚ) : ∀ (k : ℕ) (lo hi : ℚ),
    (bisectQC fC k lo hi).val = bisectQ (fun x => (fC x).val) k lo hi
  | 0, _, _ => rfl
  | k + 1, lo, hi => by
    simp only [bisectQC, bisectQ, Gen.val_bind, addQC_val, divQC_val, leQC_val,
      decide_eq_true_eq]
    split_ifs <;> exact bisectQC_val fC k _ _

/-- The ends of the bisection keep the denominator `D₀ 2^j` after `j` halvings and stay ordered. -/
theorem bisectQ_rep (f : ℚ → ℚ) {D0 K : ℕ} (hD0 : 0 < D0) :
    ∀ (k j : ℕ) (lo hi : ℚ), j + k ≤ K → lo ≤ hi → u2Rep (D0 * 2 ^ j) lo →
      u2Rep (D0 * 2 ^ j) hi →
      u2Rep (D0 * 2 ^ K) (bisectQ f k lo hi) ∧ lo ≤ bisectQ f k lo hi ∧ bisectQ f k lo hi ≤ hi
  | 0, j, lo, hi, hjk, hlh, hlo, _ => by
    simp only [bisectQ]
    exact ⟨u2Rep_mono hlo (Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (by omega)))
      (Nat.mul_pos hD0 (pow_pos (by norm_num) K)), le_rfl, hlh⟩
  | k + 1, j, lo, hi, hjk, hlh, hlo, hhi => by
    have hm := u2Rep_mid hlo hhi
    have hlo' := u2Rep_mono hlo (Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (Nat.le_succ j)))
      (Nat.mul_pos hD0 (pow_pos (by norm_num) (j + 1)))
    have hhi' := u2Rep_mono hhi (Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 (Nat.le_succ j)))
      (Nat.mul_pos hD0 (pow_pos (by norm_num) (j + 1)))
    have hlm : lo ≤ (lo + hi) / 2 := by linarith
    have hmh : (lo + hi) / 2 ≤ hi := by linarith
    simp only [bisectQ]
    split_ifs
    · obtain ⟨h1, h2, h3⟩ := bisectQ_rep f (K := K) hD0 k (j + 1) ((lo + hi) / 2) hi (by omega) hmh hm hhi'
      exact ⟨h1, by linarith, h3⟩
    · obtain ⟨h1, h2, h3⟩ := bisectQ_rep f (K := K) hD0 k (j + 1) lo ((lo + hi) / 2) (by omega) hlm hlo' hm
      exact ⟨h1, h2, by linarith⟩

/-- **The cost of the bisection**: `k` halvings of at most `c` each, when one halving on ends in
`[A, B]` with denominator `D₀ 2^K` and step counter `k' + 1 ≤ K` costs at most `c`. -/
theorem bisectCost_le (fC : ℚ → Exec.Cnt ℚ) {A B : ℚ} {D0 K c : ℕ} (hD0 : 0 < D0)
    (hstep : ∀ (k' : ℕ) (lo hi : ℚ), k' + 1 ≤ K → A ≤ lo → lo ≤ hi → hi ≤ B →
      u2Rep (D0 * 2 ^ K) lo → u2Rep (D0 * 2 ^ K) hi → u2Rep (D0 * 2 ^ K) ((lo + hi) / 2) →
      Exec.cN (k' + 1) 1 + Exec.cQ lo hi + Exec.cQ (lo + hi) 2 + (fC ((lo + hi) / 2)).cost +
        Exec.cQ (fC ((lo + hi) / 2)).val 0 ≤ c) :
    ∀ (k j : ℕ) (lo hi : ℚ), j + k ≤ K → A ≤ lo → lo ≤ hi → hi ≤ B → u2Rep (D0 * 2 ^ j) lo →
      u2Rep (D0 * 2 ^ j) hi → bisectCost fC k lo hi ≤ k * c
  | 0, _, _, _, _, _, _, _, _, _ => by simp [bisectCost, bisectQC]
  | k + 1, j, lo, hi, hjk, hA, hlh, hB, hlo, hhi => by
    have hpos : ∀ i, 0 < D0 * 2 ^ i := fun i => Nat.mul_pos hD0 (pow_pos (by norm_num) i)
    have hdv : ∀ {i i' : ℕ}, i ≤ i' → D0 * 2 ^ i ∣ D0 * 2 ^ i' :=
      fun h => Nat.mul_dvd_mul_left _ (pow_dvd_pow 2 h)
    have hm := u2Rep_mid hlo hhi
    have hs := hstep k lo hi (by omega) hA hlh hB (u2Rep_mono hlo (hdv (by omega)) (hpos K))
      (u2Rep_mono hhi (hdv (by omega)) (hpos K)) (u2Rep_mono hm (hdv (by omega)) (hpos K))
    have hlo' := u2Rep_mono hlo (hdv (Nat.le_succ j)) (hpos (j + 1))
    have hhi' := u2Rep_mono hhi (hdv (Nat.le_succ j)) (hpos (j + 1))
    have hlm : lo ≤ (lo + hi) / 2 := by linarith
    have hmh : (lo + hi) / 2 ≤ hi := by linarith
    have hcost : bisectCost fC (k + 1) lo hi =
        Exec.cN (k + 1) 1 + (Exec.cQ lo hi + (Exec.cQ (lo + hi) 2 + ((fC ((lo + hi) / 2)).cost +
          (Exec.cQ (fC ((lo + hi) / 2)).val 0 +
            (if decide ((fC ((lo + hi) / 2)).val ≤ 0) then bisectCost fC k ((lo + hi) / 2) hi
              else bisectCost fC k lo ((lo + hi) / 2)))))) := by
      simp only [bisectCost, bisectQC, Gen.cost_bind, Gen.subN_cost,
        addQC_val, addQC_cost, divQC_val, divQC_cost, leQC_val, leQC_cost]
      by_cases h : decide ((fC ((lo + hi) / 2)).val ≤ 0) = true <;> simp [h]
    rw [hcost, add_mul, one_mul]
    split_ifs
    · have ih := bisectCost_le fC hD0 hstep k (j + 1) ((lo + hi) / 2) hi (by omega)
        (by linarith) hmh hB hm hhi'
      omega
    · have ih := bisectCost_le fC hD0 hstep k (j + 1) lo ((lo + hi) / 2) (by omega) hA hlm
        (by linarith) hlo' hm
      omega

/-! ### `cos(π/106)` and `sin(π/106)`, counted -/

theorem size_D_le (b : ℕ) : (2000 * 2 ^ (b + 1)).size ≤ b + 13 := by
  have h1 := Exec.size_mul_le 2000 (2 ^ (b + 1))
  have h2 : (2000 : ℕ).size ≤ 11 := Nat.size_le.2 (by norm_num)
  rw [Exec.size_two_pow] at h1
  omega

/-- Counted evaluator of `T_53(x)`. -/
def cheb53C (x : ℚ) : Exec.Cnt ℚ := do
  let p ← chebPairC x 53
  pure p.1

@[simp] theorem cheb53C_val (x : ℚ) : (cheb53C x).val = (chebPair x 53).1 := by
  simp only [cheb53C, Gen.val_bind, Gen.val_pure, chebPairC_val]

@[simp] theorem cheb53C_cost (x : ℚ) : (cheb53C x).cost = chebCost x 53 := by
  simp only [cheb53C, chebCost, Gen.cost_bind, Gen.cost_pure, add_zero]

/-- One halving of the bisection for `cos(π/106)` has total bit cost at most
`161 * cB (108 * D.size + 4)` (bounding the `53 * 4 + 4 = 216` charged primitives, including the
bisection counter decrement `k' + 1 → k'` and the Chebyshev counter decrements, at width `108 * D.size + 4`). -/
theorem cosStep_le {D k' : ℕ} (hD : 0 < D) (hk' : (k' + 1).size ≤ D.size) {lo hi : ℚ}
    (hA : (9985 / 10000 : ℚ) ≤ lo) (hlh : lo ≤ hi) (hB : hi ≤ 1)
    (hlo : u2Rep D lo) (hhi : u2Rep D hi) (hm : u2Rep D ((lo + hi) / 2)) :
    Exec.cN (k' + 1) 1 + Exec.cQ lo hi + Exec.cQ (lo + hi) 2 + chebCost ((lo + hi) / 2) 53 +
      Exec.cQ (chebPair ((lo + hi) / 2) 53).1 0 ≤ 161 * Gen.cB (108 * D.size + 4) := by
  have q0 : (0 : ℚ) ≤ lo := le_trans (by norm_num) hA
  have l0 : (0 : ℝ) ≤ lo := by exact_mod_cast q0
  have l1 : (lo : ℝ) ≤ 1 := by exact_mod_cast hlh.trans hB
  have h0 : (0 : ℝ) ≤ hi := by exact_mod_cast q0.trans hlh
  have h1 : (hi : ℝ) ≤ 1 := by exact_mod_cast hB
  have hmc : (((lo + hi) / 2 : ℚ) : ℝ) = ((lo : ℝ) + hi) / 2 := by push_cast; ring
  have m0 : (-1 : ℝ) ≤ (((lo + hi) / 2 : ℚ) : ℝ) := by rw [hmc]; linarith
  have m1 : (((lo + hi) / 2 : ℚ) : ℝ) ≤ 1 := by rw [hmc]; linarith
  have slo : Exec.szQ lo ≤ 2 * D.size + 1 := by
    have h := u2Rep_szQ (M := 1) hD hlo (by rw [Nat.cast_one]; exact abs_le.2 ⟨by linarith, l1⟩)
    rw [Nat.size_one] at h; omega
  have shi : Exec.szQ hi ≤ 2 * D.size + 1 := by
    have h := u2Rep_szQ (M := 1) hD hhi (by rw [Nat.cast_one]; exact abs_le.2 ⟨by linarith, h1⟩)
    rw [Nat.size_one] at h; omega
  have ssum : Exec.szQ (lo + hi) ≤ 2 * D.size + 2 := by
    have h := u2Rep_szQ (M := 2) hD (u2Rep_add hlo hhi)
      (by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩)
    rw [size_two'] at h; omega
  have hsmall : Exec.cN (k' + 1) 1 + Exec.cQ lo hi + Exec.cQ (lo + hi) 2 ≤
      Gen.cB (108 * D.size + 4) := by
    have hcN : Exec.cN (k' + 1) 1 ≤ 4 * (D.size + 2) ^ 2 := by
      unfold Exec.cN
      rw [Nat.size_one]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have hc1 : Exec.cQ lo hi ≤ 4 * (4 * D.size + 3) ^ 2 := by
      unfold Exec.cQ
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have hc2 : Exec.cQ (lo + hi) 2 ≤ 4 * (2 * D.size + 6) ^ 2 := by
      unfold Exec.cQ
      rw [szQ_two']
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)
    have eL : 4 * (D.size + 2) ^ 2 + 4 * (4 * D.size + 3) ^ 2 + 4 * (2 * D.size + 6) ^ 2 =
        84 * D.size ^ 2 + 208 * D.size + 196 := by ring
    have eR : Gen.cB (108 * D.size + 4) = 186624 * D.size ^ 2 + 15552 * D.size + 324 := by
      unfold Gen.cB; ring
    omega
  have s0 : Exec.szQ (0 : ℚ) ≤ 108 * D.size + 4 := by rw [szQ_zero']; omega
  have sf : Exec.szQ (chebPair ((lo + hi) / 2) 53).1 ≤ 108 * D.size + 4 :=
    szQ_rep_le hD (m := 53) (by norm_num) (chebPair_rep hD hm 53).1
      (((chebPair_abs_le m0 m1 53).1).trans (by norm_num))
  have cc := chebCost_le hD hm m0 m1 53 le_rfl
  have c3 := cQ_le_cB sf s0
  omega

/-- **The counted `cosPi106 b`**: computes `k = b + 1` (charged `Gen.addN b 1`), then runs `k`
halvings of `bisectQC` evaluating `T_53` at each midpoint. -/
def cosPi106C (b : ℕ) : Exec.Cnt ℚ := do
  let k ← Gen.addN b 1
  bisectQC cheb53C k (9985 / 10000) 1

theorem cosPi106C_val (b : ℕ) : (cosPi106C b).val = cosPi106 b := by
  simp only [cosPi106C, cosPi106, Gen.val_bind, Gen.addN_val, bisectQC_val, cheb53C_val]

/-- **`cos(π/106)` to `b` bits costs `O(b^3)`**: `b + 1` halvings, each of total bit cost at most
`161 * cB (108 * b + 1408)` (stated for the bisection term itself). -/
theorem cosBis_cost_le (b : ℕ) :
    bisectCost cheb53C (b + 1) (9985 / 10000) 1 ≤
      (b + 1) * (161 * Gen.cB (108 * b + 1408)) := by
  have hw : 108 * (2000 * 2 ^ (b + 1)).size + 4 ≤ 108 * b + 1408 := by
    have := size_D_le b
    omega
  have hD : 0 < 2000 * 2 ^ (b + 1) := by positivity
  have hstep : ∀ (k' : ℕ) (lo hi : ℚ), k' + 1 ≤ b + 1 → (9985 / 10000 : ℚ) ≤ lo → lo ≤ hi →
      hi ≤ 1 → u2Rep (2000 * 2 ^ (b + 1)) lo → u2Rep (2000 * 2 ^ (b + 1)) hi →
      u2Rep (2000 * 2 ^ (b + 1)) ((lo + hi) / 2) →
      Exec.cN (k' + 1) 1 + Exec.cQ lo hi + Exec.cQ (lo + hi) 2 + (cheb53C ((lo + hi) / 2)).cost +
        Exec.cQ (cheb53C ((lo + hi) / 2)).val 0 ≤
          161 * Gen.cB (108 * (2000 * 2 ^ (b + 1)).size + 4) := by
    intro k' lo hi hk' hA hlh hB hlo hhi hm
    have hkD : (k' + 1).size ≤ (2000 * 2 ^ (b + 1)).size := by
      refine Nat.size_le_size ?_
      have hlt : b + 1 < 2 ^ (b + 1) := Nat.lt_two_pow_self
      omega
    simp only [cheb53C_cost, cheb53C_val]
    exact cosStep_le hD hkD hA hlh hB hlo hhi hm
  have h0 : u2Rep (2000 * 2 ^ 0) (9985 / 10000) := ⟨1997, by norm_num⟩
  have h1 : u2Rep (2000 * 2 ^ 0) 1 := ⟨2000, by norm_num⟩
  have h := bisectCost_le cheb53C
    (A := 9985 / 10000) (B := 1) (D0 := 2000) (K := b + 1) (by norm_num) hstep
    (b + 1) 0 (9985 / 10000) 1 (by omega) le_rfl (by norm_num) le_rfl h0 h1
  exact h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Gen.cB_mono hw)))

theorem cosPi106C_cost_le (b : ℕ) :
    (cosPi106C b).cost ≤ (b + 1) * (162 * Gen.cB (108 * b + 1408)) := by
  have hbs : b.size ≤ b := size_le_self'' b
  have hb1 : Exec.cN b 1 ≤ Gen.cB (108 * b + 1408) :=
    cN_le_cB' (by omega) (by rw [Nat.size_one]; omega)
  have hbis := cosBis_cost_le b
  have hcost : (cosPi106C b).cost =
      Exec.cN b 1 + bisectCost cheb53C (b + 1) (9985 / 10000) 1 := by
    simp only [cosPi106C, bisectCost, Gen.cost_bind, Gen.addN_val, Gen.addN_cost]
  have h1 : Exec.cN b 1 ≤ (b + 1) * Gen.cB (108 * b + 1408) :=
    hb1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos b))
  have e : (b + 1) * (162 * Gen.cB (108 * b + 1408)) =
      (b + 1) * Gen.cB (108 * b + 1408) + (b + 1) * (161 * Gen.cB (108 * b + 1408)) := by ring
  omega

theorem cosPi106_rep (b : ℕ) : u2Rep (2000 * 2 ^ (b + 1)) (cosPi106 b) ∧
    (9985 / 10000 : ℚ) ≤ cosPi106 b ∧ cosPi106 b ≤ 1 := by
  have h := bisectQ_rep (fun x => (chebPair x 53).1) (D0 := 2000) (K := b + 1) (by norm_num)
    (b + 1) 0 (9985 / 10000) 1 (by omega) (by norm_num) ⟨1997, by norm_num⟩ ⟨2000, by norm_num⟩
  unfold cosPi106
  exact h

/-- **The counted `sinPi106 b`**: computes `c = cosPi106 b` once, its square `c * c`, `1 - c^2`,
and the `b`-bit integer square root. -/
def sinPi106C (b : ℕ) : Exec.Cnt ℚ := do
  let c ← cosPi106C b
  let c2 ← mulQC c c
  let d ← subQC 1 c2
  qsqrtC b d

theorem sinPi106C_val (b : ℕ) : (sinPi106C b).val = sinPi106 b := by
  simp only [sinPi106C, sinPi106, Gen.val_bind, cosPi106C_val, mulQC_val, subQC_val, qsqrtC_val,
    sq]

theorem sinPi106C_cost (b : ℕ) :
    (sinPi106C b).cost = (cosPi106C b).cost + (Exec.cQ (cosPi106 b) (cosPi106 b) +
      (Exec.cQ 1 (cosPi106 b ^ 2) + Exec.cSqrt b (1 - cosPi106 b ^ 2))) := by
  simp only [sinPi106C, Gen.cost_bind, cosPi106C_val, mulQC_val, mulQC_cost,
    subQC_val, subQC_cost, qsqrtC_cost, sq]

theorem sinStep_le {D b W : ℕ} (hD : 0 < D) {c : ℚ} (hc : u2Rep D c) (h0 : 0 ≤ c) (h1 : c ≤ 1)
    (hW : 4 * D.size + 2 * b + 5 ≤ W) :
    Exec.cQ c c + Exec.cQ 1 (c ^ 2) + Exec.cSqrt b (1 - c ^ 2) ≤ W * Gen.cB W + 2 * Gen.cB W := by
  have c0 : (0 : ℝ) ≤ c := by exact_mod_cast h0
  have c1 : (c : ℝ) ≤ 1 := by exact_mod_cast h1
  have hsq : u2Rep (D ^ 2) (c ^ 2) := by rw [sq, sq]; exact u2Rep_mul hc hc
  have hD2 := size_pow_le' D 2
  have sc := u2Rep_szQ (M := 1) hD hc (by rw [Nat.cast_one]; exact abs_le.2 ⟨by linarith, c1⟩)
  have sc2 := u2Rep_szQ (M := 1) (pow_pos hD 2) hsq
    (by push_cast; rw [abs_le]; constructor <;> nlinarith)
  have sd := u2Rep_szQ (M := 1) (pow_pos hD 2) (u2Rep_one_sub (pow_pos hD 2) hsq)
    (by push_cast; rw [abs_le]; constructor <;> nlinarith)
  rw [Nat.size_one] at sc sc2 sd
  have k1 : Exec.cQ c c ≤ Gen.cB W := cQ_le_cB (by omega) (by omega)
  have k2 : Exec.cQ 1 (c ^ 2) ≤ Gen.cB W := cQ_le_cB (by rw [szQ_one']; omega) (by omega)
  have k3 : Exec.cSqrt b (1 - c ^ 2) ≤ W * Gen.cB W := cSqrt_le_W (by omega)
  omega

/-! ### The attenuation coefficients, counted -/

/-- Counted `2 * √d * sin(π/106)` at an already-computed working precision `b`. -/
def attQWithB (b d : ℕ) : Exec.Cnt ℚ := do
  let sd ← qsqrtC b (d : ℚ)
  let s ← sinPi106C b
  let twoSd ← mulQC 2 sd
  mulQC twoSd s

theorem attQWithB_val (b d : ℕ) :
    (attQWithB b d).val = 2 * Exec.qsqrt b d * sinPi106 b := by
  simp only [attQWithB, Gen.val_bind, qsqrtC_val, sinPi106C_val, mulQC_val]

theorem attQWithB_cost (b d : ℕ) :
    (attQWithB b d).cost = Exec.cSqrt b (d : ℚ) + ((sinPi106C b).cost +
      (Exec.cQ 2 (Exec.qsqrt b d) + Exec.cQ (2 * Exec.qsqrt b d) (sinPi106 b))) := by
  simp only [attQWithB, Gen.cost_bind, qsqrtC_val, qsqrtC_cost, sinPi106C_val,
    mulQC_val, mulQC_cost]

/-- **The counted `attQ r d`**: computes `b = r + 20`, `√d`, `sin(π/106)` at `b` bits,
and their product `2 √d sin(π/106)`. -/
def attQC (r d : ℕ) : Exec.Cnt ℚ := do
  let b ← Gen.addN r 20
  attQWithB b d

theorem attQC_val (r d : ℕ) : (attQC r d).val = attQ r d := by
  unfold attQC attQ
  rw [Gen.val_bind, Gen.addN_val, attQWithB_val]

/-- Counted body of `attEC` for precomputed `b = r + 20` and `a = attQ r d`: computes the shared
scale `sc = 2^r` once, rounds `a`, computes `√(1 - a^2)` at `b` bits, and rounds it with `sc`. -/
def attECBody (r b : ℕ) (a : ℚ) : Exec.Cnt (ℤ × ℤ) := do
  let sc ← pow2C r
  let aE ← rndWithScaleC sc a
  let a2 ← mulQC a a
  let oneSub ← subQC 1 a2
  let s ← qsqrtC b oneSub
  let bE ← rndWithScaleC sc s
  pure (aE, bE)

theorem attECBody_val (r b : ℕ) (a : ℚ) :
    (attECBody r b a).val = (rnd r a, rnd r (Exec.qsqrt b (1 - a ^ 2))) := by
  simp only [attECBody, Gen.val_bind, Gen.val_pure, pow2C_val, rndWithScaleC_val_pow,
    mulQC_val, subQC_val, qsqrtC_val, sq]

theorem attECBody_cost (r b : ℕ) (a : ℚ) :
    (attECBody r b a).cost = (pow2C r).cost + ((rndWithScaleC (2 ^ r) a).cost +
      (Exec.cQ a a + (Exec.cQ 1 (a ^ 2) + (Exec.cSqrt b (1 - a ^ 2) +
        ((rndWithScaleC (2 ^ r) (Exec.qsqrt b (1 - a ^ 2))).cost + 0))))) := by
  simp only [attECBody, Gen.cost_bind, Gen.cost_pure, pow2C_val, mulQC_val, mulQC_cost,
    subQC_val, subQC_cost, qsqrtC_val, qsqrtC_cost, sq]

/-- **The counted attenuation coefficients** `(attAE r d, attBE r d)`: computes `b = r + 20`,
`a = attQ r d`, and `sc = 2^r` once each, then rounds `a` and `√(1 - a^2)` with the shared
scale `sc`. -/
def attEC (r d : ℕ) : Exec.Cnt (ℤ × ℤ) := do
  let b ← Gen.addN r 20
  let a ← attQWithB b d
  attECBody r b a

theorem attEC_val (r d : ℕ) : (attEC r d).val = (attAE r d, attBE r d) := by
  unfold attEC attAE attBE
  rw [Gen.val_bind, Gen.addN_val, Gen.val_bind, attQWithB_val]
  exact attECBody_val r (r + 20) (attQ r d)

theorem attEC_cost (r d : ℕ) :
    (attEC r d).cost = Exec.cN r 20 + ((attQWithB (r + 20) d).cost + ((pow2C r).cost +
      ((rndWithScaleC (2 ^ r) (attQ r d)).cost + (Exec.cQ (attQ r d) (attQ r d) +
        (Exec.cQ 1 (attQ r d ^ 2) + (Exec.cSqrt (r + 20) (1 - attQ r d ^ 2) +
          ((rndWithScaleC (2 ^ r) (Exec.qsqrt (r + 20) (1 - attQ r d ^ 2))).cost + 0))))))) := by
  unfold attEC
  rw [Gen.cost_bind, Gen.addN_cost, Gen.addN_val, Gen.cost_bind, attQWithB_val]
  exact congrArg (fun x => Exec.cN r 20 + ((attQWithB (r + 20) d).cost + x))
    (attECBody_cost r (r + 20) (attQ r d))

theorem termAtt_le {d : ℕ} (hd' : d < 256) : 0 ≤ termAtt d ∧ termAtt d ≤ 951 / 1000 := by
  obtain ⟨hs1, hs2⟩ := sin_pi_div_106_bounds
  have hv16 : Real.sqrt (d : ℝ) ≤ 16 := by
    have h256 : (d : ℝ) ≤ 256 := by exact_mod_cast hd'.le
    have := Real.sqrt_le_sqrt h256
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  refine ⟨by rw [termAtt_eq]; have := Real.sqrt_nonneg (d : ℝ); positivity, ?_⟩
  rw [termAtt_eq]
  nlinarith only [mul_le_mul hv16 hs2 (by linarith : (0 : ℝ) ≤ Real.sin (Real.pi / 106))
    (by norm_num : (0 : ℝ) ≤ 16)]

theorem attQ_unit {d : ℕ} (hd' : d < 256) (r : ℕ) : 0 ≤ attQ r d ∧ attQ r d ≤ 1 := by
  obtain ⟨h0, h1⟩ := attQ_err hd' r
  obtain ⟨-, ht⟩ := termAtt_le hd'
  have hq1 : (1 / 2 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hεr : (1 / 2 : ℝ) ^ (r + 20) = (1 / 2) ^ r / 1048576 := by rw [pow_add]; ring
  have hup : ((attQ r d : ℚ) : ℝ) ≤ 1 := by
    have := (abs_le.1 h1).2
    rw [hεr] at this
    linarith
  exact ⟨by exact_mod_cast h0, by exact_mod_cast hup⟩

theorem attQ_rep (r d : ℕ) : u2Rep (2 ^ (r + 20) * 2 ^ (r + 20)) (attQ r d) := by
  unfold attQ sinPi106
  exact u2Rep_mul (u2Rep_two_mul (qsqrt_rep _ _)) (qsqrt_rep _ _)

theorem qsqrt_d_le {d : ℕ} (hd' : d < 256) (b : ℕ) :
    0 ≤ ((Exec.qsqrt b d : ℚ) : ℝ) ∧ ((Exec.qsqrt b d : ℚ) : ℝ) ≤ 16 := by
  have h0 : (0 : ℝ) ≤ ((Exec.qsqrt b d : ℚ) : ℝ) := by exact_mod_cast qsqrt_nonneg b d
  obtain ⟨h1, -⟩ := Exec.qsqrt_err b (show (0 : ℚ) ≤ d by positivity)
  have hv16 : Real.sqrt (((d : ℚ)) : ℝ) ≤ 16 := by
    have h256 : (((d : ℚ)) : ℝ) ≤ 256 := by push_cast; exact_mod_cast hd'.le
    have := Real.sqrt_le_sqrt h256
    rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
    exact this
  exact ⟨h0, h1.trans hv16⟩

/-- The charged operations on `d` of the attenuation coefficients: `√d`, `2√d` and the product
with a square root of a number in `[0, 1]`. -/
theorem attD_pieces (r W : ℕ) (hW : 108 * r + 3568 ≤ W) {d : ℕ} (hd' : d < 256) {s : ℚ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Exec.cSqrt (r + 20) (d : ℚ) ≤ (2 * r + 51) * Gen.cB W ∧
      Exec.cQ 2 (Exec.qsqrt (r + 20) d) ≤ Gen.cB W ∧
      Exec.cQ (2 * Exec.qsqrt (r + 20) d) (Exec.qsqrt (r + 20) s) ≤ Gen.cB W := by
  have hp : 0 < 2 ^ (r + 20) := by positivity
  have sd : Exec.szQ (d : ℚ) ≤ 9 := by
    rw [szQ_natCast']
    have := Nat.size_le.2 (show d < 2 ^ 8 by omega)
    omega
  obtain ⟨hq0, hq16⟩ := qsqrt_d_le hd' (r + 20)
  have sq : Exec.szQ (Exec.qsqrt (r + 20) d) ≤ 2 * (r + 20) + 7 := by
    have h := u2Rep_szQ (M := 16) hp (qsqrt_rep (r + 20) d)
      (by rw [Nat.cast_ofNat]; exact abs_le.2 ⟨by linarith, hq16⟩)
    have h16 : (16 : ℕ).size = 5 := by simpa using Exec.size_two_pow 4
    rw [h16, Exec.size_two_pow] at h
    omega
  have s2q : Exec.szQ (2 * Exec.qsqrt (r + 20) d) ≤ 2 * (r + 20) + 8 := by
    have h := u2Rep_szQ (M := 32) hp (u2Rep_two_mul (qsqrt_rep (r + 20) d))
      (by push_cast; rw [abs_le]; constructor <;> linarith)
    have h32 : (32 : ℕ).size = 6 := by simpa using Exec.size_two_pow 5
    rw [h32, Exec.size_two_pow] at h
    omega
  have ss := szQ_qsqrt_le (r + 20) hs0 hs1
  have hsqrt : Exec.cSqrt (r + 20) (d : ℚ) ≤ (2 * r + 51) * Gen.cB W :=
    (cSqrt_le_W (W := 2 * r + 51) (by omega)).trans
      (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega)))
  exact ⟨hsqrt, cQ_le_cB (by rw [szQ_two']; omega) (by omega),
    cQ_le_cB (by omega) (by omega)⟩

/-- The charged operations on `a = attQ r d` (abstract here, with denominator `E`): its rounding
with precomputed `2^r`, its square, `1 - a^2`, the square root and its rounding with `2^r`. -/
theorem attA_pieces (r W : ℕ) {E : ℕ} (hE : 0 < E) (hEs : E.size ≤ 2 * r + 42)
    (hW : 108 * r + 3568 ≤ W) {a : ℚ} (har : u2Rep E a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (rndWithScaleC (2 ^ r) a).cost ≤ 3 * Gen.cB W ∧ Exec.cQ a a ≤ Gen.cB W ∧
      Exec.cQ 1 (a ^ 2) ≤ Gen.cB W ∧ Exec.cSqrt (r + 20) (1 - a ^ 2) ≤ W * Gen.cB W ∧
      (rndWithScaleC (2 ^ r) (Exec.qsqrt (r + 20) (1 - a ^ 2))).cost ≤ 3 * Gen.cB W := by
  have a0 : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have a1 : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hEE : 0 < E * E := Nat.mul_pos hE hE
  have hs2 := Exec.size_mul_le E E
  have har2 : u2Rep (E * E) (a ^ 2) := by
    rw [sq a]
    exact u2Rep_mul har har
  have hsq1 : (a : ℝ) ^ 2 ≤ 1 := pow_le_one₀ a0 a1
  have hsq0 : (0 : ℝ) ≤ (a : ℝ) ^ 2 := sq_nonneg _
  have sa := u2Rep_szQ (M := 1) hE har (by rw [Nat.cast_one]; exact abs_le.2 ⟨by linarith, a1⟩)
  have sa2 := u2Rep_szQ (M := 1) hEE har2
    (by push_cast; exact abs_le.2 ⟨by linarith, hsq1⟩)
  have s1a2 := u2Rep_szQ (M := 1) hEE (u2Rep_one_sub hEE har2)
    (by push_cast; exact abs_le.2 ⟨by linarith, by linarith⟩)
  rw [Nat.size_one] at sa sa2 s1a2
  have q0 : (0 : ℚ) ≤ 1 - a ^ 2 := sub_nonneg.2 (pow_le_one₀ ha0 ha1)
  have q1 : 1 - a ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg a)
  have sq2 := szQ_qsqrt_le (r + 20) q0 q1
  exact ⟨(rndWithScaleC_cost_le r _).trans (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega))),
    cQ_le_cB (by omega) (by omega), cQ_le_cB (by rw [szQ_one']; omega) (by omega),
    cSqrt_le_W (by omega),
    (rndWithScaleC_cost_le r _).trans (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega)))⟩

private theorem att_sum_le {p1 c1 c2 c3 c4 c5 a1 a2 a3 a4 a5 n1 n2 n3 B1 B2 B3 : ℕ}
    (hP : p1 ≤ B1) (hQ2 : c1 + c2 + c3 ≤ B2 + 2 * B3) (hQ4 : c4 ≤ B3) (hQ5 : c5 ≤ B3)
    (hQ6 : a1 ≤ 3 * B3) (hQ7 : a2 ≤ B3) (hQ8 : a3 ≤ B3) (hQ9 : a4 ≤ B2) (hQ10 : a5 ≤ 3 * B3)
    (hC : n1 + n2 + n3 ≤ B2) :
    n1 + ((n2 + ((p1 + (c1 + (c2 + c3))) + (c4 + c5))) +
      (n3 + (a1 + (a2 + (a3 + (a4 + (a5 + 0))))))) ≤ B1 + 3 * B2 + 12 * B3 := by
  omega

/-- The cost of the attenuation coefficients, piece by piece, at any width `W ≥ 108 r + 3568`. -/
theorem attEC_cost_core {d : ℕ} (hd' : d < 256) (r W : ℕ) (hW : 108 * r + 3568 ≤ W) :
    (attEC r d).cost ≤ (r + 20 + 1) * (162 * Gen.cB W) + 3 * (W * Gen.cB W) + 12 * Gen.cB W := by
  have hw1 : 108 * (r + 20) + 1408 ≤ W := by omega
  have hwS : 4 * (2000 * 2 ^ (r + 20 + 1)).size + 2 * (r + 20) + 5 ≤ W := by
    have := size_D_le (r + 20)
    omega
  have hE : 0 < 2 ^ (r + 20) * 2 ^ (r + 20) := by positivity
  have hEs : (2 ^ (r + 20) * 2 ^ (r + 20)).size ≤ 2 * r + 42 := by
    have := Exec.size_mul_le (2 ^ (r + 20)) (2 ^ (r + 20))
    rw [Exec.size_two_pow] at this
    omega
  have P1 := (cosPi106C_cost_le (r + 20)).trans
    (Nat.mul_le_mul_left (r + 20 + 1) (Nat.mul_le_mul_left 162 (Gen.cB_mono hw1)))
  have hrs : r.size ≤ r := size_le_self'' r
  have hadd : Exec.cN r 20 ≤ Gen.cB W := by
    have h20 : (20 : ℕ).size ≤ 5 := Nat.size_le.2 (by norm_num)
    exact cN_le_cB' (by omega) (by omega)
  have hpow : (pow2C r).cost ≤ 2 * r * Gen.cB W := pow2C_cost_le_of r (by omega)
  obtain ⟨hcr, hc0, hc1⟩ := cosPi106_rep (r + 20)
  obtain ⟨ha0, ha1⟩ := attQ_unit hd' r
  have hc0' : (0 : ℚ) ≤ cosPi106 (r + 20) := le_trans (by norm_num) hc0
  have Q2 := sinStep_le (W := W) (b := r + 20) (by positivity) hcr hc0' hc1 hwS
  obtain ⟨Q3, Q4, Q5⟩ := attD_pieces r W hW hd' (s := 1 - cosPi106 (r + 20) ^ 2)
    (sub_nonneg.2 (pow_le_one₀ hc0' hc1)) (sub_le_self _ (sq_nonneg _))
  obtain ⟨Q6, Q7, Q8, Q9, Q10⟩ := attA_pieces r W hE hEs hW (attQ_rep r d) ha0 ha1
  have hQ3_comb : Exec.cN r 20 + Exec.cSqrt (r + 20) (d : ℚ) + (pow2C r).cost ≤ W * Gen.cB W := by
    have hcoeff : 1 + (2 * r + 51) + 2 * r ≤ W := by omega
    calc Exec.cN r 20 + Exec.cSqrt (r + 20) (d : ℚ) + (pow2C r).cost
        ≤ Gen.cB W + (2 * r + 51) * Gen.cB W + 2 * r * Gen.cB W := by omega
      _ = (1 + (2 * r + 51) + 2 * r) * Gen.cB W := by ring
      _ ≤ W * Gen.cB W := Nat.mul_le_mul_right _ hcoeff
  have hsin : sinPi106 (r + 20) = Exec.qsqrt (r + 20) (1 - cosPi106 (r + 20) ^ 2) := rfl
  rw [attEC_cost, attQWithB_cost, sinPi106C_cost, hsin]
  exact att_sum_le P1 Q2 Q4 Q5 Q6 Q7 Q8 Q9 Q10 hQ3_comb

/-- **The attenuation coefficients cost `O(r^3)`**: at most `486 r + 14118` charged operations at
width `108 r + 3568`. -/
theorem attEC_cost_le {d : ℕ} (hd' : d < 256) (r : ℕ) :
    (attEC r d).cost ≤ (486 * r + 14118) * Gen.cB (108 * r + 3568) := by
  have h := attEC_cost_core hd' r (108 * r + 3568) le_rfl
  have e : (r + 20 + 1) * (162 * Gen.cB (108 * r + 3568)) +
      3 * ((108 * r + 3568) * Gen.cB (108 * r + 3568)) + 12 * Gen.cB (108 * r + 3568) =
      (486 * r + 14118) * Gen.cB (108 * r + 3568) := by ring
  rw [e] at h
  exact h

/-- Tighter polynomial bound on `(attEC r d).cost` leaving headroom for loop overhead. -/
theorem attEC_cost_poly_tight {d : ℕ} (hd' : d < 256) (r : ℕ) :
    (attEC r d).cost ≤ 2876501218968 * (r + 1) ^ 3 := by
  have h1 : 486 * r + 14118 ≤ 14118 * (r + 1) := by omega
  have h2 : Gen.cB (108 * r + 3568) ≤ 203747076 * (r + 1) ^ 2 := by
    unfold Gen.cB
    have a1 : 2 * (108 * r + 3568) + 1 ≤ 7137 * (r + 1) := by linarith
    calc 4 * (2 * (108 * r + 3568) + 1) ^ 2 ≤ 4 * (7137 * (r + 1)) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a1 2)
      _ = 203747076 * (r + 1) ^ 2 := by ring
  calc (attEC r d).cost ≤ (486 * r + 14118) * Gen.cB (108 * r + 3568) := attEC_cost_le hd' r
    _ ≤ (14118 * (r + 1)) * (203747076 * (r + 1) ^ 2) := Nat.mul_le_mul h1 h2
    _ = 2876501218968 * (r + 1) ^ 3 := by ring

theorem attEC_cost_poly {d : ℕ} (hd' : d < 256) (r : ℕ) :
    (attEC r d).cost ≤ 2 ^ 42 * (r + 1) ^ 3 :=
  (attEC_cost_poly_tight hd' r).trans (Nat.mul_le_mul_right _ (by norm_num))

/-! ### The Givens coefficients, counted -/

theorem gv_pieces {m s : ℕ} (hm : 1 ≤ m) (hms : m.size ≤ s) (r W : ℕ)
    (hW : 3 * r + 2 * s + 18 ≤ W) :
    Exec.cQ 1 (m : ℚ) ≤ Gen.cB W ∧
    Exec.cSqrt (r + 4) (1 / (m : ℚ)) ≤ (2 * r + s + 11) * Gen.cB W ∧
    (rndWithScaleC (2 ^ r) (Exec.qsqrt (r + 4) (1 / (m : ℚ)))).cost ≤ 3 * Gen.cB W ∧
    Exec.cQ (m : ℚ) 1 ≤ Gen.cB W ∧
    Exec.cQ ((m : ℚ) - 1) (m : ℚ) ≤ Gen.cB W ∧
    Exec.cSqrt (r + 4) (((m : ℚ) - 1) / (m : ℚ)) ≤ (2 * r + 2 * s + 10) * Gen.cB W ∧
    (rndWithScaleC (2 ^ r) (Exec.qsqrt (r + 4) (((m : ℚ) - 1) / (m : ℚ)))).cost ≤ 3 * Gen.cB W := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have sm : Exec.szQ (m : ℚ) ≤ s + 1 := by rw [szQ_natCast']; omega
  have s1 : Exec.szQ (1 : ℚ) = 2 := szQ_one'
  have hsub : (m : ℚ) - 1 = ((m - 1 : ℕ) : ℚ) := (Nat.cast_pred hm).symm
  have hms1 : (m - 1).size ≤ s := (Nat.size_le_size (Nat.sub_le m 1)).trans hms
  have smm : Exec.szQ ((m : ℚ) - 1) ≤ s + 1 := by rw [hsub, szQ_natCast']; omega
  have sA : Exec.szQ (1 / (m : ℚ)) ≤ s + 1 := by
    have h := szQ_div_nat 1 m hm
    rw [Nat.cast_one, Nat.size_one] at h
    omega
  have sB : Exec.szQ (((m : ℚ) - 1) / (m : ℚ)) ≤ 2 * s := by
    have h := szQ_div_nat (m - 1) m hm
    rw [← hsub] at h
    omega
  have xA0 : (0 : ℚ) ≤ 1 / (m : ℚ) := by positivity
  have xA1 : 1 / (m : ℚ) ≤ 1 := (div_le_one hm0).2 hm1
  have xB0 : (0 : ℚ) ≤ ((m : ℚ) - 1) / (m : ℚ) := div_nonneg (by linarith) hm0.le
  have xB1 : ((m : ℚ) - 1) / (m : ℚ) ≤ 1 := (div_le_one hm0).2 (by linarith)
  have qA := szQ_qsqrt_le (r + 4) xA0 xA1
  have qB := szQ_qsqrt_le (r + 4) xB0 xB1
  refine ⟨cQ_le_cB (by omega) (by omega),
    (cSqrt_le_W (W := 2 * r + s + 11) (by omega)).trans
      (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega))),
    (rndWithScaleC_cost_le r _).trans (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega))),
    cQ_le_cB (by omega) (by omega), cQ_le_cB (by omega) (by omega),
    (cSqrt_le_W (W := 2 * r + 2 * s + 10) (by omega)).trans
      (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega))),
    (rndWithScaleC_cost_le r _).trans (Nat.mul_le_mul_left _ (Gen.cB_mono (by omega)))⟩

/-- Counted body of `gvEC` for precomputed `b = r + 4` and `m = d - k`. -/
def gvECBody (r b m : ℕ) : Exec.Cnt (ℤ × ℤ) := do
  let sc ← pow2C r
  let mq : ℚ := (m : ℚ)
  let invM ← divQC 1 mq
  let sA ← qsqrtC b invM
  let aE ← rndWithScaleC sc sA
  let mSub1 ← subQC mq 1
  let ratio ← divQC mSub1 mq
  let sB ← qsqrtC b ratio
  let bE ← rndWithScaleC sc sB
  pure (aE, bE)

theorem gvECBody_val (r b m : ℕ) :
    (gvECBody r b m).val =
      (rnd r (Exec.qsqrt b (1 / (m : ℚ))), rnd r (Exec.qsqrt b (((m : ℚ) - 1) / (m : ℚ)))) := by
  simp only [gvECBody, Gen.val_bind, Gen.val_pure, pow2C_val, divQC_val, qsqrtC_val,
    rndWithScaleC_val_pow, subQC_val]

theorem gvECBody_cost (r b m : ℕ) :
    (gvECBody r b m).cost =
      (pow2C r).cost + (Exec.cQ 1 (m : ℚ) + (Exec.cSqrt b (1 / (m : ℚ)) +
        ((rndWithScaleC (2 ^ r) (Exec.qsqrt b (1 / (m : ℚ)))).cost +
          (Exec.cQ (m : ℚ) 1 + (Exec.cQ ((m : ℚ) - 1) (m : ℚ) +
            (Exec.cSqrt b (((m : ℚ) - 1) / (m : ℚ)) +
              ((rndWithScaleC (2 ^ r) (Exec.qsqrt b (((m : ℚ) - 1) / (m : ℚ)))).cost + 0))))))) := by
  simp only [gvECBody, Gen.cost_bind, Gen.cost_pure, pow2C_val, divQC_val, divQC_cost,
    qsqrtC_val, qsqrtC_cost, subQC_val, subQC_cost]

/-- **The counted Givens coefficients** `(gvAE r d k, gvBE r d k)`: computes `b = r + 4`,
`m = d - k`, and `sc = 2^r` once each, then both square roots and roundings with `sc`. -/
def gvEC (r d k : ℕ) : Exec.Cnt (ℤ × ℤ) := do
  let b ← Gen.addN r 4
  let m ← Gen.subN d k
  gvECBody r b m

theorem gvEC_val (r d k : ℕ) : (gvEC r d k).val = (gvAE r d k, gvBE r d k) := by
  simp only [gvEC, gvAE, gvBE, Gen.val_bind, Gen.addN_val, Gen.subN_val, gvECBody_val]

theorem gvEC_cost_le_tight {d k : ℕ} (hk : k < d) (r : ℕ) :
    (gvEC r d k).cost ≤
      (6 * r + 3 * d.size + 32) * Gen.cB (3 * r + 2 * d.size + 18) := by
  set W := 3 * r + 2 * d.size + 18 with hW
  have hm : 1 ≤ d - k := by omega
  have hms : (d - k).size ≤ d.size := Nat.size_le_size (Nat.sub_le d k)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := gv_pieces hm hms r W le_rfl
  have hks : k.size ≤ d.size := Nat.size_le_size hk.le
  have hrs : r.size ≤ r := size_le_self'' r
  have cadd : Exec.cN r 4 ≤ Gen.cB W := by
    have h4 : (4 : ℕ).size ≤ 3 := Nat.size_le.2 (by norm_num)
    exact cN_le_cB' (by omega) (by omega)
  have c0 : Exec.cN d k ≤ Gen.cB W := cN_le_cB' (by omega) (by omega)
  have hpow : (pow2C r).cost ≤ 2 * r * Gen.cB W := pow2C_cost_le_of r (by omega)
  have hcost : (gvEC r d k).cost =
      Exec.cN r 4 + (Exec.cN d k + (gvECBody r (r + 4) (d - k)).cost) := by
    simp only [gvEC, Gen.cost_bind, Gen.addN_val, Gen.addN_cost, Gen.subN_val, Gen.subN_cost]
  rw [hcost, gvECBody_cost]
  have e : (6 * r + 3 * d.size + 32) * Gen.cB W =
      2 * r * Gen.cB W + (2 * r + d.size + 11) * Gen.cB W +
        (2 * r + 2 * d.size + 10) * Gen.cB W + 11 * Gen.cB W := by ring
  omega

/-- **The Givens coefficients cost `O((r + log d)^3)`**: at most `2W + 11` charged operations at
width `W = 3r + 2 size d + 18`. -/
theorem gvEC_cost_le {d k : ℕ} (hk : k < d) (r : ℕ) :
    (gvEC r d k).cost ≤
      (2 * (3 * r + 2 * d.size + 18) + 11) * Gen.cB (3 * r + 2 * d.size + 18) :=
  (gvEC_cost_le_tight hk r).trans (Nat.mul_le_mul_right _ (by omega))

/-- Tighter polynomial bound on `(gvEC r d k).cost` leaving headroom for loop enumeration. -/
theorem gvEC_cost_poly_tight {d k : ℕ} (hk : k < d) (r : ℕ) :
    (gvEC r d k).cost ≤ 175232 * (r + d.size + 1) ^ 3 := by
  have h := gvEC_cost_le_tight hk r
  set N := r + d.size + 1 with hN
  have h1 : 6 * r + 3 * d.size + 32 ≤ 32 * N := by omega
  have h2 : Gen.cB (3 * r + 2 * d.size + 18) ≤ 5476 * N ^ 2 := by
    unfold Gen.cB
    have a1 : 2 * (3 * r + 2 * d.size + 18) + 1 ≤ 37 * N := by omega
    calc 4 * (2 * (3 * r + 2 * d.size + 18) + 1) ^ 2 ≤ 4 * (37 * N) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a1 2)
      _ = 5476 * N ^ 2 := by ring
  calc (gvEC r d k).cost ≤ _ := h
    _ ≤ (32 * N) * (5476 * N ^ 2) := Nat.mul_le_mul h1 h2
    _ = 175232 * N ^ 3 := by ring

theorem gvEC_cost_poly {d k : ℕ} (hk : k < d) (r : ℕ) :
    (gvEC r d k).cost ≤ 2 ^ 18 * (r + d.size + 1) ^ 3 :=
  (gvEC_cost_poly_tight hk r).trans (Nat.mul_le_mul_right _ (by norm_num))

/-! ### The phase-reference coefficients as charged operations at one width -/

/-- `abEC r E j` costs at most `112 E (11 r + 88) + 9` charged operations at width `6r + E + 47`. -/
theorem abEC_cost_le' (r E : ℕ) (j : Fin E) :
    (abEC r E j).cost ≤ (112 * E * (11 * r + 88) + 9) * Gen.cB (6 * r + E + 47) := by
  have h := abEC_cost_le r E j
  have hE1 : 1 ≤ E := Fin.pos j
  have h1 : 96 * (11 * (r + 6) + 22) ^ 3 ≤ 96 * (11 * r + 88) * Gen.cB (6 * r + E + 47) := by
    unfold Gen.cB
    have a : 11 * (r + 6) + 22 = 11 * r + 88 := by ring
    rw [a]
    have b : (11 * r + 88) ^ 2 ≤ 4 * (2 * (6 * r + E + 47) + 1) ^ 2 := by
      have : 11 * r + 88 ≤ 2 * (6 * r + E + 47) + 1 := by omega
      calc (11 * r + 88) ^ 2 ≤ (2 * (6 * r + E + 47) + 1) ^ 2 := Nat.pow_le_pow_left this 2
        _ ≤ 4 * (2 * (6 * r + E + 47) + 1) ^ 2 := Nat.le_mul_of_pos_left _ (by norm_num)
    calc 96 * (11 * r + 88) ^ 3 = 96 * (11 * r + 88) * (11 * r + 88) ^ 2 := by ring
      _ ≤ 96 * (11 * r + 88) * (4 * (2 * (6 * r + E + 47) + 1) ^ 2) := Nat.mul_le_mul_left _ b
  have h2 : Gen.cB (3 * r + E + 22) ≤ Gen.cB (6 * r + E + 47) := Gen.cB_mono (by omega)
  have h3 : E * (96 * (11 * (r + 6) + 22) ^ 3) ≤
      E * (96 * (11 * r + 88) * Gen.cB (6 * r + E + 47)) :=
    Nat.mul_le_mul_left _ h1
  have h4 : (E + 2 * r + 10) * Gen.cB (3 * r + E + 22) ≤
      (E + 2 * r + 10) * Gen.cB (6 * r + E + 47) :=
    Nat.mul_le_mul_left _ h2
  have hcoeff : 96 * E * (11 * r + 88) + (E + 2 * r + 10) ≤ 112 * E * (11 * r + 88) + 9 := by
    nlinarith only [hE1]
  calc (abEC r E j).cost
      ≤ E * (96 * (11 * r + 88) * Gen.cB (6 * r + E + 47)) +
          (E + 2 * r + 10) * Gen.cB (6 * r + E + 47) := by omega
    _ = (96 * E * (11 * r + 88) + (E + 2 * r + 10)) * Gen.cB (6 * r + E + 47) := by ring
    _ ≤ (112 * E * (11 * r + 88) + 9) * Gen.cB (6 * r + E + 47) :=
      Nat.mul_le_mul_right _ hcoeff

/-! ### The form of the design: charged operations at the interface's `arith`

Each bound above is a number of operations times the package's charge `Gen.cB W` of one operation at
width `W`; a cost interface charges at least that (`CostIface.cB_le`). -/

theorem abEC_cost_cm (cm : GenQ.CostIface) (r E : ℕ) (j : Fin E) :
    (abEC r E j).cost ≤ (112 * E * (11 * r + 88) + 9) * cm.arith (6 * r + E + 47) :=
  (abEC_cost_le' r E j).trans (Nat.mul_le_mul_left _ (cm.cB_le _))

theorem attEC_cost_cm (cm : GenQ.CostIface) {d : ℕ} (hd' : d < 256) (r : ℕ) :
    (attEC r d).cost ≤ (486 * r + 14118) * cm.arith (108 * r + 3568) :=
  (attEC_cost_le hd' r).trans (Nat.mul_le_mul_left _ (cm.cB_le _))

theorem gvEC_cost_cm (cm : GenQ.CostIface) {d k : ℕ} (hk : k < d) (r : ℕ) :
    (gvEC r d k).cost ≤
      (2 * (3 * r + 2 * d.size + 18) + 11) * cm.arith (3 * r + 2 * d.size + 18) :=
  (gvEC_cost_le hk r).trans (Nat.mul_le_mul_left _ (cm.cB_le _))

end GenA2

end RS

end Refined

end LinearQuerySynthesis
