/-
Proposition G.1: the counted fixed-point QR step and its pieces

Implements the counted fixed-point Householder QR step (`qrStepC`) in `Exec.Cnt` (charging `cAdd`,
`cMul`, `cRnd`, `cQ`, `cN`, and `cIdx` by operand bit length, with counted power-of-two doubling
`pow2HC`, single-pass bit-length/power `sizePowC`, carried-power integer square root `isqrtHC`, and
materialized arrays for the pivot vector, column coefficients, and updated matrix entries so array
reads do not recompute arithmetic).

* `sqrtGC`: counted `⌊2^t √|q|⌋ / 2^t` (using `q.num.natAbs`, agreeing with `⌊2^t √q⌋ / 2^t` on the nonnegative QR input domain `0 ≤ q`) via `pow2HC`, `sizePowC`, and `isqrtHC`, bounded by `sqB W`.
* `qrStepC`, `qrStepC_val`, `qrStepC_cost_le_decomp`: materialized elimination step computing `qrStep`.
* Piece bounds (`hhNuC_cost_le`, `hhPhaseC_cost_le`, `sqrtGC_cost_le`).
-/
import LinearQuerySynthesis.Consistency.HouseQRLocal
import LinearQuerySynthesis.Refined.CoefGen
import LinearQuerySynthesis.Exec.GlueBound

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

/-! ### Bit lengths -/

section Sizes

theorem szQ_mul_le_hh (x y : ℚ) : szQ (x * y) ≤ szQ x + szQ y := by
  have e : x * y = Rat.divInt (x.num * y.num) (x.den * y.den) := by
    rw [Rat.divInt_eq_div]
    push_cast
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y]
    have : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_pos.ne'
    have : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    field_simp
  rw [e]
  refine (szQ_divInt_le _ _ (by positivity)).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have := size_mul_le x.num.natAbs y.num.natAbs
  have := size_mul_le x.den y.den
  unfold szQ
  omega

theorem szQ_neg_hh (y : ℚ) : szQ (-y) = szQ y := by
  unfold szQ
  rw [Rat.neg_num, Rat.neg_den, Int.natAbs_neg]

theorem szQ_sub_le_hh (x y : ℚ) : szQ (x - y) ≤ 2 * (szQ x + szQ y) + 1 := by
  rw [sub_eq_add_neg]
  have h := szQ_add_le x (-y)
  rw [szQ_neg_hh] at h
  exact h

theorem szC_mul_le_hh (a b : QC) : szC (a * b) ≤ 4 * (szC a + szC b) + 2 := by
  unfold szC
  rw [QC.mul_re, QC.mul_im]
  have h1 := szQ_sub_le_hh (a.re * b.re) (a.im * b.im)
  have h2 := szQ_add_le (a.re * b.im) (a.im * b.re)
  have h3 := szQ_mul_le_hh a.re b.re
  have h4 := szQ_mul_le_hh a.im b.im
  have h5 := szQ_mul_le_hh a.re b.im
  have h6 := szQ_mul_le_hh a.im b.re
  omega

theorem szQ_natCast_hh (m : ℕ) : szQ (m : ℚ) = m.size + 1 := by
  unfold szQ
  simp [Rat.num_natCast, Rat.den_natCast]

theorem szQ_two_pow_hh (t : ℕ) : szQ ((2 : ℚ) ^ t) = t + 2 := by
  have e : ((2 : ℚ) ^ t) = ((2 ^ t : ℕ) : ℚ) := by push_cast; rfl
  rw [e, szQ_natCast_hh, size_two_pow]

theorem szQ_sgnQ_le (x : ℚ) : szQ (sgnQ x) ≤ 2 := by
  unfold sgnQ
  split_ifs
  · rw [szQ_neg_hh, szQ_one]
  · rw [szQ_one]

theorem szC_ofQ_hh (q : ℚ) : szC (QC.ofQ q) = szQ q + 1 := by
  show szQ q + szQ 0 = szQ q + 1
  rw [szQ_zero]

theorem sqrtRatio_le_hh (r p q : ℕ) : Refined.Coeffs.sqrtRatio r p q ≤ 2 ^ (2 * r) * p := by
  unfold Refined.Coeffs.sqrtRatio
  exact (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)

theorem size_sqrtRatio_le_hh (r p q : ℕ) :
    (Refined.Coeffs.sqrtRatio r p q).size ≤ 2 * r + 1 + p.size := by
  have h1 := Nat.size_le_size (sqrtRatio_le_hh r p q)
  have h2 := size_mul_le (2 ^ (2 * r)) p
  rw [size_two_pow] at h2
  omega

theorem szQ_sqrtG_le (t : ℕ) (q : ℚ) : szQ (sqrtG t q) ≤ 3 * t + 4 + szQ q := by
  unfold sqrtG
  have h1 := szQ_div_le ((Refined.Coeffs.sqrtRatio t q.num.natAbs q.den : ℕ) : ℚ) (2 ^ t)
  rw [szQ_natCast_hh, szQ_two_pow_hh] at h1
  have h2 := size_sqrtRatio_le_hh t q.num.natAbs q.den
  have h3 : q.num.natAbs.size ≤ szQ q := by unfold szQ; omega
  omega

theorem size_le_self_hh (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

end Sizes

/-! ### The counted pieces -/

section Counted

variable {N : ℕ}

/-- The counted squared modulus `re·re + im·im`: two products and a sum. -/
def normSqC (a : QC) : Cnt ℚ :=
  ⟨a.re * a.re + a.im * a.im, cQ a.re a.re + cQ a.im a.im + cQ (a.re * a.re) (a.im * a.im)⟩

theorem normSqC_val (a : QC) : (normSqC a).val = QC.normSq a := rfl

/-- The counted rounding of a rational to `t` fractional bits. -/
def rndQC (t : ℕ) (q : ℚ) : Cnt ℚ := ⟨rndQ t q, cRnd t (QC.ofQ q)⟩

/-- The counted sum of a list of rationals, from the left (`sumC` on their embeddings), binding
the reduction once so value and cost share the computation. -/
def sumQC (l : List ℚ) : Cnt ℚ :=
  let s := sumC (l.map QC.ofQ) 0
  ⟨s.val.re, s.cost⟩

theorem sum_map_ofQ_re (l : List ℚ) : ((l.map QC.ofQ).sum).re = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, List.sum_cons, QC.add_re, ih]
    rfl

theorem sumQC_val (l : List ℚ) : (sumQC l).val = l.sum := by
  simp only [sumQC, sumC_val, zero_add, sum_map_ofQ_re]

/-- Counted exponentiation `2 ^ k` by repeated doubling, charging the loop-counter decrement and
the doubling step. -/
def pow2HC : ℕ → Cnt ℕ
  | 0 => ⟨1, 0⟩
  | k + 1 =>
      let r := pow2HC k
      ⟨2 * r.val, cN (k + 1) 1 + cN 2 r.val + r.cost⟩

theorem pow2HC_val : ∀ k : ℕ, (pow2HC k).val = 2 ^ k
  | 0 => rfl
  | k + 1 => by simp only [pow2HC, pow2HC_val k, pow_succ']

theorem pow2HC_cost_le : ∀ (k W : ℕ), 2 ≤ W → k + 1 ≤ W → (pow2HC k).cost ≤ 2 * k * uN W
  | 0, _, _, _ => by simp [pow2HC]
  | k + 1, W, hW, hk => by
      simp only [pow2HC, pow2HC_val]
      have h1 : (k + 1).size ≤ W := le_trans (size_le_self_hh (k + 1)) (by omega)
      have h2 : (2 : ℕ).size = 2 := by decide
      have h3 : (1 : ℕ).size = 1 := by simp
      have c1 : cN (k + 1) 1 ≤ uN W := cN_le_uN h1 (by omega)
      have c2 : cN 2 (2 ^ k) ≤ uN W := cN_le_uN (by omega) (by rw [size_two_pow]; omega)
      have ih := pow2HC_cost_le k W hW (by omega)
      have hr : 2 * (k + 1) * uN W = 2 * uN W + 2 * k * uN W := by ring
      omega

/-- Counted loop computing `(v.size, 2 ^ v.size)` by doubling `pw = 2 ^ k` until `v < pw`,
charging `cN` for fuel decrement, comparison `v < pw`, increment `k + 1`, and doubling `2 * pw`. -/
def sizePowLoopC (v : ℕ) : ℕ → ℕ → ℕ → Cnt (ℕ × ℕ)
  | 0, k, pw => ⟨(k, pw), 0⟩
  | fuel + 1, k, pw =>
      if v < pw then ⟨(k, pw), cN (fuel + 1) 1 + cN v pw⟩
      else
        let rest := sizePowLoopC v fuel (k + 1) (2 * pw)
        ⟨rest.val, cN (fuel + 1) 1 + cN v pw + cN k 1 + cN 2 pw + rest.cost⟩

/-- Counted bit-length and upper power `(v.size, 2 ^ v.size)` computed together in one loop
(with `sizePowLoopC 0 0 0 1 = ⟨(0, 1), 0⟩` directly handling `v = 0`). -/
def sizePowC (v : ℕ) : Cnt (ℕ × ℕ) :=
  sizePowLoopC v v 0 1

theorem sizePowLoopC_val (v : ℕ) :
    ∀ (fuel k : ℕ), k ≤ v.size → v.size - k ≤ fuel →
      (sizePowLoopC v fuel k (2 ^ k)).val = (v.size, 2 ^ v.size)
  | 0, k, hk, hrem => by
      have hk_eq : k = v.size := by omega
      subst hk_eq; rfl
  | fuel + 1, k, hk, hrem => by
      unfold sizePowLoopC
      split_ifs with hlt
      · have hle : v.size ≤ k := Nat.size_le.2 hlt
        have hk_eq : k = v.size := by omega
        subst hk_eq; rfl
      · have hlt' : k < v.size := by
          by_contra hge
          have h1 : v < 2 ^ v.size := Nat.lt_size_self v
          have h2 : 2 ^ v.size ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact hlt (lt_of_lt_of_le h1 h2)
        have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        rw [hp]
        exact sizePowLoopC_val v fuel (k + 1) (by omega) (by omega)

theorem sizePowC_val (v : ℕ) : (sizePowC v).val = (v.size, 2 ^ v.size) := by
  unfold sizePowC
  have hle : v.size ≤ v := size_le_self_hh v
  simpa using sizePowLoopC_val v v 0 (Nat.zero_le _) (by omega)

theorem sizePowLoopC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    ∀ (fuel k : ℕ), fuel ≤ v → k ≤ v.size →
      (sizePowLoopC v fuel k (2 ^ k)).cost ≤ (4 * (v.size - k) + 2) * uN (W + 1)
  | 0, _, _, _ => by simp [sizePowLoopC]
  | fuel + 1, k, hf, hk => by
      have hv_lt : v < 2 ^ W := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by norm_num) hv)
      have hf1 : (fuel + 1).size ≤ W + 1 :=
        Nat.size_le.2 (lt_of_le_of_lt (by omega : fuel + 1 ≤ 2 ^ W) (Nat.pow_lt_pow_right (by norm_num) (by omega)))
      have h1 : (1 : ℕ).size = 1 := by simp
      have h2 : (2 : ℕ).size = 2 := by decide
      have hpw : (2 ^ k).size ≤ W + 1 := by rw [size_two_pow]; omega
      have hk_sz : k.size ≤ W + 1 := le_trans (size_le_self_hh k) (by omega)
      have c1 : cN (fuel + 1) 1 ≤ uN (W + 1) := cN_le_uN hf1 (by omega)
      have c2 : cN v (2 ^ k) ≤ uN (W + 1) := cN_le_uN (by omega) hpw
      unfold sizePowLoopC
      split_ifs with hlt
      · dsimp only
        have hr : 2 * uN (W + 1) ≤ (4 * (v.size - k) + 2) * uN (W + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hlt' : k < v.size := by
          by_contra hge
          have h3 : v < 2 ^ v.size := Nat.lt_size_self v
          have h4 : 2 ^ v.size ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          exact hlt (lt_of_lt_of_le h3 h4)
        have c3 : cN k 1 ≤ uN (W + 1) := cN_le_uN hk_sz (by omega)
        have c4 : cN 2 (2 ^ k) ≤ uN (W + 1) := cN_le_uN (by omega) hpw
        have hp : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
        rw [hp]
        have ih := sizePowLoopC_cost_le v W hW hv fuel (k + 1) (by omega) (by omega)
        have hdiff : v.size - k = (v.size - (k + 1)) + 1 := by omega
        rw [hdiff]
        have hr : (4 * (v.size - (k + 1) + 1) + 2) * uN (W + 1) =
            4 * uN (W + 1) + (4 * (v.size - (k + 1)) + 2) * uN (W + 1) := by ring
        dsimp only; omega

theorem sizePowC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    (sizePowC v).cost ≤ (4 * W + 2) * uN (W + 1) := by
  unfold sizePowC
  have h := sizePowLoopC_cost_le v W hW hv v 0 le_rfl (Nat.zero_le _)
  have hle : (4 * (v.size - 0) + 2) * uN (W + 1) ≤ (4 * W + 2) * uN (W + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  exact h.trans hle

/-- Counted integer square root loop carrying `pw = 2 ^ j` (halved by `pw / 2` per step) and
charging `cN` for the loop counter, halving, candidate sum, square, and comparison. -/
def isqrtAuxHC (v : ℕ) : ℕ → ℕ → ℕ → Cnt ℕ
  | 0, r, _ => ⟨r, 0⟩
  | j + 1, r, pw =>
      let half := pw / 2
      let cand := r + half
      let sq := cand * cand
      let stepCost := cN (j + 1) 1 + cN pw 2 + cN r half + cN cand cand + cN sq v
      if sq ≤ v then
        let rest := isqrtAuxHC v j cand half
        ⟨rest.val, stepCost + rest.cost⟩
      else
        let rest := isqrtAuxHC v j r half
        ⟨rest.val, stepCost + rest.cost⟩

/-- Counted integer square root using `sizePowC` and carried-power `isqrtAuxHC`. -/
def isqrtHC (v : ℕ) : Cnt ℕ :=
  let sp := sizePowC v
  let r := isqrtAuxHC v sp.val.1 0 sp.val.2
  ⟨r.val, sp.cost + r.cost⟩

theorem isqrtAuxHC_val (v : ℕ) : ∀ (j r : ℕ), (isqrtAuxHC v j r (2 ^ j)).val = isqrtAux v j r
  | 0, _ => rfl
  | j + 1, r => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      unfold isqrtAuxHC isqrtAux
      rw [hdiv]
      dsimp only
      split_ifs
      · exact isqrtAuxHC_val v j (r + 2 ^ j)
      · exact isqrtAuxHC_val v j r

theorem isqrtHC_val (v : ℕ) : (isqrtHC v).val = Nat.sqrt v := by
  unfold isqrtHC
  dsimp only
  rw [sizePowC_val, isqrtAuxHC_val]
  refine isqrtAux_eq v _ 0 (by simp) ?_
  have h1 := Nat.lt_size_self v
  have h2 := Nat.one_le_two_pow (n := Nat.size v)
  rw [zero_add]
  nlinarith

theorem isqrtAuxHC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    ∀ (j r : ℕ), j ≤ W → r * r ≤ v → 2 ^ j ≤ 2 * v + 1 →
      (isqrtAuxHC v j r (2 ^ j)).cost ≤ j * (4 * uN (W + 1) + uN (2 * W + 3))
  | 0, _, _, _, _ => by simp [isqrtAuxHC]
  | j + 1, r, hjW, hr, hj => by
      have hdiv : 2 ^ (j + 1) / 2 = 2 ^ j := by rw [pow_succ]; omega
      have hj' : 2 ^ j ≤ v := by rw [pow_succ] at hj; omega
      have hrv : r ≤ v := le_trans (Nat.le_mul_self r) hr
      have hv_lt : v < 2 ^ W := (Nat.lt_size_self v).trans_le (Nat.pow_le_pow_right (by norm_num) hv)
      have hcand_lt : r + 2 ^ j < 2 ^ (W + 1) := by rw [pow_succ']; omega
      have hsq_lt : (r + 2 ^ j) * (r + 2 ^ j) < 2 ^ (2 * W + 3) := by
        have h1 : (r + 2 ^ j) * (r + 2 ^ j) < 2 ^ (W + 1) * 2 ^ (W + 1) :=
          Nat.mul_lt_mul'' hcand_lt hcand_lt
        have h2 : 2 ^ (W + 1) * 2 ^ (W + 1) = 2 ^ (2 * W + 2) := by rw [← pow_add]; congr 1; ring
        have h3 : 2 ^ (2 * W + 2) ≤ 2 ^ (2 * W + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact lt_of_lt_of_le (h1.trans_eq h2) h3
      have h1 : (1 : ℕ).size = 1 := by simp
      have h2 : (2 : ℕ).size = 2 := by decide
      have c1 : cN (j + 1) 1 ≤ uN (W + 1) :=
        cN_le_uN (le_trans (size_le_self_hh (j + 1)) (by omega)) (by omega)
      have c2 : cN (2 ^ (j + 1)) 2 ≤ uN (W + 1) :=
        cN_le_uN (by rw [size_two_pow]; omega) (by omega)
      have c3 : cN r (2 ^ j) ≤ uN (W + 1) :=
        cN_le_uN (le_trans (Nat.size_le_size hrv) (by omega)) (by rw [size_two_pow]; omega)
      have c4 : cN (r + 2 ^ j) (r + 2 ^ j) ≤ uN (W + 1) :=
        cN_le_uN (Nat.size_le.2 hcand_lt) (Nat.size_le.2 hcand_lt)
      have c5 : cN ((r + 2 ^ j) * (r + 2 ^ j)) v ≤ uN (2 * W + 3) :=
        cN_le_uN (Nat.size_le.2 hsq_lt) (by omega)
      unfold isqrtAuxHC
      rw [hdiv]
      dsimp only
      split_ifs with hle
      · have ih := isqrtAuxHC_cost_le v W hW hv j (r + 2 ^ j) (by omega) hle (by omega)
        dsimp only
        rw [Nat.add_one_mul]
        omega
      · have ih := isqrtAuxHC_cost_le v W hW hv j r (by omega) hr (by omega)
        dsimp only
        rw [Nat.add_one_mul]
        omega

theorem three_mul_uN_le (W : ℕ) : 3 * uN (W + 1) ≤ uN (2 * W + 3) := by
  unfold uN
  have h1 : 3 * (4 * (2 * (W + 1) + 1) ^ 2) = 48 * W ^ 2 + 144 * W + 108 := by ring
  have h2 : 4 * (2 * (2 * W + 3) + 1) ^ 2 = 64 * W ^ 2 + 224 * W + 196 := by ring
  rw [h1, h2]; nlinarith

theorem isqrtHC_cost_le (v W : ℕ) (hW : 1 ≤ W) (hv : v.size ≤ W) :
    (isqrtHC v).cost ≤ (4 * W + 1) * uN (2 * W + 3) := by
  unfold isqrtHC
  dsimp only
  have hsp := sizePowC_cost_le v W hW hv
  rw [sizePowC_val]
  dsimp only
  have hpow : 2 ^ v.size ≤ 2 * v + 1 := by
    rcases Nat.eq_zero_or_pos v with rfl | hvpos
    · simp [Nat.size_zero]
    · have h1 : 2 ^ (v.size - 1) ≤ v := Nat.lt_size.1 (by have := Nat.size_pos.2 hvpos; omega)
      have h2 : 2 ^ v.size = 2 * 2 ^ (v.size - 1) := by
        rw [← pow_succ']; congr 1; have := Nat.size_pos.2 hvpos; omega
      omega
  have hr := (isqrtAuxHC_cost_le v W hW hv v.size 0 hv (by simp) hpow).trans
    (Nat.mul_le_mul_right _ hv)
  have h3 := three_mul_uN_le W
  have h8 : (8 * W + 2) * uN (W + 1) ≤ (3 * W + 1) * uN (2 * W + 3) := by
    have hle : 8 * W + 2 ≤ 3 * (3 * W + 1) := by omega
    calc (8 * W + 2) * uN (W + 1)
        ≤ (3 * (3 * W + 1)) * uN (W + 1) := Nat.mul_le_mul_right _ hle
      _ = (3 * W + 1) * (3 * uN (W + 1)) := by ring
      _ ≤ (3 * W + 1) * uN (2 * W + 3) := Nat.mul_le_mul_left _ h3
  have e1 : (4 * W + 2) * uN (W + 1) + W * (4 * uN (W + 1) + uN (2 * W + 3)) =
      (8 * W + 2) * uN (W + 1) + W * uN (2 * W + 3) := by ring
  have e2 : (3 * W + 1) * uN (2 * W + 3) + W * uN (2 * W + 3) = (4 * W + 1) * uN (2 * W + 3) := by ring
  omega

/-- The counted `⌊2^t √|q|⌋ / 2^t` (agreeing with `⌊2^t √q⌋ / 2^t` on the nonnegative inputs
`0 ≤ q` where the QR routine invokes it): computes `2^t` once via `pow2HC t`, squares it once to
`2^(2t)`, scales and divides `q.num.natAbs / q.den`, takes the counted integer square root via
`isqrtHC`, and divides by `2^t`. -/
def sqrtGC (t : ℕ) (q : ℚ) : Cnt ℚ :=
  let pwt := pow2HC t
  let pw2t := pwt.val * pwt.val
  let num := pw2t * q.num.natAbs
  let quo := num / q.den
  let sq := isqrtHC quo
  ⟨(sq.val : ℚ) / (pwt.val : ℚ),
    pwt.cost + cN pwt.val pwt.val + cN pw2t q.num.natAbs + cN num q.den +
      sq.cost + cQ (sq.val : ℚ) (pwt.val : ℚ)⟩

theorem sqrtGC_val (t : ℕ) (q : ℚ) : (sqrtGC t q).val = sqrtG t q := by
  have h2t : 2 ^ t * 2 ^ t = 2 ^ (2 * t) := by rw [← pow_add, two_mul]
  simp only [sqrtGC, sqrtG, Refined.Coeffs.sqrtRatio, isqrtHC_val, pow2HC_val, h2t]
  push_cast
  rfl

/-- Materialized length-`N` array with statically tracked size for O(1) indexed reads. -/
abbrev VecN (α : Type*) (N : ℕ) := { a : Array α // a.size = N }

/-- Materialize `f : Fin N → α` into an `Array α` of length `N`. -/
def VecN.ofFn {α : Type*} {N : ℕ} (f : Fin N → α) : VecN α N :=
  ⟨Array.ofFn f, Array.size_ofFn⟩

/-- Read entry `i` from a materialized `VecN α N`. -/
def VecN.get {α : Type*} {N : ℕ} (v : VecN α N) (i : Fin N) : α :=
  v.1[i.val]'(by rw [v.2]; exact i.2)

@[simp] theorem VecN.get_ofFn {α : Type*} {N : ℕ} (f : Fin N → α) (i : Fin N) :
    (VecN.ofFn f).get i = f i := by
  simp [VecN.ofFn, VecN.get]

private theorem finRange_succ_append_qr (k : ℕ) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_finRange] at h1
    by_cases hi : i < k
    · rw [List.getElem_append_left (by simp [hi])]; simp
    · have hik : i = k := by omega
      subst hik
      rw [List.getElem_append_right (by simp)]
      ext; simp

private theorem finRange_drop_cons_qr {N k : ℕ} (hk : k < N) :
    (List.finRange N).drop k = ⟨k, hk⟩ :: (List.finRange N).drop (k + 1) := by
  have hk' : k < (List.finRange N).length := by simp [hk]
  rw [List.drop_eq_getElem_cons hk']
  simp

/-- Single-pass tail-recursive counted list builder over `0, ..., N - 1`, charging `cN (k + 1) 1`
for every loop-counter decrement without constructing an intermediate `List.finRange`. -/
def listBuildLoopC {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    (k : ℕ) → k ≤ N → List α → ℕ → Cnt (List α)
  | 0, _, acc, c => ⟨acc, c⟩
  | k + 1, hk, acc, c =>
      let r := f ⟨k, hk⟩
      listBuildLoopC f k (Nat.le_of_lt hk) (r.val :: acc) (c + r.cost + cN (k + 1) 1)

/-- Single-pass counted list constructor over `0, ..., N - 1`. -/
def listBuildC {α : Type*} (N : ℕ) (f : Fin N → Cnt α) : Cnt (List α) :=
  listBuildLoopC f N le_rfl [] 0

theorem listBuildLoopC_val {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (k : ℕ) (hk : k ≤ N) (acc : List α) (c : ℕ),
      (listBuildLoopC f k hk acc c).val =
        ((List.finRange k).map fun i => (f ⟨i.val, lt_of_lt_of_le i.2 hk⟩).val) ++ acc
  | 0, _, _, _ => rfl
  | k + 1, hk, acc, c => by
      unfold listBuildLoopC
      rw [listBuildLoopC_val f k (Nat.le_of_lt hk), finRange_succ_append_qr k,
        List.map_append, List.map_map, List.map_singleton, List.append_assoc]
      rfl

theorem listBuildC_val {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (listBuildC N f).val = (List.finRange N).map fun i => (f i).val := by
  unfold listBuildC
  rw [listBuildLoopC_val, List.append_nil]

theorem listBuildLoopC_cost {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (k : ℕ) (hk : k ≤ N) (acc : List α) (c : ℕ),
      (listBuildLoopC f k hk acc c).cost =
        c + ∑ i : Fin k, ((f ⟨i.val, lt_of_lt_of_le i.2 hk⟩).cost + cN (i.val + 1) 1)
  | 0, _, _, c => by simp [listBuildLoopC]
  | k + 1, hk, acc, c => by
      unfold listBuildLoopC
      rw [listBuildLoopC_cost f k (Nat.le_of_lt hk), Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega

theorem listBuildC_cost {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (listBuildC N f).cost = ∑ i : Fin N, ((f i).cost + cN (i.val + 1) 1) := by
  unfold listBuildC
  rw [listBuildLoopC_cost, zero_add]

theorem listBuildC_cost_le {α : Type*} {N : ℕ} (hN : 1 ≤ N) (f : Fin N → Cnt α) :
    (listBuildC N f).cost ≤ (∑ i : Fin N, (f i).cost) + N * cN N N := by
  rw [listBuildC_cost, Finset.sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  calc ∑ i : Fin N, cN (i.val + 1) 1
      ≤ ∑ _i : Fin N, cN N N := Finset.sum_le_sum fun i _ => cN_mono i.2 hN
    _ = N * cN N N := by simp

/-- Single-pass counted array builder pushing `(f ⟨k, _⟩).val` for `k = 0, ..., N - 1` into a
materialized `VecN α N` while charging `cN (rem + 1) 1 + cN k 1` per index step without calling
`Array.ofFn` or `List.finRange`. -/
def vecBuildLoopC {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    (rem k : ℕ) → k + rem = N → (acc : Array α) → acc.size = k → ℕ → Cnt (VecN α N)
  | 0, _, hk, acc, hacc, c => ⟨⟨acc, by omega⟩, c⟩
  | rem + 1, k, hk, acc, hacc, c =>
      let r := f ⟨k, by omega⟩
      vecBuildLoopC f rem (k + 1) (by omega) (acc.push r.val) (by simp [hacc])
        (c + r.cost + cN (rem + 1) 1 + cN k 1)

/-- Single-pass counted `VecN` constructor over `0, ..., N - 1`. -/
def vecBuildC {α : Type*} (N : ℕ) (f : Fin N → Cnt α) : Cnt (VecN α N) :=
  vecBuildLoopC f N 0 (Nat.zero_add N) (Array.mkEmpty N) (by simp) 0

theorem vecBuildLoopC_get {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (rem k : ℕ) (hk : k + rem = N) (acc : Array α) (hacc : acc.size = k) (c : ℕ) (i : Fin N),
      (vecBuildLoopC f rem k hk acc hacc c).val.get i =
        if hi : i.val < k then acc[i.val]'(by omega) else (f i).val
  | 0, k, hk, acc, hacc, c, i => by
      have hi : i.val < k := by have := i.2; omega
      simp [vecBuildLoopC, VecN.get, hi]
  | rem + 1, k, hk, acc, hacc, c, i => by
      unfold vecBuildLoopC
      rw [vecBuildLoopC_get f rem (k + 1) (by omega) (acc.push (f ⟨k, by omega⟩).val) (by simp [hacc])]
      by_cases hi : i.val < k
      · have hi1 : i.val < k + 1 := by omega
        simp only [hi, hi1, ↓reduceDIte]
        exact Array.getElem_push_lt (by omega)
      · by_cases heq : i.val = k
        · have hi1 : i.val < k + 1 := by omega
          simp only [hi, hi1, ↓reduceDIte]
          rw [Array.getElem_push]
          have hlt_sz : ¬ i.val < acc.size := by omega
          simp only [hlt_sz, ↓reduceDIte]
          exact congrArg (fun idx => (f idx).val) (Fin.ext heq.symm)
        · have hi1 : ¬ i.val < k + 1 := by omega
          simp only [hi, hi1, ↓reduceDIte]

@[simp] theorem vecBuildC_get {α : Type*} (N : ℕ) (f : Fin N → Cnt α) (i : Fin N) :
    (vecBuildC N f).val.get i = (f i).val := by
  have h := vecBuildLoopC_get f N 0 (Nat.zero_add N) (Array.mkEmpty N) (by simp) 0 i
  simpa [vecBuildC] using h

theorem vecBuildLoopC_cost {α : Type*} {N : ℕ} (f : Fin N → Cnt α) :
    ∀ (rem k : ℕ) (hk : k + rem = N) (acc : Array α) (hacc : acc.size = k) (c : ℕ),
      (vecBuildLoopC f rem k hk acc hacc c).cost =
        c + ∑ i : Fin rem, ((f ⟨k + i.val, by have := i.2; omega⟩).cost +
          cN (rem - i.val) 1 + cN (k + i.val) 1)
  | 0, _, _, _, _, c => by simp [vecBuildLoopC]
  | rem + 1, k, hk, acc, hacc, c => by
      unfold vecBuildLoopC
      rw [vecBuildLoopC_cost f rem (k + 1) (by omega), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.sub_zero]
      have hsum :
          (∑ i : Fin rem, ((f ⟨k + 1 + i.val, by have := i.2; omega⟩).cost +
            cN (rem - i.val) 1 + cN (k + 1 + i.val) 1)) =
          (∑ i : Fin rem, ((f ⟨k + (i.val + 1), by have := i.2; omega⟩).cost +
            cN (rem + 1 - (i.val + 1)) 1 + cN (k + (i.val + 1)) 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have ha : k + 1 + i.val = k + (i.val + 1) := by omega
        have hb : rem - i.val = rem + 1 - (i.val + 1) := by omega
        simp only [ha, hb]
      rw [hsum]
      omega

theorem vecBuildC_cost {α : Type*} (N : ℕ) (f : Fin N → Cnt α) :
    (vecBuildC N f).cost = ∑ i : Fin N, ((f i).cost + cN (N - i.val) 1 + cN i.val 1) := by
  have h := vecBuildLoopC_cost f N 0 (Nat.zero_add N) (Array.mkEmpty N) (by simp) 0
  simpa [vecBuildC] using h

theorem vecBuildC_cost_le {α : Type*} {N : ℕ} (hN : 1 ≤ N) (f : Fin N → Cnt α) :
    (vecBuildC N f).cost ≤ (∑ i : Fin N, (f i).cost) + 2 * N * cN N N := by
  rw [vecBuildC_cost]
  have h1 : (∑ i : Fin N, ((f i).cost + cN (N - i.val) 1 + cN i.val 1)) =
      (∑ i : Fin N, (f i).cost) + ∑ i : Fin N, (cN (N - i.val) 1 + cN i.val 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by omega
  rw [h1]
  refine Nat.add_le_add_left ?_ _
  calc ∑ i : Fin N, (cN (N - i.val) 1 + cN i.val 1)
      ≤ ∑ _i : Fin N, (cN N N + cN N N) :=
        Finset.sum_le_sum fun i _ => Nat.add_le_add
          (cN_mono (Nat.sub_le N i.val) hN) (cN_mono (le_of_lt i.2) hN)
    _ = 2 * N * cN N N := by simp; ring

/-- Single-pass counted dot-product loop over `k, ..., N - 1`, explicitly charging
`cN (rem + 1) 1 + cN k 1` for loop control alongside each product and accumulation without
constructing an intermediate `List.finRange`. -/
def dotLoopC {N : ℕ} (u v : Fin N → QC) :
    (rem k : ℕ) → k + rem = N → QC → ℕ → Cnt QC
  | 0, _, _, acc, c => ⟨acc, c⟩
  | rem + 1, k, h, acc, c =>
      let i : Fin N := ⟨k, by omega⟩
      let prod := u i * v i
      dotLoopC u v rem (k + 1) (by omega) (acc + prod)
        (c + cN (rem + 1) 1 + cN k 1 + cMul (u i) (v i) + cAdd acc prod)

/-- Single-pass counted dot product `∑ i, u i * v i` with explicit loop-counter charges. -/
def dotLocalC {N : ℕ} (u v : Fin N → QC) : Cnt QC :=
  dotLoopC u v N 0 (Nat.zero_add N) 0 0

theorem dotLoopC_val {N : ℕ} (u v : Fin N → QC) :
    ∀ (rem k : ℕ) (hk : k + rem = N) (acc : QC) (c : ℕ),
      (dotLoopC u v rem k hk acc c).val =
        (sumC (((List.finRange N).drop k).map fun i => u i * v i) acc).val
  | 0, k, hk, acc, _ => by
      have hdrop : (List.finRange N).drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hdrop]; rfl
  | rem + 1, k, hk, acc, c => by
      have hlt : k < N := by omega
      rw [finRange_drop_cons_qr hlt, List.map_cons]
      unfold dotLoopC sumC
      dsimp only
      exact dotLoopC_val u v rem (k + 1) (by omega) (acc + u ⟨k, hlt⟩ * v ⟨k, hlt⟩) _

theorem dotLocalC_val {N : ℕ} (u v : Fin N → QC) :
    (dotLocalC u v).val = (dotC u v).val := by
  simpa [dotLocalC, dotC] using dotLoopC_val u v N 0 (Nat.zero_add N) 0 0

theorem dotLoopC_cost {N : ℕ} (u v : Fin N → QC) :
    ∀ (rem k : ℕ) (hk : k + rem = N) (acc : QC) (c : ℕ),
      (dotLoopC u v rem k hk acc c).cost =
        c + (((List.finRange N).drop k).map fun i => cMul (u i) (v i)).sum +
          (sumC (((List.finRange N).drop k).map fun i => u i * v i) acc).cost +
          ∑ i : Fin rem, (cN (rem - i.val) 1 + cN (k + i.val) 1)
  | 0, k, hk, acc, c => by
      have hdrop : (List.finRange N).drop k = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [hdrop]; simp [dotLoopC, sumC]
  | rem + 1, k, hk, acc, c => by
      have hlt : k < N := by omega
      rw [finRange_drop_cons_qr hlt, List.map_cons, List.map_cons, List.sum_cons]
      unfold dotLoopC sumC
      dsimp only
      rw [dotLoopC_cost u v rem (k + 1) (by omega), Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero, Nat.sub_zero]
      have hsum :
          (∑ i : Fin rem, (cN (rem - i.val) 1 + cN (k + 1 + i.val) 1)) =
          (∑ i : Fin rem, (cN (rem + 1 - (i.val + 1)) 1 + cN (k + (i.val + 1)) 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have ha : k + 1 + i.val = k + (i.val + 1) := by omega
        have hb : rem - i.val = rem + 1 - (i.val + 1) := by omega
        simp only [ha, hb]
      rw [hsum]
      omega

theorem dotLocalC_cost_le {N : ℕ} (hN : 1 ≤ N) (u v : Fin N → QC) :
    (dotLocalC u v).cost ≤ (dotC u v).cost + 2 * N * cN N N := by
  have h := dotLoopC_cost u v N 0 (Nat.zero_add N) 0 0
  simp only [List.drop_zero, zero_add] at h
  show (dotLoopC u v N 0 (Nat.zero_add N) 0 0).cost ≤ _
  rw [h]
  have hsum : (∑ i : Fin N, (cN (N - i.val) 1 + cN i.val 1)) ≤ 2 * N * cN N N := by
    calc ∑ i : Fin N, (cN (N - i.val) 1 + cN i.val 1)
        ≤ ∑ _i : Fin N, (cN N N + cN N N) :=
          Finset.sum_le_sum fun i _ => Nat.add_le_add
            (cN_mono (Nat.sub_le N i.val) hN) (cN_mono (le_of_lt i.2) hN)
      _ = 2 * N * cN N N := by simp; ring
  unfold dotC; dsimp only; omega

/-- **The counted norm `ν`** (Appendix G.1, norm calculation preceding Eq. (G.8)): builds the list of `N` rounded squared moduli in one counted
traversal (`listBuildC`), binds `sumQC` once, and takes the rounded square root `sqrtGC`. -/
def hhNuC (t : ℕ) (x : Fin N → QC) : Cnt ℚ :=
  let entries := listBuildC N fun i =>
    let nsq := normSqC (x i)
    let r := rndQC t nsq.val
    ⟨r.val, nsq.cost + r.cost⟩
  let sC := sumQC entries.val
  let sq := sqrtGC t sC.val
  ⟨sq.val, entries.cost + sC.cost + sq.cost⟩

theorem hhNuC_val (t : ℕ) (x : Fin N → QC) : (hhNuC t x).val = hhNu t x := by
  simp only [hhNuC, hhNu, listBuildC_val, sqrtGC_val, sumQC_val, rndQC, normSqC_val,
    Fin.sum_univ_def]

/-- The counted sign (a comparison with zero). -/
def sgnQC (x : ℚ) : Cnt ℚ := ⟨sgnQ x, cQ x 0⟩

/-- **The counted pivot phase** (Eq. (G.8)): the exact squared modulus and its zero test; then per
component a square, the exact quotient, the rounded root, the sign and their product, binding each
subcomputation once. -/
def hhPhaseC (t : ℕ) (z : QC) : Cnt QC :=
  let ns := normSqC z
  if ns.val = 0 then ⟨1, ns.cost + cQ ns.val 0⟩ else
    let re2 := z.re * z.re
    let im2 := z.im * z.im
    let qRe := re2 / ns.val
    let qIm := im2 / ns.val
    let srRe := sqrtGC t qRe
    let srIm := sqrtGC t qIm
    let sRe := sgnQC z.re
    let sIm := sgnQC z.im
    ⟨⟨sRe.val * srRe.val, sIm.val * srIm.val⟩,
      ns.cost + cQ ns.val 0 + cQ z.re z.re + cQ z.im z.im +
        cQ re2 ns.val + cQ im2 ns.val +
        srRe.cost + srIm.cost + sRe.cost + sIm.cost +
        cQ sRe.val srRe.val + cQ sIm.val srIm.val⟩

theorem hhPhaseC_val (t : ℕ) (z : QC) : (hhPhaseC t z).val = hhPhase t z := by
  simp only [hhPhaseC, hhPhase, normSqC_val, sqrtGC_val, sgnQC, sq]
  split_ifs <;> rfl

/-- The computed `s₀`, from the counted norm and phase. -/
def s0C (t : ℕ) (st : QRState N) (j : Fin N) : QC :=
  rndC t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val)

theorem s0C_eq (t : ℕ) (st : QRState N) (j : Fin N) : s0C t st j = stepS0 t st j := by
  simp only [s0C, stepS0, hhPhaseC_val, hhNuC_val]

/-- The computed stored vector. -/
def vC (t : ℕ) (st : QRState N) (j : Fin N) : Fin N → QC :=
  fun i => if i = j then stepX st j i + s0C t st j else stepX st j i

theorem vC_eq (t : ℕ) (st : QRState N) (j : Fin N) : vC t st j = stepV t st j := by
  funext i
  simp only [vC, stepV, s0C_eq]

/-- Partial counted sum for `v_*† v_*` given pre-supplied squared moduli `(normSqC (vC t st j i)).val` (their squared-modulus costs are charged separately in `qrStepC`). -/
def vvC (t : ℕ) (st : QRState N) (j : Fin N) : Cnt ℚ :=
  sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)

theorem vvC_val (t : ℕ) (st : QRState N) (j : Fin N) : (vvC t st j).val = stepVV t st j := by
  simp only [vvC, sumQC_val, normSqC_val, vC_eq, stepVV, Fin.sum_univ_def]

/-- The counted rounding `β̂` (the quotient `2 / v_*† v_*` is charged by `qrStepC`). -/
def betaC (t : ℕ) (st : QRState N) (j : Fin N) : Cnt ℚ := rndQC t (2 / (vvC t st j).val)

theorem betaC_val (t : ℕ) (st : QRState N) (j : Fin N) : (betaC t st j).val = stepBeta t st j := by
  simp only [betaC, rndQC, vvC_val, stepBeta]

/-- Partial counted dot product `v_*† b` of column `b` given already-conjugated entries `star (vC t st j i)` (their conjugation costs are charged separately in `qrStepC`). -/
def dC (t : ℕ) (st : QRState N) (j b : Fin N) : Cnt QC :=
  dotC (fun i => star (vC t st j i)) (fun i => st.M i b)

theorem dC_val (t : ℕ) (st : QRState N) (j b : Fin N) :
    (dC t st j b).val = ∑ i, star (stepV t st j i) * st.M i b := by
  simp only [dC, dotC_val, vC_eq]

/-- `β̂ v_*† b`, before rounding. -/
def pC (t : ℕ) (st : QRState N) (j b : Fin N) : QC := QC.ofQ (betaC t st j).val * (dC t st j b).val

/-- `c_b`. -/
def cC (t : ℕ) (st : QRState N) (j b : Fin N) : QC := rndC t (pC t st j b)

theorem cC_eq (t : ℕ) (st : QRState N) (j b : Fin N) : cC t st j b = stepC t st j b := by
  simp only [cC, pC, betaC_val, dC_val, stepC]

/-- The cost of updating the later column `b`: the dot product, the product with `β̂` and its
rounding, and per entry a product, a rounding and a difference. -/
def colCost (t : ℕ) (st : QRState N) (j b : Fin N) : ℕ :=
  (dC t st j b).cost + cMul (QC.ofQ (betaC t st j).val) (dC t st j b).val + cRnd t (pC t st j b) +
    ∑ i, (cMul (cC t st j b) (vC t st j i) + cRnd t (cC t st j b * vC t st j i) +
      cAdd (st.M i b) (rndC t (cC t st j b * vC t st j i)))

/-- The cost of the step up to and including the zero test of `v_*† v_*`; `2N cIdx N` charges the
index comparisons `j ≤ i` and `i = j` of the masks of `x` and `v_*`. -/
def preCost (t : ℕ) (st : QRState N) (j : Fin N) : ℕ :=
  (hhNuC t (stepX st j)).cost + (hhPhaseC t (st.M j j)).cost +
    cMul (hhPhaseC t (st.M j j)).val (QC.ofQ (hhNuC t (stepX st j)).val) +
    cRnd t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val) +
    cAdd (stepX st j j) (s0C t st j) +
    ∑ i, (normSqC (vC t st j i)).cost + (vvC t st j).cost + cQ (vvC t st j).val 0 +
    2 * N * cIdx N

/-- **The counted elimination step** (Appendix G.1, “The fixed-point QR update”, Eqs. (G.8)–(G.12)): materializes the pivot column `xArr`, the
stored Householder vector `vArr`, its squared-norm list `vNsq`, the conjugated pivot vector
`vStarArr`, and every updated matrix column `colData` and Householder column `newVArr` using the
single-pass counted builders `vecBuildC`, `listBuildC`, and `dotLocalC` (charging every loop
counter and index increment, with zero uncharged `Array.ofFn` or `List.finRange` enumerations).
Besides arithmetic and loop-index costs, `(5N² + N) cIdx N` charges the branch index comparisons. -/
def qrStepC (t : ℕ) (st : QRState N) (j : Fin N) : Cnt (QRState N) :=
  let xArr := vecBuildC N fun i => ⟨stepX st j i, 0⟩
  let nuC := hhNuC t xArr.val.get
  let phC := hhPhaseC t (st.M j j)
  let p0 := phC.val * QC.ofQ nuC.val
  let s0 := rndC t p0
  let vArr := vecBuildC N fun i => ⟨if i = j then xArr.val.get i + s0 else xArr.val.get i, 0⟩
  let vNsq := listBuildC N fun i => normSqC (vArr.val.get i)
  let vv := sumQC vNsq.val
  let cPre :=
    xArr.cost + nuC.cost + phC.cost + cMul phC.val (QC.ofQ nuC.val) + cRnd t p0 +
    cAdd (xArr.val.get j) s0 + vArr.cost + vNsq.cost + vv.cost + cQ vv.val 0 + 2 * N * cIdx N
  if vv.val = 0 then ⟨st, cPre⟩ else
    let beta := rndQC t (2 / vv.val)
    let negS0 := -s0
    let vStarArr := vecBuildC N fun i =>
      let vi := vArr.val.get i
      ⟨star vi, cQ 0 vi.im⟩
    let colData := vecBuildC N fun b =>
      if b < j then vecBuildC N fun i => ⟨st.M i b, 0⟩
      else if b = j then
        vecBuildC N fun i => ⟨if i = j then negS0 else if j < i then 0 else st.M i b, 0⟩
      else
        let d := dotLocalC vStarArr.val.get (fun i => st.M i b)
        let pb := QC.ofQ beta.val * d.val
        let cb := rndC t pb
        let colM := vecBuildC N fun i =>
          let prod := cb * vArr.val.get i
          let r := rndC t prod
          ⟨st.M i b - r, cMul cb (vArr.val.get i) + cRnd t prod + cAdd (st.M i b) r⟩
        ⟨colM.val, d.cost + cMul (QC.ofQ beta.val) d.val + cRnd t pb + colM.cost⟩
    let newVArr := vecBuildC N fun b =>
      if b = j then ⟨vArr.val, 0⟩ else vecBuildC N fun i => ⟨st.V i b, 0⟩
    ⟨{ M := fun i b => (colData.val.get b).get i,
       V := fun i b => (newVArr.val.get b).get i },
      cPre + cQ 2 vv.val + beta.cost + cAdd 0 s0 + vStarArr.cost + colData.cost +
        newVArr.cost + (5 * N ^ 2 + N) * cIdx N⟩

/-- **The counted step computes `qrStep`.** -/
theorem qrStepC_val (t : ℕ) (st : QRState N) (j : Fin N) : (qrStepC t st j).val = qrStep t st j := by
  rw [qrStep_eq_loc]
  unfold qrStepC
  have hx : (vecBuildC N fun i => ⟨stepX st j i, 0⟩).val.get = stepX st j := by
    funext i; exact vecBuildC_get N _ i
  dsimp only
  simp only [hx, vecBuildC_get, listBuildC_val]
  have hv_app : ∀ i,
      (if i = j then stepX st j i + rndC t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val)
       else stepX st j i) = vC t st j i := fun _ => rfl
  simp only [hv_app]
  have hvs : (vecBuildC N fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩).val.get =
      fun i => star (vC t st j i) := by
    funext i; exact vecBuildC_get N _ i
  have hvv : (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val =
      stepVV t st j := vvC_val t st j
  rw [hvv]
  split_ifs with h0
  · rfl
  · dsimp only
    congr 1
    · funext i b
      by_cases hlt : b < j
      · simp [hlt]
      · by_cases heq : b = j
        · subst heq
          simp only [lt_irrefl, ↓reduceIte, vecBuildC_get]
          change (if i = b then -s0C t st b else if b < i then 0 else st.M i b) =
            if i = b then -stepS0 t st b else if b < i then 0 else st.M i b
          rw [s0C_eq]
        · simp only [hlt, heq, ↓reduceIte, vecBuildC_get, hvs, dotLocalC_val]
          rw [← hvv]
          change st.M i b - rndC t (cC t st j b * vC t st j i) =
            st.M i b - rndC t (stepC t st j b * stepV t st j i)
          rw [cC_eq, vC_eq]
    · funext i b
      by_cases heq : b = j
      · simp only [heq, ↓reduceIte, vecBuildC_get, vC_eq]
      · simp [heq]

/-- Upper-bound cost decomposition of `qrStepC` in terms of `preCost`, pivot-vector conjugation,
`colCost`, and the counted loop-index charges of `vecBuildC`, `listBuildC`, and `dotLocalC`. -/
theorem qrStepC_cost_le_decomp (hN : 1 ≤ N) (t : ℕ) (st : QRState N) (j : Fin N) :
    (qrStepC t st j).cost ≤
      if (vvC t st j).val = 0 then preCost t st j + 5 * N * cN N N
      else preCost t st j + cQ 2 (vvC t st j).val + (betaC t st j).cost + cAdd 0 (s0C t st j) +
        (∑ i : Fin N, cQ 0 (vC t st j i).im) +
        (∑ b ∈ Finset.univ.filter (fun b => j < b), colCost t st j b) +
        (5 * N ^ 2 + N) * cIdx N + (6 * N ^ 2 + 11 * N) * cN N N := by
  unfold qrStepC
  have hx : (vecBuildC N fun i => ⟨stepX st j i, 0⟩).val.get = stepX st j := by
    funext i; exact vecBuildC_get N _ i
  dsimp only
  simp only [hx, vecBuildC_get, listBuildC_val]
  have hv_app : ∀ i,
      (if i = j then stepX st j i + rndC t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val)
       else stepX st j i) = vC t st j i := fun _ => rfl
  simp only [hv_app]
  have hvs : (vecBuildC N fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩).val.get =
      fun i => star (vC t st j i) := by
    funext i; exact vecBuildC_get N _ i
  have hcx : (vecBuildC N fun i => ⟨stepX st j i, 0⟩).cost ≤ 2 * N * cN N N := by
    simpa using vecBuildC_cost_le hN fun i => ⟨stepX st j i, 0⟩
  have hcv : (vecBuildC N fun i => ⟨vC t st j i, 0⟩).cost ≤ 2 * N * cN N N := by
    simpa using vecBuildC_cost_le hN fun i => ⟨vC t st j i, 0⟩
  have hcn : (listBuildC N fun i => normSqC (vC t st j i)).cost ≤
      (∑ i : Fin N, (normSqC (vC t st j i)).cost) + N * cN N N :=
    listBuildC_cost_le hN fun i => normSqC (vC t st j i)
  unfold preCost betaC s0C vvC
  by_cases h0 : (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val = 0
  · simp only [h0, ↓reduceIte]
    have e5 : 5 * N * cN N N = 2 * N * cN N N + 2 * N * cN N N + N * cN N N := by ring
    omega
  · simp only [h0, ↓reduceIte]
    have hcstar : (vecBuildC N fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩).cost ≤
        (∑ i : Fin N, cQ 0 (vC t st j i).im) + 2 * N * cN N N :=
      vecBuildC_cost_le hN fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩
    have hcnewV : (vecBuildC N fun b =>
        if b = j then ⟨(vecBuildC N fun i => ⟨vC t st j i, 0⟩).val, 0⟩
        else vecBuildC N fun i => ⟨st.V i b, 0⟩).cost ≤ (2 * N ^ 2 + 2 * N) * cN N N := by
      have h1 := vecBuildC_cost_le hN fun b =>
        if b = j then ⟨(vecBuildC N fun i => ⟨vC t st j i, 0⟩).val, 0⟩
        else vecBuildC N fun i => ⟨st.V i b, 0⟩
      have h2 : (∑ b : Fin N, (if b = j then ⟨(vecBuildC N fun i => ⟨vC t st j i, 0⟩).val, 0⟩
          else vecBuildC N fun i => ⟨st.V i b, 0⟩).cost) ≤ 2 * N ^ 2 * cN N N := by
        calc _ ≤ ∑ _b : Fin N, (2 * N * cN N N) := Finset.sum_le_sum fun b _ => by
                split_ifs
                · simp
                · simpa using vecBuildC_cost_le hN fun i => ⟨st.V i b, 0⟩
          _ = 2 * N ^ 2 * cN N N := by simp [sq]; ring
      have e : (2 * N ^ 2 + 2 * N) * cN N N = 2 * N ^ 2 * cN N N + 2 * N * cN N N := by ring
      omega
    have hccol :
        (vecBuildC N fun b =>
          if b < j then vecBuildC N fun i => ⟨st.M i b, 0⟩
          else if b = j then
            vecBuildC N fun i =>
              ⟨if i = j then -rndC t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val)
               else if j < i then 0 else st.M i b, 0⟩
          else
            let d := dotLocalC (vecBuildC N fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩).val.get
              (fun i => st.M i b)
            let pb := QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val * d.val
            let cb := rndC t pb
            let colM := vecBuildC N fun i =>
              let prod := cb * vC t st j i
              let r := rndC t prod
              ⟨st.M i b - r, cMul cb (vC t st j i) + cRnd t prod + cAdd (st.M i b) r⟩
            ⟨colM.val, d.cost + cMul (QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val) d.val +
              cRnd t pb + colM.cost⟩).cost ≤
        (∑ b ∈ Finset.univ.filter (fun b => j < b), colCost t st j b) + (4 * N ^ 2 + 2 * N) * cN N N := by
      have h1 := vecBuildC_cost_le hN fun b =>
        if b < j then vecBuildC N fun i => ⟨st.M i b, 0⟩
        else if b = j then
          vecBuildC N fun i =>
            ⟨if i = j then -rndC t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val)
             else if j < i then 0 else st.M i b, 0⟩
        else
          let d := dotLocalC (vecBuildC N fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩).val.get
            (fun i => st.M i b)
          let pb := QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val * d.val
          let cb := rndC t pb
          let colM := vecBuildC N fun i =>
            let prod := cb * vC t st j i
            let r := rndC t prod
            ⟨st.M i b - r, cMul cb (vC t st j i) + cRnd t prod + cAdd (st.M i b) r⟩
          ⟨colM.val, d.cost + cMul (QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val) d.val +
            cRnd t pb + colM.cost⟩
      have h2 :
          (∑ b : Fin N,
            (if b < j then vecBuildC N fun i => ⟨st.M i b, 0⟩
             else if b = j then
               vecBuildC N fun i =>
                 ⟨if i = j then -rndC t ((hhPhaseC t (st.M j j)).val * QC.ofQ (hhNuC t (stepX st j)).val)
                  else if j < i then 0 else st.M i b, 0⟩
             else
               let d := dotLocalC (vecBuildC N fun i => ⟨star (vC t st j i), cQ 0 (vC t st j i).im⟩).val.get
                 (fun i => st.M i b)
               let pb := QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val * d.val
               let cb := rndC t pb
               let colM := vecBuildC N fun i =>
                 let prod := cb * vC t st j i
                 let r := rndC t prod
                 ⟨st.M i b - r, cMul cb (vC t st j i) + cRnd t prod + cAdd (st.M i b) r⟩
               ⟨colM.val, d.cost + cMul (QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val) d.val +
                 cRnd t pb + colM.cost⟩).cost) ≤
          (∑ b ∈ Finset.univ.filter (fun b => j < b), colCost t st j b) + 4 * N ^ 2 * cN N N := by
        rw [Finset.sum_filter]
        have hsum4 : 4 * N ^ 2 * cN N N = ∑ _b : Fin N, (4 * N * cN N N) := by simp [sq]; ring
        rw [hsum4, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun b _ => ?_
        by_cases hlt : b < j
        · have hnot : ¬ j < b := not_lt.2 (le_of_lt hlt)
          simp only [hlt, hnot, ↓reduceIte, zero_add]
          have hc := vecBuildC_cost_le hN fun i => ⟨st.M i b, 0⟩
          simp only [Finset.sum_const_zero, zero_add] at hc
          exact hc.trans (Nat.mul_le_mul_right _ (by omega))
        · by_cases heq : b = j
          · subst heq
            simp only [lt_irrefl, ↓reduceIte, zero_add]
            have hc := vecBuildC_cost_le hN fun i =>
              ⟨if i = b then -rndC t ((hhPhaseC t (st.M b b)).val * QC.ofQ (hhNuC t (stepX st b)).val)
               else if b < i then 0 else st.M i b, 0⟩
            simp only [Finset.sum_const_zero, zero_add] at hc
            exact hc.trans (Nat.mul_le_mul_right _ (by omega))
          · have hgt : j < b := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
            simp only [hlt, heq, hgt, ↓reduceIte, hvs]
            rw [dotLocalC_val]
            have hdot := dotLocalC_cost_le hN (fun i => star (vC t st j i)) (fun i => st.M i b)
            have hcm := vecBuildC_cost_le hN fun i =>
              let cb := rndC t (QC.ofQ (rndQC t (2 / (sumQC ((List.finRange N).map fun i => (normSqC (vC t st j i)).val)).val)).val *
                (dotC (fun i => star (vC t st j i)) (fun i => st.M i b)).val)
              let prod := cb * vC t st j i
              let r := rndC t prod
              ⟨st.M i b - r, cMul cb (vC t st j i) + cRnd t prod + cAdd (st.M i b) r⟩
            simp only [colCost, cC, pC, dC, betaC, vvC]
            dsimp only at hcm ⊢
            have e4 : 4 * N * cN N N = 2 * N * cN N N + 2 * N * cN N N := by ring
            omega
      have e : (4 * N ^ 2 + 2 * N) * cN N N = 4 * N ^ 2 * cN N N + 2 * N * cN N N := by ring
      omega
    dsimp only at hccol
    have eall : (6 * N ^ 2 + 11 * N) * cN N N =
        2 * N * cN N N + 2 * N * cN N N + N * cN N N + 2 * N * cN N N +
        (4 * N ^ 2 + 2 * N) * cN N N + (2 * N ^ 2 + 2 * N) * cN N N := by ring
    omega

end Counted

/-! ### The size and cost constants -/

section Bounds

variable {t N : ℕ}

/-- The magnitude bound `4096 N` of every number of a step. -/
def qMm (N : ℕ) : ℕ := 4096 * N

/-- The bit-length bound of every bounded number of a step (denominators dividing `2^{3t}`). -/
def qZ (t N : ℕ) : ℕ := Zof (qMm N) (2 ^ (3 * t))

/-- The cost bound of one arithmetic operation of a step. -/
def qK (t N : ℕ) : ℕ := cU (5 * qZ t N + 12) t

/-- The bit-length bound of the inputs of a square root. -/
def qW (t N : ℕ) : ℕ := 2 * t + 2 + 2 * qZ t N

/-- The cost bound of one counted square root on numbers of at most `W` bits. -/
def sqB (W : ℕ) : ℕ := (5 * W + 5) * uN (2 * W + 3)

theorem qZ_ge (t N : ℕ) : 6 * t + 2 ≤ qZ t N := by
  unfold qZ Zof
  rw [size_two_pow]
  omega

theorem size_le_qZ (t N : ℕ) : N.size ≤ qZ t N := by
  have h : N ≤ qMm N * 2 ^ (3 * t) := by
    unfold qMm
    have := Nat.one_le_two_pow (n := 3 * t)
    nlinarith
  have := Nat.size_le_size h
  unfold qZ Zof
  omega

/-- One comparison of two indices below `N` costs at most one operation. -/
theorem cIdx_qK (t N : ℕ) : cIdx N ≤ qK t N := by
  have h1 := size_le_qZ t N
  unfold cIdx qK cU
  have h2 : 2 * (N.size + 1) ≤ 6 * (5 * qZ t N + 12) + t + 8 := by omega
  have h3 := Nat.le_self_pow (two_ne_zero) (6 * (5 * qZ t N + 12) + t + 8)
  omega

/-- Index arithmetic up to `N` is bounded well below `qK t N` (`900 * cN N N ≤ qK t N`). -/
theorem nine_hundred_cN_le_qK (t N : ℕ) : 900 * cN N N ≤ qK t N := by
  have h1 := size_le_qZ t N
  unfold cN qK cU
  have hle : 15 * (N.size + N.size + 1) ≤ 6 * (5 * qZ t N + 12) + t + 8 := by omega
  calc 900 * (4 * (N.size + N.size + 1) ^ 2)
      = 16 * (15 * (N.size + N.size + 1)) ^ 2 := by ring
    _ ≤ 16 * (6 * (5 * qZ t N + 12) + t + 8) ^ 2 :=
        Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hle 2)

theorem cIdx_le_cN (N : ℕ) : cIdx N ≤ cN N N := by
  unfold cIdx cN
  have h : N.size + 1 ≤ (N.size + N.size + 1) ^ 2 := by nlinarith
  omega

theorem sqB_mono {W W' : ℕ} (h : W ≤ W') : sqB W ≤ sqB W' := by
  unfold sqB
  exact Nat.mul_le_mul (by omega) (uN_mono (by omega))

theorem qMm_ge (hN : 1 ≤ N) : (4096 : ℝ) ≤ (qMm N : ℝ) := by
  unfold qMm
  push_cast
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  linarith

theorem szQ_qZ {q : ℚ} {e : ℕ} (he : e ≤ 3 * t) (hd : q.den ∣ 2 ^ e) {R : ℝ}
    (hq : |(q : ℝ)| ≤ R) (hR : R ≤ (qMm N : ℝ)) : szQ q ≤ qZ t N :=
  szQ_le_Z hd (pow_dvd_pow 2 he) (by positivity) (hq.trans hR)

theorem szC_qZ {a : QC} {e : ℕ} (he : e ≤ 3 * t) {R : ℝ} (ha : Bd (2 ^ e) R a)
    (hR : R ≤ (qMm N : ℝ)) : szC a ≤ qZ t N :=
  ha.sz (pow_dvd_pow 2 he) (by positivity) hR

theorem cQ_qK {x y : ℚ} (hx : szQ x ≤ 3 * qZ t N + 3) (hy : szQ y ≤ 3 * qZ t N + 3) :
    cQ x y ≤ qK t N :=
  cQ_le (Z := 5 * qZ t N + 12) (b := t) (by omega)

theorem cAdd_qK {a c : QC} (ha : szC a ≤ 5 * qZ t N + 12) (hc : szC c ≤ 5 * qZ t N + 12) :
    cAdd a c ≤ qK t N :=
  cAdd_le ha hc

theorem cMul_qK {a c : QC} (ha : szC a ≤ 5 * qZ t N + 12) (hc : szC c ≤ 5 * qZ t N + 12) :
    cMul a c ≤ qK t N :=
  cMul_le ha hc

theorem cRnd_qK {a : QC} (ha : szC a ≤ 30 * qZ t N + 79) : cRnd t a ≤ qK t N := by
  unfold cRnd qK cU
  exact Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)

/-! ### Magnitudes and denominators -/

theorem bd_ofQ {q : ℚ} {D : ℕ} {R : ℝ} (hd : q.den ∣ D) (hq : |(q : ℝ)| ≤ R) :
    Bd D R (QC.ofQ q) :=
  ⟨DenC.ofQ hd, by rw [QC.toC_ofQ, Complex.norm_ratCast]; exact hq⟩

theorem two_pow_mul_two_pow (e : ℕ) : (2 : ℕ) ^ e * 2 ^ e = 2 ^ (2 * e) := by
  rw [← pow_add, two_mul]

theorem re_bd {e : ℕ} {R : ℝ} {a : QC} (ha : Bd (2 ^ e) R a) :
    a.re.den ∣ 2 ^ e ∧ |(a.re : ℝ)| ≤ R :=
  ⟨ha.1.1, by
    have := Complex.abs_re_le_norm (QC.toC a)
    rw [QC.toC_re] at this
    exact this.trans ha.2⟩

theorem im_bd {e : ℕ} {R : ℝ} {a : QC} (ha : Bd (2 ^ e) R a) :
    a.im.den ∣ 2 ^ e ∧ |(a.im : ℝ)| ≤ R :=
  ⟨ha.1.2, by
    have := Complex.abs_im_le_norm (QC.toC a)
    rw [QC.toC_im] at this
    exact this.trans ha.2⟩

theorem sq_bd {e : ℕ} {R : ℝ} {x : ℚ} (hx : x.den ∣ 2 ^ e ∧ |(x : ℝ)| ≤ R) :
    (x * x).den ∣ 2 ^ (2 * e) ∧ |((x * x : ℚ) : ℝ)| ≤ R ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [← two_pow_mul_two_pow]; exact den_mul_dvd' hx.1 hx.1
  · push_cast
    rw [abs_mul, sq]
    exact mul_le_mul hx.2 hx.2 (abs_nonneg _) ((abs_nonneg _).trans hx.2)

theorem normSq_bd {e : ℕ} {R : ℝ} {a : QC} (ha : Bd (2 ^ e) R a) :
    (QC.normSq a).den ∣ 2 ^ (2 * e) ∧ |((QC.normSq a : ℚ) : ℝ)| ≤ R ^ 2 ∧ 0 ≤ QC.normSq a := by
  have h1 := sq_bd (re_bd ha)
  have h2 := sq_bd (im_bd ha)
  refine ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd h1.1 h2.1), ?_, ?_⟩
  · rw [QC.normSq_eq, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ha.2 2
  · unfold QC.normSq
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem rndQ_bd {e : ℕ} {R : ℝ} {x : ℚ} (hx : |(x : ℝ)| ≤ R) :
    (rndQ e x).den ∣ 2 ^ e ∧ |((rndQ e x : ℚ) : ℝ)| ≤ R + 1 := by
  refine ⟨den_rndQ_dvd e x, ?_⟩
  have h1 := rndQ_err e x
  have h2 : (1 / 2 : ℝ) ^ e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 := abs_sub_abs_le_abs_sub ((rndQ e x : ℚ) : ℝ) (x : ℝ)
  linarith

theorem list_sum_bd {l : List ℚ} {D : ℕ} {R : ℝ} (h : ∀ x ∈ l, x.den ∣ D ∧ |(x : ℝ)| ≤ R) :
    l.sum.den ∣ D ∧ |((l.sum : ℚ) : ℝ)| ≤ l.length * R := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (List.mem_cons_self ..)
    have hl := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.sum_cons, List.length_cons]
    refine ⟨(Rat.add_den_dvd_lcm _ _).trans (Nat.lcm_dvd hx.1 hl.1), ?_⟩
    have e1 : |((x + l.sum : ℚ) : ℝ)| ≤ |(x : ℝ)| + |((l.sum : ℚ) : ℝ)| := by
      rw [Rat.cast_add]
      exact abs_add_le _ _
    have e2 : ((l.length + 1 : ℕ) : ℝ) * R = R + (l.length : ℝ) * R := by push_cast; ring
    rw [e2]
    linarith [hx.2, hl.2]

theorem bd_dot {Du Dv : ℕ} {Mu Mv : ℝ} {u v : Fin N → QC} (hu : ∀ k, Bd Du Mu (u k))
    (hv : ∀ k, Bd Dv Mv (v k)) : Bd (Du * Dv) (N * (Mu * Mv)) (∑ k, u k * v k) := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_def]
    exact DenC.sum fun x hx => by
      obtain ⟨k, rfl⟩ := mem_map_finRange hx
      exact ((hu k).mul (hv k)).1
  · rw [QC.toC_sum]
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Finset.univ (fun k => ‖QC.toC (u k * v k)‖) (Mu * Mv)
      fun k _ => ((hu k).mul (hv k)).2
    simpa [Finset.card_univ] using this

/-! ### The counted pieces: costs -/

theorem normSqC_cost_le (hN : 1 ≤ N) {a : QC} {R : ℝ} (ha : Bd (2 ^ t) R a) (hR : R ≤ 6) :
    (normSqC a).cost ≤ 3 * qK t N := by
  have hM := qMm_ge hN
  have hre := re_bd ha
  have him := im_bd ha
  have s1 : szQ a.re ≤ qZ t N := szQ_qZ (by omega) hre.1 hre.2 (by linarith)
  have s2 : szQ a.im ≤ qZ t N := szQ_qZ (by omega) him.1 him.2 (by linarith)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans ha.2
  have hR2 : R ^ 2 ≤ 36 := by nlinarith
  have q1 := sq_bd hre
  have q2 := sq_bd him
  have s3 : szQ (a.re * a.re) ≤ qZ t N := szQ_qZ (by omega) q1.1 q1.2 (by linarith)
  have s4 : szQ (a.im * a.im) ≤ qZ t N := szQ_qZ (by omega) q2.1 q2.2 (by linarith)
  have c1 : cQ a.re a.re ≤ qK t N := cQ_qK (by omega) (by omega)
  have c2 : cQ a.im a.im ≤ qK t N := cQ_qK (by omega) (by omega)
  have c3 : cQ (a.re * a.re) (a.im * a.im) ≤ qK t N := cQ_qK (by omega) (by omega)
  show cQ a.re a.re + cQ a.im a.im + cQ (a.re * a.re) (a.im * a.im) ≤ 3 * qK t N
  omega

theorem szQ_normSq_le (hN : 1 ≤ N) {a : QC} {R : ℝ} (ha : Bd (2 ^ t) R a) (hR : R ≤ 6) :
    szQ (QC.normSq a) ≤ qZ t N := by
  have h := normSq_bd ha
  have hR0 : 0 ≤ R := (norm_nonneg _).trans ha.2
  have hM := qMm_ge hN
  exact szQ_qZ (by omega) h.1 h.2.1 (by nlinarith)

/-- **The cost of one counted square root.** -/
theorem sqrtGC_cost_le (t : ℕ) (q : ℚ) {W : ℕ} (hW : 2 * t + 2 + szQ q ≤ W) :
    (sqrtGC t q).cost ≤ sqB W := by
  have hpd : q.num.natAbs.size + q.den.size = szQ q := rfl
  have hs2t : (2 ^ t).size = t + 1 := size_two_pow _
  have hs2 : (2 ^ (2 * t)).size = 2 * t + 1 := size_two_pow _
  have hsp : (2 ^ (2 * t) * q.num.natAbs).size ≤ 2 * t + 1 + q.num.natAbs.size := by
    have := size_mul_le (2 ^ (2 * t)) q.num.natAbs
    omega
  have hmle : 2 ^ (2 * t) * q.num.natAbs / q.den ≤ 2 ^ (2 * t) * q.num.natAbs :=
    Nat.div_le_self _ _
  have hsm : (2 ^ (2 * t) * q.num.natAbs / q.den).size ≤ W := by
    have := Nat.size_le_size hmle
    omega
  have hU : uN W ≤ uN (2 * W + 3) := uN_mono (by omega)
  have hU1 : uN (W + 1) ≤ uN (2 * W + 3) := uN_mono (by omega)
  have hW2 : 2 ≤ W := by omega
  have c0 : (pow2HC t).cost ≤ W * uN (2 * W + 3) := by
    have h1 := pow2HC_cost_le t W hW2 (by omega)
    calc (pow2HC t).cost ≤ 2 * t * uN W := h1
      _ ≤ W * uN W := Nat.mul_le_mul_right _ (by omega)
      _ ≤ W * uN (2 * W + 3) := Nat.mul_le_mul_left _ hU
  have c1 : cN (2 ^ t) (2 ^ t) ≤ uN W := cN_le_uN (by omega) (by omega)
  have c2 : cN (2 ^ (2 * t)) q.num.natAbs ≤ uN W := cN_le_uN (by omega) (by omega)
  have c3 : cN (2 ^ (2 * t) * q.num.natAbs) q.den ≤ uN W := cN_le_uN (by omega) (by omega)
  have c4 : (isqrtHC (2 ^ (2 * t) * q.num.natAbs / q.den)).cost ≤
      (4 * W + 1) * uN (2 * W + 3) := isqrtHC_cost_le _ W (by omega) hsm
  have hk : Nat.sqrt (2 ^ (2 * t) * q.num.natAbs / q.den) ≤ 2 ^ (2 * t) * q.num.natAbs / q.den :=
    Nat.sqrt_le_self _
  have c6 : cQ ((Nat.sqrt (2 ^ (2 * t) * q.num.natAbs / q.den) : ℕ) : ℚ) ((2 ^ t : ℕ) : ℚ) ≤
      uN (W + 1) := by
    apply cQ_le_uN
    · rw [szQ_natCast_hh]
      have := Nat.size_le_size hk
      omega
    · rw [szQ_natCast_hh, hs2t]
      omega
  unfold sqrtGC
  dsimp only
  rw [pow2HC_val, two_pow_mul_two_pow, isqrtHC_val]
  have e2 : sqB W = W * uN (2 * W + 3) + 4 * uN (2 * W + 3) + (4 * W + 1) * uN (2 * W + 3) := by
    unfold sqB; ring
  rw [e2]
  omega

/-- **The counted norm** costs at most `5N` operations, `N cN N N` loop-index charges, and one square root. -/
theorem hhNuC_cost_le (hN : 1 ≤ N) {x : Fin N → QC} (hx : ∀ i, Bd (2 ^ t) 6 (x i)) :
    (hhNuC t x).cost ≤ 5 * N * qK t N + N * cN N N + sqB (qW t N) := by
  have hM := qMm_ge hN
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hMm : (qMm N : ℝ) = 4096 * N := by unfold qMm; push_cast; ring
  have hel : ∀ y ∈ (List.finRange N).map (fun i => (rndQC t (normSqC (x i)).val).val),
      y.den ∣ 2 ^ t ∧ |(y : ℝ)| ≤ 37 := by
    intro y hy
    obtain ⟨i, rfl⟩ := mem_map_finRange hy
    have h := normSq_bd (hx i)
    have h36 : |((QC.normSq (x i) : ℚ) : ℝ)| ≤ 36 := by have := h.2.1; norm_num at this; linarith
    have h' := rndQ_bd (e := t) h36
    show (rndQ t (QC.normSq (x i))).den ∣ 2 ^ t ∧ |((rndQ t (QC.normSq (x i)) : ℚ) : ℝ)| ≤ 37
    exact ⟨h'.1, by linarith [h'.2]⟩
  have hlen : ((List.finRange N).map (fun i => (rndQC t (normSqC (x i)).val).val)).length = N := by
    simp
  -- the squared moduli and their roundings
  have c1 : ∑ i, ((normSqC (x i)).cost + (rndQC t (normSqC (x i)).val).cost) ≤ N * (4 * qK t N) := by
    have := finset_sum_le (fun i => (normSqC (x i)).cost + (rndQC t (normSqC (x i)).val).cost)
      (4 * qK t N) fun i => by
        have a1 := normSqC_cost_le hN (hx i) le_rfl
        have a2 : (rndQC t (normSqC (x i)).val).cost ≤ qK t N := by
          show cRnd t (QC.ofQ (QC.normSq (x i))) ≤ qK t N
          apply cRnd_qK
          rw [szC_ofQ_hh]
          have := szQ_normSq_le hN (hx i) le_rfl
          omega
        omega
    simpa using this
  -- the sum
  have c2 : (sumQC ((List.finRange N).map fun i => (rndQC t (normSqC (x i)).val).val)).cost ≤
      N * qK t N := by
    have h := sumC_cost (Mm := qMm N) (b := t) (pow_dvd_pow 2 (by omega : t ≤ 3 * t))
      (by positivity : 0 < 2 ^ (3 * t)) (by norm_num : (0 : ℝ) ≤ 37)
      (((List.finRange N).map fun i => (rndQC t (normSqC (x i)).val).val).map QC.ofQ) 0 0
      Bd.zero_acc
      (fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
        exact bd_ofQ (hel z hz).1 (hel z hz).2)
      (by rw [List.length_map, hlen, hMm]; push_cast; linarith)
    rw [List.length_map, hlen] at h
    exact h.trans (Nat.mul_le_mul_left _ (cU_mono (by unfold qZ; omega)))
  -- the square root
  have hs := list_sum_bd hel
  rw [hlen] at hs
  have c3 : (sqrtGC t (sumQC ((List.finRange N).map fun i =>
      (rndQC t (normSqC (x i)).val).val)).val).cost ≤ sqB (qW t N) := by
    rw [sumQC_val]
    refine (sqrtGC_cost_le t _ le_rfl).trans (sqB_mono ?_)
    have := szQ_qZ (t := t) (N := N) (by omega : t ≤ 3 * t) hs.1 hs.2 (by rw [hMm]; linarith)
    unfold qW
    omega
  have hent := listBuildC_cost_le hN fun i =>
    let nsq := normSqC (x i)
    let r := rndQC t nsq.val
    ⟨r.val, nsq.cost + r.cost⟩
  unfold hhNuC
  dsimp only at hent ⊢
  rw [listBuildC_val]
  dsimp only
  have e : 5 * N * qK t N = N * (4 * qK t N) + N * qK t N := by ring
  rw [e]
  omega

/-- The bit length of the computed norm. -/
theorem szQ_hhNu_le (hN : 1 ≤ N) {x : Fin N → QC} (hx : ∀ i, Bd (2 ^ t) 6 (x i)) :
    szQ (hhNu t x) ≤ 3 * t + 4 + qZ t N := by
  have hM := qMm_ge hN
  have hMm : (qMm N : ℝ) = 4096 * N := by unfold qMm; push_cast; ring
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hel : ∀ y ∈ (List.finRange N).map (fun i => rndQ t (QC.normSq (x i))),
      y.den ∣ 2 ^ t ∧ |(y : ℝ)| ≤ 37 := by
    intro y hy
    obtain ⟨i, rfl⟩ := mem_map_finRange hy
    have h := normSq_bd (hx i)
    have h36 : |((QC.normSq (x i) : ℚ) : ℝ)| ≤ 36 := by have := h.2.1; norm_num at this; linarith
    have h' := rndQ_bd (e := t) h36
    exact ⟨h'.1, by linarith [h'.2]⟩
  have hs := list_sum_bd hel
  simp only [List.length_map, List.length_finRange] at hs
  have h1 := szQ_qZ (t := t) (N := N) (by omega : t ≤ 3 * t) hs.1 hs.2 (by rw [hMm]; linarith)
  have h2 := szQ_sqrtG_le t ((List.finRange N).map (fun i => rndQ t (QC.normSq (x i)))).sum
  unfold hhNu
  rw [Fin.sum_univ_def]
  omega

/-- **The counted pivot phase** costs at most `12` operations and two square roots. -/
theorem hhPhaseC_cost_le (hN : 1 ≤ N) {z : QC} (hz : Bd (2 ^ t) 6 z) :
    (hhPhaseC t z).cost ≤ 12 * qK t N + 2 * sqB (qW t N) := by
  have hM := qMm_ge hN
  have hn := normSqC_cost_le (N := N) hN hz le_rfl
  have sn := szQ_normSq_le (N := N) hN hz le_rfl
  have hre := re_bd hz
  have him := im_bd hz
  have s1 : szQ z.re ≤ qZ t N := szQ_qZ (by omega) hre.1 hre.2 (by linarith)
  have s2 : szQ z.im ≤ qZ t N := szQ_qZ (by omega) him.1 him.2 (by linarith)
  have q1 := sq_bd hre
  have q2 := sq_bd him
  have s3 : szQ (z.re ^ 2) ≤ qZ t N := by
    rw [sq]; exact szQ_qZ (by omega) q1.1 q1.2 (by linarith)
  have s4 : szQ (z.im ^ 2) ≤ qZ t N := by
    rw [sq]; exact szQ_qZ (by omega) q2.1 q2.2 (by linarith)
  have h0 : szQ (0 : ℚ) = 1 := szQ_zero
  have hZ := qZ_ge t N
  unfold hhPhaseC
  dsimp only
  split_ifs with hz0
  · have c := cQ_qK (t := t) (N := N) (x := (normSqC z).val) (y := 0) (by rw [normSqC_val]; omega)
      (by omega)
    show (normSqC z).cost + cQ (normSqC z).val 0 ≤ _
    omega
  · rw [normSqC_val] at *
    have hre_sq : z.re * z.re = z.re ^ 2 := (sq z.re).symm
    have him_sq : z.im * z.im = z.im ^ 2 := (sq z.im).symm
    dsimp only
    rw [hre_sq, him_sq]
    have d1 := szQ_div_le (z.re ^ 2) (QC.normSq z)
    have d2 := szQ_div_le (z.im ^ 2) (QC.normSq z)
    have r1 := sqrtGC_cost_le t (z.re ^ 2 / QC.normSq z) (W := qW t N) (by unfold qW; omega)
    have r2 := sqrtGC_cost_le t (z.im ^ 2 / QC.normSq z) (W := qW t N) (by unfold qW; omega)
    have g1 := szQ_sgnQ_le z.re
    have g2 := szQ_sgnQ_le z.im
    have t1 := szQ_sqrtG_le t (z.re ^ 2 / QC.normSq z)
    have t2 := szQ_sqrtG_le t (z.im ^ 2 / QC.normSq z)
    have c1 : cQ (QC.normSq z) 0 ≤ qK t N := cQ_qK (by omega) (by omega)
    have c2 : cQ z.re z.re ≤ qK t N := cQ_qK (by omega) (by omega)
    have c3 : cQ z.im z.im ≤ qK t N := cQ_qK (by omega) (by omega)
    have c4 : cQ (z.re ^ 2) (QC.normSq z) ≤ qK t N := cQ_qK (by omega) (by omega)
    have c5 : cQ (z.im ^ 2) (QC.normSq z) ≤ qK t N := cQ_qK (by omega) (by omega)
    have c6 : (sgnQC z.re).cost ≤ qK t N := cQ_qK (by omega) (by omega)
    have c7 : (sgnQC z.im).cost ≤ qK t N := cQ_qK (by omega) (by omega)
    have c8 : cQ (sgnQC z.re).val (sqrtGC t (z.re ^ 2 / QC.normSq z)).val ≤ qK t N := by
      rw [sqrtGC_val]; exact cQ_qK (by show szQ (sgnQ z.re) ≤ _; omega) (by omega)
    have c9 : cQ (sgnQC z.im).val (sqrtGC t (z.im ^ 2 / QC.normSq z)).val ≤ qK t N := by
      rw [sqrtGC_val]; exact cQ_qK (by show szQ (sgnQ z.im) ≤ _; omega) (by omega)
    omega

/-- The bit length of the pivot phase. -/
theorem szC_hhPhase_le (hN : 1 ≤ N) {z : QC} (hz : Bd (2 ^ t) 6 z) :
    szC (hhPhase t z) ≤ 5 * qZ t N + 12 := by
  have hM := qMm_ge hN
  have sn := szQ_normSq_le (N := N) hN hz le_rfl
  have hre := re_bd hz
  have him := im_bd hz
  have q1 := sq_bd hre
  have q2 := sq_bd him
  have s3 : szQ (z.re ^ 2) ≤ qZ t N := by
    rw [sq]; exact szQ_qZ (by omega) q1.1 q1.2 (by linarith)
  have s4 : szQ (z.im ^ 2) ≤ qZ t N := by
    rw [sq]; exact szQ_qZ (by omega) q2.1 q2.2 (by linarith)
  have hZ := qZ_ge t N
  unfold hhPhase
  split_ifs
  · show szQ 1 + szQ 0 ≤ _
    rw [szQ_one, szQ_zero]
    omega
  · show szQ (sgnQ z.re * sqrtG t (z.re ^ 2 / QC.normSq z)) +
      szQ (sgnQ z.im * sqrtG t (z.im ^ 2 / QC.normSq z)) ≤ _
    have m1 := szQ_mul_le_hh (sgnQ z.re) (sqrtG t (z.re ^ 2 / QC.normSq z))
    have m2 := szQ_mul_le_hh (sgnQ z.im) (sqrtG t (z.im ^ 2 / QC.normSq z))
    have d1 := szQ_div_le (z.re ^ 2) (QC.normSq z)
    have d2 := szQ_div_le (z.im ^ 2) (QC.normSq z)
    have g1 := szQ_sgnQ_le z.re
    have g2 := szQ_sgnQ_le z.im
    have t1 := szQ_sqrtG_le t (z.re ^ 2 / QC.normSq z)
    have t2 := szQ_sqrtG_le t (z.im ^ 2 / QC.normSq z)
    omega

end Bounds

end Householder

end LinearQuerySynthesis
