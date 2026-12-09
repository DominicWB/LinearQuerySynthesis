import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfDefs

/-!
`cfE n p` is computed with rationals: a bisection on `T₅₃` (`cosPi106`), integer square roots of
floors (`Exec.qsqrt`) and roundings (`rnd`). This file states every constituent through integer
operations only (`+ - * /` on `ℤ`, the machine's `Op`s), with explicit iterations:

* `chebI M D2 k = (chebStep M D2)^[k] (1, M)` is `(D^k T_k(M/D), D^{k+1} T_{k+1}(M/D))` when
  `D2 = D²` (`chebPair_eqI`);
* `bisStep D2` is one halving on numerators over `D`; `cosPi106_eqI`: `cosPi106 b = L / D` with
  `L = ((bisStep (D·D))^[b+1] (1997·2^{b+1}, D)).1`, `D = 2000·2^{b+1}` (exact: the numerators stay
  divisible by the remaining powers of two);
* `isqStep y`: one bisection step of the integer square root; `isq_iter`: from `(0, y + 1)`, after
  `K` steps with `y + 1 ≤ 2^K`, the left end is `Nat.sqrt y`;
* `sinPi106_eqI`, `attAE_eqI`, `attBE_eqI`, `gvAE_eqI`, `gvBE_eqI`: the closed integer forms;
* `clogStep`: `Nat.clog 2 x` by counting the powers of two below `x` (`clog_iter`);
* `d0_eq_iter`: `Prm.d₀ n = scheduleNext^[180 n] (2^n)`.

No real analysis is used: every identity is exact.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace CfT

/-! ### Floors, roundings and divisions -/

theorem floorNat_intCast_div (N : ℤ) (d : ℕ) : ⌊(N : ℚ) / (d : ℚ)⌋₊ = (N / (d : ℤ)).toNat := by
  rw [← Int.floor_toNat, Rat.floor_intCast_div_natCast]

/-- **Rounding a quotient**: `round (a / q) = ⌊(2a + q) / (2q)⌋` for `q > 0`. -/
theorem round_intCast_div (a : ℤ) (q : ℕ) (hq : 0 < q) :
    round ((a : ℚ) / (q : ℚ)) = (2 * a + q) / (2 * (q : ℤ)) := by
  rw [round_eq]
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have e : (a : ℚ) / q + 1 / 2 = ((2 * a + q : ℤ) : ℚ) / ((2 * q : ℕ) : ℚ) := by
    push_cast; field_simp
  rw [e, Rat.floor_intCast_div_natCast]
  push_cast; ring_nf

/-- `rnd r (N / 2^(r + e)) = (2N + 2^e) / 2^(e+1)`. -/
theorem rnd_div_two_pow (r e : ℕ) (N : ℤ) :
    rnd r ((N : ℚ) / 2 ^ (r + e)) = (2 * N + 2 ^ e) / (2 * 2 ^ e) := by
  unfold rnd
  have e1 : (2 : ℚ) ^ r * ((N : ℚ) / 2 ^ (r + e)) = (N : ℚ) / ((2 ^ e : ℕ) : ℚ) := by
    rw [pow_add]; push_cast; field_simp
  rw [e1, round_intCast_div N (2 ^ e) (by positivity)]
  push_cast; ring_nf

theorem qsqrt_natCast (b d : ℕ) : Exec.qsqrt b (d : ℚ) = (Nat.sqrt (d * 4 ^ b) : ℚ) / 2 ^ b := by
  unfold Exec.qsqrt
  congr 3
  have : (d : ℚ) * 4 ^ b = ((d * 4 ^ b : ℕ) : ℚ) := by push_cast; ring
  rw [this, Nat.floor_natCast]

/-! ### The Chebyshev recurrence over the integers -/

/-- One step `(u, v) ↦ (v, 2Mv - D2·u)`. -/
def chebStep (M D2 : ℤ) (s : ℤ × ℤ) : ℤ × ℤ := (s.2, 2 * M * s.2 - D2 * s.1)

/-- **`chebPair` over the integers**: at `x = M/D`, `chebPair x k` is
`(chebStep M D²)^[k] (1, M)` divided by `(D^k, D^{k+1})`. -/
theorem chebPair_eqI (M D : ℤ) (hD : 0 < D) : ∀ k : ℕ,
    chebPair ((M : ℚ) / D) k =
      ((((chebStep M (D * D))^[k] (1, M)).1 : ℚ) / (D : ℚ) ^ k,
        (((chebStep M (D * D))^[k] (1, M)).2 : ℚ) / (D : ℚ) ^ (k + 1))
  | 0 => by simp [chebPair]
  | k + 1 => by
    have ih := chebPair_eqI M D hD k
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [Function.iterate_succ_apply']
    generalize (chebStep M (D * D))^[k] (1, M) = s at ih ⊢
    simp only [chebPair, ih, chebStep]
    refine Prod.ext rfl ?_
    simp only
    push_cast
    field_simp
    ring

theorem cheb53_nonpos_iff (M D : ℤ) (hD : 0 < D) :
    (chebPair ((M : ℚ) / D) 53).1 ≤ 0 ↔ ((chebStep M (D * D))^[53] (1, M)).1 ≤ 0 := by
  rw [chebPair_eqI M D hD 53]
  simp only
  have hp : (0 : ℚ) < (D : ℚ) ^ 53 := by positivity
  rw [div_nonpos_iff]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_le.2 hp)
    · exact_mod_cast h
  · intro h
    right
    exact ⟨by exact_mod_cast h, hp.le⟩

/-! ### The bisection over the integers -/

/-- One halving on numerators: midpoint `(L + H)/2`, kept as the left end when `T₅₃` is not
positive there. -/
def bisStep (D2 : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if ((chebStep ((s.1 + s.2) / 2) D2)^[53] (1, (s.1 + s.2) / 2)).1 ≤ 0 then ((s.1 + s.2) / 2, s.2)
  else (s.1, (s.1 + s.2) / 2)

theorem bisectQ_eqI (D : ℤ) (hD : 0 < D) : ∀ (k : ℕ) (L H : ℤ), 2 ^ k ∣ L → 2 ^ k ∣ H →
    bisectQ (fun x => (chebPair x 53).1) k ((L : ℚ) / D) ((H : ℚ) / D) =
      (((bisStep (D * D))^[k] (L, H)).1 : ℚ) / D
  | 0, L, H, _, _ => by simp [bisectQ]
  | k + 1, L, H, hL, hH => by
    obtain ⟨a, rfl⟩ := hL
    obtain ⟨c, rfl⟩ := hH
    have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    have hmid : (2 ^ (k + 1) * a + 2 ^ (k + 1) * c) / 2 = 2 ^ k * (a + c) := by
      rw [show 2 ^ (k + 1) * a + 2 ^ (k + 1) * c = 2 * (2 ^ k * (a + c)) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    have hmidQ : (((2 ^ (k + 1) * a : ℤ) : ℚ) / D + ((2 ^ (k + 1) * c : ℤ) : ℚ) / D) / 2 =
        ((2 ^ k * (a + c) : ℤ) : ℚ) / D := by
      push_cast; field_simp; ring
    rw [Function.iterate_succ_apply]
    simp only [bisectQ, bisStep, hmidQ, hmid, cheb53_nonpos_iff _ D hD]
    split_ifs with h
    · exact bisectQ_eqI D hD k _ _ (dvd_mul_right _ _) (by rw [pow_succ]; exact Dvd.dvd.mul_right (dvd_mul_right _ _) c)
    · exact bisectQ_eqI D hD k _ _ (by rw [pow_succ]; exact Dvd.dvd.mul_right (dvd_mul_right _ _) a) (dvd_mul_right _ _)

/-- The denominator of the bisection at `b` bits: `2000·2^{b+1}`. -/
def cfD (b : ℕ) : ℕ := 2000 * 2 ^ (b + 1)

/-- The numerator of `cosPi106 b` over `cfD b`. -/
def cfL (b : ℕ) : ℤ := ((bisStep ((cfD b : ℤ) * (cfD b : ℤ)))^[b + 1] (1997 * 2 ^ (b + 1), (cfD b : ℤ))).1

/-- **`cosPi106` over the integers.** -/
theorem cosPi106_eqI (b : ℕ) : cosPi106 b = (cfL b : ℚ) / (cfD b : ℚ) := by
  have hD : (0 : ℤ) < (cfD b : ℤ) := by unfold cfD; positivity
  have h := bisectQ_eqI (cfD b : ℤ) hD (b + 1) (1997 * 2 ^ (b + 1)) (cfD b : ℤ)
    (dvd_mul_left _ _) (by unfold cfD; push_cast; exact dvd_mul_left _ _)
  have e1 : ((1997 * 2 ^ (b + 1) : ℤ) : ℚ) / ((cfD b : ℤ) : ℚ) = 9985 / 10000 := by
    unfold cfD; push_cast; field_simp; norm_num
  have e2 : (((cfD b : ℤ)) : ℚ) / ((cfD b : ℤ) : ℚ) = 1 := by
    have : ((cfD b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  rw [e1, e2] at h
  unfold cosPi106 cfL
  rw [h]
  push_cast
  rfl

/-! ### The integer square root by bisection -/

/-- One bisection step of the integer square root of `y`: `(lo, hi) ↦ (mid, hi)` if `mid² ≤ y`,
else `(lo, mid)`. -/
def isqStep (y : ℤ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if (s.1 + s.2) / 2 * ((s.1 + s.2) / 2) ≤ y then ((s.1 + s.2) / 2, s.2) else (s.1, (s.1 + s.2) / 2)

theorem isq_inv (y : ℤ) (K : ℕ) : ∀ j : ℕ, j ≤ K → ∀ s : ℤ × ℤ,
    0 ≤ s.1 → s.1 * s.1 ≤ y → y < s.2 * s.2 → s.1 < s.2 → s.2 - s.1 ≤ 2 ^ K →
    0 ≤ ((isqStep y)^[j] s).1 ∧ ((isqStep y)^[j] s).1 * ((isqStep y)^[j] s).1 ≤ y ∧
      y < ((isqStep y)^[j] s).2 * ((isqStep y)^[j] s).2 ∧ ((isqStep y)^[j] s).1 < ((isqStep y)^[j] s).2 ∧
      ((isqStep y)^[j] s).2 - ((isqStep y)^[j] s).1 ≤ 2 ^ (K - j)
  | 0, _, s, h0, h1, h2, h3, h4 => by
    simp only [Function.iterate_zero, id_eq, Nat.sub_zero]
    exact ⟨h0, h1, h2, h3, h4⟩
  | j + 1, hj, s, h0, h1, h2, h3, h4 => by
    obtain ⟨g0, g1, g2, g3, g4⟩ := isq_inv y K j (by omega) s h0 h1 h2 h3 h4
    rw [Function.iterate_succ_apply']
    generalize (isqStep y)^[j] s = t at g0 g1 g2 g3 g4
    obtain ⟨lo, hi⟩ := t
    simp only at g0 g1 g2 g3 g4
    have hP : (2 : ℤ) ^ (K - j) = 2 * 2 ^ (K - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    rw [hP] at g4
    have hm1 : lo ≤ (lo + hi) / 2 := by omega
    have hm2 : (lo + hi) / 2 < hi := by omega
    unfold isqStep
    simp only
    split_ifs with h
    · refine ⟨by omega, h, g2, hm2, by omega⟩
    · refine ⟨g0, g1, not_le.1 h, by
        by_contra hc
        have : (lo + hi) / 2 = lo := by omega
        rw [this] at h
        exact h g1, by omega⟩

/-- **The integer square root**: from `(0, y + 1)`, `K` steps with `y + 1 ≤ 2^K` end at
`(Nat.sqrt y, Nat.sqrt y + 1)`. -/
theorem isq_iter (y K : ℕ) (hK : y + 1 ≤ 2 ^ K) :
    ((isqStep (y : ℤ))^[K] (0, (y : ℤ) + 1)).1 = (Nat.sqrt y : ℤ) := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := isq_inv (y : ℤ) K K le_rfl (0, (y : ℤ) + 1) le_rfl (by simp)
    (by simp only; nlinarith) (by simp only; omega)
    (by have := (Nat.cast_le (α := ℤ)).2 hK; push_cast at this; simp only; linarith)
  generalize (isqStep (y : ℤ))^[K] (0, (y : ℤ) + 1) = t at g0 g1 g2 g3 g4
  obtain ⟨lo, hi⟩ := t
  simp only at g0 g1 g2 g3 g4 ⊢
  rw [Nat.sub_self, pow_zero] at g4
  have hhi : hi = lo + 1 := by omega
  rw [hhi] at g2
  obtain ⟨l, rfl⟩ : ∃ l : ℕ, lo = l := ⟨lo.toNat, by omega⟩
  have e : l = Nat.sqrt y := by
    rw [Nat.eq_sqrt]
    constructor
    · exact_mod_cast g1
    · exact_mod_cast g2
  rw [e]

/-! ### Counting powers of two: `Nat.clog 2` -/

/-- One step `(c, w) ↦ (c + [w < x], 2w)`. -/
def clogStep (x : ℤ) (s : ℤ × ℤ) : ℤ × ℤ := (s.1 + (if s.2 < x then 1 else 0), s.2 * 2)

theorem clog_iter_aux (x : ℕ) : ∀ j : ℕ,
    (clogStep (x : ℤ))^[j] (0, 1) = (((min j (Nat.clog 2 x) : ℕ) : ℤ), ((2 ^ j : ℕ) : ℤ))
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', clog_iter_aux x j]
    unfold clogStep
    simp only
    have hlt : (((2 ^ j : ℕ) : ℤ) < (x : ℤ)) ↔ j < Nat.clog 2 x := by
      rw [Nat.lt_clog_iff_pow_lt (by norm_num)]; exact_mod_cast Iff.rfl
    refine Prod.ext ?_ ?_
    · simp only
      by_cases h : j < Nat.clog 2 x
      · simp only [hlt.2 h, ↓reduceIte]; push_cast; omega
      · simp only [show ¬ (((2 ^ j : ℕ) : ℤ) < (x : ℤ)) from fun h' => h (hlt.1 h'), ↓reduceIte]
        push_cast; omega
    · simp only; push_cast; ring

/-- **`Nat.clog 2 x` by counting**: `K` steps from `(0, 1)` with `x ≤ 2^K`. -/
theorem clog_iter (x K : ℕ) (hK : x ≤ 2 ^ K) :
    ((clogStep (x : ℤ))^[K] (0, 1)).1 = (Nat.clog 2 x : ℤ) := by
  rw [clog_iter_aux]
  simp only
  rw [min_eq_right (Nat.clog_le_of_le_pow hK)]

theorem clog_le_bound (n p : ℕ) : 16384 * (n + p + 1) ≤ 2 ^ (n + p + 15) := by
  have h := Nat.lt_two_pow_self (n := n + p + 1)
  rw [show n + p + 15 = (n + p + 1) + 14 by ring, pow_add]
  have : (2 : ℕ) ^ 14 = 16384 := by norm_num
  rw [this]
  nlinarith

/-- **`rCh` by counting.** -/
theorem rCh_eqI (n p : ℕ) :
    (rCh n p : ℤ) = p + 97 + 2 * ((clogStep ((16384 * (n + p + 1) : ℕ) : ℤ))^[n + p + 15] (0, 1)).1 := by
  rw [clog_iter _ _ (clog_le_bound n p)]
  push_cast
  ring

theorem rCh_le (n p : ℕ) : rCh n p ≤ 2 * n + 3 * p + 127 := by
  have h := Nat.clog_le_of_le_pow (clog_le_bound n p)
  show p + 97 + 2 * Nat.clog 2 (16384 * (n + p + 1)) ≤ _
  omega

/-! ### The dimension of the terminal -/

/-- One schedule step on the integers: `d ↦ d - [256 ≤ d]·⌊d/128⌋`. -/
def schStep (d : ℤ) : ℤ := d - (if 256 ≤ d then 1 else 0) * (d / 128)

theorem schStep_natCast (d : ℕ) : schStep (d : ℤ) = ((scheduleNext d : ℕ) : ℤ) := by
  unfold schStep scheduleNext
  split_ifs <;> omega

theorem schStep_iter (d : ℕ) : ∀ j : ℕ, (fun s : ℤ × ℤ => (schStep s.1, 0))^[j] ((d : ℤ), 0) =
    (((scheduleNext^[j] d : ℕ) : ℤ), if j = 0 then 0 else 0)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', schStep_iter d j, Function.iterate_succ_apply', schStep_natCast]
    simp

theorem scheduleNext_iterate_small {y : ℕ} (hy : y < 256) : ∀ j : ℕ, scheduleNext^[j] y = y
  | 0 => rfl
  | j + 1 => by
    rw [Function.iterate_succ_apply, show scheduleNext y = y by simp [scheduleNext, not_le.2 hy]]
    exact scheduleNext_iterate_small hy j

/-- **The terminal dimension**: `Prm.d₀ n = scheduleNext^[180 n] (2^n)`, and it is below `256`. -/
theorem d0_eq_iter (n : ℕ) : Prm.d₀ n = scheduleNext^[180 * n] (2 ^ n) ∧ Prm.d₀ n < 256 := by
  have hJ : Prm.J n ≤ 180 * n := Nat.find_min' _ (schedule_reaches n)
  have hs : scheduleNext^[Prm.J n] (2 ^ n) < 256 := Nat.find_spec (Prm.schedule_exists n)
  have e : Prm.d₀ n = scheduleNext^[Prm.J n] (2 ^ n) := by
    simp [Prm.d₀, Prm.dim]
  refine ⟨?_, by rw [e]; exact hs⟩
  rw [e, show 180 * n = (180 * n - Prm.J n) + Prm.J n by omega, Function.iterate_add_apply,
    scheduleNext_iterate_small hs]

/-! ### The closed integer forms of the coefficients -/

/-- `(D² - L²)·4^b`, the numerator of `(1 - cosPi106 b ^ 2)·4^b` over `D²`. -/
def cfN (b : ℕ) : ℤ := ((cfD b : ℤ) * (cfD b : ℤ) - cfL b * cfL b) * 4 ^ b

/-- `sin(π/106)` at `b` bits: the integer square root of `⌊(D² - L²)·4^b / D²⌋₊`. -/
def cfS (b : ℕ) : ℕ := Nat.sqrt ((cfN b / ((cfD b * cfD b : ℕ) : ℤ)).toNat)

theorem sinPi106_eqI (b : ℕ) : sinPi106 b = (cfS b : ℚ) / 2 ^ b := by
  have hD : (cfD b : ℚ) ≠ 0 := by unfold cfD; positivity
  have e : (1 - ((cfL b : ℚ) / (cfD b : ℚ)) ^ 2) * 4 ^ b = ((cfN b : ℤ) : ℚ) / ((cfD b * cfD b : ℕ) : ℚ) := by
    unfold cfN
    push_cast
    generalize (cfD b : ℚ) = D at hD ⊢
    field_simp
  unfold sinPi106 Exec.qsqrt cfS
  rw [cosPi106_eqI, e, floorNat_intCast_div]

/-- The numerator `X = 2·√(d 4^b)·S` of `attQ r d` over `4^b`, `b = r + 20`. -/
def cfX (r d : ℕ) : ℕ := 2 * Nat.sqrt (d * 4 ^ (r + 20)) * cfS (r + 20)

theorem attQ_eqI (r d : ℕ) : attQ r d = (cfX r d : ℚ) / ((4 : ℚ) ^ (r + 20)) := by
  unfold attQ cfX
  rw [qsqrt_natCast, sinPi106_eqI]
  have : (4 : ℚ) ^ (r + 20) = 2 ^ (r + 20) * 2 ^ (r + 20) := by
    rw [← mul_pow]; norm_num
  rw [this]
  push_cast
  generalize (Nat.sqrt (d * 4 ^ (r + 20)) : ℚ) = A
  generalize (cfS (r + 20) : ℚ) = S
  generalize hP : (2 : ℚ) ^ (r + 20) = P
  have hP0 : P ≠ 0 := by rw [← hP]; positivity
  field_simp

/-- **`attAE` over the integers.** -/
theorem attAE_eqI (r d : ℕ) :
    attAE r d = (2 * (cfX r d : ℤ) + 2 ^ (r + 40)) / (2 * 2 ^ (r + 40)) := by
  unfold attAE
  rw [attQ_eqI]
  have e : (cfX r d : ℚ) / (4 : ℚ) ^ (r + 20) = ((cfX r d : ℤ) : ℚ) / 2 ^ (r + (r + 40)) := by
    have : (4 : ℚ) ^ (r + 20) = 2 ^ (r + (r + 40)) := by
      rw [show r + (r + 40) = 2 * (r + 20) by ring, pow_mul]; norm_num
    rw [this]; push_cast; rfl
  rw [e, rnd_div_two_pow]

/-- `⌊(1 - attQ²)·4^b⌋₊`, `b = r + 20`. -/
def cfY2 (r d : ℕ) : ℕ :=
  ((4 ^ (r + 20) * 4 ^ (r + 20) - (cfX r d : ℤ) * (cfX r d : ℤ)) / ((4 ^ (r + 20) : ℕ) : ℤ)).toNat

/-- **`attBE` over the integers.** -/
theorem attBE_eqI (r d : ℕ) :
    attBE r d = (2 * (Nat.sqrt (cfY2 r d) : ℤ) + 2 ^ 20) / (2 * 2 ^ 20) := by
  unfold attBE Exec.qsqrt
  rw [attQ_eqI]
  have e1 : (1 - ((cfX r d : ℚ) / (4 : ℚ) ^ (r + 20)) ^ 2) * 4 ^ (r + 20) =
      ((4 ^ (r + 20) * 4 ^ (r + 20) - (cfX r d : ℤ) * (cfX r d : ℤ) : ℤ) : ℚ) / ((4 ^ (r + 20) : ℕ) : ℚ) := by
    push_cast
    generalize (cfX r d : ℚ) = X
    generalize hP : (4 : ℚ) ^ (r + 20) = P
    have hP0 : P ≠ 0 := by rw [← hP]; positivity
    field_simp
  rw [e1, floorNat_intCast_div]
  have h := rnd_div_two_pow r 20 (Nat.sqrt (cfY2 r d) : ℤ)
  push_cast at h
  exact h

/-- **`gvAE` over the integers** (`m = d - k ≥ 1`). -/
theorem gvAE_eqI (r d k : ℕ) :
    gvAE r d k = (2 * (Nat.sqrt (4 ^ (r + 4) / (d - k)) : ℤ) + 2 ^ 4) / (2 * 2 ^ 4) := by
  unfold gvAE Exec.qsqrt
  have e1 : (1 / ((d - k : ℕ) : ℚ)) * 4 ^ (r + 4) = ((4 ^ (r + 4) : ℕ) : ℚ) / ((d - k : ℕ) : ℚ) := by
    push_cast; ring
  rw [e1, Nat.floor_div_eq_div]
  have h := rnd_div_two_pow r 4 (Nat.sqrt (4 ^ (r + 4) / (d - k)) : ℤ)
  push_cast at h
  exact h

/-- **`gvBE` over the integers** (`m = d - k ≥ 1`). -/
theorem gvBE_eqI (r d k : ℕ) (hk : k < d) :
    gvBE r d k = (2 * (Nat.sqrt ((d - k - 1) * 4 ^ (r + 4) / (d - k)) : ℤ) + 2 ^ 4) / (2 * 2 ^ 4) := by
  unfold gvBE Exec.qsqrt
  have e1 : ((((d - k : ℕ) : ℚ) - 1) / ((d - k : ℕ) : ℚ)) * 4 ^ (r + 4) =
      (((d - k - 1) * 4 ^ (r + 4) : ℕ) : ℚ) / ((d - k : ℕ) : ℚ) := by
    have : ((d - k - 1 : ℕ) : ℚ) = ((d - k : ℕ) : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    push_cast [this]; ring
  rw [e1, Nat.floor_div_eq_div]
  have h := rnd_div_two_pow r 4 (Nat.sqrt ((d - k - 1) * 4 ^ (r + 4) / (d - k)) : ℤ)
  push_cast at h
  exact h

end CfT

end GenA2

end RS

end Refined

end LinearQuerySynthesis

