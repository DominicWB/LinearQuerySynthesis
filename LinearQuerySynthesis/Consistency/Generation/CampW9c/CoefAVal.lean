import LinearQuerySynthesis.Refined.WBnd
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefBlkA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.CoefA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.Scale

/-!
# The values of the amplitude-coefficient block `CfA.CoefA`

* `CfA.CIn`: the inputs of the block `CfA.CoefA W q r Kh pd px py pm o`: a fixed point, the length
  `d ≤ 2^q`, the amplitude numerators `X`, `Y` on the words `px`, `py` with `|X|, |Y| ≤ 2^E`, bits on
  the mask words, `q < 2^{K_h}`, and the word length `4 r + 2 q + 2 E + 3 K_h + 12 < W - 1`.
* **`CIn.phase_val`**: the two phase words are `Coeffs.phaseCoeffs r X (-Y)` (cosine and minus
  sine numerators of `(X + iY)/|X + iY|` at scale `2^r`; the default `(2^r, 0)` at `X = Y = 0`),
  Appendix H.5, “Roots of unity and state preparation data” ("dividing its real and imaginary parts by its modulus gives
  the two coefficients of its phase; a zero entry receives the fixed default").
* **`CIn.par_val`**: the parity word is `∑_i (coefFieldsXY Kh r d X Y)_i m_i`;
  **`CIn.par_valA`**: for an entry that is a positive multiple of the numerators `CoefA.numXY z`
  of an amplitude `z`, it is the parity of `CoefA.coefFieldsA Kh r d z` (the gate fields of the
  amplitude-coefficient word `CoefA.cwA`).
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CfA

open SLC SLC.WExp XC Exec CfB

/-! ### The phase coefficients and the fields -/

/-- The gate fields of a record of length `d` whose amplitude has the integer numerators `(X, Y)`:
the flag fields of `d`, and the phase fields `Coeffs.phaseCoeffs r X (-Y)` (as `CoefR.coefW`). -/
def coefFieldsXY (Kh r d : ℕ) (X Y : ℤ) : Fin (CoefR.KC Kh r) → ZMod 2 :=
  CoefR.coefW Kh r (flagH d) (CoefR.flagCN r d) (CoefR.flagSN r d)
    (Coeffs.phaseCoeffs r X (-Y)).1 (Coeffs.phaseCoeffs r X (-Y)).2

/-- The value of field `f`: the flag cosine, the flag sine, the phase cosine, the phase sine. -/
def fV (r d : ℕ) (X Y : ℤ) (f : ℕ) : ℤ :=
  if f = 0 then (CoefR.flagCN r d : ℤ) else if f = 1 then (CoefR.flagSN r d : ℤ)
  else if f = 2 then (Coeffs.phaseCoeffs r X (-Y)).1 else (Coeffs.phaseCoeffs r X (-Y)).2

/-- The phase coefficients are at most `2^r` in absolute value, for every `X`, `Y` (the default at
`X = Y = 0` included). -/
theorem phaseCoeffs_natAbs_le (r : ℕ) (X Y : ℤ) :
    (Coeffs.phaseCoeffs r X Y).1.natAbs ≤ 2 ^ r ∧ (Coeffs.phaseCoeffs r X Y).2.natAbs ≤ 2 ^ r := by
  by_cases h : X ≠ 0 ∨ Y ≠ 0
  · obtain ⟨-, -, h3, h4⟩ := Coeffs.phaseCoeffs_spec r h
    exact ⟨h3, h4⟩
  · simp only [not_or, not_not] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [Coeffs.phaseCoeffs]

/-- **The phase coefficients of two positive multiples of one pair agree**: `c (X, Y) = c' (X', Y')`
with `c, c' > 0` (from `CoefA.phaseCoeffs_mul`). -/
theorem phaseCoeffs_eq (r : ℕ) {c c' : ℤ} (hc : 0 < c) (hc' : 0 < c') {X Y X' Y' : ℤ}
    (hX : c * X = c' * X') (hY : c * Y = c' * Y') :
    Coeffs.phaseCoeffs r X (-Y) = Coeffs.phaseCoeffs r X' (-Y') := by
  rw [← Refined.CoefA.phaseCoeffs_mul r hc, ← Refined.CoefA.phaseCoeffs_mul r hc' X' (-Y'),
    show c * -Y = -(c * Y) by ring, show c' * -Y' = -(c' * Y') by ring, hX, hY]

theorem coefFieldsXY_eq (Kh r d : ℕ) {c c' : ℤ} (hc : 0 < c) (hc' : 0 < c') {X Y X' Y' : ℤ}
    (hX : c * X = c' * X') (hY : c * Y = c' * Y') :
    coefFieldsXY Kh r d X Y = coefFieldsXY Kh r d X' Y' := by
  unfold coefFieldsXY
  rw [phaseCoeffs_eq r hc hc' hX hY]

/-- On the numerators of an amplitude, the fields are those of the amplitude-coefficient word. -/
theorem coefFieldsXY_numXY (Kh r d : ℕ) (z : QC) :
    coefFieldsXY Kh r d (Refined.CoefA.numXY z).1 (Refined.CoefA.numXY z).2 =
      Refined.CoefA.coefFieldsA Kh r d z := rfl

/-! ### The inputs of the block -/

/-- **The inputs of the amplitude-coefficient block** `CfA.CoefA W q r Kh pd px py pm o`: a fixed
point of the block with the length `d` and the amplitude numerators `X`, `Y` on their words,
`|X|, |Y| ≤ 2^E`, bits on the mask words, the width field long enough, and the word length (linear
in `r + q + E + K_h`; no residue width). -/
structure CIn (W q r Kh E : ℕ) (pd px py pm o : ℕ) (G : ℕ → ℤ) (d : ℕ) (X Y : ℤ) : Prop where
  fix : XIsFix (CoefA W q r Kh pd px py pm o) G o
  hd : G pd = d
  hx : G px = X
  hy : G py = Y
  hdQ : d ≤ 2 ^ q
  hXb : X.natAbs ≤ 2 ^ E
  hYb : Y.natAbs ≤ 2 ^ E
  hm : ∀ i < Kh + CoefR.KF r, G (pm + i) = 0 ∨ G (pm + i) = 1
  hKh : q < 2 ^ Kh
  hW : 4 * r + 2 * q + 2 * E + 3 * Kh + 12 < W - 1

/-- The word-length condition of `CIn` follows from the design's terminal term
(`WireTA.WTA`: `4 (r + E + 3) + 2 r + 3 q + 3 K_h + 60 < W - 1`, with `E = e_T + 1`). -/
theorem hW_of_design {W q r Kh E : ℕ}
    (h : 4 * (r + E + 3) + 2 * r + 3 * q + 3 * Kh + 60 < W - 1) :
    4 * r + 2 * q + 2 * E + 3 * Kh + 12 < W - 1 := by omega

namespace CIn

variable {W q r Kh E : ℕ} {pd px py pm o : ℕ} {G : ℕ → ℤ} {d : ℕ} {X Y : ℤ}
  (S : CIn W q r Kh E pd px py pm o G d X Y)
include S

theorem fix0 : XIsFix (List.ofFn (fun u : Fin (nF q) => flE W q r pd o u) ++
    List.ofFn (fun u : Fin 13 => phE W q r px py o u) ++
    List.ofFn (fun u : Fin 8 => sgE W q o u) ++
    [parE q r Kh pm o]) G o := S.fix

theorem fixF (u : ℕ) (hu : u < q + 13) : G (o + u) = (flE W q r pd o u).eval G := by
  have h := S.fix0.left.left.left
  exact h.ofFn ⟨u, hu⟩

theorem fixQ (i : ℕ) (hi : i < 13) : G (o + q + i) = (flE W q r pd o (q + i)).eval G := by
  rw [Nat.add_assoc]; exact S.fixF (q + i) (by omega)

theorem fixPh (u : ℕ) (hu : u < 13) : G (oP q o + u) = (phE W q r px py o u).eval G := by
  have h := S.fix0.left.left.right
  rw [List.length_ofFn] at h
  have := h.ofFn ⟨u, hu⟩
  simpa [Nat.add_assoc] using this

theorem fixS (u : ℕ) (hu : u < 8) : G (os q o + u) = (sgE W q o u).eval G := by
  have h := S.fix0.left.right
  rw [List.length_append, List.length_ofFn, List.length_ofFn] at h
  have := h.ofFn ⟨u, hu⟩
  simpa [Nat.add_assoc] using this

theorem fixP : G (pP q o) = (parE q r Kh pm o).eval G := by
  have h := S.fix0.right
  simp only [List.length_append, List.length_ofFn] at h
  have := h 0 (by simp)
  simpa [Nat.add_assoc] using this

theorem pow_lt (κ : ℕ) (hk : κ ≤ 4 * r + 2 * q + 2 * E + 3 * Kh + 11) :
    (2 : ℤ) ^ κ < 2 ^ (W - 1) :=
  pow_lt_pow_right₀ (by norm_num) (by have := S.hW; omega)

theorem inR {x : ℤ} {κ : ℕ} (h : x.natAbs ≤ 2 ^ κ) (hk : κ ≤ 4 * r + 2 * q + 2 * E + 3 * Kh + 11) :
    InRange W x := by
  have h3 : ((x.natAbs : ℕ) : ℤ) ≤ 2 ^ κ := by exact_mod_cast h
  rw [Int.natCast_natAbs] at h3
  have h4 := S.pow_lt κ hk
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) (lt_of_le_of_lt h3 h4)

theorem inRA {x : ℤ} {κ : ℕ} (h : |x| ≤ 2 ^ κ) (hk : κ ≤ 4 * r + 2 * q + 2 * E + 3 * Kh + 11) :
    InRange W x := by
  have h4 := S.pow_lt κ hk
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) (lt_of_le_of_lt h h4)



/-- The comparisons `[2^u ≤ d - 1]`. -/
theorem cmp {u : ℕ} (hu : u < q + 1) : G (o + u) = if u < flagH d then 1 else 0 := by
  rw [S.fixF u (by omega), flE, ite_eq_left hu]
  simp only [XE.eval]
  have hev : (sub (sub (var pd) (cst 1)) (cst (2 ^ u))).eval G = (d : ℤ) - 1 - 2 ^ u := by
    simp only [eval, S.hd]
  have hq : 2 ^ u ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hR : InRange W ((sub (sub (var pd) (cst 1)) (cst (2 ^ u))).eval G) := by
    rw [hev]
    refine S.inRA (κ := q + 2) ?_ (by omega)
    have hdQ := S.hdQ
    have h1 : (d : ℤ) ≤ 2 ^ q := by exact_mod_cast hdQ
    have h2 : (2 : ℤ) ^ u ≤ 2 ^ q := by exact_mod_cast hq
    have h3 : (0 : ℤ) < 2 ^ u := by positivity
    rw [abs_le, pow_add]
    constructor <;> nlinarith
  have key : (0 ≤ (d : ℤ) - 1 - 2 ^ u) ↔ u < flagH d := by
    rw [flagH, Nat.lt_size]
    constructor
    · intro h
      have : (2 ^ u : ℤ) + 1 ≤ d := by linarith
      have : 2 ^ u + 1 ≤ d := by exact_mod_cast this
      omega
    · intro h
      have : 2 ^ u + 1 ≤ d := by
        have := Nat.one_le_two_pow (n := u)
        omega
      have : (2 ^ u : ℤ) + 1 ≤ d := by exact_mod_cast this
      linarith
  by_cases hc : u < flagH d
  · rw [ite_eq_left hc, AngC.geZ_one hR (by rw [hev]; exact key.2 hc)]
  · rw [ite_eq_right hc, AngC.geZ_zero hR (by rw [hev]; exact not_le.1 (fun h => hc (key.1 h)))]

theorem flagH_le' : flagH d ≤ q := flagH_le S.hdQ

/-- **The width** `h = flagH d`. -/
theorem h_val : G (o + q + 1) = (flagH d : ℤ) := by
  rw [S.fixQ 1 (by norm_num), flE, ite_eq_right (by omega), ite_eq_left rfl]
  simp only [XE.eval]
  rw [sumF_eval]
  have e : ∀ u ∈ Finset.range (q + 1), (var (o + u)).eval G =
      (((if u < flagH d then 1 else 0 : ℕ)) : ℤ) := fun u hu => by
    simp only [eval]
    rw [S.cmp (Finset.mem_range.1 hu)]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, _root_.LinearQuerySynthesis.Refined.CfB.CIn.sum_ind_one]
  have := S.flagH_le'
  congr 1; omega

/-- **The power** `2^h`. -/
theorem p2_val : G (o + q + 2) = ((2 ^ flagH d : ℕ) : ℤ) := by
  rw [S.fixQ 2 (by norm_num), flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [XE.eval, eval]
  rw [sumF_eval]
  have e : ∀ u ∈ Finset.range (q + 1), (mul (var (o + u)) (cst (2 ^ u))).eval G =
      (((if u < flagH d then 2 ^ u else 0 : ℕ)) : ℤ) := fun u hu => by
    simp only [eval]
    rw [S.cmp (Finset.mem_range.1 hu)]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, _root_.LinearQuerySynthesis.Refined.CfB.CIn.sum_ind_pow]
  have := S.flagH_le'
  rw [show min (q + 1) (flagH d) = flagH d by omega]
  have := Nat.one_le_two_pow (n := flagH d)
  push_cast [Nat.cast_sub this]
  ring

/-- `[d ≥ 1]`. -/
theorem g_val : G (o + q + 3) = if 1 ≤ d then 1 else 0 := by
  rw [S.fixQ 3 (by norm_num), flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  simp only [XE.eval]
  have hev : (sub (var pd) (cst 1)).eval G = (d : ℤ) - 1 := by simp only [eval, S.hd]
  have hR : InRange W ((sub (var pd) (cst 1)).eval G) := by
    rw [hev]
    refine S.inRA (κ := q + 1) ?_ (by omega)
    have hdQ := S.hdQ
    have h1 : (d : ℤ) ≤ 2 ^ q := by exact_mod_cast hdQ
    have h3 : (1 : ℤ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    rw [abs_le, pow_succ]
    constructor <;> linarith
  by_cases hd1 : 1 ≤ d
  · have h1 : (0 : ℤ) ≤ (d : ℤ) - 1 := by
      have : (1 : ℤ) ≤ d := by exact_mod_cast hd1
      linarith
    rw [ite_eq_left hd1, AngC.geZ_one hR (by rw [hev]; exact h1)]
  · have h0 : (d : ℤ) - 1 < 0 := by
      have : d = 0 := by omega
      subst this; norm_num
    rw [ite_eq_right hd1, AngC.geZ_zero hR (by rw [hev]; exact h0)]

/-- The divisor `4d`, or `1` for `d = 0`. -/
theorem dv_val : G (o + q + 4) = if 1 ≤ d then 4 * (d : ℤ) else 1 := by
  rw [S.fixQ 4 (by norm_num), flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  simp only [XE.eval, eval, S.hd, S.g_val]
  split_ifs with h
  · ring
  · have : d = 0 := by omega
    subst this
    simp

theorem ns_val : G (o + q + 5) = 4 ^ r * ((2 ^ flagH d : ℕ) : ℤ) := by
  rw [S.fixQ 5 (by norm_num), flE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [XE.eval, eval, S.p2_val]

theorem nc_val : G (o + q + 9) = 4 ^ r * (if 1 ≤ d then 4 * (d : ℤ) - 2 ^ flagH d else 0) := by
  rw [S.fixQ 9 (by norm_num), flE]
  simp only [show ¬ (q + 9 < q + 1) by omega, show ¬ (q + 9 = q + 1) by omega,
    show ¬ (q + 9 = q + 2) by omega, show ¬ (q + 9 = q + 3) by omega,
    show ¬ (q + 9 = q + 4) by omega, show ¬ (q + 9 = q + 5) by omega,
    show ¬ (q + 9 = q + 6) by omega, show ¬ (q + 9 = q + 7) by omega,
    show ¬ (q + 9 = q + 8) by omega, ite_false, ite_true]
  simp only [XE.eval, eval, S.hd, S.g_val, S.p2_val]
  split_ifs <;> push_cast <;> ring


/-- **The flag sine numerator.** -/
theorem bF_val : G (o + q + 8) = (CoefR.flagSN r d : ℤ) := by
  have e6 := S.fixF (q + 6) (by omega)
  have e7 := S.fixF (q + 7) (by omega)
  have e8 := S.fixF (q + 8) (by omega)
  simp only [flE, show ¬ (q + 6 < q + 1) by omega, show ¬ (q + 6 = q + 1) by omega,
    show ¬ (q + 6 = q + 2) by omega, show ¬ (q + 6 = q + 3) by omega,
    show ¬ (q + 6 = q + 4) by omega, show ¬ (q + 6 = q + 5) by omega, ite_false, ite_true,
    XE.eval] at e6
  simp only [flE, show ¬ (q + 7 < q + 1) by omega, show ¬ (q + 7 = q + 1) by omega,
    show ¬ (q + 7 = q + 2) by omega, show ¬ (q + 7 = q + 3) by omega,
    show ¬ (q + 7 = q + 4) by omega, show ¬ (q + 7 = q + 5) by omega,
    show ¬ (q + 7 = q + 6) by omega, ite_false, ite_true, XE.eval] at e7
  simp only [flE, show ¬ (q + 8 < q + 1) by omega, show ¬ (q + 8 = q + 1) by omega,
    show ¬ (q + 8 = q + 2) by omega, show ¬ (q + 8 = q + 3) by omega,
    show ¬ (q + 8 = q + 4) by omega, show ¬ (q + 8 = q + 5) by omega,
    show ¬ (q + 8 = q + 6) by omega, show ¬ (q + 8 = q + 7) by omega, ite_false, ite_true,
    XE.eval, eval] at e8
  rw [show o + (q + 8) = o + q + 8 by ring] at e8
  rw [e8, S.g_val, show o + q + 7 = o + (q + 7) by ring, e7,
    show o + q + 6 = o + (q + 6) by ring, e6, S.ns_val, S.dv_val]
  unfold CoefR.flagSN Coeffs.sqrtRatio
  by_cases hd1 : 1 ≤ d
  · rw [ite_eq_left hd1, ite_eq_left hd1, ite_eq_right (by omega), one_mul]
    have e4 : (4 : ℤ) ^ r * ((2 ^ flagH d : ℕ) : ℤ) = ((2 ^ (2 * r) * 2 ^ flagH d : ℕ) : ℤ) := by
      rw [pow_mul]; push_cast; ring
    rw [e4, show (4 : ℤ) * (d : ℤ) = ((4 * d : ℕ) : ℤ) by push_cast; ring, _root_.LinearQuerySynthesis.Refined.CfB.CIn.sqrt_div_eq]
  · rw [ite_eq_right hd1, ite_eq_right hd1, ite_eq_left (by omega), zero_mul]
    rfl

/-- **The flag cosine numerator.** -/
theorem aF_val : G (o + q + 12) = (CoefR.flagCN r d : ℤ) := by
  have e10 := S.fixF (q + 10) (by omega)
  have e11 := S.fixF (q + 11) (by omega)
  have e12 := S.fixF (q + 12) (by omega)
  simp only [flE, show ¬ (q + 10 < q + 1) by omega, show ¬ (q + 10 = q + 1) by omega,
    show ¬ (q + 10 = q + 2) by omega, show ¬ (q + 10 = q + 3) by omega,
    show ¬ (q + 10 = q + 4) by omega, show ¬ (q + 10 = q + 5) by omega,
    show ¬ (q + 10 = q + 6) by omega, show ¬ (q + 10 = q + 7) by omega,
    show ¬ (q + 10 = q + 8) by omega, show ¬ (q + 10 = q + 9) by omega, ite_false, ite_true,
    XE.eval] at e10
  simp only [flE, show ¬ (q + 11 < q + 1) by omega, show ¬ (q + 11 = q + 1) by omega,
    show ¬ (q + 11 = q + 2) by omega, show ¬ (q + 11 = q + 3) by omega,
    show ¬ (q + 11 = q + 4) by omega, show ¬ (q + 11 = q + 5) by omega,
    show ¬ (q + 11 = q + 6) by omega, show ¬ (q + 11 = q + 7) by omega,
    show ¬ (q + 11 = q + 8) by omega, show ¬ (q + 11 = q + 9) by omega,
    show ¬ (q + 11 = q + 10) by omega, ite_false, ite_true, XE.eval] at e11
  simp only [flE, show ¬ (q + 12 < q + 1) by omega, show ¬ (q + 12 = q + 1) by omega,
    show ¬ (q + 12 = q + 2) by omega, show ¬ (q + 12 = q + 3) by omega,
    show ¬ (q + 12 = q + 4) by omega, show ¬ (q + 12 = q + 5) by omega,
    show ¬ (q + 12 = q + 6) by omega, show ¬ (q + 12 = q + 7) by omega,
    show ¬ (q + 12 = q + 8) by omega, show ¬ (q + 12 = q + 9) by omega,
    show ¬ (q + 12 = q + 10) by omega, show ¬ (q + 12 = q + 11) by omega, ite_false,
    XE.eval, eval] at e12
  rw [show o + (q + 12) = o + q + 12 by ring] at e12
  rw [e12, S.g_val, show o + q + 11 = o + (q + 11) by ring, e11,
    show o + q + 10 = o + (q + 10) by ring, e10, S.nc_val, S.dv_val]
  unfold CoefR.flagCN Coeffs.sqrtRatio
  by_cases hd1 : 1 ≤ d
  · rw [ite_eq_left hd1, ite_eq_left hd1, ite_eq_left hd1, ite_eq_right (by omega), one_mul,
      sub_self, zero_mul, add_zero]
    have h1 := two_pow_flagH_lt hd1
    have e4 : (4 : ℤ) ^ r * (4 * (d : ℤ) - 2 ^ flagH d) =
        ((2 ^ (2 * r) * (4 * d - 2 ^ flagH d) : ℕ) : ℤ) := by
      rw [pow_mul]; push_cast [show 2 ^ flagH d ≤ 4 * d by omega]; ring
    rw [e4, show (4 : ℤ) * (d : ℤ) = ((4 * d : ℕ) : ℤ) by push_cast; ring, _root_.LinearQuerySynthesis.Refined.CfB.CIn.sqrt_div_eq]
  · rw [ite_eq_right hd1, ite_eq_right hd1, ite_eq_right hd1, ite_eq_left (by omega), zero_mul]
    push_cast; ring


/-! ### The phase words -/

omit S in
theorem natAbs_sq_eq (Z : ℤ) : ((Z.natAbs ^ 2 : ℕ) : ℤ) = Z * Z := by
  rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs, sq]

omit S in
theorem nsq_cast (X Y : ℤ) : ((X.natAbs ^ 2 + Y.natAbs ^ 2 : ℕ) : ℤ) = X * X + Y * Y := by
  rw [Nat.cast_add, natAbs_sq_eq, natAbs_sq_eq]

omit S in
theorem nsq_iff (X Y : ℤ) : X.natAbs ^ 2 + Y.natAbs ^ 2 = 0 ↔ X * X + Y * Y = 0 := by
  rw [← nsq_cast, Nat.cast_eq_zero]

omit S in
theorem mul_self_bd {Z : ℤ} {E : ℕ} (h : Z.natAbs ≤ 2 ^ E) :
    0 ≤ Z * Z ∧ Z * Z ≤ 2 ^ (2 * E) := by
  refine ⟨mul_self_nonneg Z, ?_⟩
  have h1 : |Z| ≤ 2 ^ E := by rw [Int.abs_eq_natAbs]; exact_mod_cast h
  rw [← abs_mul_abs_self Z, show 2 * E = E + E by ring, pow_add]
  exact mul_le_mul h1 h1 (abs_nonneg _) (by positivity)

omit S in
theorem zero_of_sum {X Y : ℤ} (h : X * X + Y * Y = 0) : X = 0 ∧ Y = 0 := by
  have h1 := mul_self_nonneg X
  have h2 := mul_self_nonneg Y
  exact ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith)⟩

omit S in
/-- The quotient words: `⌊4^r Z² / (X² + Y² + [X² + Y² = 0])⌋` is the natural quotient of
`Coeffs.sqrtRatio` (both `0` at `X = Y = 0`). -/
theorem quot_eq (r : ℕ) (X Y Z : ℤ) (hZ : Z = X ∨ Z = Y) :
    4 ^ r * (Z * Z) / (X * X + Y * Y + (if X * X + Y * Y = 0 then 1 else 0)) =
      ((2 ^ (2 * r) * Z.natAbs ^ 2 / (X.natAbs ^ 2 + Y.natAbs ^ 2) : ℕ) : ℤ) := by
  by_cases h0 : X * X + Y * Y = 0
  · obtain ⟨rfl, rfl⟩ := zero_of_sum h0
    rcases hZ with rfl | rfl <;> simp
  · have e1 : (4 : ℤ) ^ r * (Z * Z) = ((2 ^ (2 * r) * Z.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_mul, natAbs_sq_eq, Nat.cast_pow, Nat.cast_ofNat, pow_mul]; norm_num
    rw [ite_eq_right h0, add_zero, e1, ← nsq_cast]
    norm_cast

theorem bd_X : |G px| ≤ 2 ^ E := by
  rw [S.hx, Int.abs_eq_natAbs]; exact_mod_cast S.hXb

theorem bd_Y : |G py| ≤ 2 ^ E := by
  rw [S.hy, Int.abs_eq_natAbs]; exact_mod_cast S.hYb

/-- `N = X² + Y²`. -/
theorem n_val : G (oP q o) = X * X + Y * Y := by
  have h := S.fixPh 0 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval, add_zero, S.hx, S.hy] at h
  exact h

theorem bd_n : 0 ≤ G (oP q o) ∧ G (oP q o) ≤ 2 ^ (2 * E + 1) := by
  obtain ⟨a0, a1⟩ := mul_self_bd S.hXb
  obtain ⟨b0, b1⟩ := mul_self_bd S.hYb
  rw [S.n_val, pow_succ]
  constructor <;> linarith

/-- `[N = 0]`. -/
theorem z_val : G (oP q o + 1) = if X * X + Y * Y = 0 then 1 else 0 := by
  have h := S.fixPh 1 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval] at h
  have hev : (sub (cst 0) (var (oP q o))).eval G = -(X * X + Y * Y) := by
    simp only [eval, S.n_val]; ring
  have hn : 0 ≤ X * X + Y * Y := add_nonneg (mul_self_nonneg X) (mul_self_nonneg Y)
  have hR : InRange W ((sub (cst 0) (var (oP q o))).eval G) := by
    rw [hev]
    refine S.inRA (κ := 2 * E + 1) ?_ (by omega)
    have hb := S.bd_n
    rw [S.n_val] at hb
    rw [abs_neg, abs_of_nonneg hn]
    exact hb.2
  rw [h, eval_geZ G _ hR, hev]
  by_cases h0 : X * X + Y * Y = 0
  · rw [ite_eq_left h0, ite_eq_left (by rw [h0, neg_zero])]
  · rw [ite_eq_right h0, ite_eq_right (fun hc => h0 (le_antisymm (by linarith) hn))]

theorem z01 : G (oP q o + 1) = 0 ∨ G (oP q o + 1) = 1 := by
  rw [S.z_val]; split_ifs <;> simp

/-- The divisor `N + [N = 0]`. -/
theorem m_val : G (oP q o + 2) = X * X + Y * Y + (if X * X + Y * Y = 0 then 1 else 0) := by
  have h := S.fixPh 2 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval] at h
  rw [h, S.n_val, S.z_val]

theorem bd_m : 1 ≤ G (oP q o + 2) ∧ G (oP q o + 2) ≤ 2 ^ (2 * E + 1) := by
  have hb := S.bd_n
  rw [S.n_val] at hb
  have h1 : (1 : ℤ) ≤ 2 ^ (2 * E + 1) := one_le_pow₀ (by norm_num)
  rw [S.m_val]
  by_cases h0 : X * X + Y * Y = 0
  · rw [ite_eq_left h0, h0]; constructor <;> linarith
  · rw [ite_eq_right h0, add_zero]
    refine ⟨?_, hb.2⟩
    rcases lt_or_eq_of_le hb.1 with h | h
    · have := Int.add_one_le_of_lt h
      linarith
    · exact absurd h.symm h0

/-- `4^r X²`. -/
theorem x2_val : G (oP q o + 3) = 4 ^ r * (X * X) := by
  have h := S.fixPh 3 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval, S.hx] at h
  exact h

theorem qx_raw : G (oP q o + 4) = G (oP q o + 3) / G (oP q o + 2) := by
  have h := S.fixPh 4 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval] at h
  exact h

theorem sx_raw : G (oP q o + 5) = (Nat.sqrt (G (oP q o + 4)).toNat : ℤ) := by
  have h := S.fixPh 5 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval] at h
  exact h

theorem qx_val : G (oP q o + 4) =
    ((2 ^ (2 * r) * X.natAbs ^ 2 / (X.natAbs ^ 2 + Y.natAbs ^ 2) : ℕ) : ℤ) := by
  rw [S.qx_raw, S.x2_val, S.m_val]
  exact quot_eq r X Y X (Or.inl rfl)

/-- The root of the cosine quotient: `Coeffs.sqrtRatio r |X|² (|X|² + |Y|²)`. -/
theorem sx_val : G (oP q o + 5) =
    (Coeffs.sqrtRatio r (X.natAbs ^ 2) (X.natAbs ^ 2 + Y.natAbs ^ 2) : ℤ) := by
  rw [S.sx_raw, S.qx_val, Int.toNat_natCast]
  rfl

/-- The sign of `X` (`Coeffs.sgnI`). -/
theorem sgx_val : G (oP q o + 6) = Coeffs.sgnI X := by
  have h := S.fixPh 6 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval] at h
  have hev : (sub (cst (-1)) (var px)).eval G = -1 - X := by simp only [eval, S.hx]
  have hR : InRange W ((sub (cst (-1)) (var px)).eval G) := by
    rw [hev]
    refine S.inRA (κ := E + 1) ?_ (by omega)
    have hb := S.bd_X
    rw [S.hx] at hb
    have h1 : (1 : ℤ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
    rw [abs_le] at hb ⊢
    rw [pow_succ]
    constructor <;> linarith [hb.1, hb.2]
  rw [h, eval_geZ G _ hR, hev]
  unfold Coeffs.sgnI
  by_cases hX : X < 0
  · rw [ite_eq_left (by omega), ite_eq_left hX]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right hX]; norm_num

/-- **The cosine numerator** `(Coeffs.phaseCoeffs r X (-Y)).1`. -/
theorem aP_val : G (oP q o + 7) = (Coeffs.phaseCoeffs r X (-Y)).1 := by
  have h := S.fixPh 7 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval] at h
  rw [h, S.z_val, S.sgx_val, S.sx_val]
  unfold Coeffs.phaseCoeffs
  rw [Int.natAbs_neg]
  by_cases h0 : X * X + Y * Y = 0
  · rw [ite_eq_left h0, ite_eq_left ((nsq_iff X Y).2 h0)]
    simp
  · rw [ite_eq_right h0, ite_eq_right (fun hc => h0 ((nsq_iff X Y).1 hc))]
    simp

/-- `4^r Y²`. -/
theorem y2_val : G (oP q o + 8) = 4 ^ r * (Y * Y) := by
  have h := S.fixPh 8 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval, S.hy] at h
  exact h

theorem qy_raw : G (oP q o + 9) = G (oP q o + 8) / G (oP q o + 2) := by
  have h := S.fixPh 9 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval] at h
  exact h

theorem sy_raw : G (oP q o + 10) = (Nat.sqrt (G (oP q o + 9)).toNat : ℤ) := by
  have h := S.fixPh 10 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval] at h
  exact h

theorem qy_val : G (oP q o + 9) =
    ((2 ^ (2 * r) * Y.natAbs ^ 2 / (X.natAbs ^ 2 + Y.natAbs ^ 2) : ℕ) : ℤ) := by
  rw [S.qy_raw, S.y2_val, S.m_val]
  exact quot_eq r X Y Y (Or.inr rfl)

/-- The root of the sine quotient: `Coeffs.sqrtRatio r |Y|² (|X|² + |Y|²)`. -/
theorem sy_val : G (oP q o + 10) =
    (Coeffs.sqrtRatio r (Y.natAbs ^ 2) (X.natAbs ^ 2 + Y.natAbs ^ 2) : ℤ) := by
  rw [S.sy_raw, S.qy_val, Int.toNat_natCast]
  rfl

/-- The sign of `-Y`. -/
theorem sgy_val : G (oP q o + 11) = Coeffs.sgnI (-Y) := by
  have h := S.fixPh 11 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval] at h
  have hev : (sub (var py) (cst 1)).eval G = Y - 1 := by simp only [eval, S.hy]
  have hR : InRange W ((sub (var py) (cst 1)).eval G) := by
    rw [hev]
    refine S.inRA (κ := E + 1) ?_ (by omega)
    have hb := S.bd_Y
    rw [S.hy] at hb
    have h1 : (1 : ℤ) ≤ 2 ^ E := one_le_pow₀ (by norm_num)
    rw [abs_le] at hb ⊢
    rw [pow_succ]
    constructor <;> linarith [hb.1, hb.2]
  rw [h, eval_geZ G _ hR, hev]
  unfold Coeffs.sgnI
  by_cases hY : 1 ≤ Y
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; norm_num
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; norm_num

/-- **The sine numerator** `(Coeffs.phaseCoeffs r X (-Y)).2`. -/
theorem bP_val : G (oP q o + 12) = (Coeffs.phaseCoeffs r X (-Y)).2 := by
  have h := S.fixPh 12 (by norm_num)
  simp only [phE, reduceIte, Nat.reduceEqDiff, XE.eval, eval] at h
  rw [h, S.z_val, S.sgy_val, S.sy_val]
  unfold Coeffs.phaseCoeffs
  rw [Int.natAbs_neg]
  by_cases h0 : X * X + Y * Y = 0
  · rw [ite_eq_left h0, ite_eq_left ((nsq_iff X Y).2 h0)]
    simp
  · rw [ite_eq_right h0, ite_eq_right (fun hc => h0 ((nsq_iff X Y).1 hc))]
    simp

/-- **The phase words are the phase coefficients of the amplitude numerators**
(Appendix H.5, “Roots of unity and state preparation data”): cosine and minus sine of `(X + iY)/|X + iY|` at scale
`2^r`, the default `(2^r, 0)` at `X = Y = 0` (`Coeffs.phaseCoeffs r X (-Y)`). -/
theorem phase_val : G (oP q o + 7) = (Coeffs.phaseCoeffs r X (-Y)).1 ∧
    G (oP q o + 12) = (Coeffs.phaseCoeffs r X (-Y)).2 := ⟨S.aP_val, S.bP_val⟩

/-- **The phase words on a positive multiple of the numerators of an amplitude `z`** are
`CoefA.phA r z` (the record coefficients of `CoefA.cwA`). -/
theorem phase_valA (z : QC) {c c' : ℤ} (hc : 0 < c) (hc' : 0 < c')
    (hX : c * X = c' * (Refined.CoefA.numXY z).1) (hY : c * Y = c' * (Refined.CoefA.numXY z).2) :
    G (oP q o + 7) = (Refined.CoefA.phA r z).1 ∧ G (oP q o + 12) = (Refined.CoefA.phA r z).2 := by
  have e : Refined.CoefA.phA r z = Coeffs.phaseCoeffs r X (-Y) :=
    (phaseCoeffs_eq r hc hc' hX hY).symm
  rw [e]
  exact S.phase_val

/-! ### The values of the fields, the signs and the parity -/

theorem fV_bd {f : ℕ} (hf : f < 4) : (fV r d X Y f).natAbs ≤ 2 ^ r := by
  unfold fV
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using CoefR.flagCN_le r d
  · simpa using CoefR.flagSN_le r d
  · simpa using (phaseCoeffs_natAbs_le r X (-Y)).1
  · simpa using (phaseCoeffs_natAbs_le r X (-Y)).2

theorem vPos_val {f : ℕ} (hf : f < 4) : G (vPos q o f) = fV r d X Y f := by
  unfold vPos fV
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [ite_true]; exact S.aF_val
  · simp only [show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]; exact S.bF_val
  · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]
    exact S.aP_val
  · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ite_false]
    exact S.bP_val

/-- **The signs** `[v_f < 0]`. -/
theorem ng_val {f : ℕ} (hf : f < 4) :
    G (os q o + 2 * f) = if fV r d X Y f < 0 then 1 else 0 := by
  have h := S.fixS (2 * f) (by omega)
  rw [h, sgE, ite_eq_left (by omega)]
  simp only [XE.eval]
  rw [show 2 * f / 2 = f by omega]
  have hev : (sub (cst (-1)) (var (vPos q o f))).eval G = -1 - fV r d X Y f := by
    simp only [eval, S.vPos_val hf]
  have hR : InRange W ((sub (cst (-1)) (var (vPos q o f))).eval G) := by
    rw [hev]
    refine S.inR (κ := r + 1) ?_ (by omega)
    have := S.fV_bd hf
    have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    have h1 := Nat.one_le_two_pow (n := r)
    omega
  by_cases hn : fV r d X Y f < 0
  · rw [ite_eq_left hn, AngC.geZ_one hR (by rw [hev]; omega)]
  · rw [ite_eq_right hn, AngC.geZ_zero hR (by rw [hev]; omega)]

/-- **The magnitudes** `|v_f|`. -/
theorem mag_val {f : ℕ} (hf : f < 4) :
    G (os q o + 2 * f + 1) = ((fV r d X Y f).natAbs : ℤ) := by
  have h := S.fixS (2 * f + 1) (by omega)
  rw [show os q o + (2 * f + 1) = os q o + 2 * f + 1 by ring] at h
  rw [h, sgE, ite_eq_right (by omega)]
  simp only [XE.eval, eval]
  rw [show (2 * f + 1) / 2 = f by omega, S.vPos_val hf, S.ng_val hf]
  split_ifs with hn
  · rw [Int.ofNat_natAbs_of_nonpos hn.le]; ring
  · rw [Int.natAbs_of_nonneg (by omega)]; ring

theorem natAbs_lt (f : ℕ) (hf : f < 4) : (fV r d X Y f).natAbs < 2 ^ (r + 1) := by
  have := S.fV_bd hf
  have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have h1 := Nat.one_le_two_pow (n := r)
  omega

/-- The parity of one signed field in the block's words. -/
theorem fieldPar {f : ℕ} (hf : f < 4) (pq : ℕ) :
    (add (sumF (r + 1) fun i => mul (bitE (var (os q o + 2 * f + 1)) i) (var (pq + i)))
        (mul (var (os q o + 2 * f)) (var (pq + (r + 1))))).eval G =
      dotI (CoefR.sField r (fV r d X Y f)) G pq := by
  rw [dotI_sField r (S.natAbs_lt f hf)]
  simp only [eval]
  rw [sumF_eval, S.ng_val hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval]
  rw [_root_.LinearQuerySynthesis.Refined.XC.bitE_val, eval, S.mag_val hf]
  push_cast
  rfl

/-- **The parity of the coefficient fields** with the mask words. -/
theorem par_val : G (pP q o) = dotI (coefFieldsXY Kh r d X Y) G pm := by
  rw [S.fixP, parE]
  simp only [XE.eval, eval]
  rw [sumF_eval, sumF_eval]
  have hh : flagH d < 2 ^ Kh := lt_of_le_of_lt S.flagH_le' S.hKh
  have hsum : ∑ i ∈ Finset.range Kh, (mul (bitE (var (o + q + 1)) i) (var (pm + i))).eval G =
      ∑ i ∈ Finset.range Kh, ((flagH d / 2 ^ i % 2 : ℕ) : ℤ) * G (pm + i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval]
    rw [_root_.LinearQuerySynthesis.Refined.XC.bitE_val, eval, S.h_val]
    push_cast
    rfl
  have hf : ∑ f ∈ Finset.range 4, (add (sumF (r + 1) fun i =>
        mul (bitE (var (os q o + 2 * f + 1)) i) (var (pm + Kh + f * (r + 2) + i)))
        (mul (var (os q o + 2 * f)) (var (pm + Kh + f * (r + 2) + (r + 1))))).eval G =
      ∑ f ∈ Finset.range 4, dotI (CoefR.sField r (fV r d X Y f)) G (pm + Kh + f * (r + 2)) :=
    Finset.sum_congr rfl fun f hf => S.fieldPar (Finset.mem_range.1 hf) _
  rw [hsum, hf]
  unfold coefFieldsXY CoefR.coefW
  rw [dotI_append, dotI_natBits hh, dotI_append, dotI_append, dotI_append]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, fV, ite_true,
    show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ite_false,
    Nat.zero_mul, Nat.add_zero]
  have e1 : pm + Kh + 1 * (r + 2) = pm + Kh + CoefR.SW r := by simp only [CoefR.SW]; omega
  have e2 : pm + Kh + 2 * (r + 2) = pm + Kh + CoefR.SW r + CoefR.SW r := by
    simp only [CoefR.SW]; omega
  have e3 : pm + Kh + 3 * (r + 2) = pm + Kh + CoefR.SW r + CoefR.SW r + CoefR.SW r := by
    simp only [CoefR.SW]; omega
  rw [e1, e2, e3]
  ring

/-- **The parity with the amplitude record fields**: when the block's entry is a positive multiple
of the numerators `CoefA.numXY z` of an amplitude `z` (`c X = c' numXY z`, `c, c' > 0`), the parity
word is the parity of the gate fields `CoefA.coefFieldsA Kh r d z` of `CoefA.cwA`. -/
theorem par_valA (z : QC) {c c' : ℤ} (hc : 0 < c) (hc' : 0 < c')
    (hX : c * X = c' * (Refined.CoefA.numXY z).1) (hY : c * Y = c' * (Refined.CoefA.numXY z).2) :
    G (pP q o) = dotI (Refined.CoefA.coefFieldsA Kh r d z) G pm := by
  rw [S.par_val, coefFieldsXY_eq Kh r d hc hc' hX hY, coefFieldsXY_numXY]

end CIn

end CfA

end Refined

end LinearQuerySynthesis
