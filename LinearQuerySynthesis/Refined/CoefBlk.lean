/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CoefRec
import LinearQuerySynthesis.Refined.WordX
import LinearQuerySynthesis.Refined.LetTools
import LinearQuerySynthesis.FbCirc.AngleCirc

/-!
# The coefficient fields of a record as a word-program block

`CfB.Coef W q r β Kh wr wi pd pk pm o`: from the length `d` (word `pd`, `0 ≤ d ≤ 2^q`) and the phase
residue `k` (word `pk`, `0 ≤ k < 2^β`) of a record, the block at position `o` computes the
coefficient fields `CoefR.coefFields Kh r β d k` of the coefficient record words and the parity of
those fields with the mask bits on the words `pm, pm + 1, …`. It is the one implementation of the
coefficient arithmetic, used by every stage of the classical generator.

* **The flag** (`flE`): the comparisons `[2^u ≤ d - 1]` (`u ≤ q`), the width `h = flagH d`, the
  power `2^h`, `[d ≥ 1]`, then one quotient and one integer square root per coefficient:
  `flagSN r d = [d ≥ 1] ⌊√(4^r 2^h / (4d))⌋` and
  `flagCN r d = [d ≥ 1] ⌊√(4^r (4d - 2^h) / (4d))⌋ + [d = 0] 2^r` (the divisor is `4d + [d = 0]`).
* **The phase** (`lpE`): rounded binary powering of the evaluator's root `rootQ b β` (the integer
  words `wr`, `wi` of its coordinates at scale `2^b`, `b = r + 2β + 10`), one bit of `k` per round,
  the highest first: `A ← ⌊A² · (w or 1) / 2^{2b}⌋` coordinatewise, which is `CoefR.phZ r β k` at
  scale `2^b` (`loop_val`); then rounding and clamping (`rdE`): `phCN r β k`, `phSN r β k`.
* **The signed fields** (`sgE`): the signs `[v < 0]` and the magnitudes `|v|`; the parity
  (`parE`).

**`CIn.par_val`**: the parity word is `∑_i (coefFields Kh r β d k)_i · m_i`. The ranges and the
preconditions of the block (`CoefWf.lean`) hold, for `4b + 2r + 3q + 3K_h + 60 < W - 1`.
-/

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace CfB

open SLC SLC.WExp XC Exec

/-! ### The layout and the block -/

section Layout

variable (W q r β Kh : ℕ)

/-- The working precision of the phase coefficients, `b = r + 2β + 10`. -/
abbrev bP : ℕ := CoefR.phPrec r β

/-- The number of words of the flag part. -/
abbrev nF : ℕ := q + 13

/-- The start of the powering. -/
abbrev oL (o : ℕ) : ℕ := o + nF q

/-- The start of the rounding. -/
abbrev pe (o : ℕ) : ℕ := oL q o + 7 * β

/-- The start of the signs. -/
abbrev os (o : ℕ) : ℕ := pe q β o + 6

/-- The position of the parity. -/
abbrev pP (o : ℕ) : ℕ := os q β o + 8

/-- The number of words of the block. -/
abbrev nB : ℕ := nF q + 7 * β + 15

/-- The real part of the running power before round `t` (scale `2^b`). -/
def aRe (o t : ℕ) : WExp := if t = 0 then cst (2 ^ bP r β) else var (oL q o + 7 * t - 2)

/-- The imaginary part of the running power before round `t`. -/
def aIm (o t : ℕ) : WExp := if t = 0 then cst 0 else var (oL q o + 7 * t - 1)

/-- The flag words. -/
def flE (pd o u : ℕ) : XE :=
  if u < q + 1 then .e (geZ W (sub (sub (var pd) (cst 1)) (cst (2 ^ u))))
  else if u = q + 1 then .e (sumF (q + 1) fun k => var (o + k))
  else if u = q + 2 then .e (add (cst 1) (sumF (q + 1) fun k => mul (var (o + k)) (cst (2 ^ k))))
  else if u = q + 3 then .e (geZ W (sub (var pd) (cst 1)))
  else if u = q + 4 then .e (sub (add (mul (cst 4) (var pd)) (cst 1)) (var (o + q + 3)))
  else if u = q + 5 then .e (mul (cst (4 ^ r)) (var (o + q + 2)))
  else if u = q + 6 then .div (o + q + 5) (o + q + 4)
  else if u = q + 7 then .sqrt (o + q + 6)
  else if u = q + 8 then .e (mul (var (o + q + 3)) (var (o + q + 7)))
  else if u = q + 9 then
    .e (mul (cst (4 ^ r)) (mul (var (o + q + 3)) (sub (mul (cst 4) (var pd)) (var (o + q + 2)))))
  else if u = q + 10 then .div (o + q + 9) (o + q + 4)
  else if u = q + 11 then .sqrt (o + q + 10)
  else .e (add (mul (var (o + q + 3)) (var (o + q + 11)))
    (mul (sub (cst 1) (var (o + q + 3))) (cst (2 ^ r))))

/-- Word `e` of round `t` of the powering (the bit `β - 1 - t` of `k`). -/
def lpE (wr wi : ℤ) (pk o t e : ℕ) : XE :=
  if e = 0 then .e (bitE (var pk) (β - 1 - t))
  else if e = 1 then
    .e (sub (mul (aRe q r β o t) (aRe q r β o t)) (mul (aIm q o t) (aIm q o t)))
  else if e = 2 then .e (mul (cst 2) (mul (aRe q r β o t) (aIm q o t)))
  else if e = 3 then
    .e (add (mul (var (oL q o + 7 * t)) (cst wr))
      (mul (sub (cst 1) (var (oL q o + 7 * t))) (cst (2 ^ bP r β))))
  else if e = 4 then .e (mul (var (oL q o + 7 * t)) (cst wi))
  else if e = 5 then
    .e (sar (sub (mul (var (oL q o + 7 * t + 1)) (var (oL q o + 7 * t + 3)))
      (mul (var (oL q o + 7 * t + 2)) (var (oL q o + 7 * t + 4)))) (2 * bP r β))
  else
    .e (sar (add (mul (var (oL q o + 7 * t + 1)) (var (oL q o + 7 * t + 4)))
      (mul (var (oL q o + 7 * t + 2)) (var (oL q o + 7 * t + 3)))) (2 * bP r β))

/-- `min(x, N)` of the word `px`. -/
def minE (px : ℕ) (N : ℤ) : WExp :=
  sub (var px) (mul (geZ W (sub (var px) (cst N))) (sub (var px) (cst N)))

/-- `max(x, -N)` of the word `px`. -/
def maxE (px : ℕ) (N : ℤ) : WExp :=
  add (var px) (mul (geZ W (sub (cst (-N)) (var px))) (sub (cst (-N)) (var px)))

/-- The rounding and the clamping of the two coordinates of the power. -/
def rdE (o u : ℕ) : XE :=
  if u = 0 then
    .e (sar (add (aRe q r β o β) (cst (2 ^ (bP r β - r - 1)))) (bP r β - r))
  else if u = 1 then .e (minE W (pe q β o) (2 ^ r))
  else if u = 2 then .e (maxE W (pe q β o + 1) (2 ^ r))
  else if u = 3 then
    .e (sar (add (sub (cst 0) (aIm q o β)) (cst (2 ^ (bP r β - r - 1)))) (bP r β - r))
  else if u = 4 then .e (minE W (pe q β o + 3) (2 ^ r))
  else .e (maxE W (pe q β o + 4) (2 ^ r))

/-- The position of the value of field `f`: the flag cosine, the flag sine, the phase cosine, the
phase sine. -/
def vPos (o f : ℕ) : ℕ :=
  if f = 0 then o + q + 12 else if f = 1 then o + q + 8 else if f = 2 then pe q β o + 2
  else pe q β o + 5

/-- The signs and magnitudes of the four fields. -/
def sgE (o u : ℕ) : XE :=
  if u % 2 = 0 then .e (geZ W (sub (cst (-1)) (var (vPos q β o (u / 2)))))
  else .e (sub (var (vPos q β o (u / 2)))
    (mul (cst 2) (mul (var (os q β o + 2 * (u / 2))) (var (vPos q β o (u / 2))))))

/-- The parity of the coefficient fields with the mask words from `pm`. -/
def parE (pm o : ℕ) : XE :=
  .e (add (sumF Kh fun i => mul (bitE (var (o + q + 1)) i) (var (pm + i)))
    (sumF 4 fun f => add
      (sumF (r + 1) fun i => mul (bitE (var (os q β o + 2 * f + 1)) i)
        (var (pm + Kh + f * (r + 2) + i)))
      (mul (var (os q β o + 2 * f)) (var (pm + Kh + f * (r + 2) + (r + 1))))))

/-- **The coefficient block.** -/
def Coef (wr wi : ℤ) (pd pk pm o : ℕ) : List XE :=
  List.ofFn (fun u : Fin (nF q) => flE W q r pd o u) ++
    List.ofFn (fun u : Fin (7 * β) => lpE q r β wr wi pk o (u / 7) (u % 7)) ++
    List.ofFn (fun u : Fin 6 => rdE W q r β o u) ++
    List.ofFn (fun u : Fin 8 => sgE W q β o u) ++
    [parE q r β Kh pm o]

theorem Coef_length (wr wi : ℤ) (pd pk pm o : ℕ) :
    (Coef W q r β Kh wr wi pd pk pm o).length = nB q β := by
  simp only [Coef, List.length_append, List.length_ofFn, List.length_singleton]

end Layout

/-! ### Dyadic rationals and the powers of the root -/

section Dyadic

/-- A rational with at most `b` binary digits after the point. -/
def Dy (b : ℕ) (x : ℚ) : Prop := ∃ n : ℤ, x = n / 2 ^ b

theorem Dy.floor_eq {b : ℕ} {x : ℚ} (h : Dy b x) : x = (⌊x * 2 ^ b⌋ : ℚ) / 2 ^ b := by
  obtain ⟨n, rfl⟩ := h
  have h2 : (2 : ℚ) ^ b ≠ 0 := by positivity
  rw [div_mul_cancel₀ _ h2, Int.floor_intCast]

theorem dy_rndQ (b : ℕ) (x : ℚ) : Dy b (rndQ b x) := ⟨_, rfl⟩

theorem dy_int (b : ℕ) (n : ℤ) : Dy b n := ⟨n * 2 ^ b, by
  have h2 : (2 : ℚ) ^ b ≠ 0 := by positivity
  push_cast
  field_simp⟩

theorem dy_qsqrt (b : ℕ) (x : ℚ) : Dy b (qsqrt b x) :=
  ⟨(Nat.sqrt ⌊x * 4 ^ b⌋₊ : ℕ), by simp [qsqrt]⟩

/-- **The root has `b` binary digits.** -/
theorem dy_rootQ (b K : ℕ) : Dy b (rootQ b K).re ∧ Dy b (rootQ b K).im := by
  unfold rootQ
  split_ifs with h0 h1
  · exact ⟨by simpa using dy_int b 1, by simpa using dy_int b 0⟩
  · exact ⟨by simpa using dy_int b (-1), by simpa using dy_int b 0⟩
  · obtain ⟨m, hm⟩ : ∃ m, K - 2 = m := ⟨_, rfl⟩
    rw [hm]
    cases m with
    | zero => exact ⟨by simpa [halfAngle] using dy_int b 0, by simpa [halfAngle] using dy_int b 1⟩
    | succ m => exact ⟨dy_qsqrt b _, dy_rndQ b _⟩

/-- **The rounded powers have `b` binary digits.** -/
theorem dy_qpow (b : ℕ) (w : QC) (c : ℕ) : Dy b (qpow b w c).re ∧ Dy b (qpow b w c).im := by
  by_cases hc : c = 0
  · subst hc
    rw [qpow, dite_eq_left rfl]
    exact ⟨by simpa using dy_int b 1, by simpa using dy_int b 0⟩
  · rw [qpow_eq b w hc]
    exact ⟨dy_rndQ b _, dy_rndQ b _⟩

variable (r β : ℕ)

/-- The real part of `phZ r β c` at scale `2^b`. -/
def zR (c : ℕ) : ℤ := ⌊(CoefR.phZ r β c).re * 2 ^ bP r β⌋

/-- The imaginary part of `phZ r β c` at scale `2^b`. -/
def zI (c : ℕ) : ℤ := ⌊(CoefR.phZ r β c).im * 2 ^ bP r β⌋

theorem phZ_re (c : ℕ) : (CoefR.phZ r β c).re = (zR r β c : ℚ) / 2 ^ bP r β :=
  (dy_qpow _ _ c).1.floor_eq

theorem phZ_im (c : ℕ) : (CoefR.phZ r β c).im = (zI r β c : ℚ) / 2 ^ bP r β :=
  (dy_qpow _ _ c).2.floor_eq

theorem zR_zero : zR r β 0 = 2 ^ bP r β := by
  unfold zR CoefR.phZ
  rw [qpow, dite_eq_left rfl]
  simp only [QC.one_re, one_mul]
  exact_mod_cast Int.floor_intCast (2 ^ bP r β : ℤ)

theorem zI_zero : zI r β 0 = 0 := by
  unfold zI CoefR.phZ
  rw [qpow, dite_eq_left rfl]
  simp

/-- **One round of the powering in integers**: with the root at scale `2^b` (`wr`, `wi`) and the
bit `e`, the power of `2c + e` is the floor of `A² · (w or 1) / 2^{2b}` of the power of `c`. -/
theorem z_step {wr wi : ℤ} (hw : (rootQ (bP r β) β).re = (wr : ℚ) / 2 ^ bP r β ∧
      (rootQ (bP r β) β).im = (wi : ℚ) / 2 ^ bP r β) (c : ℕ) {e : ℤ} (he : e = 0 ∨ e = 1) :
    zR r β (2 * c + e.toNat) =
        ((zR r β c * zR r β c - zI r β c * zI r β c) * (e * wr + (1 - e) * 2 ^ bP r β) -
          (2 * (zR r β c * zI r β c)) * (e * wi)) / 2 ^ (2 * bP r β) ∧
      zI r β (2 * c + e.toNat) =
        ((zR r β c * zR r β c - zI r β c * zI r β c) * (e * wi) +
          (2 * (zR r β c * zI r β c)) * (e * wr + (1 - e) * 2 ^ bP r β)) / 2 ^ (2 * bP r β) := by
  set b := bP r β with hb
  have h2 : (0 : ℚ) < 2 ^ b := by positivity
  -- the selected factor
  set sel : QC := if (2 * c + e.toNat) % 2 = 1 then rootQ b β else 1 with hsel
  have hsr : sel.re = ((e * wr + (1 - e) * 2 ^ b : ℤ) : ℚ) / 2 ^ b := by
    rcases he with rfl | rfl
    · rw [hsel, ite_eq_right (by simp), QC.one_re]; push_cast
      rw [eq_div_iff h2.ne']; ring
    · rw [hsel, ite_eq_left (by simp), hw.1]; push_cast; ring
  have hsi : sel.im = ((e * wi : ℤ) : ℚ) / 2 ^ b := by
    rcases he with rfl | rfl
    · rw [hsel, ite_eq_right (by simp)]; simp
    · rw [hsel, ite_eq_left (by simp), hw.2]; push_cast; ring
  -- the power before rounding
  set P := CoefR.phZ r β c with hP
  set X : QC := P * P * sel with hX
  have hR : P.re = (zR r β c : ℚ) / 2 ^ b := phZ_re r β c
  have hI : P.im = (zI r β c : ℚ) / 2 ^ b := phZ_im r β c
  have hXr : X.re * 2 ^ b = (((zR r β c * zR r β c - zI r β c * zI r β c) *
      (e * wr + (1 - e) * 2 ^ b) - (2 * (zR r β c * zI r β c)) * (e * wi) : ℤ) : ℚ) /
        ((2 ^ (2 * b) : ℕ) : ℚ) := by
    rw [hX, QC.mul_re, QC.mul_re, QC.mul_im, hR, hI, hsr, hsi]
    push_cast
    field_simp
    ring
  have hXi : X.im * 2 ^ b = (((zR r β c * zR r β c - zI r β c * zI r β c) * (e * wi) +
      (2 * (zR r β c * zI r β c)) * (e * wr + (1 - e) * 2 ^ b) : ℤ) : ℚ) /
        ((2 ^ (2 * b) : ℕ) : ℚ) := by
    rw [hX, QC.mul_im, QC.mul_re, QC.mul_im, hR, hI, hsr, hsi]
    push_cast
    field_simp
    ring
  -- the rounded power
  have hpow : CoefR.phZ r β (2 * c + e.toNat) = rndC b X := by
    by_cases h0 : 2 * c + e.toNat = 0
    · have hc0 : c = 0 := by omega
      have he0 : e.toNat = 0 := by omega
      subst hc0
      rw [h0]
      have hP1 : P = 1 := by rw [hP, CoefR.phZ, qpow, dite_eq_left rfl]
      have hs1 : sel = 1 := by rw [hsel, ite_eq_right (by rw [h0]; simp)]
      rw [hX, hP1, hs1, CoefR.phZ, qpow, dite_eq_left rfl]
      have h1 : rndQ b 1 = 1 := by
        have : ⌊(1 : ℚ) * 2 ^ b⌋ = 2 ^ b := by
          rw [one_mul]; exact_mod_cast Int.floor_intCast ((2 : ℤ) ^ b)
        rw [rndQ, this]; push_cast; exact div_self h2.ne'
      have h0' : rndQ b 0 = 0 := by simp [rndQ]
      ext <;> simp [rndC, h1, h0']
    · rw [CoefR.phZ, qpow_eq _ _ h0]
      have e1 : (2 * c + e.toNat) / 2 = c := by omega
      rw [e1]
      rfl
  have hfl : ∀ x : ℚ, ⌊rndQ b x * 2 ^ b⌋ = ⌊x * 2 ^ b⌋ := fun x => by
    rw [rndQ, div_mul_cancel₀ _ h2.ne', Int.floor_intCast]
  refine ⟨?_, ?_⟩
  · unfold zR
    rw [hpow, rndC, hfl, hXr, Rat.floor_intCast_div_natCast]
    push_cast; rfl
  · unfold zI
    rw [hpow, rndC, hfl, hXi, Rat.floor_intCast_div_natCast]
    push_cast; rfl

/-- **The powers are bounded**: `‖phZ r β c‖ ≤ 1 + 1/32` for `c < 2^β`. -/
theorem norm_phZ_le {c : ℕ} (hc : c < 2 ^ β) : ‖QC.toC (CoefR.phZ r β c)‖ ≤ 33 / 32 := by
  have h := CoefR.phZ_err r β hc
  have h1 : (1 : ℝ) / 2 ^ r / 32 ≤ 1 / 32 := by
    have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc ‖QC.toC (CoefR.phZ r β c)‖
      ≤ ‖QC.toC (CoefR.phZ r β c) - LinearQuerySynthesis.binPhase (2 ^ β) (c : ℤ)‖ + ‖LinearQuerySynthesis.binPhase (2 ^ β) (c : ℤ)‖ := by
        have := norm_add_le (QC.toC (CoefR.phZ r β c) - LinearQuerySynthesis.binPhase (2 ^ β) (c : ℤ))
          (LinearQuerySynthesis.binPhase (2 ^ β) (c : ℤ))
        rwa [sub_add_cancel] at this
    _ ≤ 1 / 32 + 1 := by rw [LinearQuerySynthesis.norm_binPhase]; linarith
    _ = 33 / 32 := by norm_num

theorem zR_bd {c : ℕ} (hc : c < 2 ^ β) : |zR r β c| ≤ 2 ^ (bP r β + 1) := by
  have h := norm_phZ_le r β hc
  have hre : ((|(CoefR.phZ r β c).re| : ℚ) : ℝ) ≤ ((33 / 32 : ℚ) : ℝ) := by
    have := Complex.abs_re_le_norm (QC.toC (CoefR.phZ r β c))
    rw [QC.toC_re] at this
    push_cast
    exact this.trans h
  have e := phZ_re r β c
  have h2 : (0 : ℚ) < 2 ^ bP r β := by positivity
  have hq : |((zR r β c : ℤ) : ℚ)| ≤ (33 / 32) * 2 ^ bP r β := by
    have : ((zR r β c : ℤ) : ℚ) = (CoefR.phZ r β c).re * 2 ^ bP r β := by
      rw [e, div_mul_cancel₀ _ h2.ne']
    rw [this, abs_mul, abs_of_pos h2]
    have h' : |(CoefR.phZ r β c).re| ≤ 33 / 32 := Rat.cast_le.1 hre
    nlinarith
  have hq2 : |((zR r β c : ℤ) : ℚ)| ≤ ((2 ^ (bP r β + 1) : ℤ) : ℚ) := by
    push_cast
    rw [pow_succ]
    nlinarith
  exact_mod_cast hq2

theorem zI_bd {c : ℕ} (hc : c < 2 ^ β) : |zI r β c| ≤ 2 ^ (bP r β + 1) := by
  have h := norm_phZ_le r β hc
  have him : ((|(CoefR.phZ r β c).im| : ℚ) : ℝ) ≤ ((33 / 32 : ℚ) : ℝ) := by
    have := Complex.abs_im_le_norm (QC.toC (CoefR.phZ r β c))
    rw [QC.toC_im] at this
    push_cast
    exact this.trans h
  have e := phZ_im r β c
  have h2 : (0 : ℚ) < 2 ^ bP r β := by positivity
  have hq : |((zI r β c : ℤ) : ℚ)| ≤ (33 / 32) * 2 ^ bP r β := by
    have : ((zI r β c : ℤ) : ℚ) = (CoefR.phZ r β c).im * 2 ^ bP r β := by
      rw [e, div_mul_cancel₀ _ h2.ne']
    rw [this, abs_mul, abs_of_pos h2]
    have h' : |(CoefR.phZ r β c).im| ≤ 33 / 32 := Rat.cast_le.1 him
    nlinarith
  have hq2 : |((zI r β c : ℤ) : ℚ)| ≤ ((2 ^ (bP r β + 1) : ℤ) : ℚ) := by
    push_cast
    rw [pow_succ]
    nlinarith
  exact_mod_cast hq2

/-- **The rounding of the cosine numerator in integers.** -/
theorem phCN_eq (k : ℕ) :
    CoefR.phCN r β k = CoefR.clampZ (2 ^ r)
      ((zR r β k + 2 ^ (bP r β - r - 1)) / 2 ^ (bP r β - r)) := by
  unfold CoefR.phCN
  congr 1
  have hbr : r + 1 ≤ bP r β := by unfold bP CoefR.phPrec; omega
  have e1 : (2 ^ r : ℚ) * (CoefR.phZ r β k).re =
      ((zR r β k : ℤ) : ℚ) / ((2 ^ (bP r β - r) : ℕ) : ℚ) := by
    rw [phZ_re]
    have : (2 : ℚ) ^ bP r β = 2 ^ r * 2 ^ (bP r β - r) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    push_cast
    field_simp
  rw [e1, round_eq]
  have e2 : ((zR r β k : ℤ) : ℚ) / ((2 ^ (bP r β - r) : ℕ) : ℚ) + 1 / 2 =
      ((zR r β k + 2 ^ (bP r β - r - 1) : ℤ) : ℚ) / ((2 ^ (bP r β - r) : ℕ) : ℚ) := by
    have : (2 : ℚ) ^ (bP r β - r) = 2 * 2 ^ (bP r β - r - 1) := by
      rw [← pow_succ']; congr 1; omega
    push_cast
    rw [this]
    field_simp
  rw [e2, Rat.floor_intCast_div_natCast]
  push_cast; rfl

/-- **The rounding of the sine numerator in integers.** -/
theorem phSN_eq (k : ℕ) :
    CoefR.phSN r β k = CoefR.clampZ (2 ^ r)
      ((0 - zI r β k + 2 ^ (bP r β - r - 1)) / 2 ^ (bP r β - r)) := by
  unfold CoefR.phSN
  congr 1
  have hbr : r + 1 ≤ bP r β := by unfold bP CoefR.phPrec; omega
  have e1 : -(2 ^ r : ℚ) * (CoefR.phZ r β k).im =
      ((0 - zI r β k : ℤ) : ℚ) / ((2 ^ (bP r β - r) : ℕ) : ℚ) := by
    rw [phZ_im]
    have : (2 : ℚ) ^ bP r β = 2 ^ r * 2 ^ (bP r β - r) := by
      rw [← pow_add]; congr 1; omega
    rw [this]
    push_cast
    field_simp
    ring
  rw [e1, round_eq]
  have e2 : ((0 - zI r β k : ℤ) : ℚ) / ((2 ^ (bP r β - r) : ℕ) : ℚ) + 1 / 2 =
      ((0 - zI r β k + 2 ^ (bP r β - r - 1) : ℤ) : ℚ) / ((2 ^ (bP r β - r) : ℕ) : ℚ) := by
    have : (2 : ℚ) ^ (bP r β - r) = 2 * 2 ^ (bP r β - r - 1) := by
      rw [← pow_succ']; congr 1; omega
    push_cast
    rw [this]
    field_simp
  rw [e2, Rat.floor_intCast_div_natCast]
  push_cast; rfl

end Dyadic

/-! ### Fixed points of appended programs -/

section FixTools

theorem _root_.LinearQuerySynthesis.Refined.XC.XIsFix.left {l₁ l₂ : List XE} {G : ℕ → ℤ} {t : ℕ} (h : XIsFix (l₁ ++ l₂) G t) :
    XIsFix l₁ G t := fun j hj => by
  have := h j (by simp; omega)
  rwa [List.getElem_append_left hj] at this

theorem _root_.LinearQuerySynthesis.Refined.XC.XIsFix.right {l₁ l₂ : List XE} {G : ℕ → ℤ} {t : ℕ} (h : XIsFix (l₁ ++ l₂) G t) :
    XIsFix l₂ G (t + l₁.length) := fun j hj => by
  have := h (l₁.length + j) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at this
  simpa [Nat.add_assoc] using this

theorem _root_.LinearQuerySynthesis.Refined.XC.XIsFix.ofFn {n : ℕ} {f : Fin n → XE} {G : ℕ → ℤ} {t : ℕ} (h : XIsFix (List.ofFn f) G t)
    (u : Fin n) : G (t + u) = (f u).eval G := by
  have := h u (by simp)
  simpa using this

end FixTools

/-! ### Parities of words as integers -/

section Dot

/-- The parity of a word with the words `pm, pm + 1, …`, as an integer. -/
def dotI {n : ℕ} (w : Fin n → ZMod 2) (G : ℕ → ℤ) (pm : ℕ) : ℤ :=
  ∑ i : Fin n, ((w i).val : ℤ) * G (pm + i)

theorem dotI_append {n₁ n₂ : ℕ} (a : Fin n₁ → ZMod 2) (b : Fin n₂ → ZMod 2) (G : ℕ → ℤ)
    (pm : ℕ) : dotI (Fin.append a b) G pm = dotI a G pm + dotI b G (pm + n₁) := by
  unfold dotI
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.add_assoc]

theorem dotI_natBits {K x : ℕ} (hx : x < 2 ^ K) (G : ℕ → ℤ) (pm : ℕ) :
    dotI (natBits K x) G pm =
      ∑ i ∈ Finset.range K, ((x / 2 ^ i % 2 : ℕ) : ℤ) * G (pm + i) := by
  unfold dotI
  rw [← Fin.sum_univ_eq_sum_range (fun i => ((x / 2 ^ i % 2 : ℕ) : ℤ) * G (pm + i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natBits_apply, Nat.mod_eq_of_lt hx]

theorem dotI_sField (r : ℕ) {a : ℤ} (ha : a.natAbs < 2 ^ (r + 1)) (G : ℕ → ℤ) (pm : ℕ) :
    dotI (CoefR.sField r a) G pm =
      ∑ i ∈ Finset.range (r + 1), ((a.natAbs / 2 ^ i % 2 : ℕ) : ℤ) * G (pm + i) +
        (if a < 0 then 1 else 0) * G (pm + (r + 1)) := by
  unfold CoefR.sField
  rw [dotI_append, dotI_natBits ha]
  congr 1
  unfold dotI
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, add_zero]
  split_ifs <;> simp [show (1 : ZMod 2).val = 1 from rfl]

end Dot

/-! ### The values -/

section Values

/-- **The inputs of the coefficient block**: a fixed point of the block with the length `d` and
the residue `k` on their words, bits on the mask words, the root at scale `2^b`, the width field
long enough, and the word length. -/
structure CIn (W q r β Kh : ℕ) (wr wi : ℤ) (pd pk pm o : ℕ) (G : ℕ → ℤ) (d k : ℕ) : Prop where
  fix : XIsFix (Coef W q r β Kh wr wi pd pk pm o) G o
  hd : G pd = d
  hk : G pk = k
  hdQ : d ≤ 2 ^ q
  hkB : k < 2 ^ β
  hm : ∀ i < Kh + CoefR.KF r, G (pm + i) = 0 ∨ G (pm + i) = 1
  hw : (rootQ (bP r β) β).re = (wr : ℚ) / 2 ^ bP r β ∧
    (rootQ (bP r β) β).im = (wi : ℚ) / 2 ^ bP r β
  hKh : q < 2 ^ Kh
  hW : 4 * bP r β + 2 * r + 3 * q + 3 * Kh + 60 < W - 1

namespace CIn

variable {W q r β Kh : ℕ} {wr wi : ℤ} {pd pk pm o : ℕ} {G : ℕ → ℤ} {d k : ℕ}
  (S : CIn W q r β Kh wr wi pd pk pm o G d k)
include S

theorem fix0 : XIsFix (List.ofFn (fun u : Fin (nF q) => flE W q r pd o u) ++
    List.ofFn (fun u : Fin (7 * β) => lpE q r β wr wi pk o (u / 7) (u % 7)) ++
    List.ofFn (fun u : Fin 6 => rdE W q r β o u) ++
    List.ofFn (fun u : Fin 8 => sgE W q β o u) ++
    [parE q r β Kh pm o]) G o := S.fix

theorem fixF (u : ℕ) (hu : u < q + 13) : G (o + u) = (flE W q r pd o u).eval G := by
  have h := S.fix0.left.left.left.left
  exact h.ofFn ⟨u, hu⟩

theorem fixQ (i : ℕ) (hi : i < 13) : G (o + q + i) = (flE W q r pd o (q + i)).eval G := by
  rw [Nat.add_assoc]; exact S.fixF (q + i) (by omega)

theorem fixL (t e : ℕ) (ht : t < β) (he : e < 7) :
    G (oL q o + 7 * t + e) = (lpE q r β wr wi pk o t e).eval G := by
  have h := S.fix0.left.left.left.right
  rw [List.length_ofFn] at h
  have := h.ofFn ⟨7 * t + e, by omega⟩
  simp only at this
  rw [show 7 * t + e = 7 * t + e from rfl, Nat.mul_add_div (by norm_num),
    Nat.mul_add_mod] at this
  rw [Nat.div_eq_of_lt he, add_zero, Nat.mod_eq_of_lt he] at this
  simpa [Nat.add_assoc] using this

theorem fixR (u : ℕ) (hu : u < 6) : G (pe q β o + u) = (rdE W q r β o u).eval G := by
  have h := S.fix0.left.left.right
  rw [List.length_append, List.length_ofFn, List.length_ofFn] at h
  have := h.ofFn ⟨u, hu⟩
  simpa [Nat.add_assoc] using this

theorem fixS (u : ℕ) (hu : u < 8) : G (os q β o + u) = (sgE W q β o u).eval G := by
  have h := S.fix0.left.right
  rw [List.length_append, List.length_append, List.length_ofFn, List.length_ofFn,
    List.length_ofFn] at h
  have := h.ofFn ⟨u, hu⟩
  simpa [Nat.add_assoc] using this

theorem fixP : G (pP q β o) = (parE q r β Kh pm o).eval G := by
  have h := S.fix0.right
  simp only [List.length_append, List.length_ofFn] at h
  have := h 0 (by simp)
  simpa [Nat.add_assoc] using this

theorem pow_lt (κ : ℕ) (hk : κ ≤ 3 * bP r β + 2 * r + q + Kh + 12) : (2 : ℤ) ^ κ < 2 ^ (W - 1) :=
  pow_lt_pow_right₀ (by norm_num) (by have := S.hW; omega)

theorem inR {x : ℤ} {κ : ℕ} (h : x.natAbs ≤ 2 ^ κ) (hk : κ ≤ 3 * bP r β + 2 * r + q + Kh + 12) :
    InRange W x := by
  have h3 : ((x.natAbs : ℕ) : ℤ) ≤ 2 ^ κ := by exact_mod_cast h
  rw [Int.natCast_natAbs] at h3
  have h4 := S.pow_lt κ hk
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) (lt_of_le_of_lt h3 h4)

theorem inRA {x : ℤ} {κ : ℕ} (h : |x| ≤ 2 ^ κ) (hk : κ ≤ 3 * bP r β + 2 * r + q + Kh + 12) :
    InRange W x := by
  have h4 := S.pow_lt κ hk
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) (lt_of_le_of_lt h h4)

omit S in
theorem sum_ind_one (n h : ℕ) :
    ∑ x ∈ Finset.range n, (if x < h then 1 else 0 : ℕ) = min n h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with hx <;> omega

omit S in
theorem sum_ind_pow (n h : ℕ) :
    ∑ x ∈ Finset.range n, (if x < h then 2 ^ x else 0 : ℕ) = 2 ^ min n h - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with hx
    · rw [show min (n + 1) h = n + 1 by omega, show min n h = n by omega, pow_succ]
      have := Nat.one_le_two_pow (n := n)
      omega
    · rw [show min (n + 1) h = min n h by omega, add_zero]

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
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, sum_ind_one]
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
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, sum_ind_pow]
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

omit S in
theorem sqrt_div_eq (A : ℕ) (D : ℕ) :
    (Nat.sqrt ((((A : ℤ) / (D : ℤ)) : ℤ).toNat) : ℤ) = (Nat.sqrt (A / D) : ℤ) := by
  congr 2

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
    rw [e4, show (4 : ℤ) * (d : ℤ) = ((4 * d : ℕ) : ℤ) by push_cast; ring, sqrt_div_eq]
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
    rw [e4, show (4 : ℤ) * (d : ℤ) = ((4 * d : ℕ) : ℤ) by push_cast; ring, sqrt_div_eq]
  · rw [ite_eq_right hd1, ite_eq_right hd1, ite_eq_right hd1, ite_eq_left (by omega), zero_mul]
    push_cast; ring


omit S in
theorem bitE_eval' (x : WExp) (v : ℕ → ℤ) (b : ℕ) : (bitE x b).eval v = x.eval v / 2 ^ b % 2 := by
  simp only [bitE, WExp.eval]
  rw [pow_succ, ← Int.ediv_ediv_of_nonneg (by positivity)]
  have := Int.emod_add_mul_ediv (x.eval v / 2 ^ b) 2
  omega

/-- The bit `β - 1 - t` of `k`. -/
theorem kb_val {t : ℕ} (ht : t < β) :
    G (oL q o + 7 * t) = ((k / 2 ^ (β - 1 - t) % 2 : ℕ) : ℤ) := by
  have h := S.fixL t 0 ht (by norm_num)
  rw [add_zero] at h
  rw [h, lpE, ite_eq_left rfl]
  simp only [XE.eval]
  rw [bitE_eval', eval, S.hk]
  push_cast
  rfl

omit S in
theorem div_two_pow_succ (k a : ℕ) : k / 2 ^ a = 2 * (k / 2 ^ (a + 1)) + k / 2 ^ a % 2 := by
  have h1 : k / 2 ^ (a + 1) = k / 2 ^ a / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  rw [h1]
  have := Nat.div_add_mod (k / 2 ^ a) 2
  omega

/-- **The powering**: before round `t` the running power is `phZ r β ⌊k / 2^{β-t}⌋` at scale
`2^b`. -/
theorem loop_val : ∀ t ≤ β, (aRe q r β o t).eval G = zR r β (k / 2 ^ (β - t)) ∧
    (aIm q o t).eval G = zI r β (k / 2 ^ (β - t))
  | 0, _ => by
    have hk0 : k / 2 ^ β = 0 := Nat.div_eq_of_lt S.hkB
    simp only [aRe, aIm, Nat.sub_zero, hk0, zR_zero, zI_zero]
    exact ⟨by push_cast; rfl, rfl⟩
  | t + 1, ht => by
    obtain ⟨ih1, ih2⟩ := loop_val t (by omega)
    set ib := oL q o + 7 * t with hib
    have hc : k / 2 ^ (β - (t + 1)) = 2 * (k / 2 ^ (β - t)) + k / 2 ^ (β - 1 - t) % 2 := by
      have := div_two_pow_succ k (β - 1 - t)
      rw [show β - 1 - t + 1 = β - t by omega] at this
      rw [show β - (t + 1) = β - 1 - t by omega]
      exact this
    have hb := S.kb_val (t := t) (by omega)
    have h1 := S.fixL t 1 (by omega) (by norm_num)
    have h2 := S.fixL t 2 (by omega) (by norm_num)
    have h3 := S.fixL t 3 (by omega) (by norm_num)
    have h4 := S.fixL t 4 (by omega) (by norm_num)
    have h5 := S.fixL t 5 (by omega) (by norm_num)
    have h6 := S.fixL t 6 (by omega) (by norm_num)
    simp only [lpE, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 0 by omega, show (4 : ℕ) ≠ 1 by omega,
      show (4 : ℕ) ≠ 2 by omega, show (4 : ℕ) ≠ 3 by omega, show (5 : ℕ) ≠ 0 by omega,
      show (5 : ℕ) ≠ 1 by omega, show (5 : ℕ) ≠ 2 by omega, show (5 : ℕ) ≠ 3 by omega,
      show (5 : ℕ) ≠ 4 by omega, show (6 : ℕ) ≠ 0 by omega, show (6 : ℕ) ≠ 1 by omega,
      show (6 : ℕ) ≠ 2 by omega, show (6 : ℕ) ≠ 3 by omega, show (6 : ℕ) ≠ 4 by omega,
      show (6 : ℕ) ≠ 5 by omega, ite_true, ite_false, XE.eval, eval] at h1 h2 h3 h4 h5 h6
    rw [ih1, ih2] at h1 h2
    rw [← hib] at h3 h4 h5 h6
    rw [hb] at h3 h4
    rw [h1, h2, h3, h4] at h5 h6
    set e : ℤ := ((k / 2 ^ (β - 1 - t) % 2 : ℕ) : ℤ) with he
    have he01 : e = 0 ∨ e = 1 := by
      have := Nat.mod_lt (k / 2 ^ (β - 1 - t)) (by norm_num : 0 < 2)
      rcases (show k / 2 ^ (β - 1 - t) % 2 = 0 ∨ k / 2 ^ (β - 1 - t) % 2 = 1 by omega) with h | h
      · left; rw [he, h]; rfl
      · right; rw [he, h]; rfl
    have hz := z_step r β S.hw (k / 2 ^ (β - t)) he01
    have hte : e.toNat = k / 2 ^ (β - 1 - t) % 2 := by rw [he, Int.toNat_natCast]
    rw [hte, ← hc] at hz
    have ha : aRe q r β o (t + 1) = var (ib + 5) := by
      rw [aRe, ite_eq_right (by omega), hib]; congr 1
    have hi : aIm q o (t + 1) = var (ib + 6) := by
      rw [aIm, ite_eq_right (by omega), hib]; congr 1
    rw [ha, hi]
    simp only [eval]
    refine ⟨?_, ?_⟩
    · rw [show ib + 5 = oL q o + 7 * t + 5 from rfl, h5, hz.1]
    · rw [show ib + 6 = oL q o + 7 * t + 6 from rfl, h6, hz.2]

omit S in
/-- The clamp `min(x, N)` from below and above, for `x` and `N` in range. -/
theorem minE_eval {px : ℕ} {N : ℤ} (hR : InRange W (G px - N)) :
    (minE W px N).eval G = min (G px) N := by
  simp only [minE, eval]
  rw [eval_geZ G _ (by simpa [eval] using hR)]
  by_cases h : 0 ≤ eval G (sub (var px) (cst N))
  · rw [ite_eq_left h]; simp only [eval] at h ⊢; rw [min_eq_right (by linarith)]; ring
  · rw [ite_eq_right h]; simp only [eval] at h ⊢; rw [min_eq_left (by linarith)]; ring

omit S in
theorem maxE_eval {px : ℕ} {N : ℤ} (hR : InRange W (-N - G px)) :
    (maxE W px N).eval G = max (-N) (G px) := by
  simp only [maxE, eval]
  rw [eval_geZ G _ (by simpa [eval] using hR)]
  by_cases h : 0 ≤ eval G (sub (cst (-N)) (var px))
  · rw [ite_eq_left h]; simp only [eval] at h ⊢; rw [max_eq_left (by linarith)]; ring
  · rw [ite_eq_right h]; simp only [eval] at h ⊢; rw [max_eq_right (by linarith)]; ring

omit S in
theorem hbr : r + 1 ≤ bP r β := by unfold bP CoefR.phPrec; omega

/-- The rounded real part. -/
theorem xr_val : G (pe q β o) = (zR r β k + 2 ^ (bP r β - r - 1)) / 2 ^ (bP r β - r) := by
  have h := S.fixR 0 (by norm_num)
  rw [add_zero] at h
  rw [h, rdE, ite_eq_left rfl]
  simp only [XE.eval, eval]
  rw [(S.loop_val β le_rfl).1, Nat.sub_self, pow_zero, Nat.div_one]

theorem xi_val : G (pe q β o + 3) = (0 - zI r β k + 2 ^ (bP r β - r - 1)) / 2 ^ (bP r β - r) := by
  have h := S.fixR 3 (by norm_num)
  rw [h, rdE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl]
  simp only [XE.eval, eval]
  rw [(S.loop_val β le_rfl).2, Nat.sub_self, pow_zero, Nat.div_one]

omit S in
/-- The rounded coordinates are at most `2^{r+2}`. -/
theorem round_bd {z : ℤ} (hz : |z| ≤ 2 ^ (bP r β + 1)) :
    |(z + 2 ^ (bP r β - r - 1)) / 2 ^ (bP r β - r)| ≤ 2 ^ (r + 2) := by
  have hb := hbr (r := r) (β := β)
  set h := bP r β - r with hh
  have hpos : (0 : ℤ) < 2 ^ h := by positivity
  have e1 : (2 : ℤ) ^ (bP r β + 1) = 2 ^ (r + 1) * 2 ^ h := by
    rw [← pow_add]; congr 1; omega
  have e2 : (2 : ℤ) ^ h = 2 * 2 ^ (h - 1) := by rw [← pow_succ']; congr 1; omega
  rw [e1] at hz
  rw [abs_le] at hz ⊢
  have hq1 := Int.ediv_mul_le (z + 2 ^ (h - 1)) hpos.ne'
  have hq2 := Int.lt_ediv_add_one_mul_self (z + 2 ^ (h - 1)) hpos
  have h4 : (2 : ℤ) ^ (r + 2) = 2 * 2 ^ (r + 1) := by rw [pow_succ]; ring
  have h5 : (0 : ℤ) < 2 ^ (r + 1) := by positivity
  constructor
  · by_contra hc
    push Not at hc
    have : (z + 2 ^ (h - 1)) / 2 ^ h + 1 ≤ -2 ^ (r + 2) := by omega
    nlinarith
  · by_contra hc
    push Not at hc
    have : 2 ^ (r + 2) + 1 ≤ (z + 2 ^ (h - 1)) / 2 ^ h := by omega
    nlinarith

/-- **The phase cosine numerator.** -/
theorem aP_val : G (pe q β o + 2) = CoefR.phCN r β k := by
  have hx := S.xr_val
  have hzb := zR_bd r β S.hkB
  have hxb := round_bd (r := r) (β := β) hzb
  rw [← hx] at hxb
  have h1 := S.fixR 1 (by norm_num)
  rw [rdE, ite_eq_right (by norm_num), ite_eq_left rfl] at h1
  simp only [XE.eval] at h1
  have h2 := S.fixR 2 (by norm_num)
  rw [rdE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_left rfl] at h2
  simp only [XE.eval] at h2
  have hr2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hm1 : G (pe q β o + 1) = min (G (pe q β o)) (2 ^ r) := by
    rw [h1, minE_eval]
    refine S.inRA (κ := r + 3) ?_ (by omega)
    rw [abs_le] at hxb ⊢
    have : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
    have h0 : (0 : ℤ) ≤ 2 ^ r := by positivity
    constructor <;> linarith
  rw [h2, maxE_eval, hm1, CfB.phCN_eq, ← hx]
  · rfl
  · rw [hm1]
    refine S.inRA (κ := r + 3) ?_ (by omega)
    rw [abs_le] at hxb ⊢
    have : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
    have h0 : (0 : ℤ) ≤ 2 ^ r := by positivity
    constructor
    · have := min_le_left (G (pe q β o)) (2 ^ r)
      linarith
    · have := min_le_right (G (pe q β o)) (2 ^ r)
      rcases le_total (G (pe q β o)) (2 ^ r) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith

/-- **The phase sine numerator.** -/
theorem bP_val : G (pe q β o + 5) = CoefR.phSN r β k := by
  have hx := S.xi_val
  have hzb := zI_bd r β S.hkB
  have hzb' : |0 - zI r β k| ≤ 2 ^ (bP r β + 1) := by rw [zero_sub, abs_neg]; exact hzb
  have hxb := round_bd (r := r) (β := β) hzb'
  rw [← hx] at hxb
  have h1 := S.fixR 4 (by norm_num)
  rw [rdE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_left rfl] at h1
  simp only [XE.eval] at h1
  have h2 := S.fixR 5 (by norm_num)
  rw [rdE, ite_eq_right (by norm_num), ite_eq_right (by norm_num), ite_eq_right (by norm_num),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num)] at h2
  simp only [XE.eval] at h2
  have hm1 : G (pe q β o + 4) = min (G (pe q β o + 3)) (2 ^ r) := by
    rw [h1, minE_eval]
    refine S.inRA (κ := r + 3) ?_ (by omega)
    rw [abs_le] at hxb ⊢
    have : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
    have h0 : (0 : ℤ) ≤ 2 ^ r := by positivity
    have hr2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    constructor <;> linarith
  rw [h2, maxE_eval, hm1, CfB.phSN_eq, ← hx]
  · rfl
  · rw [hm1]
    refine S.inRA (κ := r + 3) ?_ (by omega)
    rw [abs_le] at hxb ⊢
    have : (2 : ℤ) ^ (r + 3) = 2 * 2 ^ (r + 2) := by rw [pow_succ]; ring
    have h0 : (0 : ℤ) ≤ 2 ^ r := by positivity
    have hr2 : (2 : ℤ) ^ r ≤ 2 ^ (r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    constructor
    · have := min_le_left (G (pe q β o + 3)) (2 ^ r)
      linarith
    · rcases le_total (G (pe q β o + 3)) (2 ^ r) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith

/-- The value of field `f`. -/
def fV (r β : ℕ) (d k f : ℕ) : ℤ :=
  if f = 0 then (CoefR.flagCN r d : ℤ) else if f = 1 then (CoefR.flagSN r d : ℤ)
  else if f = 2 then CoefR.phCN r β k else CoefR.phSN r β k

theorem vPos_val {f : ℕ} (hf : f < 4) : G (vPos q β o f) = fV r β d k f := by
  unfold vPos fV
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · simp only [ite_true]; exact S.aF_val
  · simp only [show (1 : ℕ) ≠ 0 by omega, ite_false, ite_true]; exact S.bF_val
  · simp only [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false, ite_true]
    exact S.aP_val
  · simp only [show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega,
      show (3 : ℕ) ≠ 2 by omega, ite_false]
    exact S.bP_val

theorem fV_bd {f : ℕ} (hf : f < 4) : (fV r β d k f).natAbs ≤ 2 ^ r := by
  unfold fV
  rcases (show f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 by omega) with rfl | rfl | rfl | rfl
  · simpa using CoefR.flagCN_le r d
  · simpa using CoefR.flagSN_le r d
  · simpa using CoefR.phCN_natAbs_le r β k
  · simpa using CoefR.phSN_natAbs_le r β k

/-- **The signs** `[v_f < 0]`. -/
theorem ng_val {f : ℕ} (hf : f < 4) :
    G (os q β o + 2 * f) = if fV r β d k f < 0 then 1 else 0 := by
  have h := S.fixS (2 * f) (by omega)
  rw [h, sgE, ite_eq_left (by omega)]
  simp only [XE.eval]
  rw [show 2 * f / 2 = f by omega]
  have hev : (sub (cst (-1)) (var (vPos q β o f))).eval G = -1 - fV r β d k f := by
    simp only [eval, S.vPos_val hf]
  have hR : InRange W ((sub (cst (-1)) (var (vPos q β o f))).eval G) := by
    rw [hev]
    refine S.inR (κ := r + 1) ?_ (by omega)
    have := S.fV_bd hf
    have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    have h1 := Nat.one_le_two_pow (n := r)
    omega
  by_cases hn : fV r β d k f < 0
  · rw [ite_eq_left hn, AngC.geZ_one hR (by rw [hev]; omega)]
  · rw [ite_eq_right hn, AngC.geZ_zero hR (by rw [hev]; omega)]

/-- **The magnitudes** `|v_f|`. -/
theorem mag_val {f : ℕ} (hf : f < 4) :
    G (os q β o + 2 * f + 1) = ((fV r β d k f).natAbs : ℤ) := by
  have h := S.fixS (2 * f + 1) (by omega)
  rw [show os q β o + (2 * f + 1) = os q β o + 2 * f + 1 by ring] at h
  rw [h, sgE, ite_eq_right (by omega)]
  simp only [XE.eval, eval]
  rw [show (2 * f + 1) / 2 = f by omega, S.vPos_val hf, S.ng_val hf]
  split_ifs with hn
  · rw [Int.ofNat_natAbs_of_nonpos hn.le]; ring
  · rw [Int.natAbs_of_nonneg (by omega)]; ring

theorem natAbs_lt (f : ℕ) (hf : f < 4) : (fV r β d k f).natAbs < 2 ^ (r + 1) := by
  have := S.fV_bd hf
  have h2 : (2 : ℕ) ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
  have h1 := Nat.one_le_two_pow (n := r)
  omega

/-- The parity of one signed field in the block's words. -/
theorem fieldPar {f : ℕ} (hf : f < 4) (pq : ℕ) :
    (add (sumF (r + 1) fun i => mul (bitE (var (os q β o + 2 * f + 1)) i) (var (pq + i)))
        (mul (var (os q β o + 2 * f)) (var (pq + (r + 1))))).eval G =
      dotI (CoefR.sField r (fV r β d k f)) G pq := by
  rw [dotI_sField r (S.natAbs_lt f hf)]
  simp only [eval]
  rw [sumF_eval, S.ng_val hf]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [eval]
  rw [bitE_eval', eval, S.mag_val hf]
  push_cast
  rfl

/-- **The parity of the coefficient fields** with the mask words. -/
theorem par_val : G (pP q β o) = dotI (CoefR.coefFields Kh r β d k) G pm := by
  rw [S.fixP, parE]
  simp only [XE.eval, eval]
  rw [sumF_eval, sumF_eval]
  have hh : flagH d < 2 ^ Kh := lt_of_le_of_lt S.flagH_le' S.hKh
  have hsum : ∑ i ∈ Finset.range Kh, (mul (bitE (var (o + q + 1)) i) (var (pm + i))).eval G =
      ∑ i ∈ Finset.range Kh, ((flagH d / 2 ^ i % 2 : ℕ) : ℤ) * G (pm + i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval]
    rw [bitE_eval', eval, S.h_val]
    push_cast
    rfl
  have hf : ∑ f ∈ Finset.range 4, (add (sumF (r + 1) fun i =>
        mul (bitE (var (os q β o + 2 * f + 1)) i) (var (pm + Kh + f * (r + 2) + i)))
        (mul (var (os q β o + 2 * f)) (var (pm + Kh + f * (r + 2) + (r + 1))))).eval G =
      ∑ f ∈ Finset.range 4, dotI (CoefR.sField r (fV r β d k f)) G (pm + Kh + f * (r + 2)) :=
    Finset.sum_congr rfl fun f hf => S.fieldPar (Finset.mem_range.1 hf) _
  rw [hsum, hf]
  unfold CoefR.coefFields CoefR.coefW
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

end CIn

end Values

end CfB

end Refined

end LinearQuerySynthesis
