/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LinMD
import LinearQuerySynthesis.Refined.LinPort
import LinearQuerySynthesis.Refined.LinSwap
import LinearQuerySynthesis.Elem.TrmEnc

/-!
# The mixed label exchange with a linear number of gates per digit step

The exchange of the label word `w` with the number `N = b + 2 (y + c_Y x)` of a mixed target
`((x, y), b)` when `w < D`, as a let-program on one word `V = x + 2^mX (y + 2^mY (b + 2 w))`:
unpack the digits by shifts, form `c_Y x` by `ℓ` shift-and-add steps, exchange, and recover the
new digits `⌊N'/2⌋ mod c_Y` and `⌊⌊N'/2⌋ / c_Y⌋` by `ℓ` steps of restoring long division. When
`x < 2^ℓ` and `D ≤ 2 c_Y 2^ℓ` it computes the same digits as `Elem.mixProg`, with
`(55 + 42 ℓ) W` gates on words of `W = mX + mY + K + 4` bits instead of `O(W^2)` per
instruction.

* `lmixProg`, `lmixO`, **`lmixProg_spec`**;
* `wordsZ_four`: the word of the four digit blocks;
* `lpMixC`, **`lpMix_impl`**: the analogue of `Elem.pMix_impl`, with `LPMixA`, `lpMixG`, `lmixB`
  and `length_lpMixC_le`;
* **`ltagEx_impl`**: the analogue of `Elem.tagEx_impl`, the exchange of the terminal tag, with
  `ℓ` steps for `d ≤ 2^ℓ`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open Matrix SLC Elem

/-! ### Unpacking -/

/-- Division of a split number by its base. -/
theorem lsplit_div {x P A : ℕ} (hx : x < P) : ((x + P * A : ℕ) : ℤ) / (P : ℤ) = (A : ℤ) := by
  rw [← Int.natCast_div, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add]

/-- **The unpacking of the word** `V = x + 2^mX (y + 2^mY (b + 2 w))` (variable `0`): `1` is
`⌊V / 2^mX⌋`, `2` its shift back, `3` is `x`, `4` is `b + 2 w`, `5` its shift back, `6` is `y`,
`7` is `w`, `8` is `2 w`, `9` is `b`, `10` is zero. -/
def lmixHead (mX mY : ℕ) : List LE :=
  [.e (.sar (.var 0) mX), .shl 1 mX, .e (.sub (.var 0) (.var 2)),
    .e (.sar (.var 1) mY), .shl 4 mY, .e (.sub (.var 1) (.var 5)),
    .e (.sar (.var 4) 1), .shl 7 1, .e (.sub (.var 4) (.var 8)), .e (.cst 0)]

theorem lmixHead_length (mX mY : ℕ) : (lmixHead mX mY).length = 10 := rfl

theorem lmixHead_ok (mX mY : ℕ) : LLetsOK (lmixHead mX mY) 1 := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_nil _))))))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt]
  all_goals omega

theorem lletsCost_lmixHead (mX mY W : ℕ) : lletsCost W (lmixHead mX mY) = 19 * W := by
  simp only [lletsCost, lmixHead, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  ring

/-- **The unpacking is in range and computes the digits.** -/
theorem lmixHead_spec {mX mY K Wd x y bb w : ℕ} (hx : x < 2 ^ mX) (hy : y < 2 ^ mY)
    (hb : bb ≤ 1) (hw : w < 2 ^ K) (hWd : mX + mY + K + 2 ≤ Wd) {v : ℕ → ℤ}
    (hv : v 0 = ((x + 2 ^ mX * (y + 2 ^ mY * (bb + 2 * w)) : ℕ) : ℤ)) :
    LLetsIn Wd (lmixHead mX mY) v 1 ∧
      lletsEval (lmixHead mX mY) v 1 3 = (x : ℤ) ∧ lletsEval (lmixHead mX mY) v 1 6 = (y : ℤ) ∧
      lletsEval (lmixHead mX mY) v 1 7 = (w : ℤ) ∧
      lletsEval (lmixHead mX mY) v 1 9 = (bb : ℤ) ∧ lletsEval (lmixHead mX mY) v 1 10 = 0 := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (lmixHead mX mY) v 1 = F := ⟨_, rfl⟩
  have hok := lmixHead_ok mX mY
  have hfix : ∀ j (hj : j < 10), F (1 + j) =
      ((lmixHead mX mY)[j]'(by rw [lmixHead_length]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have f0 : F 0 = v 0 := by rw [← hF]; exact lletsEval_lt _ _ _ (by norm_num)
  obtain ⟨B, hB⟩ : ∃ B, bb + 2 * w = B := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, y + 2 ^ mY * B = A := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, x + 2 ^ mX * A = V := ⟨_, rfl⟩
  rw [hB, hA, hV] at hv
  have e2X : (2 : ℤ) ^ mX = ((2 ^ mX : ℕ) : ℤ) := by push_cast; rfl
  have e2Y : (2 : ℤ) ^ mY = ((2 ^ mY : ℕ) : ℤ) := by push_cast; rfl
  -- the sizes
  have hpK := Nat.two_pow_pos K
  have hBlt : B + 1 ≤ 2 ^ (K + 1) := by rw [pow_succ]; omega
  have hAlt : A + 1 ≤ 2 ^ (mY + K + 1) := by
    have h1 : 2 ^ mY * (B + 1) ≤ 2 ^ mY * 2 ^ (K + 1) := Nat.mul_le_mul_left _ hBlt
    rw [show mY + K + 1 = mY + (K + 1) by omega, pow_add]
    rw [mul_add, mul_one] at h1
    omega
  have hVlt : V + 1 ≤ 2 ^ (mX + mY + K + 1) := by
    have h1 : 2 ^ mX * (A + 1) ≤ 2 ^ mX * 2 ^ (mY + K + 1) := Nat.mul_le_mul_left _ hAlt
    rw [show mX + mY + K + 1 = mX + (mY + K + 1) by omega, pow_add]
    rw [mul_add, mul_one] at h1
    omega
  have hAV : 2 ^ mX * A ≤ V := by omega
  have hA1 : A ≤ 2 ^ mX * A := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos mX)
  have hBA : 2 ^ mY * B ≤ A := by omega
  have hB1 : B ≤ 2 ^ mY * B := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos mY)
  have hW1 : (2 : ℤ) ^ (mX + mY + K + 1) ≤ 2 ^ (Wd - 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hVz : ((V : ℕ) : ℤ) + 1 ≤ 2 ^ (Wd - 1) := by
    have : ((V + 1 : ℕ) : ℤ) ≤ ((2 ^ (mX + mY + K + 1) : ℕ) : ℤ) := by exact_mod_cast hVlt
    push_cast at this
    linarith
  -- the values
  have f1 : F 1 = (A : ℤ) := by
    rw [hfix 0 (by omega)]
    show F 0 / 2 ^ mX = _
    rw [f0, hv, ← hV, e2X, lsplit_div hx]
  have f2 : F 2 = ((2 ^ mX * A : ℕ) : ℤ) := by
    rw [hfix 1 (by omega)]
    show F 1 * 2 ^ mX = _
    rw [f1]; push_cast; ring
  have f3 : F 3 = (x : ℤ) := by
    rw [hfix 2 (by omega)]
    show F 0 - F 2 = _
    rw [f0, f2, hv, ← hV]; push_cast; ring
  have f4 : F 4 = (B : ℤ) := by
    rw [hfix 3 (by omega)]
    show F 1 / 2 ^ mY = _
    rw [f1, ← hA, e2Y, lsplit_div hy]
  have f5 : F 5 = ((2 ^ mY * B : ℕ) : ℤ) := by
    rw [hfix 4 (by omega)]
    show F 4 * 2 ^ mY = _
    rw [f4]; push_cast; ring
  have f6 : F 6 = (y : ℤ) := by
    rw [hfix 5 (by omega)]
    show F 1 - F 5 = _
    rw [f1, f5, ← hA]; push_cast; ring
  have f7 : F 7 = (w : ℤ) := by
    rw [hfix 6 (by omega)]
    show F 4 / 2 ^ 1 = _
    rw [f4, ← hB, pow_one]; push_cast; omega
  have f8 : F 8 = 2 * (w : ℤ) := by
    rw [hfix 7 (by omega)]
    show F 7 * 2 ^ 1 = _
    rw [f7]; ring
  have f9 : F 9 = (bb : ℤ) := by
    rw [hfix 8 (by omega)]
    show F 4 - F 8 = _
    rw [f4, f8, ← hB]; push_cast; ring
  have f10 : F 10 = 0 := by
    rw [hfix 9 (by omega)]
    rfl
  -- the ranges
  have hAz : (A : ℤ) ≤ V := by exact_mod_cast (hA1.trans hAV)
  have hBz : (B : ℤ) ≤ A := by exact_mod_cast (hB1.trans hBA)
  have hwB : 2 * (w : ℤ) ≤ B := by exact_mod_cast (show 2 * w ≤ B by omega)
  have hxV : (x : ℤ) ≤ V := by exact_mod_cast (show x ≤ V by omega)
  have hyA : (y : ℤ) ≤ A := by exact_mod_cast (show y ≤ A by omega)
  have hbB : (bb : ℤ) ≤ B := by exact_mod_cast (show bb ≤ B by omega)
  have hAXz : ((2 ^ mX * A : ℕ) : ℤ) ≤ V := by exact_mod_cast hAV
  have hBYz : ((2 ^ mY * B : ℕ) : ℤ) ≤ A := by exact_mod_cast hBA
  have hin : ∀ z : ℤ, 0 ≤ z → z ≤ V → InRange Wd z := fun z h0 h1 =>
    ⟨by have : (0 : ℤ) ≤ 2 ^ (Wd - 1) := by positivity
        linarith, by linarith⟩
  refine ⟨?_, by rw [hF]; exact f3, by rw [hF]; exact f6, by rw [hF]; exact f7,
    by rw [hF]; exact f9, by rw [hF]; exact f10⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj10 : j < 10 := by simpa [lmixHead] using hj
  interval_cases j
  · simp only [lmixHead, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval]
    rw [show F 0 / 2 ^ mX = F 1 from (hfix 0 (by omega)).symm, f0, hv, f1]
    exact ⟨hin _ (by positivity) le_rfl, hin _ (by positivity) hAz⟩
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show F 1 * 2 ^ mX = F 2 from (hfix 1 (by omega)).symm, f2]
    exact hin _ (by positivity) hAXz
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F 0 - F 2 = F 3 from (hfix 2 (by omega)).symm, f0, hv, f2, f3]
    exact ⟨hin _ (by positivity) le_rfl, hin _ (by positivity) hAXz, hin _ (by positivity) hxV⟩
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F 1 / 2 ^ mY = F 4 from (hfix 3 (by omega)).symm, f1, f4]
    exact ⟨hin _ (by positivity) hAz, hin _ (by positivity) (hBz.trans hAz)⟩
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show F 4 * 2 ^ mY = F 5 from (hfix 4 (by omega)).symm, f5]
    exact hin _ (by positivity) (hBYz.trans hAz)
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F 1 - F 5 = F 6 from (hfix 5 (by omega)).symm, f1, f5, f6]
    exact ⟨hin _ (by positivity) hAz, hin _ (by positivity) (hBYz.trans hAz),
      hin _ (by positivity) (hyA.trans hAz)⟩
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F 4 / 2 ^ 1 = F 7 from (hfix 6 (by omega)).symm, f4, f7]
    exact ⟨hin _ (by positivity) (hBz.trans hAz),
      hin _ (by positivity) (by linarith [hBz.trans hAz])⟩
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show F 7 * 2 ^ 1 = F 8 from (hfix 7 (by omega)).symm, f8]
    exact hin _ (by positivity) (hwB.trans (hBz.trans hAz))
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F 4 - F 8 = F 9 from (hfix 8 (by omega)).symm, f4, f8, f9]
    exact ⟨hin _ (by positivity) (hBz.trans hAz), hin _ (by positivity) (hwB.trans (hBz.trans hAz)),
      hin _ (by positivity) (hbB.trans (hBz.trans hAz))⟩
  · simp only [lmixHead, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn]
    exact hin _ le_rfl (by positivity)

/-! ### The exchange -/

/-- **The exchange**, from base `t`, on `y` (variable `6`), `w` (`7`), `b` (`9`) and `c_Y x`
(variable `P`): `t` is `s = y + c_Y x`, `t + 1` is `2 s`, `t + 2` is `N = b + 2 s`, `t + 3` is
`[w < D]`, `t + 4` is the new number `N'`, `t + 5` the new word, `t + 6` is `⌊N'/2⌋`, `t + 7` its
shift back, `t + 8` is `N' mod 2`. -/
def lmixMid (K D P t : ℕ) : List LE :=
  [.e (.add (.var 6) (.var P)), .shl t 1, .e (.add (.var 9) (.var (t + 1))),
    .e (.sub (.cst 0) (.sar (.sub (.var 7) (.cst D)) K)),
    .sel (t + 3) 7 (t + 2), .sel (t + 3) (t + 2) 7,
    .e (.sar (.var (t + 4)) 1), .shl (t + 6) 1, .e (.sub (.var (t + 4)) (.var (t + 7)))]

theorem lmixMid_length (K D P t : ℕ) : (lmixMid K D P t).length = 9 := rfl

theorem lmixMid_ok {K D P t : ℕ} (hP : P < t) (ht : 10 ≤ t) : LLetsOK (lmixMid K D P t) t := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem lletsCost_lmixMid (K D P t W : ℕ) : lletsCost W (lmixMid K D P t) = 36 * W := by
  simp only [lletsCost, lmixMid, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    LE.cost, wcostE]
  ring

/-- **The exchange is in range and computes the new number, word and digits.** -/
theorem lmixMid_spec {K D P t Wd y cx bb w : ℕ} (hP : P < t) (ht : 10 ≤ t) (hD : D ≤ 2 ^ K)
    (hb : bb ≤ 1) (hw : w < 2 ^ K) (hn : bb + 2 * (y + cx) < D) (hKW : K + 2 ≤ Wd)
    {v : ℕ → ℤ} (h6 : v 6 = (y : ℤ)) (hPv : v P = (cx : ℤ)) (h7 : v 7 = (w : ℤ))
    (h9 : v 9 = (bb : ℤ)) :
    LLetsIn Wd (lmixMid K D P t) v t ∧
      (∀ u < t, lletsEval (lmixMid K D P t) v t u = v u) ∧
      lletsEval (lmixMid K D P t) v t (t + 4) =
        ((if w < D then w else bb + 2 * (y + cx) : ℕ) : ℤ) ∧
      lletsEval (lmixMid K D P t) v t (t + 5) =
        ((if w < D then bb + 2 * (y + cx) else w : ℕ) : ℤ) ∧
      lletsEval (lmixMid K D P t) v t (t + 6) =
        (((if w < D then w else bb + 2 * (y + cx)) / 2 : ℕ) : ℤ) ∧
      lletsEval (lmixMid K D P t) v t (t + 8) =
        (((if w < D then w else bb + 2 * (y + cx)) % 2 : ℕ) : ℤ) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (lmixMid K D P t) v t = F := ⟨_, rfl⟩
  have hok := lmixMid_ok (K := K) (D := D) hP ht
  have hfix : ∀ j (hj : j < 9), F (t + j) =
      ((lmixMid K D P t)[j]'(by rw [lmixMid_length]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have hlt : ∀ u < t, F u = v u := fun u hu => by rw [← hF]; exact lletsEval_lt _ _ _ hu
  obtain ⟨N, hN⟩ : ∃ N, bb + 2 * (y + cx) = N := ⟨_, rfl⟩
  rw [hN] at hn ⊢
  obtain ⟨N', hN'⟩ : ∃ N', (if w < D then w else N) = N' := ⟨_, rfl⟩
  obtain ⟨W', hW'⟩ : ∃ W', (if w < D then N else w) = W' := ⟨_, rfl⟩
  rw [hN', hW']
  have hpK : (0 : ℤ) < 2 ^ K := by positivity
  have hDz : (D : ℤ) ≤ 2 ^ K := by exact_mod_cast hD
  have hwz : (w : ℤ) < 2 ^ K := by exact_mod_cast hw
  have hKW' : (2 : ℤ) ^ (Wd - 1) = 2 * 2 ^ (Wd - 2) := by
    rw [show Wd - 1 = Wd - 2 + 1 by omega, pow_succ]; ring
  have hK2 : (2 : ℤ) ^ K ≤ 2 ^ (Wd - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hND : N' < D := by rw [← hN']; split_ifs with h <;> omega
  have hWD : W' < 2 ^ K := by rw [← hW']; split_ifs with h <;> omega
  have hNz : (N' : ℤ) < 2 ^ K := by
    have : (N' : ℤ) < D := by exact_mod_cast hND
    linarith
  have hWz : (W' : ℤ) < 2 ^ K := by exact_mod_cast hWD
  have hNNz : (N : ℤ) < 2 ^ K := by
    have : (N : ℤ) < D := by exact_mod_cast hn
    linarith
  have f0 : F t = ((y + cx : ℕ) : ℤ) := by
    have := hfix 0 (by omega)
    rw [add_zero] at this
    rw [this]
    show F 6 + F P = _
    rw [hlt 6 (by omega), hlt P hP, h6, hPv]; push_cast; ring
  have f1 : F (t + 1) = ((2 * (y + cx) : ℕ) : ℤ) := by
    rw [hfix 1 (by omega)]
    show F (t + 0) * 2 ^ 1 = _
    rw [add_zero, f0]; push_cast; ring
  have f2 : F (t + 2) = (N : ℤ) := by
    rw [hfix 2 (by omega)]
    show F 9 + F (t + 1) = _
    rw [hlt 9 (by omega), h9, f1, ← hN]; push_cast; ring
  have hs : ((w : ℤ) - D) / 2 ^ K = if w < D then -1 else 0 := by
    split_ifs with h
    · exact lediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have f3 : F (t + 3) = if w < D then 1 else 0 := by
    rw [hfix 3 (by omega)]
    show 0 - (F 7 - D) / 2 ^ K = _
    rw [hlt 7 (by omega), h7, hs]
    split_ifs <;> simp
  have hodd : (F (t + 3) % 2 = 1) ↔ w < D := by
    rw [f3]; split_ifs with h <;> simp [h]
  have f4 : F (t + 4) = (N' : ℤ) := by
    rw [hfix 4 (by omega)]
    show (if F (t + 3) % 2 = 1 then F 7 else F (t + 2)) = _
    rw [hlt 7 (by omega), h7, f2, ← hN']
    by_cases h : w < D
    · rw [ite_eq_left (hodd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h')), ite_eq_right h]
  have f5 : F (t + 5) = (W' : ℤ) := by
    rw [hfix 5 (by omega)]
    show (if F (t + 3) % 2 = 1 then F (t + 2) else F 7) = _
    rw [hlt 7 (by omega), h7, f2, ← hW']
    by_cases h : w < D
    · rw [ite_eq_left (hodd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h')), ite_eq_right h]
  have f6 : F (t + 6) = ((N' / 2 : ℕ) : ℤ) := by
    rw [hfix 6 (by omega)]
    show F (t + 4) / 2 ^ 1 = _
    rw [f4, pow_one]; omega
  have f7 : F (t + 7) = 2 * ((N' / 2 : ℕ) : ℤ) := by
    rw [hfix 7 (by omega)]
    show F (t + 6) * 2 ^ 1 = _
    rw [f6]; ring
  have f8 : F (t + 8) = ((N' % 2 : ℕ) : ℤ) := by
    rw [hfix 8 (by omega)]
    show F (t + 4) - F (t + 7) = _
    rw [f4, f7]; omega
  have hpW : (0 : ℤ) < 2 ^ (Wd - 2) := by positivity
  have hin : ∀ z : ℤ, -(2 ^ K) ≤ z → z ≤ 2 ^ K → InRange Wd z := fun z h0 h1 =>
    ⟨by rw [hKW']; linarith, by rw [hKW']; linarith⟩
  have hin0 : ∀ z : ℤ, 0 ≤ z → z ≤ 2 ^ K → InRange Wd z := fun z h0 h1 =>
    hin z (by linarith) h1
  have hsN : ((y + cx : ℕ) : ℤ) ≤ N := by rw [← hN]; push_cast; omega
  have h2N : ((2 * (y + cx) : ℕ) : ℤ) ≤ N := by rw [← hN]; push_cast; omega
  refine ⟨?_, fun u hu => by rw [hF]; exact hlt u hu, by rw [hF]; exact f4,
    by rw [hF]; exact f5, by rw [hF]; exact f6, by rw [hF]; exact f8⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj9 : j < 9 := by simpa [lmixMid] using hj
  have hy0 : (0 : ℤ) ≤ (y : ℤ) := by positivity
  have hc0 : (0 : ℤ) ≤ (cx : ℤ) := by positivity
  have hyN : (y : ℤ) ≤ N := by push_cast at hsN; linarith
  have hcN : (cx : ℤ) ≤ N := by push_cast at hsN; linarith
  interval_cases j
  · simp only [lmixMid, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval]
    rw [show F 6 + F P = F (t + 0) from (hfix 0 (by omega)).symm, add_zero, f0, hlt 6 (by omega),
      hlt P hP, h6, hPv]
    refine ⟨hin0 _ hy0 (by linarith), hin0 _ hc0 (by linarith),
      hin0 _ (by linarith) (by linarith)⟩
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show F t * 2 ^ 1 = F (t + 1) from (hfix 1 (by omega)).symm, f1]
    exact hin0 _ (by positivity) (by linarith)
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F 9 + F (t + 1) = F (t + 2) from (hfix 2 (by omega)).symm, f2, hlt 9 (by omega), h9,
      f1]
    have hbN : (bb : ℤ) ≤ N := by rw [← hN]; push_cast; omega
    exact ⟨hin0 _ (by positivity) (by linarith), hin0 _ (by positivity) (by linarith),
      hin0 _ (by positivity) hNNz.le⟩
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [hlt 7 (by omega), h7, hs]
    have hD0 : (0 : ℤ) ≤ D := by positivity
    have hw0 : (0 : ℤ) ≤ w := by positivity
    refine ⟨hin _ (by linarith) (by linarith), ⟨⟨hin0 _ hw0 hwz.le, hin0 _ hD0 hDz,
      hin _ (by linarith) (by linarith)⟩, ?_⟩, ?_⟩
    · split_ifs <;> exact hin _ (by linarith) (by linarith)
    · split_ifs <;> exact hin _ (by linarith) (by linarith)
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show (if F (t + 3) % 2 = 1 then F 7 else F (t + 2)) = F (t + 4) from
      (hfix 4 (by omega)).symm, f4]
    exact hin0 _ (by positivity) hNz.le
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show (if F (t + 3) % 2 = 1 then F (t + 2) else F 7) = F (t + 5) from
      (hfix 5 (by omega)).symm, f5]
    exact hin0 _ (by positivity) hWz.le
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F (t + 4) / 2 ^ 1 = F (t + 6) from (hfix 6 (by omega)).symm, f4, f6]
    exact ⟨hin0 _ (by positivity) hNz.le, hin0 _ (by positivity) (by omega)⟩
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn]
    rw [show F (t + 6) * 2 ^ 1 = F (t + 7) from (hfix 7 (by omega)).symm, f7]
    exact hin _ (by omega) (by omega)
  · simp only [lmixMid, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval]
    rw [show F (t + 4) - F (t + 7) = F (t + 8) from (hfix 8 (by omega)).symm, f4, f7, f8]
    exact ⟨hin _ (by omega) hNz.le, hin _ (by omega) (by omega), hin _ (by omega) (by omega)⟩

/-! ### The program -/

/-- **The linear mixed exchange program** on the word `V = x + 2^mX (y + 2^mY (b + 2 w))`
(variable `0`): the unpacking, `ℓ` multiplication steps forming `c_Y x`, the exchange, and `ℓ`
long-division steps of `⌊N'/2⌋` by `c_Y`. -/
def lmixProg (mX mY K ℓ cY D : ℕ) : List LE :=
  lmixHead mX mY ++ (mulSteps 10 cY 11 3 10 0 ℓ ++ (lmixMid K D (maPos 11 10 ℓ) (11 + 6 * ℓ) ++
    divSteps 10 cY (mX + mY) (20 + 6 * ℓ) (17 + 6 * ℓ) 10 ℓ))

/-- The outputs: the bits of the new `x`, `y`, `b`, then of the new word. -/
def lmixO (mX mY K ℓ : ℕ) (q : Fin (1 * (mX + mY + 1 + K))) : ℕ × ℕ :=
  if (q : ℕ) < mX then (dqPos (20 + 6 * ℓ) 10 ℓ, (q : ℕ))
  else if (q : ℕ) < mX + mY then (drPos (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ, (q : ℕ) - mX)
  else if (q : ℕ) = mX + mY then (19 + 6 * ℓ, 0)
  else (16 + 6 * ℓ, (q : ℕ) - (mX + mY + 1))

theorem lmixProg_length (mX mY K ℓ cY D : ℕ) :
    (lmixProg mX mY K ℓ cY D).length = 19 + 13 * ℓ := by
  simp only [lmixProg, List.length_append, lmixHead_length, mulSteps_length, lmixMid_length,
    divSteps_length]
  ring

theorem lmixProg_ok (mX mY K ℓ cY D : ℕ) : LLetsOK (lmixProg mX mY K ℓ cY D) 1 := by
  refine LLetsOK_append (lmixHead_ok mX mY) ?_
  rw [lmixHead_length]
  refine LLetsOK_append (mulSteps_ok _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) ?_
  rw [mulSteps_length, show 1 + 10 + 6 * ℓ = 11 + 6 * ℓ by ring]
  refine LLetsOK_append (lmixMid_ok (maPos_lt 11 10 ℓ (by norm_num)) (by omega)) ?_
  rw [lmixMid_length, show 11 + 6 * ℓ + 9 = 20 + 6 * ℓ by ring]
  exact divSteps_ok _ _ _ _ _ _ _ (by omega) (by omega) (by omega)

theorem lletsCost_lmixProg (mX mY K ℓ cY D W : ℕ) :
    lletsCost W (lmixProg mX mY K ℓ cY D) = (55 + 42 * ℓ) * W := by
  simp only [lmixProg, lletsCost_append, lletsCost_lmixHead, lletsCost_mulSteps,
    lletsCost_lmixMid, lletsCost_divSteps]
  ring

/-- **The linear mixed exchange program is in range and computes the exchanged digits and
word**, when `x < 2^ℓ` and `D ≤ 2 c_Y 2^ℓ`: the same values as `Elem.mixProg_spec`. -/
theorem lmixProg_spec {mX mY K ℓ cY D x y bb w : ℕ} (hℓ : ℓ ≤ mX) (hcY : 0 < cY)
    (hcYm : cY ≤ 2 ^ mY) (hD : D ≤ 2 ^ K) (hD2 : D ≤ 2 * (cY * 2 ^ ℓ)) (hb1 : bb ≤ 1)
    (hx : x < 2 ^ ℓ) (hy : y < 2 ^ mY) (hw : w < 2 ^ K) (hn : bb + 2 * (y + cY * x) < D)
    {v : ℕ → ℤ} (hv : v 0 = ((x + 2 ^ mX * (y + 2 ^ mY * (bb + 2 * w)) : ℕ) : ℤ)) :
    LLetsIn (mX + mY + K + 4) (lmixProg mX mY K ℓ cY D) v 1 ∧
      lletsEval (lmixProg mX mY K ℓ cY D) v 1 (dqPos (20 + 6 * ℓ) 10 ℓ) =
        (((if w < D then w else bb + 2 * (y + cY * x)) / 2 / cY : ℕ) : ℤ) ∧
      lletsEval (lmixProg mX mY K ℓ cY D) v 1 (drPos (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ) =
        (((if w < D then w else bb + 2 * (y + cY * x)) / 2 % cY : ℕ) : ℤ) ∧
      lletsEval (lmixProg mX mY K ℓ cY D) v 1 (19 + 6 * ℓ) =
        (((if w < D then w else bb + 2 * (y + cY * x)) % 2 : ℕ) : ℤ) ∧
      lletsEval (lmixProg mX mY K ℓ cY D) v 1 (16 + 6 * ℓ) =
        ((if w < D then bb + 2 * (y + cY * x) else w : ℕ) : ℤ) := by
  have hpl : 2 ^ ℓ ≤ 2 ^ mX := Nat.pow_le_pow_right (by norm_num) hℓ
  have hxX : x < 2 ^ mX := hx.trans_le hpl
  have hcS : cY * 2 ^ ℓ ≤ 2 ^ (mX + mY) := by
    rw [pow_add, mul_comm (2 ^ mX)]
    exact Nat.mul_le_mul hcYm hpl
  have hSW : 2 ^ (mX + mY) ≤ 2 ^ (mX + mY + K + 4 - 2) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  -- the unpacking
  obtain ⟨g1, g3, g6, g7, g9, g10⟩ := lmixHead_spec (Wd := mX + mY + K + 4) hxX hy hb1 hw
    (by omega) hv
  obtain ⟨E1, hE1⟩ : ∃ E, lletsEval (lmixHead mX mY) v 1 = E := ⟨_, rfl⟩
  rw [hE1] at g3 g6 g7 g9 g10
  -- the multiplication
  have hxW : x < 2 ^ (mX + mY + K + 4 - 2) :=
    hxX.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨i1, i2, -, i4⟩ := mulSteps_spec (W := mX + mY + K + 4) (Z := 10) (c := cY) (x := x)
    (by omega) hxW ℓ 11 3 10 0 E1 (by norm_num) (by norm_num) (by norm_num)
    (by rw [zero_add]; omega) g10 (by rw [g3, pow_zero, Nat.div_one])
    (by rw [g10, pow_zero, Nat.mod_one, mul_zero, Nat.cast_zero])
  obtain ⟨E2, hE2⟩ : ∃ E, lletsEval (mulSteps 10 cY 11 3 10 0 ℓ) E1 11 = E := ⟨_, rfl⟩
  rw [hE2] at i2 i4
  rw [zero_add, Nat.mod_eq_of_lt hx] at i4
  -- the exchange
  obtain ⟨m1, m2, m4, m5, m6, m8⟩ := lmixMid_spec (K := K) (D := D) (Wd := mX + mY + K + 4)
    (maPos_lt 11 10 ℓ (by norm_num)) (by omega) hD hb1 hw hn (by omega) (v := E2)
    (by rw [i2 6 (by norm_num), g6]) i4 (by rw [i2 7 (by norm_num), g7])
    (by rw [i2 9 (by norm_num), g9])
  obtain ⟨E3, hE3⟩ : ∃ E,
      lletsEval (lmixMid K D (maPos 11 10 ℓ) (11 + 6 * ℓ)) E2 (11 + 6 * ℓ) = E := ⟨_, rfl⟩
  rw [hE3] at m2 m4 m5 m6 m8
  obtain ⟨N', hN'⟩ : ∃ N', (if w < D then w else bb + 2 * (y + cY * x)) = N' := ⟨_, rfl⟩
  rw [hN'] at m4 m6 m8
  have hND : N' < D := by rw [← hN']; split_ifs <;> omega
  have hR : N' / 2 < cY * 2 ^ ℓ := by omega
  -- the division
  have hQ : 0 + 2 ^ ℓ ≤ 2 ^ (mX + mY + K + 4 - 2) := by
    rw [zero_add]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans hSW
  obtain ⟨d1, d2, d3, d4⟩ := divSteps_spec (W := mX + mY + K + 4) (Z := 10) (c := cY)
    (S := mX + mY) hcY (by omega) ℓ (20 + 6 * ℓ) (17 + 6 * ℓ) 10 (N' / 2) 0 E3 (by omega)
    (by omega) (by omega) hR hcS hQ (dvd_zero _)
    (by rw [m2 10 (by omega), i2 10 (by norm_num), g10])
    (by rw [show 17 + 6 * ℓ = 11 + 6 * ℓ + 6 by ring, m6])
    (by rw [m2 10 (by omega), i2 10 (by norm_num), g10, Nat.cast_zero])
  obtain ⟨E4, hE4⟩ : ∃ E, lletsEval (divSteps 10 cY (mX + mY) (20 + 6 * ℓ) (17 + 6 * ℓ) 10 ℓ) E3
    (20 + 6 * ℓ) = E := ⟨_, rfl⟩
  rw [hE4] at d2 d3 d4
  have hev : lletsEval (lmixProg mX mY K ℓ cY D) v 1 = E4 := by
    rw [lmixProg, lletsEval_append, lletsEval_append, lletsEval_append, lmixHead_length,
      mulSteps_length, lmixMid_length, hE1, show 1 + 10 = 11 from rfl, hE2,
      show 11 + 6 * ℓ = 11 + 6 * ℓ from rfl, hE3, show 11 + 6 * ℓ + 9 = 20 + 6 * ℓ by ring, hE4]
  rw [hN']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine LLetsIn_append _ _ _ _ _ g1 ?_
    rw [hE1, lmixHead_length]
    refine LLetsIn_append _ _ _ _ _ i1 ?_
    rw [hE2, mulSteps_length, show 1 + 10 + 6 * ℓ = 11 + 6 * ℓ by ring]
    refine LLetsIn_append _ _ _ _ _ m1 ?_
    rw [hE3, lmixMid_length, show 11 + 6 * ℓ + 9 = 20 + 6 * ℓ by ring]
    exact d1
  · rw [hev, d4, zero_add]
  · rw [hev, d3]
  · rw [hev, d2 _ (by omega), show 19 + 6 * ℓ = 11 + 6 * ℓ + 8 by ring, m8]
  · rw [hev, d2 _ (by omega), show 16 + 6 * ℓ = 11 + 6 * ℓ + 5 by ring, m5]

/-! ### Four digit blocks as one word -/

/-- **The word of four digit blocks** `x`, `y`, `b`, `w`. -/
theorem wordsZ_four {mX mY K : ℕ} (b : Fin (1 * (mX + mY + 1 + K)) → ZMod 2) {x y bb w : ℕ}
    (hx : x < 2 ^ mX) (hy : y < 2 ^ mY) (hw : w < 2 ^ K)
    (hxb : ∀ j : Fin mX, b ⟨j, by have := j.2; omega⟩ = natBits mX x j)
    (hyb : ∀ j : Fin mY, b ⟨mX + j, by have := j.2; omega⟩ = natBits mY y j)
    (hbb : (b ⟨mX + mY, by omega⟩).val = bb)
    (hwb : ∀ j : Fin K, b ⟨mX + mY + 1 + j, by have := j.2; omega⟩ = natBits K w j) :
    wordsZ b 0 = ((x + 2 ^ mX * (y + 2 ^ mY * (bb + 2 * w)) : ℕ) : ℤ) := by
  rw [wordsZ, dite_eq_left (by norm_num)]
  congr 1
  rw [lbitsNat_add (a := mX + mY + 1) (b := K), lbitsNat_add (a := mX + mY) (b := 1),
    lbitsNat_add (a := mX) (b := mY)]
  have e1 : (bitsNat fun j : Fin mX => b ⟨j, by have := j.2; omega⟩) = x := by
    rw [show (fun j : Fin mX => b ⟨j, by have := j.2; omega⟩) = natBits mX x from funext hxb,
      bitsNat_natBits hx]
  have e2 : (bitsNat fun j : Fin mY => b ⟨mX + j, by have := j.2; omega⟩) = y := by
    rw [show (fun j : Fin mY => b ⟨mX + j, by have := j.2; omega⟩) = natBits mY y from funext hyb,
      bitsNat_natBits hy]
  have e3 : (bitsNat fun j : Fin 1 => b ⟨mX + mY + j, by have := j.2; omega⟩) = bb := by
    rw [bitsNat_eq_sum, Fin.sum_univ_one]
    simpa using hbb
  have e4 : (bitsNat fun j : Fin K => b ⟨mX + mY + 1 + j, by have := j.2; omega⟩) = w := by
    rw [show (fun j : Fin K => b ⟨mX + mY + 1 + j, by have := j.2; omega⟩) = natBits K w from
      funext hwb, bitsNat_natBits hw]
  show bitsNat (fun j : Fin mX => b ⟨j, _⟩) +
      2 ^ mX * bitsNat (fun j : Fin mY => b ⟨mX + j, _⟩) +
      2 ^ (mX + mY) * bitsNat (fun j : Fin 1 => b ⟨mX + mY + j, _⟩) +
      2 ^ (mX + mY + 1) * bitsNat (fun j : Fin K => b ⟨mX + mY + 1 + j, _⟩) = _
  rw [e1, e2, e3, e4, pow_add, pow_add, pow_one]
  ring

/-! ### The circuit -/

section MixGate

variable (pp : PPar) (mX mY ℓ : ℕ)

/-- The width of the linear mixed exchange. -/
abbrev lpMixWd : ℕ := mX + mY + pp.K₁ + 4

/-- The number of work wires of the linear mixed exchange. -/
def lpMixG : ℕ := 2 + (55 + 42 * ℓ) * (mX + mY + pp.K₁ + 4)

theorem lpMixG_pos : 0 < lpMixG pp mX mY ℓ := by unfold lpMixG; omega

/-- The ancillas of the linear mixed exchange: copies, padding, work. -/
abbrev LPMixA := Fin (1 * pMixN pp mX mY) ⊕
  ((Fin 1 × Fin (lpMixWd pp mX mY - pMixN pp mX mY)) ⊕ Fin (lpMixG pp mX mY ℓ))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The digits of the target and the label word, as one word. -/
def lpMixIn : Fin (1 * pMixN pp mX mY) ↪ PW (MixW mX mY) pp ⊕ P :=
  ⟨fun d => pMixIn pp mX mY ⟨d, by have := d.2; simp only [one_mul] at this; exact this⟩,
    fun a b h => by
      have := (pMixIn pp mX mY).injective h
      ext; simpa using congrArg Fin.val this⟩

variable (cY D : ℕ) (pa : LPMixA pp mX mY ℓ ↪ P)

/-- **The linear mixed exchange circuit.** -/
def lpMixRC : RCirc (PW (MixW mX mY) pp ⊕ P) :=
  lwordPermRC (lpMixWd pp mX mY) (pMixN pp mX mY) (lpMixIn pp mX mY)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, lpMixG_pos pp mX mY ℓ⟩))))
    (lmixProg mX mY pp.K₁ ℓ cY D) (lmixProg mX mY pp.K₁ ℓ cY D) (lmixO mX mY pp.K₁ ℓ)
    (lmixO mX mY pp.K₁ ℓ)

/-- The linear mixed exchange in elementary gates. -/
def lpMixC : ECirc (PW (MixW mX mY) pp ⊕ P) := RCirc.lower (lpMixRC pp mX mY ℓ cY D pa)

/-- The gates of the linear mixed exchange. -/
abbrev lmixB : ℕ := 19 * (8 * lpMixG pp mX mY ℓ + 5 * (1 * pMixN pp mX mY))

theorem lmixG_cost : 2 + lletsCost (lpMixWd pp mX mY) (lmixProg mX mY pp.K₁ ℓ cY D) ≤
    lpMixG pp mX mY ℓ := by
  rw [lletsCost_lmixProg]; unfold lpMixG; exact le_rfl

theorem length_lpMixC_le : (lpMixC pp mX mY ℓ cY D pa).length ≤ lmixB pp mX mY ℓ :=
  length_lowerLPerm_le _ _ _ _ _ _ _ _ _ _ _ (lmixG_cost pp mX mY ℓ cY D)
    (lmixG_cost pp mX mY ℓ cY D)

variable {pp mX mY ℓ cY D}

omit [Fintype P] [DecidableEq P] in
theorem lpMixIn_apply (i : Fin (1 * pMixN pp mX mY)) :
    lpMixIn pp mX mY (P := P) i =
      pMixIn pp mX mY ⟨i, by have := i.2; simp only [one_mul] at this; exact this⟩ := rfl

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Enum X] [Fintype Y] [DecidableEq Y] [Enum Y]
  (hX : Enum.card X ≤ 2 ^ mX) (hXp : 0 < Enum.card X) (hY : Enum.card Y ≤ 2 ^ mY)
  (hYp : 0 < Enum.card Y)

omit [DecidableEq P] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **The word of the linear mixed exchange.** -/
theorem lpMix_word (y : PRg ((X × Y) × Bool) pp) :
    wordsZ (fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc y (lpMixIn pp mX mY i)) 0 =
      (((Enum.equiv y.1.1.1.1 : ℕ) + 2 ^ mX * ((Enum.equiv y.1.1.1.2 : ℕ) +
        2 ^ mY * (y.1.1.2.toNat + 2 * bitsNat y.1.2.1)) : ℕ) : ℤ) := by
  have hpN : ∀ u, u < pMixN pp mX mY ↔ u < mX + mY + 1 + pp.K₁ := fun u => Iff.rfl
  refine wordsZ_four _ ((Enum.equiv y.1.1.1.1).2.trans_le hX)
    ((Enum.equiv y.1.1.1.2).2.trans_le hY) (bitsNat_lt y.1.2.1) (fun j => ?_) (fun j => ?_) ?_
    (fun j => ?_)
  · apply ZMod.val_injective
    have := pMix_bits (P := P) hX hXp hY hYp y j ((hpN _).2 (by have := j.2; omega))
    rw [bitsZ, dite_eq_left ((hpN _).2 (by have := j.2; omega)), dite_eq_left j.2] at this
    exact_mod_cast this
  · apply ZMod.val_injective
    have := pMix_bits (P := P) hX hXp hY hYp y (mX + j) ((hpN _).2 (by have := j.2; omega))
    rw [bitsZ, dite_eq_left ((hpN _).2 (by have := j.2; omega)),
      dite_eq_right (show ¬ mX + (j : ℕ) < mX by omega),
      dite_eq_left (show mX + (j : ℕ) < mX + mY by have := j.2; omega)] at this
    have e : natBits mY (Enum.equiv y.1.1.1.2 : ℕ) ⟨mX + j - mX, by have := j.2; omega⟩ =
        natBits mY (Enum.equiv y.1.1.1.2 : ℕ) j := by congr 1; ext; simp
    rw [e] at this
    exact_mod_cast this
  · have := pMix_bits (P := P) hX hXp hY hYp y (mX + mY) ((hpN _).2 (by omega))
    rw [bitsZ, dite_eq_left ((hpN _).2 (by omega)),
      dite_eq_right (show ¬ mX + mY < mX by omega),
      dite_eq_right (show ¬ mX + mY < mX + mY by omega), dite_eq_left rfl] at this
    exact_mod_cast this
  · apply ZMod.val_injective
    have := pMix_bits (P := P) hX hXp hY hYp y (mX + mY + 1 + j)
      ((hpN _).2 (by have := j.2; omega))
    rw [bitsZ, dite_eq_left ((hpN _).2 (by have := j.2; omega)),
      dite_eq_right (show ¬ mX + mY + 1 + (j : ℕ) < mX by omega),
      dite_eq_right (show ¬ mX + mY + 1 + (j : ℕ) < mX + mY by omega),
      dite_eq_right (show ¬ mX + mY + 1 + (j : ℕ) = mX + mY by omega)] at this
    have e : natBits pp.K₁ (bitsNat y.1.2.1) ⟨mX + mY + 1 + j - (mX + mY + 1), by
        have := j.2; omega⟩ = natBits pp.K₁ (bitsNat y.1.2.1) j := by congr 1; ext; simp
    rw [e] at this
    exact_mod_cast this

omit [DecidableEq P] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **The linear mixed exchange program computes the bits of the exchanged register.** -/
theorem lpMixBits (hℓ : Enum.card X ≤ 2 ^ ℓ) (hℓm : ℓ ≤ mX)
    (hD : Enum.card ((X × Y) × Bool) ≤ 2 ^ pp.K₁) (y : PRg ((X × Y) × Bool) pp) :
    LProgBits (lpMixWd pp mX mY)
      (lmixProg mX mY pp.K₁ ℓ (Enum.card Y) (Enum.card ((X × Y) × Bool))) (lmixO mX mY pp.K₁ ℓ)
      (fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc y (lpMixIn pp mX mY i))
      (fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc
        (decPermg (K₂ := pp.KW) (Q := pp.Qn)
          ⟨enumCode ((X × Y) × Bool) pp.K₁, enumCode_injective hD⟩ y)
        (lpMixIn pp mX mY i)) := by
  set t := y.1.1 with ht
  set W := bitsNat y.1.2.1 with hW
  set C := Enum.card ((X × Y) × Bool) with hC
  set cY := Enum.card Y with hcY
  have hCe : C = Enum.card X * cY * 2 := rfl
  have hxlt : (Enum.equiv t.1.1 : ℕ) < Enum.card X := (Enum.equiv t.1.1).2
  have hxl : (Enum.equiv t.1.1 : ℕ) < 2 ^ ℓ := hxlt.trans_le hℓ
  have hylt : (Enum.equiv t.1.2 : ℕ) < 2 ^ mY := (Enum.equiv t.1.2).2.trans_le hY
  have hwlt : W < 2 ^ pp.K₁ := bitsNat_lt y.1.2.1
  have hD2 : C ≤ 2 * (cY * 2 ^ ℓ) := by
    rw [hCe]
    have := Nat.mul_le_mul_right cY hℓ
    nlinarith
  have hnum : t.2.toNat + 2 * ((Enum.equiv t.1.2 : ℕ) + cY * (Enum.equiv t.1.1 : ℕ)) < C := by
    rw [← num_mixed]; exact (Enum.equiv t).2
  have hb1 : t.2.toNat ≤ 1 := by cases t.2 <;> decide
  obtain ⟨hLets, h9, h10, h8, h6⟩ := lmixProg_spec (K := pp.K₁) (D := C) hℓm hYp hY hD hD2 hb1
    hxl hylt hwlt hnum (lpMix_word (P := P) hX hXp hY hYp y)
  have hlen := lmixProg_length mX mY pp.K₁ ℓ cY C
  have hWd : lpMixWd pp mX mY = mX + mY + pp.K₁ + 4 := rfl
  refine ⟨hLets, fun i => ?_⟩
  have hi : (i : ℕ) < mX + mY + 1 + pp.K₁ := by have := i.2; simp only [one_mul] at this; exact this
  have hq1 := dqPos_lt (20 + 6 * ℓ) 10 ℓ (by omega)
  have hq2 := drPos_lt (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ (by omega)
  rw [pDecPermg_apply hD]
  set newt := (if h : W < C then Enum.equiv.symm ⟨W, h⟩ else t) with hnewt
  have hnewN : (Enum.equiv newt : ℕ) = if W < C then W else
      t.2.toNat + 2 * ((Enum.equiv t.1.2 : ℕ) + cY * (Enum.equiv t.1.1 : ℕ)) := by
    by_cases hc : W < C
    · rw [hnewt, dite_eq_left hc, Equiv.apply_symm_apply, ite_eq_left hc]
    · rw [hnewt, dite_eq_right hc, ite_eq_right hc, num_mixed]
  obtain ⟨sx, sy, sb⟩ := num_split newt
  rw [hnewN] at sx sy sb
  have hxn : (Enum.equiv newt.1.1 : ℕ) < 2 ^ mX := (Enum.equiv newt.1.1).2.trans_le hX
  have hyn : (Enum.equiv newt.1.2 : ℕ) < 2 ^ mY := (Enum.equiv newt.1.2).2.trans_le hY
  by_cases h1 : (i : ℕ) < mX
  · have hO : lmixO mX mY pp.K₁ ℓ i = (dqPos (20 + 6 * ℓ) 10 ℓ, (i : ℕ)) := by
      rw [lmixO, ite_eq_left h1]
    rw [hO]
    dsimp only
    rw [h9]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc _ pp P).enc _ (lpMixIn pp mX mY i)).val
    rw [lpMixIn_apply, pMixIn_x (show ((⟨i, hi⟩ : Fin (pMixN pp mX mY)) : ℕ) < mX from h1),
      pg_tag]
    show _ = ((NumEnc.leaf X mX hX hXp).E.enc newt.1.1 ⟨i, h1⟩).val
    rw [NumEnc.leaf_enc, natBits_apply, Nat.mod_eq_of_lt hxn, sx]
  · by_cases h2 : (i : ℕ) < mX + mY
    · have hO : lmixO mX mY pp.K₁ ℓ i = (drPos (20 + 6 * ℓ) (17 + 6 * ℓ) ℓ, (i : ℕ) - mX) := by
        rw [lmixO, ite_eq_right h1, ite_eq_left h2]
      rw [hO]
      dsimp only
      rw [h10]
      refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
      rw [Int.toNat_natCast]
      show _ = ((pEnc _ pp P).enc _ (lpMixIn pp mX mY i)).val
      rw [lpMixIn_apply, pMixIn_y (show ¬ ((⟨i, hi⟩ : Fin (pMixN pp mX mY)) : ℕ) < mX from h1) h2,
        pg_tag]
      show _ = ((NumEnc.leaf Y mY hY hYp).E.enc newt.1.2 ⟨(i : ℕ) - mX, by omega⟩).val
      rw [NumEnc.leaf_enc, natBits_apply, Nat.mod_eq_of_lt hyn, sy]
    · by_cases h3 : (i : ℕ) = mX + mY
      · have hO : lmixO mX mY pp.K₁ ℓ i = (19 + 6 * ℓ, 0) := by
          rw [lmixO, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hO]
        dsimp only
        rw [h8]
        refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
        rw [Int.toNat_natCast]
        show _ = ((pEnc _ pp P).enc _ (lpMixIn pp mX mY i)).val
        rw [lpMixIn_apply, pMixIn_b (show ((⟨i, hi⟩ : Fin (pMixN pp mX mY)) : ℕ) = mX + mY from h3),
          pg_tag]
        show _ = (boolLeaf.E.enc newt.2 0).val
        rw [boolLeaf_val, sb, pow_zero, Nat.div_one, Nat.mod_mod]
      · have hO : lmixO mX mY pp.K₁ ℓ i = (16 + 6 * ℓ, (i : ℕ) - (mX + mY + 1)) := by
          rw [lmixO, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        rw [hO]
        dsimp only
        rw [h6]
        refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
        rw [Int.toNat_natCast]
        show _ = ((pEnc _ pp P).enc _ (lpMixIn pp mX mY i)).val
        rw [lpMixIn_apply, pMixIn_w (show ¬ ((⟨i, hi⟩ : Fin (pMixN pp mX mY)) : ℕ) < mX + mY + 1 by
          show ¬ (i : ℕ) < mX + mY + 1; omega), pg_lab]
        have htlt : t.2.toNat + 2 * ((Enum.equiv t.1.2 : ℕ) + cY * (Enum.equiv t.1.1 : ℕ)) <
            2 ^ pp.K₁ := hnum.trans_le hD
        by_cases hc : W < C
        · have hc' : bitsNat y.1.2.1 < Enum.card ((X × Y) × Bool) := hc
          rw [ite_eq_left hc, ite_eq_left hc']
          dsimp only
          rw [enumCode, natBits_apply]
          have e : (Enum.equiv y.1.1 : ℕ) =
              t.2.toNat + 2 * ((Enum.equiv t.1.2 : ℕ) + cY * (Enum.equiv t.1.1 : ℕ)) :=
            num_mixed _
          rw [e, Nat.mod_eq_of_lt htlt]
        · have hc' : ¬ bitsNat y.1.2.1 < Enum.card ((X × Y) × Bool) := hc
          rw [ite_eq_right hc, ite_eq_right hc']
          dsimp only
          conv_rhs => rw [← natBits_bitsNat y.1.2.1]
          rw [natBits_apply, Nat.mod_eq_of_lt (bitsNat_lt y.1.2.1)]

/-- **The linear label exchange with the binary code, for a mixed target, exactly**: the analogue
of `Elem.pMix_impl`, for `card X ≤ 2^ℓ` with `ℓ ≤ mX`. -/
theorem lpMix_impl (hℓ : Enum.card X ≤ 2 ^ ℓ) (hℓm : ℓ ≤ mX)
    (hD : Enum.card ((X × Y) × Bool) ≤ 2 ^ pp.K₁) :
    Impl (pEnc (mixNT hX hXp hY hYp) pp P)
      (ECirc.eval (lpMixC pp mX mY ℓ (Enum.card Y) (Enum.card ((X × Y) × Bool)) pa))
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) (enumCode ((X × Y) × Bool) pp.K₁)) 0 := by
  rw [decGateg_eq (enumCode ((X × Y) × Bool) pp.K₁) (enumCode_injective hD)]
  have hlE : ∀ q, ∃ g, pMixIn pp mX mY (P := P) q = Sum.inl g := fun q => by
    by_cases h1 : (q : ℕ) < mX
    · exact ⟨_, pMixIn_x h1⟩
    · by_cases h2 : (q : ℕ) < mX + mY
      · exact ⟨_, pMixIn_y h1 h2⟩
      · by_cases h3 : (q : ℕ) = mX + mY
        · exact ⟨_, pMixIn_b h3⟩
        · exact ⟨_, pMixIn_w (by omega)⟩
  have hl : ∀ q, ∃ g, lpMixIn pp mX mY (P := P) q = Sum.inl g := fun q => by
    rw [lpMixIn_apply]; exact hlE _
  have hinj : Function.Injective (Sum.elim (lpMixIn pp mX mY (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (1 * pMixN pp mX mY) ↪ PW (MixW mX mY) pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW (MixW mX mY) pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(lpMixIn pp mX mY).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG := lmixG_cost pp mX mY ℓ (Enum.card Y) (Enum.card ((X × Y) × Bool))
  unfold lpMixC lpMixRC
  refine Impl.of_lwordPerm (by show mX + mY + 1 + pp.K₁ < mX + mY + pp.K₁ + 4; omega) hinj
    (lmixProg_ok _ _ _ _ _ _) (lmixProg_ok _ _ _ _ _ _) hG hG (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun y w hw => ?_) (fun y => lpMixBits hX hXp hY hYp hℓ hℓm hD y)
    (fun y => ?_)
  · have hw' : ∀ i, pMixIn pp mX mY (P := P) i ≠ w := fun i =>
      hw ⟨i, by have := i.2; simp only [one_mul]; exact this⟩
    rw [pDecPermg_apply hD]
    have hNd : pMixN pp mX mY = mX + mY + 1 + pp.K₁ := rfl
    rcases w with (((((j | j) | j) | j | j | j) | (j | j)) | p)
    · have hj : (j : ℕ) < pMixN pp mX mY := by have := j.2; omega
      exact absurd (pMixIn_x (P := P) (i := ⟨j, hj⟩) j.2) (hw' _)
    · have hj : mX + (j : ℕ) < pMixN pp mX mY := by have := j.2; omega
      refine absurd ?_ (hw' ⟨mX + j, hj⟩)
      rw [pMixIn_y (by simp) (by simp)]
      congr 5; ext; simp
    · have hj : mX + mY < pMixN pp mX mY := by omega
      refine absurd ?_ (hw' ⟨mX + mY, hj⟩)
      rw [pMixIn_b rfl, Fin.fin_one_eq_zero j]
    · have hj : mX + mY + 1 + (j : ℕ) < pMixN pp mX mY := by have := j.2; omega
      refine absurd ?_ (hw' ⟨mX + mY + 1 + j, hj⟩)
      rw [pMixIn_w (show ¬ mX + mY + 1 + (j : ℕ) < mX + mY + 1 by omega)]
      congr 4; ext; simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have := lpMixBits (P := P) hX hXp hY hYp hℓ hℓm hD (decPermg (K₂ := pp.KW) (Q := pp.Qn)
      ⟨enumCode ((X × Y) × Bool) pp.K₁, enumCode_injective hD⟩ y)
    rwa [pDecPermg_invol hD y] at this

end MixGate

/-! ### The tag of the terminal -/

section Tag

variable {pp : PPar} {d : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- **The label exchange of the terminal tag**, by the linear mixed exchange with `ℓ` steps for
`d ≤ 2^ℓ`, exactly: the analogue of `Elem.tagEx_impl`. -/
theorem ltagEx_impl (hX : Enum.card (Fin d) ≤ 2 ^ pp.K₁) (hXp : 0 < Enum.card (Fin d))
    (hD : Enum.card ((Fin d × Unit) × Bool) ≤ 2 ^ pp.K₁) {ℓ : ℕ} (hℓ : d ≤ 2 ^ ℓ)
    (hℓm : ℓ ≤ pp.K₁) (pa : LPMixA pp pp.K₁ 0 ℓ ↪ P) :
    Impl (pEnc (tagNT pp d hX hXp) pp P)
      (ECirc.eval (lpMixC pp pp.K₁ 0 ℓ (Enum.card Unit) (Enum.card ((Fin d × Unit) × Bool)) pa))
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) (enumCode (Fin d × Bool) pp.K₁)) 0 := by
  have h := (lpMix_impl pa hX hXp card_unit_le card_unit_pos hℓ hℓm hD).comapE
    (gregEquiv (K₁ := pp.K₁) (K₂ := pp.KW) (Q := pp.Qn) (σTag d))
  rw [← decGateg_comap (σTag d) _ (enumCode_injective hD), ← enumCode_σTag] at h
  exact Impl.congr_enc (fun y => rfl) h

end Tag

end LX

end Refined

end LinearQuerySynthesis
