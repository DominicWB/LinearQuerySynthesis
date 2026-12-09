/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Elem.PrExch

/-!
# Gate-level interval preparations in elementary gates: the label exchange, mixed tags

The exchange `decGateg (enumCode _ K₁)` for a logical target `((x, y), b) : (X × Y) × Bool`
stored digit by digit (`x` and `y` in binary, `b` one bit), as the column labels of a stage are
(degree, index and failure flag). Its number is `b + 2 (y + c_Y x)`; a word with number `m` below
the number of labels is exchanged with the code of the target: the new digits are `m mod 2`,
`⌊m/2⌋ mod c_Y` and `⌊⌊m/2⌋/c_Y⌋`.

* `mixProg`, **`mixProg_spec`**: the let-program of the exchanged digits and word.
* `num_split`: the digits of the number of a target.
* `pMixRC`, **`pMix_impl`**: the exchange, exactly.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 1024

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

/-! ### The program -/

section MixProg

/-- **The mixed exchange program** on the bits of `x` (variables `0, …, mX - 1`), of `y`
(`mX, …`), the bit `b` (`mX + mY`) and the word `w` (`mX + mY + 1, …`); with `n = mX + mY + 1 + K`:
`n` is `x`, `n + 1` is `y`, `n + 2` the number `N = b + 2 (y + c_Y x)`, `n + 3` the word number
`m`, `n + 4` is `[m < D]`, `n + 5` the new number `N'` (`m` or `N`), `n + 6` the new word (`N` or
`m`), `n + 7` is `⌊N'/2⌋`, `n + 8` is `N' mod 2`, `n + 9` is `⌊⌊N'/2⌋/c_Y⌋`, `n + 10` is
`⌊N'/2⌋ mod c_Y`. -/
def mixProg (mX mY K cY D : ℕ) : List WExp :=
  [binExp mX 0,
    binExp mY mX,
    .add (.var (mX + mY)) (.mul (.cst 2) (.add (.var (mX + mY + 1 + K + 1))
      (.mul (.cst cY) (.var (mX + mY + 1 + K))))),
    binExp K (mX + mY + 1),
    .sub (.cst 0) (.sar (.sub (.var (mX + mY + 1 + K + 3)) (.cst D)) K),
    .add (.var (mX + mY + 1 + K + 2)) (.mul (.var (mX + mY + 1 + K + 4))
      (.sub (.var (mX + mY + 1 + K + 3)) (.var (mX + mY + 1 + K + 2)))),
    .add (.var (mX + mY + 1 + K + 3)) (.mul (.var (mX + mY + 1 + K + 4))
      (.sub (.var (mX + mY + 1 + K + 2)) (.var (mX + mY + 1 + K + 3)))),
    .sar (.var (mX + mY + 1 + K + 5)) 1,
    .sub (.var (mX + mY + 1 + K + 5)) (.mul (.cst 2) (.var (mX + mY + 1 + K + 7))),
    WExp.divE (.var (mX + mY + 1 + K + 7)) cY 0 (K + K),
    .sub (.var (mX + mY + 1 + K + 7)) (.mul (.cst cY) (.var (mX + mY + 1 + K + 9)))]

/-- The outputs: the bits of the new `x`, `y`, `b`, then of the new word. -/
def mixO (mX mY K : ℕ) (i : Fin (mX + mY + 1 + K)) : ℕ × ℕ :=
  if (i : ℕ) < mX then (mX + mY + 1 + K + 9, (i : ℕ))
  else if (i : ℕ) < mX + mY then (mX + mY + 1 + K + 10, (i : ℕ) - mX)
  else if (i : ℕ) = mX + mY then (mX + mY + 1 + K + 8, 0)
  else (mX + mY + 1 + K + 6, (i : ℕ) - (mX + mY + 1))

theorem mixProg_len (mX mY K cY D : ℕ) : (mixProg mX mY K cY D).length = 11 := rfl

theorem mixProg_ok (mX mY K cY D : ℕ) : LetsOK (mixProg mX mY K cY D) (mX + mY + 1 + K) := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons (binExp_varsLt (by omega))
    (letsOK_cons ?_ (letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_cons ?_
    (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons
      (WExp.varsLt_divE (show WExp.VarsLt (mX + mY + 1 + K + 9) (.var (mX + mY + 1 + K + 7)) by
        show mX + mY + 1 + K + 7 < _; omega) _ _ _)
      (letsOK_cons ?_ (letsOK_nil _)))))))))))
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_mixProg (mX mY K cY D : ℕ) :
    letsSize (mixProg mX mY K cY D) = 3 * mX + 3 * mY + 3 * K + 34 := by
  simp only [letsSize, mixProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size, WExp.size_divE]
  ring

/-- The magic multiplier of a division is at most `2^t`. -/
theorem magic_le {m t : ℕ} (hm : 0 < m) : (2 ^ t + m - 1) / m ≤ 2 ^ t := by
  apply Nat.div_le_of_le_mul
  have hT := Nat.one_le_two_pow (n := t)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show 2 ^ t + (m' + 1) - 1 = 2 ^ t + m' by omega]
  nlinarith

/-- **The mixed exchange program is in range and computes the exchanged digits and word.** -/
theorem mixProg_spec {mX mY K cY D x y bb w : ℕ} (hmX : mX ≤ K) (hmY : mY ≤ K)
    (hD : D ≤ 2 ^ K) (hcY : 0 < cY) (hcYK : cY ≤ 2 ^ K) (hb1 : bb ≤ 1) (hx : x < 2 ^ mX)
    (hy : y < 2 ^ mY) (hw : w < 2 ^ K) (hn : bb + 2 * (y + cY * x) < D)
    {v : ℕ → ℤ} (h01 : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hxb : ∀ j : Fin mX, v (0 + j) = ((natBits mX x j).val : ℤ))
    (hyb : ∀ j : Fin mY, v (mX + j) = ((natBits mY y j).val : ℤ))
    (hbb : v (mX + mY) = bb)
    (hwb : ∀ j : Fin K, v (mX + mY + 1 + j) = ((natBits K w j).val : ℤ)) :
    LetsIn (3 * K + 4) (mixProg mX mY K cY D) v (mX + mY + 1 + K) ∧
      letsEval (mixProg mX mY K cY D) v (mX + mY + 1 + K) (mX + mY + 1 + K + 9) =
        (((if w < D then w else bb + 2 * (y + cY * x)) / 2 / cY : ℕ) : ℤ) ∧
      letsEval (mixProg mX mY K cY D) v (mX + mY + 1 + K) (mX + mY + 1 + K + 10) =
        (((if w < D then w else bb + 2 * (y + cY * x)) / 2 % cY : ℕ) : ℤ) ∧
      letsEval (mixProg mX mY K cY D) v (mX + mY + 1 + K) (mX + mY + 1 + K + 8) =
        (((if w < D then w else bb + 2 * (y + cY * x)) % 2 : ℕ) : ℤ) ∧
      letsEval (mixProg mX mY K cY D) v (mX + mY + 1 + K) (mX + mY + 1 + K + 6) =
        (((if w < D then bb + 2 * (y + cY * x) else w) : ℕ) : ℤ) := by
  set n := mX + mY + 1 + K with hnd
  set F := letsEval (mixProg mX mY K cY D) v n with hF
  set N := bb + 2 * (y + cY * x) with hN
  set N' := (if w < D then w else N) with hN'
  set W' := (if w < D then N else w) with hW'
  have hok := mixProg_ok mX mY K cY D
  have hlen := mixProg_len mX mY K cY D
  have hlt : ∀ u < n, F u = v u := fun u hu => letsEval_lt _ _ _ hu
  have hfix : ∀ j (hj : j < 11), F (n + j) =
      ((mixProg mX mY K cY D)[j]'(by rw [hlen]; exact hj)).eval F :=
    fun j hj => letsEval_fix _ _ _ hok j _
  have hpK : (0 : ℤ) < 2 ^ K := by positivity
  have hK3 : (2 : ℤ) ^ K ≤ 2 ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hND : N < 2 ^ K := hn.trans_le hD
  have hN'K : N' < 2 ^ K := by rw [hN']; split_ifs <;> omega
  have hW'K : W' < 2 ^ K := by rw [hW']; split_ifs <;> omega
  have hcx : cY * x < 2 ^ K := by omega
  have hyK : y < 2 ^ K := by omega
  have hxK : x < 2 ^ K := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hmX)
  have hN'z : (N' : ℤ) < 2 ^ K := by exact_mod_cast hN'K
  have hW'z : (W' : ℤ) < 2 ^ K := by exact_mod_cast hW'K
  have hNz : (N : ℤ) < 2 ^ K := by exact_mod_cast hND
  have hwz : (w : ℤ) < 2 ^ K := by exact_mod_cast hw
  have hcYz : (cY : ℤ) ≤ 2 ^ K := by exact_mod_cast hcYK
  have hDz : (D : ℤ) ≤ 2 ^ K := by exact_mod_cast hD
  have hcxz : (cY : ℤ) * (x : ℤ) < 2 ^ K := by exact_mod_cast hcx
  have hcx0 : (0 : ℤ) ≤ (cY : ℤ) * (x : ℤ) := by positivity
  have hyz : (y : ℤ) < 2 ^ K := by exact_mod_cast hyK
  have hxz : (x : ℤ) < 2 ^ K := by exact_mod_cast hxK
  have hNe : (N : ℤ) = bb + 2 * (y + cY * x) := by rw [hN]; push_cast; ring
  have h2N : 2 * ((y : ℤ) + cY * x) < 2 ^ K := by omega
  -- the values
  have e0 : F n = x := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hx fun j => by rw [hlt (0 + j) (by have := j.2; omega)]; exact hxb j
  have e1 : F (n + 1) = y := by
    rw [hfix 1 (by omega)]
    exact binExp_eval hy fun j => by rw [hlt (mX + j) (by have := j.2; omega)]; exact hyb j
  have hbF : F (mX + mY) = bb := by rw [hlt _ (by omega), hbb]
  have e2 : F (n + 2) = N := by
    rw [hfix 2 (by omega)]
    show F (mX + mY) + 2 * (F (n + 1) + cY * F n) = _
    rw [hbF, e1, e0, hN]; push_cast; ring
  have e3 : F (n + 3) = w := by
    rw [hfix 3 (by omega)]
    exact binExp_eval hw fun j => by
      rw [hlt (mX + mY + 1 + j) (by have := j.2; omega)]; exact hwb j
  have hdc : ((w : ℤ) - D) / 2 ^ K = if w < D then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e4 : F (n + 4) = if w < D then 1 else 0 := by
    rw [hfix 4 (by omega)]
    show 0 - (F (n + 3) - D) / 2 ^ K = _
    rw [e3, hdc]
    split_ifs <;> simp
  have hcase : (w < D ∧ F (n + 4) = 1) ∨ (¬ w < D ∧ F (n + 4) = 0) := by
    rw [e4]; by_cases h : w < D
    · exact Or.inl ⟨h, ite_eq_left h⟩
    · exact Or.inr ⟨h, ite_eq_right h⟩
  have e5 : F (n + 5) = N' := by
    rw [hfix 5 (by omega)]
    show F (n + 2) + F (n + 4) * (F (n + 3) - F (n + 2)) = _
    rw [e2, e3, hN']
    rcases hcase with ⟨h, hc⟩ | ⟨h, hc⟩ <;> rw [hc] <;> simp [h]
  have e6 : F (n + 6) = W' := by
    rw [hfix 6 (by omega)]
    show F (n + 3) + F (n + 4) * (F (n + 2) - F (n + 3)) = _
    rw [e2, e3, hW']
    rcases hcase with ⟨h, hc⟩ | ⟨h, hc⟩ <;> rw [hc] <;> simp [h]
  have e7 : F (n + 7) = ((N' / 2 : ℕ) : ℤ) := by
    rw [hfix 7 (by omega)]
    show F (n + 5) / 2 ^ 1 = _
    rw [e5]; push_cast; rfl
  have e8 : F (n + 8) = ((N' % 2 : ℕ) : ℤ) := by
    rw [hfix 8 (by omega)]
    show F (n + 5) - 2 * F (n + 7) = _
    rw [e5, e7]
    have := Nat.div_add_mod N' 2
    push_cast
    omega
  have hhK : N' / 2 < 2 ^ K := lt_of_le_of_lt (Nat.div_le_self _ _) hN'K
  have hhz : ((N' / 2 : ℕ) : ℤ) < 2 ^ K := by exact_mod_cast hhK
  have e9 : F (n + 9) = ((N' / 2 / cY : ℕ) : ℤ) := by
    rw [hfix 9 (by omega)]
    show (WExp.divE (.var (n + 7)) cY 0 (K + K)).eval F = _
    rw [WExp.eval_divE F (.var (n + 7)) hcY (Q := K)
      (by show (0 : ℤ) ≤ F (n + 7) + ((0 * cY : ℕ) : ℤ); rw [e7]; positivity)
      (by show F (n + 7) + ((0 * cY : ℕ) : ℤ) < 2 ^ K
          rw [e7, Nat.zero_mul, Nat.cast_zero, add_zero]; exact hhz)
      (by rw [pow_add]; exact Nat.mul_le_mul_right _ hcYK)]
    simp only [WExp.eval, e7]
    push_cast; rfl
  have e10 : F (n + 10) = ((N' / 2 % cY : ℕ) : ℤ) := by
    rw [hfix 10 (by omega)]
    show F (n + 7) - cY * F (n + 9) = _
    rw [e7, e9]
    have h := Nat.div_add_mod (N' / 2) cY
    have h' : ((N' / 2 : ℕ) : ℤ) = (cY : ℤ) * ((N' / 2 / cY : ℕ) : ℤ) + ((N' / 2 % cY : ℕ) : ℤ) := by
      exact_mod_cast h.symm
    linarith
  -- the ranges
  have hgle : (2 ^ (K + K) + cY - 1) / cY ≤ 2 ^ (K + K) := magic_le hcY
  have hgz : (((2 ^ (K + K) + cY - 1) / cY : ℕ) : ℤ) ≤ 2 ^ (K + K) := by exact_mod_cast hgle
  have hKK : (2 : ℤ) ^ (K + K) ≤ 2 ^ (3 * K) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod : ((N' / 2 : ℕ) : ℤ) * (((2 ^ (K + K) + cY - 1) / cY : ℕ) : ℤ) < 2 ^ (3 * K) := by
    have h1 : ((N' / 2 : ℕ) : ℤ) * (((2 ^ (K + K) + cY - 1) / cY : ℕ) : ℤ) ≤
        ((N' / 2 : ℕ) : ℤ) * 2 ^ (K + K) := mul_le_mul_of_nonneg_left hgz (by positivity)
    have h2 : ((N' / 2 : ℕ) : ℤ) * 2 ^ (K + K) < 2 ^ K * 2 ^ (K + K) :=
      mul_lt_mul_of_pos_right hhz (by positivity)
    have h3 : (2 : ℤ) ^ K * 2 ^ (K + K) = 2 ^ (3 * K) := by rw [← pow_add]; congr 1; ring
    linarith
  have hprod0 : (0 : ℤ) ≤ ((N' / 2 : ℕ) : ℤ) * (((2 ^ (K + K) + cY - 1) / cY : ℕ) : ℤ) := by
    positivity
  have hsar : ((N' / 2 : ℕ) : ℤ) * (((2 ^ (K + K) + cY - 1) / cY : ℕ) : ℤ) / 2 ^ (K + K) =
      ((N' / 2 / cY : ℕ) : ℤ) := by
    have := WExp.magic_div hcY hhK (show cY * 2 ^ K ≤ 2 ^ (K + K) by
      rw [pow_add]; exact Nat.mul_le_mul_right _ hcYK)
    rw [← this]; push_cast; rfl
  have hq1 : N' / 2 / cY ≤ N' / 2 := Nat.div_le_self _ _
  have hq2 : N' / 2 % cY < cY := Nat.mod_lt _ hcY
  have hq3 : cY * (N' / 2 / cY) ≤ N' / 2 := Nat.mul_div_le _ _
  have hq3z : (cY : ℤ) * ((N' / 2 / cY : ℕ) : ℤ) ≤ ((N' / 2 : ℕ) : ℤ) := by exact_mod_cast hq3
  have hh2 : 2 * ((N' / 2 : ℕ) : ℤ) ≤ N' := by
    have := Nat.div_mul_le_self N' 2; push_cast; omega
  have a0 : ((mixProg mX mY K cY D)[0]'(by rw [hlen]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : 0 + mX ≤ n)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hx h01 hxb)
  have a1 : ((mixProg mX mY K cY D)[1]'(by rw [hlen]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : mX + mY ≤ n)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hy h01 hyb)
  have a3 : ((mixProg mX mY K cY D)[3]'(by rw [hlen]; omega)).AllIn (3 * K + 4) F :=
    WExp.allIn_congr (binExp_varsLt (by omega : mX + mY + 1 + K ≤ n))
      (fun u hu => (hlt u hu).symm) (binExp_allIn (by omega) hw h01 hwb)
  have hg0 : (0 : ℤ) ≤ (((2 ^ (K + K) + cY - 1) / cY : ℕ) : ℤ) := by positivity
  have hq30 : (0 : ℤ) ≤ (cY : ℤ) * ((N' / 2 / cY : ℕ) : ℤ) := by positivity
  have h2c1 : ((2 : ℕ) : ℤ) ^ K = (2 : ℤ) ^ K := by norm_num
  have h2c2 : ((2 : ℕ) : ℤ) ^ (K + K) = (2 : ℤ) ^ (K + K) := by norm_num
  have h2c3 : ((2 : ℕ) : ℤ) ^ (3 * K) = (2 : ℤ) ^ (3 * K) := by norm_num
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun j hj => ?_, e9, e10, e8, e6⟩
  rw [← hF]
  rw [hlen] at hj
  interval_cases j
  · exact a0
  · exact a1
  · simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_sub_iff, ← hnd, hbF, e1, e0]
    omega
  · exact a3
  · simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_sub_iff, ← hnd, e3, hdc]
    split_ifs <;> omega
  · rcases hcase with ⟨h, hc⟩ | ⟨h, hc⟩ <;>
      simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
        inRange_sub_iff, ← hnd, e2, e3, hc] <;> omega
  · rcases hcase with ⟨h, hc⟩ | ⟨h, hc⟩ <;>
      simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
        inRange_sub_iff, ← hnd, e2, e3, hc] <;> omega
  · simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_sub_iff, ← hnd, e5]
    have : (N' : ℤ) / 2 ^ 1 = ((N' / 2 : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    omega
  · simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_sub_iff, ← hnd, e5, e7]
    omega
  · simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.divE, WExp.AllIn,
      WExp.eval, inRange_sub_iff, ← hnd, e7, Nat.zero_mul, Nat.cast_zero, add_zero, sub_zero,
      hsar]
    have : ((N' / 2 / cY : ℕ) : ℤ) ≤ ((N' / 2 : ℕ) : ℤ) := by exact_mod_cast hq1
    have hX'0 : (0 : ℤ) ≤ ((N' / 2 / cY : ℕ) : ℤ) := by positivity
    have hh0 : (0 : ℤ) ≤ ((N' / 2 : ℕ) : ℤ) := by positivity
    have h3K : (0 : ℤ) < 2 ^ (3 * K) := by positivity
    repeat' apply And.intro
    all_goals linarith
  · simp only [mixProg, List.getElem_cons_succ, List.getElem_cons_zero, WExp.AllIn, WExp.eval,
      inRange_sub_iff, ← hnd, e7, e9]
    have : ((N' / 2 / cY : ℕ) : ℤ) ≤ ((N' / 2 : ℕ) : ℤ) := by exact_mod_cast hq1
    have hX'0 : (0 : ℤ) ≤ ((N' / 2 / cY : ℕ) : ℤ) := by positivity
    have hh0 : (0 : ℤ) ≤ ((N' / 2 : ℕ) : ℤ) := by positivity
    have h3K : (0 : ℤ) < 2 ^ (3 * K) := by positivity
    have hc0 : (0 : ℤ) < cY := by exact_mod_cast hcY
    omega

end MixProg

/-! ### The digits of a mixed target -/

section Digits

variable {X Y : Type*} [Enum X] [Enum Y]

theorem enum_bool_val (b : Bool) : (Enum.equiv b : ℕ) = b.toNat := by cases b <;> rfl

/-- The number of a mixed target: `b + 2 (y + c_Y x)`. -/
theorem num_mixed (t : (X × Y) × Bool) :
    (Enum.equiv t : ℕ) = t.2.toNat + 2 * ((Enum.equiv t.1.2 : ℕ) +
      Enum.card Y * (Enum.equiv t.1.1 : ℕ)) := by
  rw [Enum.equiv_prod_val, Enum.equiv_prod_val, enum_bool_val]; rfl

/-- **The digits of the number of a mixed target.** -/
theorem num_split (t : (X × Y) × Bool) :
    (Enum.equiv t.1.1 : ℕ) = (Enum.equiv t : ℕ) / 2 / Enum.card Y ∧
      (Enum.equiv t.1.2 : ℕ) = (Enum.equiv t : ℕ) / 2 % Enum.card Y ∧
      t.2.toNat = (Enum.equiv t : ℕ) % 2 := by
  have hb : t.2.toNat < 2 := Bool.toNat_lt _
  have hy := (Enum.equiv t.1.2).2
  have h2 : (Enum.equiv t : ℕ) / 2 = (Enum.equiv t.1.2 : ℕ) + Enum.card Y * (Enum.equiv t.1.1 : ℕ) := by
    rw [num_mixed]; omega
  have hcY : 0 < Enum.card Y := (Nat.zero_le _).trans_lt hy
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, Nat.add_mul_div_left _ _ hcY, Nat.div_eq_of_lt hy, zero_add]
  · rw [h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  · rw [num_mixed]; omega

end Digits

/-! ### The exchange for mixed targets -/

section MixGate

variable (pp : PPar) (mX mY : ℕ) (cY D : ℕ)

/-- The number of inputs of the mixed exchange. -/
abbrev pMixN : ℕ := mX + mY + 1 + pp.K₁

/-- The width of the mixed exchange program. -/
abbrev pMixWd : ℕ := 3 * pp.K₁ + 4

/-- The number of work wires of the mixed exchange. -/
def pMixG : ℕ := 2 + 6 * pMixWd pp ^ 2 * (3 * mX + 3 * mY + 3 * pp.K₁ + 34)

theorem pMixG_pos : 0 < pMixG pp mX mY := by unfold pMixG; omega

/-- The ancillas of the mixed exchange: copies, padding, work. -/
abbrev PMixA := Fin (pMixN pp mX mY) ⊕ ((Fin (pMixN pp mX mY) × Fin (pMixWd pp - 1)) ⊕
  Fin (pMixG pp mX mY))

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- The target wires of a mixed target: `x`, `y`, then `b`. -/
abbrev MixW (mX mY : ℕ) := (Fin mX ⊕ Fin mY) ⊕ Fin 1

/-- The bits read and written: the digits of the target, then the label word. -/
def pMixInF (i : Fin (pMixN pp mX mY)) : PW (MixW mX mY) pp ⊕ P :=
  if h : (i : ℕ) < mX then Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨i, h⟩))))
  else if h' : (i : ℕ) < mX + mY then
    Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨i - mX, by omega⟩))))
  else if h'' : (i : ℕ) = mX + mY then Sum.inl (Sum.inl (Sum.inl (Sum.inr 0)))
  else Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨i - (mX + mY + 1), by
    have : (i : ℕ) < mX + mY + 1 + pp.K₁ := i.2; omega⟩)))

omit [DecidableEq P] [Fintype P] in
theorem pMixInF_inj : Function.Injective (pMixInF pp mX mY (P := P)) := by
  intro i i' h
  have := i.2
  have := i'.2
  unfold pMixInF at h
  split_ifs at h <;> simp [Fin.ext_iff] at h <;> ext <;> omega

/-- The bits read and written. -/
def pMixIn : Fin (pMixN pp mX mY) ↪ PW (MixW mX mY) pp ⊕ P :=
  ⟨pMixInF pp mX mY, pMixInF_inj pp mX mY⟩

variable (pa : PMixA pp mX mY ↪ P)

/-- **The mixed exchange circuit.** -/
def pMixRC : RCirc (PW (MixW mX mY) pp ⊕ P) :=
  wordPermRC (pMixWd pp) (pMixIn pp mX mY)
    ⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩
    (fun p => Sum.inr (pa (Sum.inr (Sum.inl p)))) (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))
    (Sum.inr (pa (Sum.inr (Sum.inr ⟨0, pMixG_pos pp mX mY⟩))))
    (mixProg mX mY pp.K₁ cY D) (mixProg mX mY pp.K₁ cY D) (mixO mX mY pp.K₁) (mixO mX mY pp.K₁)

/-- The mixed exchange in elementary gates. -/
def pMixC : ECirc (PW (MixW mX mY) pp ⊕ P) := RCirc.lower (pMixRC pp mX mY cY D pa)

variable {pp mX mY cY D}

omit [Fintype P] [DecidableEq P] in
theorem pMixIn_x {i : Fin (pMixN pp mX mY)} (h : (i : ℕ) < mX) :
    pMixIn pp mX mY (P := P) i = Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl ⟨i, h⟩)))) := by
  show pMixInF pp mX mY i = _
  rw [pMixInF, dite_eq_left h]

omit [Fintype P] [DecidableEq P] in
theorem pMixIn_y {i : Fin (pMixN pp mX mY)} (h : ¬ (i : ℕ) < mX) (h' : (i : ℕ) < mX + mY) :
    pMixIn pp mX mY (P := P) i =
      Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr ⟨i - mX, by omega⟩)))) := by
  show pMixInF pp mX mY i = _
  rw [pMixInF, dite_eq_right h, dite_eq_left h']

omit [Fintype P] [DecidableEq P] in
theorem pMixIn_b {i : Fin (pMixN pp mX mY)} (h : (i : ℕ) = mX + mY) :
    pMixIn pp mX mY (P := P) i = Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))) := by
  show pMixInF pp mX mY i = _
  rw [pMixInF, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h]

omit [Fintype P] [DecidableEq P] in
theorem pMixIn_w {i : Fin (pMixN pp mX mY)} (h : ¬ (i : ℕ) < mX + mY + 1) :
    pMixIn pp mX mY (P := P) i =
      Sum.inl (Sum.inl (Sum.inr (Sum.inl ⟨i - (mX + mY + 1), by
        have : (i : ℕ) < mX + mY + 1 + pp.K₁ := i.2; omega⟩))) := by
  show pMixInF pp mX mY i = _
  rw [pMixInF, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Enum X] [Fintype Y] [DecidableEq Y] [Enum Y]
  (hX : Enum.card X ≤ 2 ^ mX) (hXp : 0 < Enum.card X) (hY : Enum.card Y ≤ 2 ^ mY)
  (hYp : 0 < Enum.card Y)

/-- The numbered encoding of a mixed target. -/
abbrev mixNT : NumEnc ((X × Y) × Bool) (MixW mX mY) :=
  NumEnc.prod (NumEnc.prod (NumEnc.leaf X mX hX hXp) (NumEnc.leaf Y mY hY hYp)) boolLeaf

omit [DecidableEq P] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The values of the exchanged bits. -/
theorem pMix_bits (y : PRg ((X × Y) × Bool) pp) (u : ℕ) (hu : u < pMixN pp mX mY) :
    bitsZ (fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc y (pMixIn pp mX mY i)) u =
      if h : u < mX then ((natBits mX (Enum.equiv y.1.1.1.1 : ℕ) ⟨u, h⟩).val : ℤ)
      else if h' : u < mX + mY then
        ((natBits mY (Enum.equiv y.1.1.1.2 : ℕ) ⟨u - mX, by omega⟩).val : ℤ)
      else if h3 : u = mX + mY then (y.1.1.2.toNat : ℤ)
      else ((natBits pp.K₁ (bitsNat y.1.2.1) ⟨u - (mX + mY + 1), by
        have : u < mX + mY + 1 + pp.K₁ := hu; omega⟩).val : ℤ) := by
  rw [bitsZ, dite_eq_left hu]
  show (((pEnc (mixNT hX hXp hY hYp) pp P).enc y (pMixIn pp mX mY ⟨u, hu⟩)).val : ℤ) = _
  by_cases h1 : u < mX
  · rw [dite_eq_left h1, pMixIn_x (show ((⟨u, hu⟩ : Fin _) : ℕ) < mX from h1)]
    rfl
  · rw [dite_eq_right h1]
    by_cases h2 : u < mX + mY
    · rw [dite_eq_left h2, pMixIn_y (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < mX from h1) h2]
      rfl
    · rw [dite_eq_right h2]
      by_cases h3 : u = mX + mY
      · rw [dite_eq_left h3, pMixIn_b (show ((⟨u, hu⟩ : Fin _) : ℕ) = mX + mY from h3), pg_tag]
        show ((boolLeaf.E.enc y.1.1.2 0).val : ℤ) = _
        rw [boolLeaf_val]
      · rw [dite_eq_right h3, pMixIn_w (show ¬ ((⟨u, hu⟩ : Fin _) : ℕ) < mX + mY + 1 by
          show ¬ u < mX + mY + 1; omega), pg_lab, natBits_bitsNat]

omit [DecidableEq P] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- **The mixed exchange program computes the bits of the exchanged register.** -/
theorem pMixBits (hmX : mX ≤ pp.K₁) (hmY : mY ≤ pp.K₁)
    (hD : Enum.card ((X × Y) × Bool) ≤ 2 ^ pp.K₁) (y : PRg ((X × Y) × Bool) pp) :
    ProgBits (pMixWd pp) (mixProg mX mY pp.K₁ (Enum.card Y) (Enum.card ((X × Y) × Bool)))
      (mixO mX mY pp.K₁)
      (fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc y (pMixIn pp mX mY i))
      (fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc
        (decPermg (K₂ := pp.KW) (Q := pp.Qn)
          ⟨enumCode ((X × Y) × Bool) pp.K₁, enumCode_injective hD⟩ y)
        (pMixIn pp mX mY i)) := by
  set b := fun i => (pEnc (mixNT hX hXp hY hYp) pp P).enc y (pMixIn pp mX mY i) with hb
  set t := y.1.1 with ht
  set W := bitsNat y.1.2.1 with hW
  set C := Enum.card ((X × Y) × Bool) with hC
  set cY := Enum.card Y with hcY
  have hxlt : (Enum.equiv t.1.1 : ℕ) < 2 ^ mX := (Enum.equiv t.1.1).2.trans_le hX
  have hylt : (Enum.equiv t.1.2 : ℕ) < 2 ^ mY := (Enum.equiv t.1.2).2.trans_le hY
  have hwlt : W < 2 ^ pp.K₁ := bitsNat_lt y.1.2.1
  have hYK : cY ≤ 2 ^ pp.K₁ := hY.trans (Nat.pow_le_pow_right (by norm_num) hmY)
  have hnum : t.2.toNat + 2 * ((Enum.equiv t.1.2 : ℕ) + cY * (Enum.equiv t.1.1 : ℕ)) < C := by
    rw [← num_mixed]; exact (Enum.equiv t).2
  have hb1 : t.2.toNat ≤ 1 := by cases t.2 <;> decide
  have hpN : ∀ u, u < pMixN pp mX mY ↔ u < mX + mY + 1 + pp.K₁ := fun u => Iff.rfl
  obtain ⟨hLets, h9, h10, h8, h6⟩ := mixProg_spec hmX hmY hD hYp hYK hb1 hxlt hylt hwlt hnum
    (bitsZ_bounds b)
    (fun j => by
      rw [zero_add, pMix_bits hX hXp hY hYp y j ((hpN _).2 (by have := j.2; omega)),
        dite_eq_left j.2])
    (fun j => by
      rw [pMix_bits hX hXp hY hYp y (mX + j) ((hpN _).2 (by have := j.2; omega)),
        dite_eq_right (show ¬ mX + (j : ℕ) < mX by omega),
        dite_eq_left (show mX + (j : ℕ) < mX + mY by have := j.2; omega)]
      congr 3; ext; simp)
    (by
      rw [pMix_bits hX hXp hY hYp y (mX + mY) ((hpN _).2 (by omega)),
        dite_eq_right (show ¬ mX + mY < mX by omega),
        dite_eq_right (show ¬ mX + mY < mX + mY by omega), dite_eq_left rfl])
    (fun j => by
      rw [pMix_bits hX hXp hY hYp y (mX + mY + 1 + j) ((hpN _).2 (by have := j.2; omega)),
        dite_eq_right (show ¬ mX + mY + 1 + (j : ℕ) < mX by omega),
        dite_eq_right (show ¬ mX + mY + 1 + (j : ℕ) < mX + mY by omega),
        dite_eq_right (show ¬ mX + mY + 1 + (j : ℕ) = mX + mY by omega)]
      congr 3; ext; simp)
  have hlen := mixProg_len mX mY pp.K₁ cY C
  have hNd : pMixN pp mX mY = mX + mY + 1 + pp.K₁ := rfl
  have hWd : pMixWd pp = 3 * pp.K₁ + 4 := rfl
  refine ⟨hLets, fun i => ?_⟩
  have hi : (i : ℕ) < mX + mY + 1 + pp.K₁ := i.2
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
  · have hO : mixO mX mY pp.K₁ i = (mX + mY + 1 + pp.K₁ + 9, (i : ℕ)) := by
      rw [mixO, ite_eq_left h1]
    rw [hO, h9]
    refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
    rw [Int.toNat_natCast]
    show _ = ((pEnc (mixNT hX hXp hY hYp) pp P).enc _ (pMixIn pp mX mY i)).val
    rw [pMixIn_x h1, pg_tag]
    show _ = ((NumEnc.leaf X mX hX hXp).E.enc newt.1.1 ⟨i, h1⟩).val
    rw [NumEnc.leaf_enc, natBits_apply, Nat.mod_eq_of_lt hxn, sx]
  · by_cases h2 : (i : ℕ) < mX + mY
    · have hO : mixO mX mY pp.K₁ i = (mX + mY + 1 + pp.K₁ + 10, (i : ℕ) - mX) := by
        rw [mixO, ite_eq_right h1, ite_eq_left h2]
      rw [hO, h10]
      refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
      rw [Int.toNat_natCast]
      show _ = ((pEnc (mixNT hX hXp hY hYp) pp P).enc _ (pMixIn pp mX mY i)).val
      rw [pMixIn_y h1 h2, pg_tag]
      show _ = ((NumEnc.leaf Y mY hY hYp).E.enc newt.1.2 ⟨(i : ℕ) - mX, by omega⟩).val
      rw [NumEnc.leaf_enc, natBits_apply, Nat.mod_eq_of_lt hyn, sy]
    · by_cases h3 : (i : ℕ) = mX + mY
      · have hO : mixO mX mY pp.K₁ i = (mX + mY + 1 + pp.K₁ + 8, 0) := by
          rw [mixO, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hO, h8]
        refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
        rw [Int.toNat_natCast]
        show _ = ((pEnc (mixNT hX hXp hY hYp) pp P).enc _ (pMixIn pp mX mY i)).val
        rw [pMixIn_b h3, pg_tag]
        show _ = (boolLeaf.E.enc newt.2 0).val
        rw [boolLeaf_val, sb, pow_zero, Nat.div_one, Nat.mod_mod]
      · have hO : mixO mX mY pp.K₁ i = (mX + mY + 1 + pp.K₁ + 6, (i : ℕ) - (mX + mY + 1)) := by
          rw [mixO, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
        rw [hO, h6]
        refine ⟨by rw [hlen]; omega, by omega, by positivity, ?_⟩
        rw [Int.toNat_natCast]
        show _ = ((pEnc (mixNT hX hXp hY hYp) pp P).enc _ (pMixIn pp mX mY i)).val
        rw [pMixIn_w (show ¬ (i : ℕ) < mX + mY + 1 by omega), pg_lab]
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

/-- **The label exchange with the binary code, for a mixed target, exactly.** -/
theorem pMix_impl (hmX : mX ≤ pp.K₁) (hmY : mY ≤ pp.K₁)
    (hD : Enum.card ((X × Y) × Bool) ≤ 2 ^ pp.K₁) :
    Impl (pEnc (mixNT hX hXp hY hYp) pp P)
      (ECirc.eval (pMixC pp mX mY (Enum.card Y) (Enum.card ((X × Y) × Bool)) pa))
      (decGateg (K₂ := pp.KW) (Q := pp.Qn) (enumCode ((X × Y) × Bool) pp.K₁)) 0 := by
  rw [decGateg_eq (enumCode ((X × Y) × Bool) pp.K₁) (enumCode_injective hD)]
  have hl : ∀ q, ∃ g, pMixIn pp mX mY (P := P) q = Sum.inl g := fun q => by
    by_cases h1 : (q : ℕ) < mX
    · exact ⟨_, pMixIn_x h1⟩
    · by_cases h2 : (q : ℕ) < mX + mY
      · exact ⟨_, pMixIn_y h1 h2⟩
      · by_cases h3 : (q : ℕ) = mX + mY
        · exact ⟨_, pMixIn_b h3⟩
        · exact ⟨_, pMixIn_w (by omega)⟩
  have hinj : Function.Injective (Sum.elim (pMixIn pp mX mY (P := P))
      (Sum.elim (⟨fun j => Sum.inr (pa (Sum.inl j)), fun a b h => by simpa using h⟩ :
        Fin (pMixN pp mX mY) ↪ PW (MixW mX mY) pp ⊕ P)
        (Sum.elim (fun p => (Sum.inr (pa (Sum.inr (Sum.inl p))) : PW (MixW mX mY) pp ⊕ P))
          (fun g => Sum.inr (pa (Sum.inr (Sum.inr g))))))) := by
    rintro (i | i | i | i) (i' | i' | i' | i') h <;>
      simp only [Sum.elim_inl, Sum.elim_inr] at h
    · rw [(pMixIn pp mX mY).injective h]
    all_goals first
      | (obtain ⟨g, hg⟩ := hl i; rw [hg] at h; exact absurd h (by simp))
      | (obtain ⟨g, hg⟩ := hl i'; rw [hg] at h; exact absurd h (by simp))
      | (have := pa.injective (Sum.inr_injective h); simp at this; try rw [this])
  have hG : 2 + 6 * pMixWd pp ^ 2 *
      letsSize (mixProg mX mY pp.K₁ (Enum.card Y) (Enum.card ((X × Y) × Bool))) ≤
      pMixG pp mX mY := by
    rw [letsSize_mixProg]; rfl
  unfold pMixC pMixRC
  refine Impl.of_wordPerm (by unfold pMixWd; omega) hinj (mixProg_ok _ _ _ _ _)
    (mixProg_ok _ _ _ _ _) hG hG (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun y w hw => ?_) (fun y => pMixBits hX hXp hY hYp hmX hmY hD y) (fun y => ?_)
  · rw [pDecPermg_apply hD]
    have hNd : pMixN pp mX mY = mX + mY + 1 + pp.K₁ := rfl
    rcases w with (((((j | j) | j) | j | j | j) | (j | j)) | p)
    · have hj : (j : ℕ) < pMixN pp mX mY := by have := j.2; omega
      exact absurd (pMixIn_x (P := P) (i := ⟨j, hj⟩) j.2) (hw _)
    · have hj : mX + (j : ℕ) < pMixN pp mX mY := by have := j.2; omega
      refine absurd ?_ (hw ⟨mX + j, hj⟩)
      rw [pMixIn_y (by simp) (by simp)]
      congr 5; ext; simp
    · have hj : mX + mY < pMixN pp mX mY := by omega
      refine absurd ?_ (hw ⟨mX + mY, hj⟩)
      rw [pMixIn_b rfl, Fin.fin_one_eq_zero j]
    · have hj : mX + mY + 1 + (j : ℕ) < pMixN pp mX mY := by have := j.2; omega
      refine absurd ?_ (hw ⟨mX + mY + 1 + j, hj⟩)
      rw [pMixIn_w (show ¬ mX + mY + 1 + (j : ℕ) < mX + mY + 1 by omega)]
      congr 4; ext; simp
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · have := pMixBits (P := P) hX hXp hY hYp hmX hmY hD (decPermg (K₂ := pp.KW) (Q := pp.Qn)
      ⟨enumCode ((X × Y) × Bool) pp.K₁, enumCode_injective hD⟩ y)
    rwa [pDecPermg_invol hD y] at this

end MixGate

end Elem

end LinearQuerySynthesis
