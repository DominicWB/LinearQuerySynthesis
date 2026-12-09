import LinearQuerySynthesis.Elem.StgTools
import LinearQuerySynthesis.RandomSubcubic.GateFields

/-! # Theorem J.1 in elementary gates: the digit test of a stored word as a let-program -/

/-!
The undo word of `RecursiveBuffer.wrap` is the mixed-radix rank `Screen.wordRank R` of its letters
(`GateFields.code`); the decoder reads digit `j` as `⌊N / R^j⌋ mod R` (`Screen.wordDigits`). The
control bit of the `j`-th letter `a` is `[digit_j(N) = a] · f` for the port flag `f`. It is computed
by the let-program `digProg` with the package's reversible compiler (`wordBenRC`, Bennett):

* inputs: the `k` bits of the word (variables `0, …, k-1`) and the flag (variable `k`);
* `k+1`: `N`; `k+2`: `⌊N / R^j⌋`; `k+3`: `⌊N / R^(j+1)⌋` (magic-multiplier divisions `divE`, with
  the divisors capped at `2^k`, which does not change the quotients for `N < 2^k`);
* `k+4`: the digit `d`; `k+5`: `[d < a+1]`; `k+6`: `[d < a]`; `k+7`: `([d < a+1] - [d < a]) · f`.

**`digProg_spec`**: the program is in range for words of `Wd ≥ 3k + 2` bits and `Wd ≥ B + 2`
(`R ≤ 2^B`) and computes `[digit = a] · f`; **`digBits`**: the same as `ProgBits`, the form that
`Impl.of_wordAct` consumes. **`wordDigits_eq_map`**: the decoder's digits are these digits.
-/

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
open Elem SLC

/-- **Digit `j` of `N` in radix `R`.** -/
def digitR (R j N : ℕ) : ℕ := N / R ^ j % R

/-- A divisor capped at `2^k`. -/
def capR (R j k : ℕ) : ℕ := min (R ^ j) (2 ^ k)

theorem capR_div {R j k N : ℕ} (hN : N < 2 ^ k) : N / capR R j k = N / R ^ j := by
  unfold capR
  rcases le_total (R ^ j) (2 ^ k) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.div_eq_of_lt hN, Nat.div_eq_of_lt (lt_of_lt_of_le hN h)]

theorem capR_pos {R : ℕ} (hR : 0 < R) (j k : ℕ) : 0 < capR R j k :=
  lt_min (pow_pos hR j) (pow_pos (by norm_num) k)

theorem capR_le (R j k : ℕ) : capR R j k ≤ 2 ^ k := min_le_right _ _

/-- **The decoder's digits.** -/
theorem wordDigits_eq_map (R : ℕ) : ∀ (g N : ℕ),
    Screen.wordDigits R g N = (List.range g).map fun j => digitR R j N
  | 0, N => by simp [Screen.wordDigits]
  | g + 1, N => by
    rw [Screen.wordDigits, wordDigits_eq_map R g (N / R), List.range_succ_eq_map, List.map_cons,
      List.map_map]
    congr 1
    · simp [digitR]
    · refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, digitR, Nat.div_div_eq_div_mul, pow_succ']

theorem digitR_lt {R : ℕ} (hR : 0 < R) (j N : ℕ) : digitR R j N < R := Nat.mod_lt _ hR

/-- **The digit-test program.** -/
def digProg (k R B j a : ℕ) : List WExp :=
  [binExp k 0,
    WExp.divE (.var (k + 1)) (capR R j k) 0 (k + k),
    WExp.divE (.var (k + 1)) (capR R (j + 1) k) 0 (k + k),
    .sub (.var (k + 2)) (.mul (.cst (R : ℤ)) (.var (k + 3))),
    .sub (.cst 0) (.sar (.sub (.var (k + 4)) (.cst ((a + 1 : ℕ) : ℤ))) B),
    .sub (.cst 0) (.sar (.sub (.var (k + 4)) (.cst (a : ℤ))) B),
    .mul (.sub (.var (k + 5)) (.var (k + 6))) (.var k)]

theorem digProg_len (k R B j a : ℕ) : (digProg k R B j a).length = 7 := rfl

theorem digProg_ok (k R B j a : ℕ) : LetsOK (digProg k R B j a) (k + 1) := by
  refine letsOK_cons (binExp_varsLt (by omega)) (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_
    (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_cons ?_ (letsOK_nil _)))))))
  · exact WExp.varsLt_divE (show WExp.VarsLt (k + 1 + 1) (.var (k + 1)) by
      show k + 1 < k + 1 + 1; omega) _ _ _
  · exact WExp.varsLt_divE (show WExp.VarsLt (k + 1 + 1 + 1) (.var (k + 1)) by
      show k + 1 < k + 1 + 1 + 1; omega) _ _ _
  all_goals simp only [WExp.VarsLt, true_and, and_true]
  all_goals omega

theorem letsSize_digProg (k R B j a : ℕ) : letsSize (digProg k R B j a) = 3 * k + 30 := by
  simp only [letsSize, digProg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    WExp.size, binExp_size, WExp.size_divE]
  ring

/-- `[x < c]` by a shift, for `x - c` in `[-2^B, 2^B)`. -/
theorem lt_ind {x c : ℤ} {B : ℕ} (h0 : -2 ^ B ≤ x - c) (h1 : x - c < 2 ^ B) :
    0 - (x - c) / 2 ^ B = if x < c then 1 else 0 := by
  split_ifs with h
  · rw [ediv_pow_neg_one h0 (by omega)]; ring
  · rw [Int.ediv_eq_zero_of_lt (by omega) h1]; ring

/-- Range of the magic-multiplier division of `N < 2^k` by `c ≤ 2^k`. -/
theorem allIn_divStep {Wd k N c : ℕ} {F : ℕ → ℤ} (hc : 0 < c) (hW : 3 * k + 2 ≤ Wd)
    (hN : N < 2 ^ k) (h1 : F (k + 1) = N) :
    (WExp.divE (.var (k + 1)) c 0 (k + k)).AllIn Wd F := by
  have hW' : (2 : ℤ) ^ (3 * k) < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hk3 : (2 : ℤ) ^ k ≤ 2 ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkk : (2 : ℤ) ^ (k + k) ≤ 2 ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNz : (N : ℤ) < 2 ^ k := by exact_mod_cast hN
  have hNz0 : (0 : ℤ) ≤ N := by positivity
  have hg : (2 ^ (k + k) + c - 1) / c ≤ 2 ^ (k + k) := magic_le hc
  have hgz : (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) ≤ 2 ^ (k + k) := by exact_mod_cast hg
  have hg0 : (0 : ℤ) ≤ (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) := by positivity
  have hp0 : (0 : ℤ) ≤ N * (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) := by positivity
  have hmag : (N : ℤ) * (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) < 2 ^ (3 * k) := by
    have h1 : (N : ℤ) * (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) ≤ N * 2 ^ (k + k) :=
      mul_le_mul_of_nonneg_left hgz hNz0
    have h2 : (N : ℤ) * 2 ^ (k + k) < 2 ^ k * 2 ^ (k + k) :=
      mul_lt_mul_of_pos_right hNz (by positivity)
    have h3 : (2 : ℤ) ^ k * 2 ^ (k + k) = 2 ^ (3 * k) := by rw [← pow_add]; congr 1; ring
    linarith
  have hs0 := Int.ediv_nonneg hp0 (by positivity : (0 : ℤ) ≤ 2 ^ (k + k))
  have hs1 := Int.ediv_le_self ((2 : ℤ) ^ (k + k)) hp0
  simp only [WExp.divE, WExp.AllIn, WExp.eval, h1, Nat.zero_mul, Nat.cast_zero, add_zero,
    sub_zero, InRange]
  generalize (N : ℤ) * (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) / 2 ^ (k + k) = X at hs0 hs1 ⊢
  generalize (N : ℤ) * (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) = P at hp0 hmag hs1 ⊢
  generalize (((2 ^ (k + k) + c - 1) / c : ℕ) : ℤ) = G at hgz hg0 ⊢
  generalize (N : ℤ) = M at hNz hNz0 ⊢
  generalize (2 : ℤ) ^ (Wd - 1) = T at hW' ⊢
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    linarith

/-- Range of the digit step `q - R r`. -/
theorem allIn_digStep {Wd k B R q r : ℕ} {F : ℕ → ℤ} (hW : 3 * k + 2 ≤ Wd) (hB : B + 2 ≤ Wd)
    (hRB : R ≤ 2 ^ B) (hq : q < 2 ^ k) (hrq : R * r ≤ q) (hr : r ≤ q) (h2 : F (k + 2) = q)
    (h3 : F (k + 3) = r) :
    (WExp.sub (.var (k + 2)) (.mul (.cst (R : ℤ)) (.var (k + 3)))).AllIn Wd F := by
  have hW' : (2 : ℤ) ^ (3 * k) < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hWB : (2 : ℤ) ^ B < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hk3 : (2 : ℤ) ^ k ≤ 2 ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hqz : (q : ℤ) < 2 ^ k := by exact_mod_cast hq
  have hRz : (R : ℤ) ≤ 2 ^ B := by exact_mod_cast hRB
  have hrqz : (R : ℤ) * r ≤ q := by exact_mod_cast hrq
  have hrz : (r : ℤ) ≤ q := by exact_mod_cast hr
  have h0r : (0 : ℤ) ≤ r := by positivity
  have h0R : (0 : ℤ) ≤ R := by positivity
  have h0Rr : (0 : ℤ) ≤ R * r := by positivity
  simp only [WExp.AllIn, WExp.eval, h2, h3, InRange]
  generalize (R : ℤ) * (r : ℤ) = P at hrqz h0Rr ⊢
  generalize (q : ℤ) = Q at hqz hrqz hrz ⊢
  generalize (r : ℤ) = S at hrz h0r ⊢
  generalize (R : ℤ) = U at hRz h0R ⊢
  generalize (2 : ℤ) ^ (Wd - 1) = T at hW' hWB ⊢
  refine ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Range of the comparison `[d < c]` by a shift. -/
theorem allIn_ltStep {Wd k B d c : ℕ} {F : ℕ → ℤ} (hB : B + 2 ≤ Wd) (hd : d < 2 ^ B)
    (hc : c ≤ 2 ^ B) (h4 : F (k + 4) = d) :
    (WExp.sub (.cst 0) (.sar (.sub (.var (k + 4)) (.cst (c : ℤ))) B)).AllIn Wd F := by
  have hWB : (2 : ℤ) ^ B < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hdz : (d : ℤ) < 2 ^ B := by exact_mod_cast hd
  have hcz : (c : ℤ) ≤ 2 ^ B := by exact_mod_cast hc
  have h0d : (0 : ℤ) ≤ d := by positivity
  have h0c : (0 : ℤ) ≤ c := by positivity
  have hB1 : (1 : ℤ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
  have hl := lt_ind (x := (d : ℤ)) (c := (c : ℤ)) (B := B) (by linarith) (by linarith)
  have hX : -1 ≤ ((d : ℤ) - c) / 2 ^ B ∧ ((d : ℤ) - c) / 2 ^ B ≤ 0 := by
    split_ifs at hl <;> constructor <;> linarith
  obtain ⟨hX0, hX1⟩ := hX
  simp only [WExp.AllIn, WExp.eval, h4, InRange]
  generalize ((d : ℤ) - c) / 2 ^ B = X at hX0 hX1 ⊢
  generalize (d : ℤ) = D at hdz h0d ⊢
  generalize (c : ℤ) = C at hcz h0c ⊢
  generalize (2 : ℤ) ^ B = V at hdz hcz hB1 hWB ⊢
  generalize (2 : ℤ) ^ (Wd - 1) = T at hWB ⊢
  refine ⟨⟨?_, ?_⟩, ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Range of the flagged difference `([d < a+1] - [d < a]) · f`. -/
theorem allIn_flagStep {Wd k : ℕ} {F : ℕ → ℤ} (hW : 2 ≤ Wd) (h5 : 0 ≤ F (k + 5) ∧ F (k + 5) ≤ 1)
    (h6 : 0 ≤ F (k + 6) ∧ F (k + 6) ≤ 1) (hk : 0 ≤ F k ∧ F k ≤ 1)
    (hp : 0 ≤ (F (k + 5) - F (k + 6)) * F k ∧ (F (k + 5) - F (k + 6)) * F k ≤ 1) :
    (WExp.mul (.sub (.var (k + 5)) (.var (k + 6))) (.var k)).AllIn Wd F := by
  have hT : (2 : ℤ) ≤ 2 ^ (Wd - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (Wd - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [WExp.AllIn, WExp.eval, InRange]
  obtain ⟨a5, b5⟩ := h5
  obtain ⟨a6, b6⟩ := h6
  obtain ⟨ak, bk⟩ := hk
  obtain ⟨ap, bp⟩ := hp
  generalize (F (k + 5) - F (k + 6)) * F k = P at ap bp ⊢
  generalize F (k + 5) = A at a5 b5 ⊢
  generalize F (k + 6) = A' at a6 b6 ⊢
  generalize F k = K at ak bk ⊢
  generalize (2 : ℤ) ^ (Wd - 1) = T at hT ⊢
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- **The digit-test program is in range and computes `[digit_j(N) = a] · f`.** -/
theorem digProg_spec {k R B j a Wd N f : ℕ} (hR : 0 < R) (ha : a < R) (hRB : R ≤ 2 ^ B)
    (hW1 : 3 * k + 2 ≤ Wd) (hW2 : B + 2 ≤ Wd) (hN : N < 2 ^ k) (hf : f ≤ 1) {v : ℕ → ℤ}
    (h01 : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (hNb : ∀ i : Fin k, v (0 + i) = ((natBits k N i).val : ℤ))
    (hfv : v k = f) :
    LetsIn Wd (digProg k R B j a) v (k + 1) ∧
      letsEval (digProg k R B j a) v (k + 1) (k + 1 + 6) =
        if digitR R j N = a then (f : ℤ) else 0 := by
  set F := letsEval (digProg k R B j a) v (k + 1) with hF
  have hok := digProg_ok k R B j a
  have hlen := digProg_len k R B j a
  clear_value F
  have hlt : ∀ u < k + 1, F u = v u := fun u hu => by rw [hF]; exact letsEval_lt _ _ _ hu
  have hfix : ∀ i (hi : i < 7), F (k + 1 + i) =
      ((digProg k R B j a)[i]'(by rw [hlen]; exact hi)).eval F :=
    fun i hi => by rw [hF]; exact letsEval_fix _ _ _ hok i _
  have hW : (2 : ℤ) ^ (3 * k) < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hWB : (2 : ℤ) ^ B < 2 ^ (Wd - 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have hk3 : (2 : ℤ) ^ k ≤ 2 ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hkk : (2 : ℤ) ^ (k + k) ≤ 2 ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNz : (N : ℤ) < 2 ^ k := by exact_mod_cast hN
  have hRz : (R : ℤ) ≤ 2 ^ B := by exact_mod_cast hRB
  -- the quotients
  have hq1 : N / capR R j k = N / R ^ j := capR_div hN
  have hq2 : N / capR R (j + 1) k = N / R ^ (j + 1) := capR_div hN
  have hq21 : N / R ^ (j + 1) = N / R ^ j / R := by rw [Nat.div_div_eq_div_mul, pow_succ]
  have hdig : N / R ^ j - R * (N / R ^ j / R) = digitR R j N := by
    have := Nat.mod_add_div (N / R ^ j) R
    unfold digitR; omega
  have hle1 : R * (N / R ^ j / R) ≤ N / R ^ j := Nat.mul_div_le _ _
  have hqN : N / R ^ j ≤ N := Nat.div_le_self _ _
  have hdR := digitR_lt hR j N
  -- the magic products
  have hmag : ∀ i, (N : ℤ) * (((2 ^ (k + k) + capR R i k - 1) / capR R i k : ℕ) : ℤ) <
      2 ^ (3 * k) := fun i => by
    have hg : (2 ^ (k + k) + capR R i k - 1) / capR R i k ≤ 2 ^ (k + k) :=
      magic_le (capR_pos hR i k)
    have h1 : (N : ℤ) * (((2 ^ (k + k) + capR R i k - 1) / capR R i k : ℕ) : ℤ) ≤
        N * 2 ^ (k + k) := mul_le_mul_of_nonneg_left (by exact_mod_cast hg) (by positivity)
    have h2 : (N : ℤ) * 2 ^ (k + k) < 2 ^ k * 2 ^ (k + k) :=
      mul_lt_mul_of_pos_right hNz (by positivity)
    have h3 : (2 : ℤ) ^ k * 2 ^ (k + k) = 2 ^ (3 * k) := by rw [← pow_add]; congr 1; ring
    linarith
  have hmagc : ∀ i, (((2 ^ (k + k) + capR R i k - 1) / capR R i k : ℕ) : ℤ) ≤ 2 ^ (k + k) :=
    fun i => by exact_mod_cast magic_le (capR_pos hR i k)
  have hcap : ∀ i, capR R i k * 2 ^ k ≤ 2 ^ (k + k) := fun i => by
    rw [pow_add]; exact Nat.mul_le_mul_right _ (capR_le R i k)
  -- the values
  have e0 : F (k + 1) = N := by
    have h := hfix 0 (by omega)
    simp only [add_zero] at h
    rw [h]
    exact binExp_eval hN fun i => by rw [hlt (0 + i) (by have := i.2; omega)]; exact hNb i
  have ediv : ∀ i, (WExp.divE (.var (k + 1)) (capR R i k) 0 (k + k)).eval F =
      ((N / capR R i k : ℕ) : ℤ) := fun i => by
    rw [WExp.eval_divE F (.var (k + 1)) (capR_pos hR i k) (Q := k) (by simp [WExp.eval, e0])
      (by simp [WExp.eval, e0]; exact hNz) (hcap i)]
    simp only [WExp.eval, e0]
    rw [Int.natCast_div]
  have e1 : F (k + 1 + 1) = ((N / R ^ j : ℕ) : ℤ) := by
    rw [hfix 1 (by omega), ← hq1]; exact ediv j
  have e2 : F (k + 1 + 2) = ((N / R ^ j / R : ℕ) : ℤ) := by
    rw [hfix 2 (by omega), ← hq21, ← hq2]; exact ediv (j + 1)
  have e3 : F (k + 1 + 3) = (digitR R j N : ℤ) := by
    rw [hfix 3 (by omega)]
    show F (k + 2) - R * F (k + 3) = _
    rw [show k + 2 = k + 1 + 1 by omega, show k + 3 = k + 1 + 2 by omega, e1, e2, ← hdig]
    push_cast [hle1]
    ring
  have hd0 : (0 : ℤ) ≤ digitR R j N := by positivity
  have hdRz : (digitR R j N : ℤ) < R := by exact_mod_cast hdR
  have haz : (a : ℤ) < R := by exact_mod_cast ha
  have e4 : F (k + 1 + 4) = if (digitR R j N : ℤ) < ((a + 1 : ℕ) : ℤ) then 1 else 0 := by
    rw [hfix 4 (by omega)]
    show 0 - (F (k + 4) - ((a + 1 : ℕ) : ℤ)) / 2 ^ B = _
    rw [show k + 4 = k + 1 + 3 by omega, e3]
    exact lt_ind (by push_cast; linarith) (by push_cast; linarith)
  have e5 : F (k + 1 + 5) = if (digitR R j N : ℤ) < (a : ℤ) then 1 else 0 := by
    rw [hfix 5 (by omega)]
    show 0 - (F (k + 4) - (a : ℤ)) / 2 ^ B = _
    rw [show k + 4 = k + 1 + 3 by omega, e3]
    exact lt_ind (by linarith) (by linarith)
  have hfk : F k = f := by rw [hlt k (by omega), hfv]
  have e6 : F (k + 1 + 6) = if digitR R j N = a then (f : ℤ) else 0 := by
    rw [hfix 6 (by omega)]
    show (F (k + 5) - F (k + 6)) * F k = _
    rw [show k + 5 = k + 1 + 4 by omega, show k + 6 = k + 1 + 5 by omega, e4, e5, hfk]
    push_cast
    by_cases h1 : digitR R j N = a
    · rw [ite_eq_left h1]
      have : ¬ (digitR R j N : ℤ) < a := by rw [h1]; exact lt_irrefl _
      rw [ite_eq_left (by rw [h1]; linarith), ite_eq_right this]; ring
    · rw [ite_eq_right h1]
      rcases lt_or_gt_of_ne h1 with h2 | h2
      · have h2' : (digitR R j N : ℤ) < a := by exact_mod_cast h2
        rw [ite_eq_left (by linarith), ite_eq_left h2']; ring
      · have h2' : (a : ℤ) < digitR R j N := by exact_mod_cast h2
        rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]; ring
  -- the ranges
  have hfz : (f : ℤ) ≤ 1 := by exact_mod_cast hf
  have b5 : 0 ≤ F (k + 5) ∧ F (k + 5) ≤ 1 := by
    rw [show k + 5 = k + 1 + 4 by omega, e4]; split_ifs <;> norm_num
  have b6 : 0 ≤ F (k + 6) ∧ F (k + 6) ≤ 1 := by
    rw [show k + 6 = k + 1 + 5 by omega, e5]; split_ifs <;> norm_num
  have bk : 0 ≤ F k ∧ F k ≤ 1 := by rw [hfk]; exact ⟨by positivity, hfz⟩
  have bp : 0 ≤ (F (k + 5) - F (k + 6)) * F k ∧ (F (k + 5) - F (k + 6)) * F k ≤ 1 := by
    rw [show (F (k + 5) - F (k + 6)) * F k = F (k + 1 + 6) by rw [hfix 6 (by omega)]; rfl, e6]
    split_ifs
    · exact ⟨by positivity, hfz⟩
    · norm_num
  have hdB : digitR R j N < 2 ^ B := lt_of_lt_of_le hdR hRB
  refine ⟨LetsIn_of_fix _ _ _ _ hok fun i hi => ?_, e6⟩
  rw [← hF]
  rw [hlen] at hi
  interval_cases i
  · exact WExp.allIn_congr (binExp_varsLt (by omega : 0 + k ≤ k + 1)) (fun u hu => (hlt u hu).symm)
      (binExp_allIn (by omega) hN h01 hNb)
  · exact allIn_divStep (capR_pos hR j k) hW1 hN e0
  · exact allIn_divStep (capR_pos hR (j + 1) k) hW1 hN e0
  · exact allIn_digStep hW1 hW2 hRB (lt_of_le_of_lt hqN hN) hle1 (Nat.div_le_self _ _) e1 e2
  · exact allIn_ltStep hW2 hdB (by omega) e3
  · exact allIn_ltStep hW2 hdB (by omega) e3
  · exact allIn_flagStep (by omega) b5 b6 bk bp

/-- **The digit test as `ProgBits`**, the form `Impl.of_wordAct` consumes: the inputs are the `k`
bits of `N` and then the flag, the output bit is `[digit_j(N) = a]` times the flag. -/
theorem digBits {k R B j a Wd N : ℕ} (b : Fin (k + 1) → ZMod 2) (hR : 0 < R) (ha : a < R)
    (hRB : R ≤ 2 ^ B) (hW1 : 3 * k + 2 ≤ Wd) (hW2 : B + 2 ≤ Wd) (hN : N < 2 ^ k)
    (hb : ∀ i : Fin k, b (Fin.castSucc i) = natBits k N i) :
    ProgBits Wd (digProg k R B j a) (fun _ : Fin 1 => (k + 1 + 6, 0)) b
      (fun _ => if digitR R j N = a then b (Fin.last k) else 0) := by
  have hf : (b (Fin.last k)).val ≤ 1 := Nat.le_of_lt_succ (ZMod.val_lt _)
  obtain ⟨hL, hE⟩ := digProg_spec (j := j) (f := (b (Fin.last k)).val) hR ha hRB hW1 hW2 hN hf
    (bitsZ_bounds b)
    (fun i => by
      have hi : 0 + (i : ℕ) < k + 1 := by omega
      have he : (⟨0 + (i : ℕ), hi⟩ : Fin (k + 1)) = Fin.castSucc i := Fin.ext (by simp)
      rw [bitsZ, dite_eq_left hi, he, hb])
    (by rw [bitsZ, dite_eq_left (by omega)]; rfl)
  refine ⟨hL, fun _ => ?_⟩
  dsimp only
  refine ⟨by rw [digProg_len]; omega, by omega, ?_, ?_⟩
  · rw [hE]; split_ifs <;> positivity
  · rw [hE, pow_zero, Nat.div_one]
    split_ifs
    · rw [Int.toNat_natCast, Nat.mod_eq_of_lt (ZMod.val_lt _)]
    · rfl

end LinearQuerySynthesis.RandomSubcubic.ElemJ1
