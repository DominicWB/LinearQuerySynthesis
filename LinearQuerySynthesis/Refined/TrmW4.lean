/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.TrmW3

/-!
# The uniform-row unitary of the terminal by coefficient gadgets

The explicit uniform-row unitary `uRowGateE d L` is the product of the Givens rotations
`R_k = twoLevel (labelK k) (labelK (k + 1)) (R_y θ_k)` on consecutive labels of the index
register. Each rotation acts on the index register with a clean target qubit: the exchange `τ_k`
of `(k + 1, 0)` and `(k, 1)` moves the pair into the target, a round of the coefficient gadget
rotates the target of the block `k` (coefficients `(round (2^r cos), round (2^r sin))`) and leaves
the other blocks alone (coefficients `(2^r, 0)`), selected by a let-program, and `τ_k` again. On the
clean workspace and target each rotation is within `8·2^{-r}` of `R_k`.

* `eqTE`, **`eqTE_spec`**: the indicator `[x = c]` by two arithmetic shifts.
* `gvN`, `gvTProg`, **`gvTProg_spec`**: the exchange on the word of the index number and the
  target bit, a let-program with selections of `89 W` gates.
* `gvSProg`, **`gvSProg_bits`**: the canonical bits of the selected coefficients, `45 W` gates.
* `GvA`, `GvP`, `GvW`, `gvXE`, `gvE`: the index with the gadget's space, in binary.
* `gvSw`, `gvTC`, `gvGC`, `gvC`; **`xgiv_small_impl`**: one rotation within `8·2^{-r}`.
* `gvPC`, **`xgivP_impl`**: the product of the first `n` rotations within `n·8·2^{-r}`.
* **`xtrm_urow_impl`**: the adjoint uniform row of the terminal on the terminal wires, within
  `(d - 1)·8·2^{-r}`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin

/-! ### The indicator of a constant -/

section EqT

/-- **The indicator `[x = c]`** of the variable `i`: `⌊(x - c)/2^W⌋ - ⌊(x - c - 1)/2^W⌋`. -/
def eqTE (i : ℕ) (c : ℤ) (W : ℕ) : WExp :=
  .sub (.sar (.sub (.var i) (.cst c)) W) (.sar (.sub (.sub (.var i) (.cst c)) (.cst 1)) W)

theorem eqTE_size (i : ℕ) (c : ℤ) (W : ℕ) : (eqTE i c W).size = 9 := rfl

theorem eqTE_varsLt {i t : ℕ} (h : i < t) (c : ℤ) (W : ℕ) : (eqTE i c W).VarsLt t :=
  ⟨⟨h, trivial⟩, ⟨⟨h, trivial⟩, trivial⟩⟩

/-- **The indicator is in range and is `[x = c]`**, for `0 ≤ x, c < 2^W`. -/
theorem eqTE_spec {W Wd : ℕ} (hW : W + 2 ≤ Wd) {v : ℕ → ℤ} {i : ℕ} {c : ℤ} (h0 : 0 ≤ v i)
    (h1 : v i < 2 ^ W) (hc0 : 0 ≤ c) (hc1 : c < 2 ^ W) :
    (eqTE i c W).AllIn Wd v ∧ (eqTE i c W).eval v = if v i = c then 1 else 0 := by
  have hp : (0 : ℤ) < 2 ^ W := by positivity
  have hWd : (2 : ℤ) ^ W * 2 ≤ 2 ^ (Wd - 1) := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have d1 : (v i - c) / 2 ^ W = if v i < c then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have d2 : (v i - c - 1) / 2 ^ W = if v i ≤ c then -1 else 0 := by
    split_ifs with h
    · exact ediv_pow_neg_one (by omega) (by omega)
    · exact Int.ediv_eq_zero_of_lt (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · simp only [eqTE, WExp.AllIn, WExp.eval, InRange, d1, d2]
    and_intros
    all_goals omega
  · simp only [eqTE, WExp.eval, d1, d2]
    split_ifs <;> omega

end EqT

/-! ### The exchange program -/

section TProg

/-- **The exchange on numbers**: `(k + 1, 0) ↔ (k, 1)`, every other pair fixed. -/
def gvN (k x tv : ℕ) : ℕ × ℕ :=
  if x = k + 1 ∧ tv = 0 then (k, 1) else if x = k ∧ tv = 1 then (k + 1, 0) else (x, tv)

variable (K₁ k : ℕ)

/-- **The exchange program** on the word `V = x + 2^K₁ t` of the index number and the target bit
(variable `0`): `1` is `t`, `2` its shift back, `3` is `x`, `4` is `[x = k + 1]`, `5` is
`[x = k]`, `6` is zero, `7` is `[x = k + 1] (1 - t)`, `8` is `[x = k] t`, `9` and `10` the new index
and target. It uses `89 W` gates on `W`-bit words. -/
def gvTProg : List LX.LE :=
  [.e (.sar (.var 0) K₁), .shl 1 K₁, .e (.sub (.var 0) (.var 2)),
    .e (eqTE 3 ((k + 1 : ℕ) : ℤ) K₁), .e (eqTE 3 (k : ℤ) K₁), .e (.cst 0),
    .sel 1 6 4, .sel 1 5 6,
    .e (.add (.sub (.var 3) (.var 7)) (.var 8)), .e (.sub (.add (.var 1) (.var 7)) (.var 8))]

/-- The outputs: the bits of the new index, then the new target. -/
def gvTO (i : Fin (1 * (K₁ + 1))) : ℕ × ℕ := if (i : ℕ) < K₁ then (9, (i : ℕ)) else (10, 0)

theorem gvTProg_length : (gvTProg K₁ k).length = 10 := rfl

theorem gvTProg_ok : LX.LLetsOK (gvTProg K₁ k) 1 := by
  refine LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons
    (eqTE_varsLt (by omega) _ _) (LX.lletsOK_cons (eqTE_varsLt (by omega) _ _)
    (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_
    (LX.lletsOK_cons ?_ (LX.lletsOK_nil _))))))))))
  all_goals simp only [LX.LE.VarsLt, WExp.VarsLt]
  all_goals omega

theorem lletsCost_gvTProg (W : ℕ) : LX.lletsCost W (gvTProg K₁ k) = 89 * W := by
  simp only [LX.lletsCost, gvTProg, eqTE, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, LX.LE.cost, LX.wcostE]
  ring

variable {K₁ k}

/-- **The exchange program is in range and computes the exchange.** -/
theorem gvTProg_spec {Wd : ℕ} (hWd : K₁ + 4 ≤ Wd) (hk : k + 1 < 2 ^ K₁) {v : ℕ → ℤ} {x tv : ℕ}
    (hx : x < 2 ^ K₁) (ht : tv ≤ 1) (hv : v 0 = ((x + 2 ^ K₁ * tv : ℕ) : ℤ)) :
    LX.LLetsIn Wd (gvTProg K₁ k) v 1 ∧
      LX.lletsEval (gvTProg K₁ k) v 1 9 = ((gvN k x tv).1 : ℤ) ∧
      LX.lletsEval (gvTProg K₁ k) v 1 10 = ((gvN k x tv).2 : ℤ) := by
  obtain ⟨F, hF⟩ : ∃ F, LX.lletsEval (gvTProg K₁ k) v 1 = F := ⟨_, rfl⟩
  have hok := gvTProg_ok K₁ k
  have hfix : ∀ j (hj : j < 10), F (1 + j) =
      ((gvTProg K₁ k)[j]'(by rw [gvTProg_length]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact LX.lletsEval_fix _ _ _ hok j _
  have f0 : F 0 = v 0 := by rw [← hF]; exact LX.lletsEval_lt _ _ _ (by norm_num)
  have hp : (0 : ℤ) < 2 ^ K₁ := by positivity
  have hxz : (x : ℤ) < 2 ^ K₁ := by exact_mod_cast hx
  have hkz : ((k + 1 : ℕ) : ℤ) < 2 ^ K₁ := by exact_mod_cast hk
  have e2K : (2 : ℤ) ^ K₁ = ((2 ^ K₁ : ℕ) : ℤ) := by push_cast; rfl
  have hWd' : (2 : ℤ) ^ K₁ * 8 ≤ 2 ^ (Wd - 1) := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have htv : tv = 0 ∨ tv = 1 := by omega
  have f1 : F 1 = (tv : ℤ) := by
    rw [hfix 0 (by omega)]
    show F 0 / 2 ^ K₁ = _
    rw [f0, hv, e2K, LX.lsplit_div hx]
  have f2 : F 2 = (2 : ℤ) ^ K₁ * tv := by
    rw [hfix 1 (by omega)]
    show F 1 * 2 ^ K₁ = _
    rw [f1]; ring
  have f3 : F 3 = (x : ℤ) := by
    rw [hfix 2 (by omega)]
    show F 0 - F 2 = _
    rw [f0, f2, hv]; push_cast; ring
  obtain ⟨a1, v1⟩ := eqTE_spec (W := K₁) (Wd := Wd) (by omega) (v := F) (i := 3)
    (c := ((k + 1 : ℕ) : ℤ)) (by rw [f3]; positivity) (by rw [f3]; exact hxz) (by positivity) hkz
  obtain ⟨a2, v2⟩ := eqTE_spec (W := K₁) (Wd := Wd) (by omega) (v := F) (i := 3)
    (c := (k : ℤ)) (by rw [f3]; positivity) (by rw [f3]; exact hxz) (by positivity)
    (by push_cast at hkz; omega)
  have f4 : F 4 = if x = k + 1 then 1 else 0 := by
    rw [hfix 3 (by omega)]
    show (eqTE 3 ((k + 1 : ℕ) : ℤ) K₁).eval F = _
    rw [v1, f3]
    by_cases h : x = k + 1
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (by exact_mod_cast e))]
  have f5 : F 5 = if x = k then 1 else 0 := by
    rw [hfix 4 (by omega)]
    show (eqTE 3 (k : ℤ) K₁).eval F = _
    rw [v2, f3]
    by_cases h : x = k
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (by exact_mod_cast e))]
  have f6 : F 6 = 0 := hfix 5 (by omega)
  have f7 : F 7 = if F 1 % 2 = 1 then F 6 else F 4 := hfix 6 (by omega)
  have f8 : F 8 = if F 1 % 2 = 1 then F 5 else F 6 := hfix 7 (by omega)
  have f9 : F 9 = F 3 - F 7 + F 8 := hfix 8 (by omega)
  have f10 : F 10 = F 1 + F 7 - F 8 := hfix 9 (by omega)
  rw [f1, f6, f4] at f7
  rw [f1, f6, f5] at f8
  refine ⟨?_, ?_, ?_⟩
  · refine LX.LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
    rw [hF]
    have hj10 : j < 10 := by simpa [gvTProg] using hj
    interval_cases j
    · simp only [gvTProg, List.getElem_cons_zero, LX.LE.AllIn, WExp.AllIn, WExp.eval, InRange]
      rw [show F 0 / 2 ^ K₁ = F 1 from (hfix 0 (by omega)).symm, f1, f0, hv]
      push_cast
      rcases htv with rfl | rfl <;> norm_num <;> omega
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, InRange]
      rw [show F 1 * 2 ^ K₁ = F 2 from (hfix 1 (by omega)).symm, f2]
      rcases htv with rfl | rfl <;> norm_num
      omega
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, WExp.AllIn,
        WExp.eval, InRange]
      rw [show F 0 - F 2 = F 3 from (hfix 2 (by omega)).symm, f0, f2, f3, hv]
      push_cast
      rcases htv with rfl | rfl <;> norm_num <;> omega
    · exact a1
    · exact a2
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, WExp.AllIn,
        InRange]
      norm_num
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, InRange]
      rw [show (if F 1 % 2 = 1 then F 6 else F 4) = F 7 from (hfix 6 (by omega)).symm, f7]
      rcases htv with rfl | rfl <;> split_ifs <;> norm_num <;> omega
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, InRange]
      rw [show (if F 1 % 2 = 1 then F 5 else F 6) = F 8 from (hfix 7 (by omega)).symm, f8]
      rcases htv with rfl | rfl <;> split_ifs <;> norm_num <;> omega
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, WExp.AllIn,
        WExp.eval, InRange]
      rw [f3, f7, f8]
      rcases htv with rfl | rfl <;> split_ifs <;> norm_num <;> omega
    · simp only [gvTProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn, WExp.AllIn,
        WExp.eval, InRange]
      rw [f1, f7, f8]
      rcases htv with rfl | rfl <;> split_ifs <;> norm_num <;> omega
  · rw [hF, f9, f3, f7, f8]
    rcases htv with rfl | rfl <;> by_cases h1 : x = k + 1 <;> by_cases h2 : x = k <;>
      simp only [gvN, h1, h2] <;> push_cast <;> simp
  · rw [hF, f10, f7, f8]
    rcases htv with rfl | rfl <;> by_cases h1 : x = k + 1 <;> by_cases h2 : x = k <;>
      simp only [gvN, h1, h2] <;> push_cast <;> simp <;> omega

end TProg

/-! ### The selection program -/

section SProg

variable (K₁ k r : ℕ) (A B : ℤ)

/-- **The selection program** on the word of the index number `x` (variable `0`): `1` is
`[x = k]`, `2`–`7` the constants `|A|`, `2^r`, `|B|`, `0`, `[A < 0]`, `[B < 0]`, then the
selected magnitudes (`|A|` or `2^r`, `|B|` or `0`) and signs. It uses `45 W` gates. -/
def gvSProg : List LX.LE :=
  [.e (eqTE 0 (k : ℤ) K₁), .e (.cst A.natAbs), .e (.cst (2 ^ r)), .e (.cst B.natAbs),
    .e (.cst 0), .e (.cst (if A < 0 then 1 else 0)), .e (.cst (if B < 0 then 1 else 0)),
    .sel 1 2 3, .sel 1 4 5, .sel 1 6 5, .sel 1 7 5]

/-- The outputs: the bits of the selected magnitudes, then the selected signs. -/
def gvSO (j : Fin (2 * r + 4)) : ℕ × ℕ :=
  if (j : ℕ) < r + 1 then (8, (j : ℕ))
  else if (j : ℕ) < 2 * r + 2 then (9, (j : ℕ) - (r + 1))
  else if (j : ℕ) = 2 * r + 2 then (10, 0) else (11, 0)

theorem gvSProg_length : (gvSProg K₁ k r A B).length = 11 := rfl

theorem gvSProg_ok : LX.LLetsOK (gvSProg K₁ k r A B) 1 := by
  refine LX.lletsOK_cons (eqTE_varsLt (by omega) _ _) (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_
    (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_
    (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_ (LX.lletsOK_cons ?_
    (LX.lletsOK_nil _)))))))))))
  all_goals simp only [LX.LE.VarsLt, WExp.VarsLt]
  all_goals omega

theorem lletsCost_gvSProg (W : ℕ) : LX.lletsCost W (gvSProg K₁ k r A B) = 45 * W := by
  simp only [LX.lletsCost, gvSProg, eqTE, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, LX.LE.cost, LX.wcostE]
  ring

variable {K₁ k r A B}

/-- **The selection program writes the canonical bits** of `(A, B)` at the index `k` and of
`(2^r, 0)` elsewhere. -/
theorem gvSProg_bits (hk : k < 2 ^ K₁) (hA : A.natAbs ≤ 2 ^ r) (hB : B.natAbs ≤ 2 ^ r) {x : ℕ}
    (hx : x < 2 ^ K₁) (b : Fin (1 * K₁) → ZMod 2) (hxb : LX.wordsZ b 0 = (x : ℤ)) :
    LX.LProgBits (K₁ + r + 4) (gvSProg K₁ k r A B) (gvSO r) b
      (PrepG.coefBits r (if x = k then A else 2 ^ r) (if x = k then B else 0)) := by
  unfold LX.LProgBits
  obtain ⟨F, hF⟩ : ∃ F, LX.lletsEval (gvSProg K₁ k r A B) (LX.wordsZ b) 1 = F := ⟨_, rfl⟩
  have hok := gvSProg_ok K₁ k r A B
  have hfix : ∀ j (hj : j < 11), F (1 + j) =
      ((gvSProg K₁ k r A B)[j]'(by rw [gvSProg_length]; exact hj)).eval F :=
    fun j hj => by rw [← hF]; exact LX.lletsEval_fix _ _ _ hok j _
  have f0 : F 0 = (x : ℤ) := by rw [← hF, LX.lletsEval_lt _ _ _ (by norm_num), hxb]
  have hp : (0 : ℤ) < 2 ^ K₁ := by positivity
  have hpr : (0 : ℤ) < 2 ^ r := by positivity
  have hxz : (x : ℤ) < 2 ^ K₁ := by exact_mod_cast hx
  have hkz : (k : ℤ) < 2 ^ K₁ := by exact_mod_cast hk
  have hAz : (A.natAbs : ℤ) ≤ 2 ^ r := by exact_mod_cast hA
  have hBz : (B.natAbs : ℤ) ≤ 2 ^ r := by exact_mod_cast hB
  have hW3 : K₁ + r + 4 - 1 = K₁ + r + 3 := by omega
  have hWd : (2 : ℤ) ^ K₁ * 8 ≤ 2 ^ (K₁ + r + 3) ∧ (2 : ℤ) ^ r * 8 ≤ 2 ^ (K₁ + r + 3) := by
    constructor
    · rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    · rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨a1, v1⟩ := eqTE_spec (W := K₁) (Wd := K₁ + r + 4) (by omega) (v := F) (i := 0)
    (c := (k : ℤ)) (by rw [f0]; positivity) (by rw [f0]; exact hxz) (by positivity) hkz
  have f1 : F 1 = if x = k then 1 else 0 := by
    rw [hfix 0 (by omega)]
    show (eqTE 0 (k : ℤ) K₁).eval F = _
    rw [v1, f0]
    by_cases h : x = k
    · rw [ite_eq_left h, ite_eq_left (by rw [h])]
    · rw [ite_eq_right h, ite_eq_right (fun e => h (by exact_mod_cast e))]
  have f2 : F 2 = (A.natAbs : ℤ) := hfix 1 (by omega)
  have f3 : F 3 = 2 ^ r := hfix 2 (by omega)
  have f4 : F 4 = (B.natAbs : ℤ) := hfix 3 (by omega)
  have f5 : F 5 = 0 := hfix 4 (by omega)
  have f6 : F 6 = if A < 0 then 1 else 0 := hfix 5 (by omega)
  have f7 : F 7 = if B < 0 then 1 else 0 := hfix 6 (by omega)
  have hodd : (F 1 % 2 = 1) ↔ x = k := by
    rw [f1]; split_ifs with h <;> simp [h]
  have f8 : F 8 = if x = k then (A.natAbs : ℤ) else 2 ^ r := by
    rw [show F 8 = if F 1 % 2 = 1 then F 2 else F 3 from hfix 7 (by omega), f2, f3]
    by_cases h : x = k
    · rw [ite_eq_left (hodd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h')), ite_eq_right h]
  have f9 : F 9 = if x = k then (B.natAbs : ℤ) else 0 := by
    rw [show F 9 = if F 1 % 2 = 1 then F 4 else F 5 from hfix 8 (by omega), f4, f5]
    by_cases h : x = k
    · rw [ite_eq_left (hodd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h')), ite_eq_right h]
  have f10 : F 10 = if x = k ∧ A < 0 then 1 else 0 := by
    rw [show F 10 = if F 1 % 2 = 1 then F 6 else F 5 from hfix 9 (by omega), f6, f5]
    by_cases h : x = k
    · rw [ite_eq_left (hodd.2 h)]; simp [h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h'))]; simp [h]
  have f11 : F 11 = if x = k ∧ B < 0 then 1 else 0 := by
    rw [show F 11 = if F 1 % 2 = 1 then F 7 else F 5 from hfix 10 (by omega), f7, f5]
    by_cases h : x = k
    · rw [ite_eq_left (hodd.2 h)]; simp [h]
    · rw [ite_eq_right (fun h' => h (hodd.1 h'))]; simp [h]
  rw [hF]
  refine ⟨?_, fun j => ?_⟩
  · refine LX.LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
    rw [hF]
    have hj11 : j < 11 := by simpa [gvSProg] using hj
    interval_cases j
    · exact a1
    all_goals simp only [gvSProg, List.getElem_cons_succ, List.getElem_cons_zero, LX.LE.AllIn,
      WExp.AllIn, InRange, hW3]
    · constructor <;> omega
    · constructor <;> omega
    · constructor <;> omega
    · norm_num
    · split_ifs <;> norm_num
      omega
    · split_ifs <;> norm_num
      omega
    · rw [show (if F 1 % 2 = 1 then F 2 else F 3) = F 8 from (hfix 7 (by omega)).symm, f8]
      split_ifs <;> constructor <;> omega
    · rw [show (if F 1 % 2 = 1 then F 4 else F 5) = F 9 from (hfix 8 (by omega)).symm, f9]
      split_ifs <;> constructor <;> omega
    · rw [show (if F 1 % 2 = 1 then F 6 else F 5) = F 10 from (hfix 9 (by omega)).symm, f10]
      split_ifs <;> norm_num
      omega
    · rw [show (if F 1 % 2 = 1 then F 7 else F 5) = F 11 from (hfix 10 (by omega)).symm, f11]
      split_ifs <;> norm_num
      omega
  · have hj := j.2
    simp only [gvSO]
    by_cases h1 : (j : ℕ) < r + 1
    · rw [ite_eq_left h1]
      dsimp only
      refine ⟨by rw [gvSProg_length]; omega, by omega, by rw [f8]; split_ifs <;> positivity, ?_⟩
      simp only [PrepG.coefBits, ite_eq_left h1]
      rw [f8, zbit_val]
      split_ifs with hxk
      · rw [Int.toNat_natCast]
      · rw [show ((2 : ℤ) ^ r) = ((2 ^ r : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
        congr 2
    · rw [ite_eq_right h1]
      by_cases h2 : (j : ℕ) < 2 * r + 2
      · rw [ite_eq_left h2]
        dsimp only
        refine ⟨by rw [gvSProg_length]; omega, by omega, by rw [f9]; split_ifs <;> positivity, ?_⟩
        simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_left h2]
        rw [f9, zbit_val]
        split_ifs with hxk
        · rw [Int.toNat_natCast]
        · simp
      · rw [ite_eq_right h2]
        by_cases h3 : (j : ℕ) = 2 * r + 2
        · rw [ite_eq_left h3]
          dsimp only
          refine ⟨by rw [gvSProg_length]; omega, by omega, by rw [f10]; split_ifs <;> norm_num,
            ?_⟩
          rw [f10]
          simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          by_cases hxk : x = k
          · simp only [hxk, true_and, ite_true]
            split_ifs <;> rfl
          · simp only [hxk, false_and, ite_false]
            have : ¬ (2 : ℤ) ^ r < 0 := not_lt.2 (by positivity)
            rw [ite_eq_right this]; rfl
        · rw [ite_eq_right h3]
          dsimp only
          refine ⟨by rw [gvSProg_length]; omega, by omega, by rw [f11]; split_ifs <;> norm_num,
            ?_⟩
          rw [f11]
          simp only [PrepG.coefBits, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
          by_cases hxk : x = k
          · simp only [hxk, true_and, ite_true]
            split_ifs <;> rfl
          · simp only [hxk, false_and, ite_false]
            rw [ite_eq_right (lt_irrefl 0)]; rfl

end SProg

/-! ### Labels and two-level gates as blocks -/

section Labels

variable {d L : ℕ} [NeZero d]

theorem enum_labelK {k : ℕ} (hk : k < d) :
    ((Enum.equiv (labelK d L k) : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k := by
  show ((finSumFinEquiv (Sum.inl (Fin.ofNat d k)) : Fin (d + L)) : ℕ) = k
  rw [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_ofNat, Nat.mod_eq_of_lt hk]

theorem enum_eq_iff {k : ℕ} (hk : k < d) (z : Fin d ⊕ Fin L) :
    ((Enum.equiv z : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k ↔ z = labelK d L k := by
  constructor
  · intro e
    apply Enum.equiv.injective
    apply Fin.ext
    rw [e, enum_labelK hk]
  · rintro rfl
    exact enum_labelK hk

/-- The pair of a two-level gate as (block, target): `j ↦ (i, 1)`, every other `z ↦ (z, 0)`. -/
def piP {Z : Type*} [DecidableEq Z] (i j : Z) (z : Z) : Z × ZMod 2 :=
  if z = j then (i, 1) else (z, 0)

theorem piP_injective {Z : Type*} [DecidableEq Z] (i j : Z) :
    Function.Injective (piP i j) := by
  intro z z' e
  unfold piP at e
  by_cases hz : z = j <;> by_cases hz' : z' = j
  · rw [hz, hz']
  · rw [ite_eq_left hz, ite_eq_right hz'] at e
    exact absurd (congrArg Prod.snd e) (by simp)
  · rw [ite_eq_right hz, ite_eq_left hz'] at e
    exact absurd (congrArg Prod.snd e) (by simp)
  · rw [ite_eq_right hz, ite_eq_right hz'] at e
    exact congrArg Prod.fst e

/-- **A two-level gate as blocks**: the gate `R` on the block of `i` (the pair `i`, `j`), the
identity on the blocks of the other labels. -/
theorem twoLevel_eq_blocks {Z : Type*} [DecidableEq Z] {i j : Z} (hij : i ≠ j)
    (R : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : Z) :
    twoLevel i j (R.submatrix bz bz) a b =
      if (piP i j a).1 = (piP i j b).1 then
        (if (piP i j a).1 = i then R else 1) (piP i j a).2 (piP i j b).2 else 0 := by
  have hbz1 : bz true = 1 := rfl
  have hbz0 : bz false = 0 := rfl
  simp only [twoLevel, Matrix.of_apply, piP, submatrix_apply]
  by_cases ha : a = j <;> by_cases hb : b = j
  · subst ha; subst hb
    simp [hbz1]
  · subst ha
    by_cases hb' : b = i
    · subst hb'
      simp [hij, hbz1, hbz0, Ne.symm hij]
    · simp [hb, hb', Ne.symm hb', Ne.symm hb]
  · subst hb
    by_cases ha' : a = i
    · subst ha'
      simp [hij, hbz1, hbz0, Ne.symm hij]
    · simp [ha, ha']
  · by_cases ha' : a = i <;> by_cases hb' : b = i
    · subst ha'; subst hb'
      simp [ha, hbz0]
    · subst ha'
      simp [ha, hb, hb', Ne.symm hb']
    · subst hb'
      simp [ha, hb, ha']
    · simp only [ha, hb, ha', hb', ite_false, or_false, and_false]
      by_cases hab : a = b
      · subst hab; simp [ha, ha']
      · simp [hab]

/-- The `y`-rotation as the gadget's rotation in the target's coordinates. -/
theorem ryM_eq_rotD (θ : ℝ) :
    ryM θ = (Gadget.rotD (Real.cos (θ / 2)) (Real.sin (θ / 2)) (PK.mat .y)).submatrix bz bz := by
  rw [← IvC.rotD_pyB, pyB_eq, rotD_submatrix]

theorem rotD_one_zero {T : Type*} [Fintype T] [DecidableEq T] (P : Matrix T T ℂ) :
    Gadget.rotD 1 0 P = 1 := by
  simp [Gadget.rotD]

end Labels

/-! ### The index with the gadget's space -/

section GvReg

variable (K₁ r : ℕ)

/-- The work wires of the two let-programs. -/
abbrev gGv : ℕ := 2 + 89 * (K₁ + r + 4)

/-- **The pool of a Givens rotation**: the exchange's copy, padding and work wires (one word of
`K₁ + 1` data bits on `K₁ + 4` bits); the coefficient wires, the selection's padding and work wires
(one word of `K₁` data bits on `K₁ + r + 4` bits). -/
abbrev GvA := (Fin (1 * (K₁ + 1)) ⊕ ((Fin 1 × Fin (K₁ + 4 - (K₁ + 1))) ⊕ Fin (gGv K₁ r))) ⊕
  (Fin (2 * r + 4) ⊕ ((Fin 1 × Fin (K₁ + r + 4 - K₁)) ⊕ Fin (gGv K₁ r)))

/-- The pool with the gadget's workspace and target. -/
abbrev GvP := (Fin (nW r) ⊕ Fin 1) ⊕ GvA K₁ r

/-- The wires of the Givens register: the index, the gadget's workspace and target, the pool. -/
abbrev GvW := (Fin K₁ ⊕ (Fin (nW r) ⊕ Fin 1)) ⊕ GvA K₁ r

variable {d L : ℕ} [NeZero d]

/-- The index in binary. -/
def gvIdxE (hI : d + L ≤ 2 ^ K₁) : Enc (Fin d ⊕ Fin L) (Fin K₁) :=
  (NumEnc.leaf (Fin d ⊕ Fin L) K₁ hI (by have := NeZero.pos d; show 0 < d + L; omega)).E

/-- **The index with the gadget's space, in binary.** -/
def gvXE (hI : d + L ≤ 2 ^ K₁) : Enc ((Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) (GvW K₁ r) :=
  encPool (encPr (gvIdxE K₁ hI) (spE r)) (GvA K₁ r)

/-- **The index alone**, the gadget's space clean. -/
def gvE (hI : d + L ≤ 2 ^ K₁) : Enc (Fin d ⊕ Fin L) (GvW K₁ r) where
  enc z := (gvXE K₁ r hI).enc (z, (Gadget.u0 r, 0, 0))
  dec x := ((gvXE K₁ r hI).dec x).1
  dec_enc z := by simp only [Enc.dec_enc]

variable {K₁ r}

/-- The target wire. -/
def gvTgt : GvW K₁ r := .inl (.inr (.inr 0))

/-- The gadget's workspace wires. -/
def gvGw : Fin (nW r) ↪ GvW K₁ r := ⟨fun j => .inl (.inr (.inl j)), fun a b h => by simpa using h⟩

def gvTinF (i : Fin (1 * (K₁ + 1))) : GvW K₁ r :=
  if h : (i : ℕ) < K₁ then .inl (.inl ⟨i, h⟩) else .inl (.inr (.inr 0))

/-- The wires of the exchange: the index, then the target, as one word. -/
def gvTin : Fin (1 * (K₁ + 1)) ↪ GvW K₁ r :=
  ⟨gvTinF, by
    intro i i' e
    unfold gvTinF at e
    have := i.2; have := i'.2
    split_ifs at e with h1 h2 h2
    · simp only [Sum.inl.injEq, Fin.mk.injEq] at e; exact Fin.ext e
    · simp at e
    · simp at e
    · exact Fin.ext (by omega)⟩

theorem gvTin_lo (i : Fin (1 * (K₁ + 1))) (hi : (i : ℕ) < K₁) :
    gvTin (r := r) i = .inl (.inl ⟨i, hi⟩) := by
  show gvTinF i = _
  rw [gvTinF, dite_eq_left hi]

theorem gvTin_hi : gvTin (K₁ := K₁) (r := r) ⟨K₁, by omega⟩ = gvTgt := by
  show gvTinF _ = _
  rw [gvTinF, dite_eq_right (by simp)]
  rfl

def gvTout : Fin (1 * (K₁ + 1)) ↪ GvW K₁ r :=
  ⟨fun i => .inr (.inl (.inl i)), fun a b h => by simpa using h⟩

theorem gvTout_apply (i : Fin (1 * (K₁ + 1))) : gvTout (r := r) i = .inr (.inl (.inl i)) := rfl

theorem gvTin_inl (i : Fin (1 * (K₁ + 1))) : ∃ w, gvTin (r := r) i = .inl w := by
  by_cases hi : (i : ℕ) < K₁
  · exact ⟨_, gvTin_lo i hi⟩
  · refine ⟨.inr (.inr 0), ?_⟩
    have hie : i = ⟨K₁, by omega⟩ := Fin.ext (show (i : ℕ) = K₁ by have := i.2; omega)
    rw [hie, gvTin_hi]; rfl

def gvTpad (p : Fin 1 × Fin (K₁ + 4 - (K₁ + 1))) : GvW K₁ r := .inr (.inl (.inr (.inl p)))

def gvTwork (g : Fin (gGv K₁ r)) : GvW K₁ r := .inr (.inl (.inr (.inr g)))

/-- The input wires of the selection: the index, as one word. -/
def gvSin : Fin (1 * K₁) ↪ GvW K₁ r :=
  ⟨fun j => .inl (.inl ⟨j, by have := j.2; omega⟩), fun a b h => by
    simp only [Sum.inl.injEq, Fin.mk.injEq] at h; exact Fin.ext h⟩

/-- The coefficient wires. -/
def gvSout : Fin (2 * r + 4) ↪ GvW K₁ r := ⟨fun j => .inr (.inr (.inl j)), fun a b h => by simpa using h⟩

theorem gvSin_apply (j : Fin (1 * K₁)) :
    gvSin (r := r) j = .inl (.inl ⟨j, by have := j.2; omega⟩) := rfl

theorem gvSout_apply (j : Fin (2 * r + 4)) : gvSout (K₁ := K₁) j = .inr (.inr (.inl j)) := rfl

def gvSpad (p : Fin 1 × Fin (K₁ + r + 4 - K₁)) : GvW K₁ r := .inr (.inr (.inr (.inl p)))

def gvSwork (g : Fin (gGv K₁ r)) : GvW K₁ r := .inr (.inr (.inr (.inr g)))

theorem gv_hout (j : Fin (2 * r + 4)) (k : Fin (nW r)) : gvSout (K₁ := K₁) j ≠ gvGw k := by
  show (.inr (.inr (.inl j)) : GvW K₁ r) ≠ .inl (.inr (.inl k))
  simp

theorem gv_ht (k : Fin (nW r)) : gvTgt (K₁ := K₁) ≠ gvGw k := by
  show (.inl (.inr (.inr 0)) : GvW K₁ r) ≠ .inl (.inr (.inl k))
  simp

theorem gv_hot (j : Fin (2 * r + 4)) : gvSout (K₁ := K₁) j ≠ gvTgt := by
  show (.inr (.inr (.inl j)) : GvW K₁ r) ≠ .inl (.inr (.inr 0))
  simp

end GvReg

/-! ### The exchange -/

section Exch

variable (d L r : ℕ) [NeZero d] (k : ℕ)

/-- **The exchange of `(k + 1, 0)` and `(k, 1)`** on the index and the target. -/
def gvSwF (y : (Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) : (Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2) :=
  if y.1 = labelK d L (k + 1) ∧ y.2.2.2 = 0 then (labelK d L k, (y.2.1, y.2.2.1, 1))
  else if y.1 = labelK d L k ∧ y.2.2.2 = 1 then (labelK d L (k + 1), (y.2.1, y.2.2.1, 0))
  else y

variable {d L r k}

theorem gvSwF_hi (u : Gadget.Unif r) (f : Fin 2) :
    gvSwF d L r k (labelK d L (k + 1), (u, f, 0)) = (labelK d L k, (u, f, 1)) := by
  simp [gvSwF]

theorem gvSwF_lo (hne : labelK d L k ≠ labelK d L (k + 1)) (u : Gadget.Unif r) (f : Fin 2) :
    gvSwF d L r k (labelK d L k, (u, f, 1)) = (labelK d L (k + 1), (u, f, 0)) := by
  simp [gvSwF, hne]

theorem gvSwF_other {z : Fin d ⊕ Fin L} {t : ZMod 2} (h1 : ¬ (z = labelK d L (k + 1) ∧ t = 0))
    (h2 : ¬ (z = labelK d L k ∧ t = 1)) (u : Gadget.Unif r) (f : Fin 2) :
    gvSwF d L r k (z, (u, f, t)) = (z, (u, f, t)) := by
  dsimp only [gvSwF]
  rw [ite_eq_right h1, ite_eq_right h2]

theorem gvSwF_invol (hk : k + 1 < d) (y : (Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) :
    gvSwF d L r k (gvSwF d L r k y) = y := by
  have hne : labelK d L k ≠ labelK d L (k + 1) := labelK_ne d L (by omega) hk (by omega)
  obtain ⟨z, u, f, t⟩ := y
  by_cases h1 : z = labelK d L (k + 1) ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h1
    rw [gvSwF_hi, gvSwF_lo hne]
  · by_cases h2 : z = labelK d L k ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := h2
      rw [gvSwF_lo hne, gvSwF_hi]
    · rw [gvSwF_other h1 h2, gvSwF_other h1 h2]

variable (d L r) in
/-- The exchange as a permutation. -/
def gvSw (hk : k + 1 < d) : Equiv.Perm ((Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) where
  toFun := gvSwF d L r k
  invFun := gvSwF d L r k
  left_inv := gvSwF_invol hk
  right_inv := gvSwF_invol hk

/-- **The exchange on numbers.** -/
theorem gvSw_num (hk : k + 1 < d) (z : Fin d ⊕ Fin L) (u : Gadget.Unif r) (f : Fin 2)
    (t : ZMod 2) :
    (((Enum.equiv (gvSwF d L r k (z, (u, f, t))).1 : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ),
      ((gvSwF d L r k (z, (u, f, t))).2.2.2).val) =
      gvN k (Enum.equiv z : Fin (Enum.card (Fin d ⊕ Fin L))) t.val := by
  have hne : labelK d L k ≠ labelK d L (k + 1) := labelK_ne d L (by omega) hk (by omega)
  have hk1 := enum_labelK (L := L) hk
  have hk0 := enum_labelK (L := L) (show k < d by omega)
  have h1e := enum_eq_iff (L := L) hk z
  have h0e := enum_eq_iff (L := L) (show k < d by omega) z
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases zmod_two_cases t with rfl | rfl
  · by_cases hz : z = labelK d L (k + 1)
    · subst hz
      rw [gvSwF_hi, hk0, hk1, hv0, hv1]
      simp [gvN]
    · rw [gvSwF_other (fun h => hz h.1) (fun h => absurd h.2 (by decide)), hv0]
      have hx1 : ¬ ((Enum.equiv z : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k + 1 :=
        fun e => hz (h1e.1 e)
      simp [gvN, hx1]
  · by_cases hz : z = labelK d L k
    · subst hz
      rw [gvSwF_lo hne, hk0, hk1, hv0, hv1]
      simp [gvN]
    · rw [gvSwF_other (fun h => absurd h.2 (by decide)) (fun h => hz h.1), hv1]
      have hx0 : ¬ ((Enum.equiv z : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k :=
        fun e => hz (h0e.1 e)
      simp [gvN, hx0]

variable {K₁ : ℕ}

theorem gvX_idx (hI : d + L ≤ 2 ^ K₁) (y : (Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) (j : Fin K₁) :
    (gvXE K₁ r hI).enc y (.inl (.inl j)) =
      natBits K₁ (Enum.equiv y.1 : Fin (Enum.card (Fin d ⊕ Fin L))) j := rfl

theorem gvX_tgt (hI : d + L ≤ 2 ^ K₁) (y : (Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) :
    (gvXE K₁ r hI).enc y gvTgt = y.2.2.2 := rfl

/-- **The word of the index and the target.** -/
theorem gvT_word (s : GvW K₁ r → ZMod 2) {x : ℕ} (hx : x < 2 ^ K₁)
    (hs : ∀ j : Fin K₁, s (.inl (.inl j)) = natBits K₁ x j) :
    LX.wordsZ (fun i => s (gvTin i)) 0 = ((x + 2 ^ K₁ * (s gvTgt).val : ℕ) : ℤ) := by
  rw [LX.wordsZ, dite_eq_left (by norm_num)]
  congr 1
  rw [LX.lbitsNat_add (a := K₁) (b := 1)]
  have e1 : (bitsNat fun j : Fin K₁ => s (gvTin ⟨j, by have := j.2; omega⟩)) = x := by
    rw [show (fun j : Fin K₁ => s (gvTin ⟨j, by have := j.2; omega⟩)) = natBits K₁ x from
      funext fun j => by rw [gvTin_lo _ j.2]; exact hs j, bitsNat_natBits hx]
  have e2 : (bitsNat fun j : Fin 1 => s (gvTin ⟨K₁ + j, by have := j.2; omega⟩)) =
      (s gvTgt).val := by
    rw [bitsNat_eq_sum, Fin.sum_univ_one]
    have : s (gvTin ⟨K₁ + ((0 : Fin 1) : ℕ), by omega⟩) = s gvTgt := by
      rw [← gvTin_hi (K₁ := K₁) (r := r)]; rfl
    rw [this]; simp
  show bitsNat (fun j : Fin K₁ => s (gvTin ⟨j, _⟩)) +
      2 ^ K₁ * bitsNat (fun j : Fin 1 => s (gvTin ⟨K₁ + j, _⟩)) = _
  rw [e1, e2]

/-- **The exchange program computes the exchange** on the wires of the index and the target. -/
theorem gvT_bits (hI : d + L ≤ 2 ^ K₁) (hk : k + 1 < d)
    (y : (Fin d ⊕ Fin L) × Gadget.Sp r (ZMod 2)) :
    LX.LProgBits (K₁ + 4) (gvTProg K₁ k) (gvTO K₁) (fun i => (gvXE K₁ r hI).enc y (gvTin i))
      (fun i => (gvXE K₁ r hI).enc (gvSwF d L r k y) (gvTin i)) := by
  obtain ⟨z, u, f, t⟩ := y
  have hxlt : ((Enum.equiv z : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) < 2 ^ K₁ :=
    lt_of_lt_of_le (Enum.equiv z).2 hI
  have hk2 : k + 1 < 2 ^ K₁ := lt_of_lt_of_le (by omega) hI
  have ht1 : t.val ≤ 1 := by have := ZMod.val_lt t; omega
  have hw := gvT_word ((gvXE K₁ r hI).enc (z, (u, f, t))) hxlt (fun j => gvX_idx hI _ j)
  rw [gvX_tgt] at hw
  obtain ⟨hLets, hv9, hv10⟩ := gvTProg_spec (k := k) (Wd := K₁ + 4) le_rfl hk2 hxlt ht1 hw
  have hnum := gvSw_num (r := r) hk z u f t
  refine ⟨hLets, fun q => ?_⟩
  have hq : (q : ℕ) < K₁ + 1 := by have := q.2; omega
  simp only [gvTO]
  by_cases hqK : (q : ℕ) < K₁
  · rw [ite_eq_left hqK]
    dsimp only
    refine ⟨by rw [gvTProg_length]; omega, by omega, by rw [hv9]; positivity, ?_⟩
    rw [hv9, Int.toNat_natCast, gvTin_lo q hqK, gvX_idx, natBits_apply]
    rw [← congrArg Prod.fst hnum]
    have hlt2 : ((Enum.equiv (gvSwF d L r k (z, (u, f, t))).1 :
        Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) < 2 ^ K₁ :=
      lt_of_lt_of_le (Enum.equiv _).2 hI
    rw [Nat.mod_eq_of_lt hlt2]
  · rw [ite_eq_right hqK]
    dsimp only
    have hqe : q = ⟨K₁, by omega⟩ := Fin.ext (show (q : ℕ) = K₁ by omega)
    refine ⟨by rw [gvTProg_length]; omega, by omega, by rw [hv10]; positivity, ?_⟩
    rw [hv10, Int.toNat_natCast, hqe, gvTin_hi, gvX_tgt, pow_zero, Nat.div_one]
    rw [← congrArg Prod.snd hnum]
    exact Nat.mod_eq_of_lt (ZMod.val_lt ((gvSwF d L r k (z, (u, f, t))).2.2.2 : ZMod 2))

/-- The exchange by the permutation circuit of the exchange program. -/
def gvTC (k : ℕ) : ECirc (GvW K₁ r) :=
  RCirc.lower (LX.lwordPermRC (K₁ + 4) (K₁ + 1) gvTin gvTout gvTpad gvTwork gvTgt (gvTProg K₁ k)
    (gvTProg K₁ k) (gvTO K₁) (gvTO K₁))

theorem gvT_cost (k : ℕ) : 2 + LX.lletsCost (K₁ + 4) (gvTProg K₁ k) ≤ gGv K₁ r := by
  rw [lletsCost_gvTProg]; unfold gGv; omega

/-- **The exchange, exactly.** -/
theorem gvT_impl (hI : d + L ≤ 2 ^ K₁) (hk : k + 1 < d) :
    Impl (gvXE K₁ r hI) (gvTC (K₁ := K₁) (r := r) k).eval (permMat (gvSw d L r hk)) 0 := by
  have hinj : Function.Injective (Sum.elim (gvTin (K₁ := K₁) (r := r)) (Sum.elim gvTout
      (Sum.elim gvTpad gvTwork))) := by
    refine Function.Injective.sumElim gvTin.injective
      (Function.Injective.sumElim gvTout.injective
        (Function.Injective.sumElim (fun p p' e => by simpa [gvTpad] using e)
          (fun g g' e => by simpa [gvTwork] using e) (fun p g => by simp [gvTpad, gvTwork]))
        (fun i x => ?_)) (fun i x => ?_)
    · rcases x with p | g <;> simp [gvTout_apply, gvTpad, gvTwork]
    · obtain ⟨w, hw⟩ := gvTin_inl (r := r) i
      rw [hw]
      rcases x with j | p | g <;> simp [gvTout_apply, gvTpad, gvTwork]
  have hG := gvT_cost (K₁ := K₁) (r := r) k
  unfold gvTC
  refine LX.Impl.of_lwordPerm (by omega) hinj (gvTProg_ok _ _) (gvTProg_ok _ _) hG hG
    (fun y p => rfl) (fun y g => rfl) (fun y j => rfl) (fun y w hw => ?_) (gvT_bits hI hk)
    (fun y => ?_)
  · obtain ⟨z, u, f, t⟩ := y
    rcases w with ((j | (j | j)) | p)
    · exact absurd (by rw [gvTin_lo ⟨j, by omega⟩ j.2]) (hw ⟨j, by omega⟩)
    · show (gvXE K₁ r hI).enc (gvSwF d L r k (z, (u, f, t))) (.inl (.inr (.inl j))) =
        (gvXE K₁ r hI).enc (z, (u, f, t)) (.inl (.inr (.inl j)))
      unfold gvSwF
      split_ifs <;> rfl
    · exact absurd (by rw [Fin.fin_one_eq_zero j, gvTin_hi]; rfl) (hw ⟨K₁, by omega⟩)
    · rfl
  · have := gvT_bits hI hk (gvSwF d L r k y)
    rwa [gvSwF_invol hk] at this

end Exch

/-! ### The selected gadget round -/

section Sel

variable {d L r K₁ : ℕ} [NeZero d] (k : ℕ)

/-- The selected coefficients: `(A, B)` at the index `k`, `(2^r, 0)` elsewhere. -/
def gvSelA (A : ℤ) (ρ : Fin d ⊕ Fin L) : ℤ :=
  if ((Enum.equiv ρ : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k then A else 2 ^ r
def gvSelB (B : ℤ) (ρ : Fin d ⊕ Fin L) : ℤ :=
  if ((Enum.equiv ρ : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k then B else 0

/-- **The selected gadget round**: write the selected coefficients, run the round, unwrite. -/
noncomputable def gvGC (A B : ℤ) : ECirc (GvW K₁ r) :=
  LX.lwordActC (K₁ + r + 4) K₁ gvSin gvSout gvSpad gvSwork gvTgt (gvSProg K₁ k r A B) (gvSO r)
    ((roundW (gcw gvGw gvSout gvTgt gv_hout gv_ht gv_hot) .y).map (gψ gvGw))

theorem gvG_cost (A B : ℤ) : 2 + LX.lletsCost (K₁ + r + 4) (gvSProg K₁ k r A B) ≤ gGv K₁ r := by
  rw [lletsCost_gvSProg]; unfold gGv; omega

/-- **The word of the index.** -/
theorem gvS_word (s : GvW K₁ r → ZMod 2) {x : ℕ} (hx : x < 2 ^ K₁)
    (hs : ∀ j : Fin K₁, s (.inl (.inl j)) = natBits K₁ x j) :
    LX.wordsZ (fun i => s (gvSin i)) 0 = (x : ℤ) := by
  rw [LX.wordsZ, dite_eq_left (by norm_num)]
  congr 1
  show bitsNat (fun j : Fin K₁ => s (.inl (.inl j))) = x
  rw [show (fun j : Fin K₁ => s (.inl (.inl j))) = natBits K₁ x from funext hs,
    bitsNat_natBits hx]

/-- **The selected gadget round, exactly.** -/
theorem gvG_impl (hI : d + L ≤ 2 ^ K₁) (hk : k < d) {A B : ℤ} (hA : A.natAbs ≤ 2 ^ r)
    (hB : B.natAbs ≤ 2 ^ r) :
    Impl (gvXE K₁ r hI) (gvGC (K₁ := K₁) (r := r) k A B).eval
      (ctrl fun ρ : Fin d ⊕ Fin L => gadW r (gvSelA (r := r) k A ρ) (gvSelB k B ρ)) 0 := by
  have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hkK : k < 2 ^ K₁ := lt_of_lt_of_le (by omega) hI
  have h := lgadget_wordAct_impl (gvXE K₁ r hI) (Equiv.refl _) gvGw gvTgt gvSout
    gv_hout gv_ht gv_hot (fun y j => rfl) (fun y => rfl) ?_
    (gvSelA (r := r) k A) (gvSelB k B) (fun ρ => ?_) (fun ρ => ?_) (Wd := K₁ + r + 4) (K := K₁)
    (n := 1) (by omega) (inW := gvSin) (pad := gvSpad) (work := gvSwork) (dflt := gvTgt)
    (o := gvSO r) ?_ ?_ (gvSProg_ok K₁ k r A B) (gvG_cost k A B)
    (fun y p => rfl) (fun y g => rfl) (fun y j => rfl) (fun y => ?_) .y
  · exact h
  · intro y y' h1 w hw hk'
    rcases w with ((j | (j | j)) | p)
    · show natBits K₁ (Enum.equiv y.1) j = natBits K₁ (Enum.equiv y'.1) j
      rw [show y.1 = y'.1 from h1]
    · exact absurd rfl (hk' j)
    · exact absurd (by rw [Fin.fin_one_eq_zero j]; rfl) hw
    · rfl
  · unfold gvSelA
    split_ifs
    · exact lt_of_le_of_lt hA hlt
    · rw [show ((2 : ℤ) ^ r).natAbs = 2 ^ r by simp]; exact hlt
  · unfold gvSelB
    split_ifs
    · exact lt_of_le_of_lt hB hlt
    · simp
  · refine Function.Injective.sumElim gvSin.injective
      (Function.Injective.sumElim (fun p p' e => by simpa [gvSpad] using e)
        (fun g g' e => by simpa [gvSwork] using e) (fun p g => by simp [gvSpad, gvSwork]))
      (fun i x => ?_)
    rcases x with p | g <;> simp [gvSin_apply, gvSpad, gvSwork]
  · rintro (i | p | g) j <;>
      simp [gvSin_apply, gvSpad, gvSwork, gvSout_apply]
  · have hx : ((Enum.equiv y.1 : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) < 2 ^ K₁ :=
      lt_of_lt_of_le (Enum.equiv y.1).2 hI
    exact gvSProg_bits hkK hA hB hx _ (gvS_word _ hx fun j => gvX_idx hI y j)

end Sel

/-! ### One Givens rotation -/

section Rot

variable {d L r K₁ : ℕ} [NeZero d] (k : ℕ)

/-- **One Givens rotation on the small register**: exchange, selected round, exchange. -/
noncomputable def gvC (A B : ℤ) : ECirc (GvW K₁ r) :=
  gvTC (K₁ := K₁) (r := r) k ++ gvGC k A B ++ gvTC k

theorem gvM_impl (hI : d + L ≤ 2 ^ K₁) (hk : k + 1 < d) {A B : ℤ} (hA : A.natAbs ≤ 2 ^ r)
    (hB : B.natAbs ≤ 2 ^ r) :
    Impl (gvXE K₁ r hI) (gvC (K₁ := K₁) (r := r) k A B).eval
      (permMat (gvSw d L r hk) *
        ctrl (fun ρ : Fin d ⊕ Fin L => gadW r (gvSelA (r := r) k A ρ) (gvSelB k B ρ)) *
        permMat (gvSw d L r hk)) 0 := by
  have h := implAppend0 (implAppend0 (gvT_impl hI hk) (gvG_impl k hI (by omega) hA hB))
    (gvT_impl hI hk)
  rw [Matrix.mul_assoc]
  exact h

variable (r d) in
/-- The rounded coefficients of the `k`-th Givens rotation. -/
noncomputable def gvA (k : ℕ) : ℤ := round ((2 : ℝ) ^ r * Real.cos (givensAngle d k / 2))

variable (r d) in
noncomputable def gvB (k : ℕ) : ℤ := round ((2 : ℝ) ^ r * Real.sin (givensAngle d k / 2))

/-- **One Givens rotation on the small register, within `8·2^{-r}`.** -/
theorem xgiv_small_impl (hI : d + L ≤ 2 ^ K₁) (hk : k + 1 < d) :
    Impl (gvE K₁ r hI) (gvC (K₁ := K₁) (r := r) k (gvA d r k) (gvB d r k)).eval
      (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k))) (8 * (1 / 2 ^ r)) := by
  have hA0 := RefP.round_ok r (Real.abs_cos_le_one (givensAngle d k / 2))
  have hB0 := RefP.round_ok r (Real.abs_sin_le_one (givensAngle d k / 2))
  have hA : (gvA d r k).natAbs ≤ 2 ^ r := hA0.1
  have hB : (gvB d r k).natAbs ≤ 2 ^ r := hB0.1
  have hcA : |((gvA d r k : ℤ) : ℝ) / 2 ^ r - Real.cos (givensAngle d k / 2)| ≤ 1 / 2 ^ r := hA0.2
  have hsB : |((gvB d r k : ℤ) : ℝ) / 2 ^ r - Real.sin (givensAngle d k / 2)| ≤ 1 / 2 ^ r := hB0.2
  have hne : labelK d L k ≠ labelK d L (k + 1) := labelK_ne d L (by omega) hk (by omega)
  have hE := enum_eq_iff (L := L) (show k < d by omega)
  have hW1 : ‖gadW r (2 ^ r) 0 * Gadget.port r - Gadget.port r * (1 : Matrix (ZMod 2) (ZMod 2) ℂ)‖ ≤
      8 * (1 / 2 ^ r) := by
    have h1 := gadW_clean (r := r) (a := 2 ^ r) (b := 0) (c := 1) (s := 0) (by simp) (by simp)
      (by norm_num) (by simp) (by simp)
    rwa [rotD_one_zero] at h1
  refine Impl.gad_clean (EZ' := gvXE K₁ r hI) (fun z => rfl) (gvSw d L r hk) (gvSwF_invol hk)
    (fun ρ => gadW r (gvSelA (r := r) k (gvA d r k) ρ) (gvSelB k (gvB d r k) ρ))
    (gvM_impl k hI hk hA hB) (piP (labelK d L k) (labelK d L (k + 1)))
    (piP_injective _ _) (fun z => ?_)
    (fun ρ => if ρ = labelK d L k then
      Gadget.rotD (Real.cos (givensAngle d k / 2)) (Real.sin (givensAngle d k / 2)) (PK.mat .y)
      else 1)
    (twoLevel (labelK d L k) (labelK d L (k + 1)) (ryM (givensAngle d k))) (fun z₁ z₂ => ?_)
    (fun z t hz => ?_) (by positivity) (fun ρ => ?_)
  · show gvSwF d L r k (z, (Gadget.u0 r, 0, 0)) = gEmb (piP (labelK d L k) (labelK d L (k + 1))) z
    by_cases hz : z = labelK d L (k + 1)
    · subst hz
      rw [gvSwF_hi]
      simp [gEmb, piP]
    · rw [gvSwF_other (fun h => hz h.1) (fun h => absurd h.2 (by decide))]
      simp [gEmb, piP, hz]
  · rw [ryM_eq_rotD, twoLevel_eq_blocks hne]
  · rcases zmod_two_cases t with rfl | rfl
    · by_cases hzj : z = labelK d L (k + 1)
      · exact absurd (by simp [piP, hzj, hne]) (hz (labelK d L k))
      · exact absurd (by simp [piP, hzj]) (hz z)
    · by_cases hzj : z = labelK d L (k + 1)
      · exact absurd (by simp [piP, hzj]) (hz (labelK d L (k + 1)))
      · by_cases hzi : z = labelK d L k
        · exact absurd (by simp [piP, hzi, hne]) (hz (labelK d L (k + 1)))
        · simp [piP, hzj, hzi]
  · by_cases hρ : ρ = labelK d L k
    · have hρk : ((Enum.equiv ρ : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k := (hE ρ).2 hρ
      have ea : gvSelA (r := r) k (gvA d r k) ρ = gvA d r k := by
        unfold gvSelA; rw [ite_eq_left hρk]
      have eb : gvSelB k (gvB d r k) ρ = gvB d r k := by
        unfold gvSelB; rw [ite_eq_left hρk]
      rw [ea, eb, ite_eq_left hρ]
      exact gadW_clean hA hB (Real.cos_sq_add_sin_sq _) hcA hsB
    · have hρk : ¬ ((Enum.equiv ρ : Fin (Enum.card (Fin d ⊕ Fin L))) : ℕ) = k :=
        fun e => hρ ((hE ρ).1 e)
      have ea : gvSelA (r := r) k (gvA d r k) ρ = 2 ^ r := by
        unfold gvSelA; rw [ite_eq_right hρk]
      have eb : gvSelB k (gvB d r k) ρ = 0 := by
        unfold gvSelB; rw [ite_eq_right hρk]
      rw [ea, eb, ite_eq_right hρ]
      exact hW1

end Rot

/-! ### The Givens product and the uniform row -/

section Prod

variable {d L : ℕ} [NeZero d] (K₁ r : ℕ)

variable (d) in
/-- **The first `n` Givens rotations** on the small register. -/
noncomputable def gvPC : ℕ → ECirc (GvW K₁ r)
  | 0 => []
  | k + 1 => gvPC k ++ gvC k (gvA d r k) (gvB d r k)

/-- **The product of the first `n` Givens rotations, within `n·8·2^{-r}`.** -/
theorem xgivP_impl (hI : d + L ≤ 2 ^ K₁) :
    ∀ n, n + 1 ≤ d → Impl (gvE K₁ r hI) (gvPC d K₁ r n).eval (givensU d L n)
      (n * (8 * (1 / 2 ^ r)))
  | 0, _ => by
    show Impl (gvE K₁ r hI) (ECirc.eval []) 1 ((0 : ℕ) * (8 * (1 / 2 ^ r)))
    rw [ECirc.eval_nil, Nat.cast_zero, zero_mul]
    exact Impl.of_eq (by rw [Matrix.one_mul, Matrix.mul_one])
  | n + 1, hn => by
    have h := Impl.append (xgivP_impl hI n (by omega)) (xgiv_small_impl n hI (by omega))
      (norm_le_one_of_mem_unitaryGroup (givensU_mem d L n (by omega)))
    rw [givensU, Nat.cast_succ, add_mul, one_mul (8 * (1 / 2 ^ r) : ℝ)]
    exact h

/-- **The adjoint uniform row on the small register, within `(d - 1)·8·2^{-r}`.** -/
theorem xurow_small_impl (hI : d + L ≤ 2 ^ K₁) :
    Impl (gvE K₁ r hI) (gvPC d K₁ r (d - 1)).adj.eval (uRowGateE d L)ᴴ
      ((d - 1 : ℕ) * (8 * (1 / 2 ^ r))) :=
  (xgivP_impl K₁ r hI (d - 1) (by have := NeZero.pos d; omega)).adj_circ (uRowGateE_mem d L)

end Prod

/-! ### The uniform row of the terminal -/

section Term

variable {K₁ q Kh r β : ℕ} {d L : ℕ} [NeZero d] (h : TOK (ppW K₁ q Kh r β) d L) {PT : Type*}
  [Fintype PT] [DecidableEq PT]

variable (K₁ q Kh β) in
/-- The Givens wires in the terminal wires: the index, the pool. -/
def ιGvF (pg : GvP K₁ r ↪ PT) : GvW K₁ r → TWrX K₁ q Kh r β ⊕ PT
  | .inl (.inl j) => .inl (.inl j)
  | .inl (.inr w) => .inr (pg (.inl w))
  | .inr p => .inr (pg (.inr p))

variable (K₁ q Kh β) in
def ιGv (pg : GvP K₁ r ↪ PT) : GvW K₁ r ↪ TWrX K₁ q Kh r β ⊕ PT :=
  ⟨ιGvF K₁ q Kh β pg, by
    rintro ((j | w) | p) ((j' | w') | p') e <;>
      simp only [ιGvF, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at e
    · rw [e]
    · have := pg.injective e; simp only [Sum.inl.injEq] at this; rw [this]
    · have := pg.injective e; simp at this
    · have := pg.injective e; simp at this
    · have := pg.injective e; simp only [Sum.inr.injEq] at this; rw [this]⟩

theorem xurow_h1 (pg : GvP K₁ r ↪ PT) (y : TRX K₁ q Kh r β d L) (w : GvW K₁ r) :
    (encPool (tXE h) PT).enc y (ιGv K₁ q Kh β pg w) =
      (gvE K₁ r h.hI).enc ((Equiv.refl (TRX K₁ q Kh r β d L)) y).1 w := by
  rcases w with ((j | w) | p)
  · rfl
  · show (0 : ZMod 2) = (spE r).enc (Gadget.u0 r, 0, 0) w
    rw [spE_clean]; rfl
  · rfl

theorem xurow_h2 (pg : GvP K₁ r ↪ PT) (y y' : TRX K₁ q Kh r β d L)
    (hyy : ((Equiv.refl (TRX K₁ q Kh r β d L)) y).2 = ((Equiv.refl (TRX K₁ q Kh r β d L)) y').2)
    (w : TWrX K₁ q Kh r β ⊕ PT) (hw : w ∉ Set.range (ιGv K₁ q Kh β pg)) :
    (encPool (tXE h) PT).enc y w = (encPool (tXE h) PT).enc y' w := by
  obtain ⟨c, z⟩ := y
  obtain ⟨c2, z2⟩ := y'
  simp only [Equiv.refl_apply] at hyy
  subst hyy
  rcases w with ((j | w) | p)
  · exact absurd ⟨.inl (.inl j), rfl⟩ hw
  · rfl
  · rfl

/-- **The adjoint uniform row of the terminal, within `(d - 1)·8·2^{-r}`**: the reversed Givens
product on the index and the pool. -/
theorem xtrm_urow_impl (pg : GvP K₁ r ↪ PT) :
    Impl (encPool (tXE h) PT) (((gvPC d K₁ r (d - 1)).adj).map (ιGv K₁ q Kh β pg)).eval
      (liftR (uRowGateE d L)ᴴ : Matrix (TRX K₁ q Kh r β d L) (TRX K₁ q Kh r β d L) ℂ)
      ((d - 1 : ℕ) * (8 * (1 / 2 ^ r))) := by
  have hs := Impl.sub (Equiv.refl (TRX K₁ q Kh r β d L)) (ιGv K₁ q Kh β pg)
    (EZ := gvE K₁ r h.hI) (E := encPool (tXE h) PT) (Sum.inl 0) (tw₀X (IvC.fw₀ r))
    (xurow_h1 h pg) (xurow_h2 h pg) (xurow_small_impl K₁ r h.hI)
  rwa [Equiv.coe_refl, Matrix.submatrix_id_id, ← liftR_eq_kron] at hs

end Term

end RS

end Refined

end LinearQuerySynthesis
