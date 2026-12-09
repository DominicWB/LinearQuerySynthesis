/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.LinBlk

/-!
# Multiplication and long division by a constant in let-programs

Shift-and-add multiplication of a number by a constant `c`, one bit of the number per step, and
restoring long division by `c`, one bit of the quotient per step. Each step is a few entries of
`O(W)` gates on `W`-bit words; `s` steps handle numbers below `2^s`.

* `mulStep`, `mulSteps`, **`mulSteps_spec`**: after `s` steps from `x_i = ⌊x / 2^i⌋` and
  `c (x mod 2^i)`, the variables hold `⌊x / 2^(i+s)⌋` and `c (x mod 2^(i+s))`;
* `divStep`, `divSteps`, **`divSteps_spec`**: after `i` steps from a remainder `R < c 2^i` and a
  quotient `Q`, the variables hold `R mod c` and `Q + ⌊R / c⌋`;
* their variable bounds and gates.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace LX

open SLC Elem

/-! ### Values of single entries -/

/-- Floor division of a value in `[-2^c, 0)` by `2^c`. -/
theorem lediv_pow_neg_one {v : ℤ} {c : ℕ} (h0 : -2 ^ c ≤ v) (h1 : v < 0) : v / 2 ^ c = -1 := by
  have hp : (0 : ℤ) < 2 ^ c := by positivity
  have a1 := Int.ediv_mul_le v hp.ne'
  have a2 := Int.lt_ediv_add_one_mul_self v hp
  have hq1 : v / 2 ^ c < 0 := by
    rcases lt_or_ge (v / 2 ^ c) 0 with h | h
    · exact h
    · nlinarith
  have hq2 : -2 < v / 2 ^ c := by
    rcases lt_or_ge (-2) (v / 2 ^ c) with h | h
    · exact h
    · nlinarith
  omega

theorem inRange_iff' (W : ℕ) (x : ℤ) : InRange W x ↔ -(2 ^ (W - 1)) ≤ x ∧ x < 2 ^ (W - 1) :=
  Iff.rfl

/-! ### Multiplication -/

/-- One step of the multiplication by `c` at base `t`, from `x_i` (variable `xi`) and `acc_i`
(variable `acc`): `x_{i+1}`, `2 x_{i+1}`, the bit, `c 2^i`, the selected term, `acc_{i+1}`. -/
def mulStep (t xi acc Z c i : ℕ) : List LE :=
  [.e (.sar (.var xi) 1), .shl t 1, .e (.sub (.var xi) (.var (t + 1))), .e (.cst (c * 2 ^ i : ℕ)),
    .sel (t + 2) (t + 3) Z, .e (.add (.var acc) (.var (t + 4)))]

/-- `s` steps of the multiplication by `c`. -/
def mulSteps (Z c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List LE
  | _, _, _, _, 0 => []
  | t, xi, acc, i, s + 1 => mulStep t xi acc Z c i ++ mulSteps Z c (t + 6) t (t + 5) (i + 1) s

/-- The variable of the shifted number after `s` steps. -/
def mxPos : ℕ → ℕ → ℕ → ℕ
  | _, xi, 0 => xi
  | t, _, s + 1 => mxPos (t + 6) t s

/-- The variable of the product after `s` steps. -/
def maPos : ℕ → ℕ → ℕ → ℕ
  | _, acc, 0 => acc
  | t, _, s + 1 => maPos (t + 6) (t + 5) s

theorem mulSteps_length (Z c : ℕ) : ∀ t xi acc i s, (mulSteps Z c t xi acc i s).length = 6 * s
  | _, _, _, _, 0 => rfl
  | t, xi, acc, i, s + 1 => by
    rw [mulSteps, List.length_append, mulSteps_length Z c _ _ _ _ s]
    simp [mulStep]; ring

theorem mxPos_lt : ∀ t xi s, xi < t → mxPos t xi s < t + 6 * s
  | _, _, 0, h => by simp only [mxPos]; omega
  | t, _, s + 1, _ => by
    have := mxPos_lt (t + 6) t s (by omega)
    simp only [mxPos]; omega

theorem maPos_lt : ∀ t acc s, acc < t → maPos t acc s < t + 6 * s
  | _, _, 0, h => by simp only [maPos]; omega
  | t, _, s + 1, _ => by
    have := maPos_lt (t + 6) (t + 5) s (by omega)
    simp only [maPos]; omega

theorem mulStep_ok {t xi acc Z c i : ℕ} (hx : xi < t) (ha : acc < t) (hZ : Z < t) :
    LLetsOK (mulStep t xi acc Z c i) t := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_nil _))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt]
  all_goals omega

theorem mulSteps_ok (Z c : ℕ) : ∀ t xi acc i s, xi < t → acc < t → Z < t →
    LLetsOK (mulSteps Z c t xi acc i s) t
  | _, _, _, _, 0, _, _, _ => lletsOK_nil _
  | t, xi, acc, i, s + 1, hx, ha, hZ => by
    rw [mulSteps]
    refine LLetsOK_append (mulStep_ok hx ha hZ) ?_
    rw [show (mulStep t xi acc Z c i).length = 6 from rfl]
    exact mulSteps_ok Z c (t + 6) t (t + 5) (i + 1) s (by omega) (by omega) (by omega)

theorem lletsCost_mulSteps (W Z c : ℕ) : ∀ t xi acc i s,
    lletsCost W (mulSteps Z c t xi acc i s) = 15 * W * s
  | _, _, _, _, 0 => by simp [mulSteps, lletsCost]
  | t, xi, acc, i, s + 1 => by
    rw [mulSteps, lletsCost_append, lletsCost_mulSteps W Z c _ _ _ _ s]
    simp only [lletsCost, mulStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LE.cost, wcostE]
    ring

/-- **One multiplication step.** -/
theorem mulStep_spec {W t xi acc Z c i x : ℕ} (hW : 2 ≤ W) (hx : xi < t) (ha : acc < t) (hZ : Z < t)
    (hc : c * 2 ^ (i + 1) ≤ 2 ^ (W - 2)) (hxW : x < 2 ^ (W - 2)) {v : ℕ → ℤ} (hvZ : v Z = 0)
    (hvx : v xi = ((x / 2 ^ i : ℕ) : ℤ)) (hva : v acc = ((c * (x % 2 ^ i) : ℕ) : ℤ)) :
    LLetsIn W (mulStep t xi acc Z c i) v t ∧
      (∀ u < t, lletsEval (mulStep t xi acc Z c i) v t u = v u) ∧
      lletsEval (mulStep t xi acc Z c i) v t t = ((x / 2 ^ (i + 1) : ℕ) : ℤ) ∧
      lletsEval (mulStep t xi acc Z c i) v t (t + 5) = ((c * (x % 2 ^ (i + 1)) : ℕ) : ℤ) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (mulStep t xi acc Z c i) v t = F := ⟨_, rfl⟩
  have hok := mulStep_ok (c := c) (i := i) hx ha hZ
  have hfix : ∀ j (hj : j < 6), F (t + j) =
      ((mulStep t xi acc Z c i)[j]'(by simp [mulStep]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have hlt : ∀ u < t, F u = v u := fun u hu => by rw [← hF]; exact lletsEval_lt _ _ _ hu
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have hxi : x / 2 ^ i = 2 * (x / 2 ^ (i + 1)) + x / 2 ^ i % 2 := by
    rw [pow_succ, ← Nat.div_div_eq_div_mul]; omega
  have hmod : x % 2 ^ (i + 1) = x % 2 ^ i + 2 ^ i * (x / 2 ^ i % 2) := Nat.mod_pow_succ
  have hbit := Nat.mod_two_eq_zero_or_one (x / 2 ^ i)
  have f0 : F t = ((x / 2 ^ (i + 1) : ℕ) : ℤ) := by
    have := hfix 0 (by omega)
    rw [add_zero] at this
    rw [this]
    show F xi / 2 ^ 1 = _
    rw [hlt xi hx, hvx, pow_one]
    omega
  have f1 : F (t + 1) = 2 * ((x / 2 ^ (i + 1) : ℕ) : ℤ) := by
    rw [hfix 1 (by omega)]; show F t * 2 ^ 1 = _; rw [f0]; ring
  have f2 : F (t + 2) = ((x / 2 ^ i % 2 : ℕ) : ℤ) := by
    rw [hfix 2 (by omega)]; show F xi - F (t + 1) = _
    rw [hlt xi hx, hvx, f1]; omega
  have f3 : F (t + 3) = ((c * 2 ^ i : ℕ) : ℤ) := by rw [hfix 3 (by omega)]; rfl
  have f4 : F (t + 4) = ((c * 2 ^ i * (x / 2 ^ i % 2) : ℕ) : ℤ) := by
    rw [hfix 4 (by omega)]
    show (if F (t + 2) % 2 = 1 then F (t + 3) else F Z) = _
    rw [f2, f3, hlt Z hZ, hvZ]
    rcases hbit with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have f5 : F (t + 5) = ((c * (x % 2 ^ (i + 1)) : ℕ) : ℤ) := by
    rw [hfix 5 (by omega)]; show F acc + F (t + 4) = _
    rw [hlt acc ha, hva, f4, hmod]; push_cast; ring
  -- ranges
  have hW2 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by
    rw [show W - 1 = W - 2 + 1 by omega, pow_succ]; ring
  have hcz : ((c * 2 ^ (i + 1) : ℕ) : ℤ) ≤ 2 ^ (W - 2) := by exact_mod_cast hc
  have hxz : (x : ℤ) < 2 ^ (W - 2) := by exact_mod_cast hxW
  have hxd : ((x / 2 ^ i : ℕ) : ℤ) ≤ x := by exact_mod_cast Nat.div_le_self _ _
  have hxd1 : ((x / 2 ^ (i + 1) : ℕ) : ℤ) ≤ x := by exact_mod_cast Nat.div_le_self _ _
  have hci : ((c * 2 ^ i : ℕ) : ℤ) ≤ ((c * 2 ^ (i + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hcm : ((c * (x % 2 ^ (i + 1)) : ℕ) : ℤ) ≤ ((c * 2 ^ (i + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.mod_lt _ (by positivity)).le
  have hcm' : ((c * (x % 2 ^ i) : ℕ) : ℤ) ≤ ((c * 2 ^ (i + 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left _ ((Nat.mod_lt _ hp).le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hci4 : ((c * 2 ^ i * (x / 2 ^ i % 2) : ℕ) : ℤ) ≤ ((c * 2 ^ i : ℕ) : ℤ) := by
    exact_mod_cast mul_le_of_le_one_right (Nat.zero_le _) (by omega)
  have hn1 : (0 : ℤ) ≤ ((x / 2 ^ (i + 1) : ℕ) : ℤ) := by positivity
  have hn2 : (0 : ℤ) ≤ ((x / 2 ^ i : ℕ) : ℤ) := by positivity
  have hn3 : (0 : ℤ) ≤ ((c * 2 ^ i * (x / 2 ^ i % 2) : ℕ) : ℤ) := by positivity
  have hn4 : (0 : ℤ) ≤ ((c * (x % 2 ^ i) : ℕ) : ℤ) := by positivity
  have hn5 : (0 : ℤ) ≤ ((c * 2 ^ i : ℕ) : ℤ) := by positivity
  have hb01 : ((x / 2 ^ i % 2 : ℕ) : ℤ) ≤ 1 := by
    exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
  have hsum : ((c * (x % 2 ^ i) : ℕ) : ℤ) + ((c * 2 ^ i * (x / 2 ^ i % 2) : ℕ) : ℤ) =
      ((c * (x % 2 ^ (i + 1)) : ℕ) : ℤ) := by rw [hmod]; push_cast; ring
  refine ⟨?_, fun u hu => by rw [hF]; exact hlt u hu, by rw [hF]; exact f0,
    by rw [hF]; exact f5⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj6 : j < 6 := by simpa [mulStep] using hj
  interval_cases j
  · simp only [mulStep, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, WExp.eval, inRange_iff',
      hW2, hlt xi hx, hvx, pow_one]
    and_intros <;> omega
  · simp only [mulStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, inRange_iff',
      hW2, f0]
    and_intros <;> omega
  · simp only [mulStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_iff', hW2, hlt xi hx, hvx, f1]
    and_intros <;> omega
  · simp only [mulStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, inRange_iff', hW2]
    and_intros <;> omega
  · simp only [mulStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, inRange_iff',
      hW2]
    rw [show (if F (t + 2) % 2 = 1 then F (t + 3) else F Z) = F (t + 4) from
      (hfix 4 (by omega)).symm, f4]
    and_intros <;> omega
  · simp only [mulStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_iff', hW2, hlt acc ha, hva, f4]
    and_intros <;> omega

/-- **`s` multiplication steps.** -/
theorem mulSteps_spec {W Z c x : ℕ} (hW : 2 ≤ W) (hxW : x < 2 ^ (W - 2)) : ∀ (s t xi acc i : ℕ)
    (v : ℕ → ℤ), xi < t → acc < t → Z < t → c * 2 ^ (i + s) ≤ 2 ^ (W - 2) → v Z = 0 →
    v xi = ((x / 2 ^ i : ℕ) : ℤ) → v acc = ((c * (x % 2 ^ i) : ℕ) : ℤ) →
    LLetsIn W (mulSteps Z c t xi acc i s) v t ∧
      (∀ u < t, lletsEval (mulSteps Z c t xi acc i s) v t u = v u) ∧
      lletsEval (mulSteps Z c t xi acc i s) v t (mxPos t xi s) = ((x / 2 ^ (i + s) : ℕ) : ℤ) ∧
      lletsEval (mulSteps Z c t xi acc i s) v t (maPos t acc s) =
        ((c * (x % 2 ^ (i + s)) : ℕ) : ℤ)
  | 0, t, xi, acc, i, v, hx, ha, hZ, _, _, hvx, hva => by
    refine ⟨trivial, fun u _ => rfl, ?_, ?_⟩
    · show v xi = _; simp [hvx]
    · show v acc = _; simp [hva]
  | s + 1, t, xi, acc, i, v, hx, ha, hZ, hc, hvZ, hvx, hva => by
    have hc1 : c * 2 ^ (i + 1) ≤ 2 ^ (W - 2) :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hc
    obtain ⟨g1, g2, g3, g4⟩ := mulStep_spec (W := W) (c := c) hW hx ha hZ hc1 hxW hvZ hvx hva
    set E := lletsEval (mulStep t xi acc Z c i) v t with hE
    have hlen : (mulStep t xi acc Z c i).length = 6 := rfl
    have hEZ : E Z = 0 := by rw [g2 Z hZ, hvZ]
    obtain ⟨i1, i2, i3, i4⟩ := mulSteps_spec hW hxW s (t + 6) t (t + 5) (i + 1) E (by omega)
      (by omega) (by omega) (by rw [show i + 1 + s = i + (s + 1) by omega]; exact hc) hEZ g3 g4
    have hev : ∀ u, lletsEval (mulSteps Z c t xi acc i (s + 1)) v t u =
        lletsEval (mulSteps Z c (t + 6) t (t + 5) (i + 1) s) E (t + 6) u := fun u => by
      rw [mulSteps, lletsEval_append, hlen]
    refine ⟨?_, fun u hu => ?_, ?_, ?_⟩
    · rw [mulSteps]
      exact LLetsIn_append W _ _ _ _ g1 (by rw [hlen]; exact i1)
    · rw [hev, i2 u (by omega), g2 u hu]
    · rw [hev, mxPos, i3, show i + 1 + s = i + (s + 1) by omega]
    · rw [hev, maPos, i4, show i + 1 + s = i + (s + 1) by omega]

/-! ### Long division -/

/-- One step of the long division by `c` at base `t`, from the remainder (variable `r`) and the
quotient (variable `qv`), for quotient bit `i`: `c 2^i`, the difference, the bit `[R ≥ c 2^i]`, the
selected subtrahend, the new remainder, the bit times `2^i`, the new quotient. -/
def divStep (t r qv Z c S i : ℕ) : List LE :=
  [.e (.cst (c * 2 ^ i : ℕ)), .e (.sub (.var r) (.var t)),
    .e (.add (.cst 1) (.sar (.var (t + 1)) S)), .sel (t + 2) t Z,
    .e (.sub (.var r) (.var (t + 3))), .shl (t + 2) i, .e (.add (.var qv) (.var (t + 5)))]

/-- `i` steps of the long division by `c`, for the quotient bits `i - 1, …, 0`. -/
def divSteps (Z c S : ℕ) : ℕ → ℕ → ℕ → ℕ → List LE
  | _, _, _, 0 => []
  | t, r, qv, i + 1 => divStep t r qv Z c S i ++ divSteps Z c S (t + 7) (t + 4) (t + 6) i

/-- The variable of the remainder after `i` steps. -/
def drPos : ℕ → ℕ → ℕ → ℕ
  | _, r, 0 => r
  | t, _, i + 1 => drPos (t + 7) (t + 4) i

/-- The variable of the quotient after `i` steps. -/
def dqPos : ℕ → ℕ → ℕ → ℕ
  | _, qv, 0 => qv
  | t, _, i + 1 => dqPos (t + 7) (t + 6) i

theorem divSteps_length (Z c S : ℕ) : ∀ t r qv i, (divSteps Z c S t r qv i).length = 7 * i
  | _, _, _, 0 => rfl
  | t, r, qv, i + 1 => by
    rw [divSteps, List.length_append, divSteps_length Z c S _ _ _ i]
    simp [divStep]; ring

theorem drPos_lt : ∀ t r i, r < t → drPos t r i < t + 7 * i
  | _, _, 0, h => by simp only [drPos]; omega
  | t, _, i + 1, _ => by
    have := drPos_lt (t + 7) (t + 4) i (by omega)
    simp only [drPos]; omega

theorem dqPos_lt : ∀ t qv i, qv < t → dqPos t qv i < t + 7 * i
  | _, _, 0, h => by simp only [dqPos]; omega
  | t, _, i + 1, _ => by
    have := dqPos_lt (t + 7) (t + 6) i (by omega)
    simp only [dqPos]; omega

theorem divStep_ok {t r qv Z c S i : ℕ} (hr : r < t) (hq : qv < t) (hZ : Z < t) :
    LLetsOK (divStep t r qv Z c S i) t := by
  refine lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_cons ?_
    (lletsOK_cons ?_ (lletsOK_cons ?_ (lletsOK_nil _)))))))
  all_goals simp only [LE.VarsLt, WExp.VarsLt, true_and]
  all_goals omega

theorem divSteps_ok (Z c S : ℕ) : ∀ t r qv i, r < t → qv < t → Z < t →
    LLetsOK (divSteps Z c S t r qv i) t
  | _, _, _, 0, _, _, _ => lletsOK_nil _
  | t, r, qv, i + 1, hr, hq, hZ => by
    rw [divSteps]
    refine LLetsOK_append (divStep_ok hr hq hZ) ?_
    rw [show (divStep t r qv Z c S i).length = 7 from rfl]
    exact divSteps_ok Z c S (t + 7) (t + 4) (t + 6) i (by omega) (by omega) (by omega)

theorem lletsCost_divSteps (W Z c S : ℕ) : ∀ t r qv i,
    lletsCost W (divSteps Z c S t r qv i) = 27 * W * i
  | _, _, _, 0 => by simp [divSteps, lletsCost]
  | t, r, qv, i + 1 => by
    rw [divSteps, lletsCost_append, lletsCost_divSteps W Z c S _ _ _ i]
    simp only [lletsCost, divStep, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      LE.cost, wcostE]
    ring

/-- **One division step.** -/
theorem divStep_spec {W t r qv Z c S i R Q : ℕ} (hr : r < t) (hq : qv < t) (hZ : Z < t)
    (hRc : R < c * 2 ^ (i + 1)) (hcS : c * 2 ^ (i + 1) ≤ 2 ^ S) (hSW : S + 2 ≤ W)
    (hQ : Q + 2 ^ (i + 1) ≤ 2 ^ (W - 2)) {v : ℕ → ℤ} (hvZ : v Z = 0) (hvr : v r = (R : ℤ))
    (hvq : v qv = (Q : ℤ)) :
    LLetsIn W (divStep t r qv Z c S i) v t ∧
      (∀ u < t, lletsEval (divStep t r qv Z c S i) v t u = v u) ∧
      lletsEval (divStep t r qv Z c S i) v t (t + 4) =
        ((if c * 2 ^ i ≤ R then R - c * 2 ^ i else R : ℕ) : ℤ) ∧
      lletsEval (divStep t r qv Z c S i) v t (t + 6) =
        ((Q + if c * 2 ^ i ≤ R then 2 ^ i else 0 : ℕ) : ℤ) := by
  obtain ⟨F, hF⟩ : ∃ F, lletsEval (divStep t r qv Z c S i) v t = F := ⟨_, rfl⟩
  have hok := divStep_ok (c := c) (S := S) (i := i) hr hq hZ
  have hfix : ∀ j (hj : j < 7), F (t + j) =
      ((divStep t r qv Z c S i)[j]'(by simp [divStep]; omega)).eval F :=
    fun j hj => by rw [← hF]; exact lletsEval_fix _ _ _ hok j _
  have hlt : ∀ u < t, F u = v u := fun u hu => by rw [← hF]; exact lletsEval_lt _ _ _ hu
  obtain ⟨C, hC⟩ : ∃ C, c * 2 ^ i = C := ⟨_, rfl⟩
  have hC2 : c * 2 ^ (i + 1) = 2 * C := by rw [← hC, pow_succ]; ring
  rw [hC2] at hRc hcS
  rw [hC]
  have hpS : (0 : ℤ) < 2 ^ S := by positivity
  have hcSz : ((2 * C : ℕ) : ℤ) ≤ 2 ^ S := by exact_mod_cast hcS
  have hRz : (R : ℤ) < 2 * C := by exact_mod_cast hRc
  have f0 : F t = (C : ℤ) := by
    have := hfix 0 (by omega); rw [add_zero] at this; rw [this]; show ((c * 2 ^ i : ℕ) : ℤ) = _
    rw [hC]
  have f1 : F (t + 1) = (R : ℤ) - C := by
    rw [hfix 1 (by omega)]; show F r - F t = _; rw [hlt r hr, hvr, f0]
  have hs : ((R : ℤ) - C) / 2 ^ S = if C ≤ R then 0 else -1 := by
    split_ifs with h
    · exact Int.ediv_eq_zero_of_lt (by omega) (by push_cast at hcSz; omega)
    · exact lediv_pow_neg_one (by push_cast at hcSz; omega) (by omega)
  have f2 : F (t + 2) = if C ≤ R then 1 else 0 := by
    rw [hfix 2 (by omega)]; show 1 + F (t + 1) / 2 ^ S = _; rw [f1, hs]
    split_ifs <;> simp
  have f3 : F (t + 3) = if C ≤ R then (C : ℤ) else 0 := by
    rw [hfix 3 (by omega)]
    show (if F (t + 2) % 2 = 1 then F t else F Z) = _
    rw [f2, f0, hlt Z hZ, hvZ]
    split_ifs <;> simp_all
  have f4 : F (t + 4) = ((if C ≤ R then R - C else R : ℕ) : ℤ) := by
    rw [hfix 4 (by omega)]; show F r - F (t + 3) = _
    rw [hlt r hr, hvr, f3]
    split_ifs with h
    · push_cast [Nat.cast_sub h]; ring
    · simp
  have f5 : F (t + 5) = (if C ≤ R then 1 else 0) * 2 ^ i := by
    rw [hfix 5 (by omega)]; show F (t + 2) * 2 ^ i = _; rw [f2]
  have f6 : F (t + 6) = ((Q + if C ≤ R then 2 ^ i else 0 : ℕ) : ℤ) := by
    rw [hfix 6 (by omega)]; show F qv + F (t + 5) = _
    rw [hlt qv hq, hvq, f5]
    split_ifs <;> push_cast <;> ring
  have hW2 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by
    rw [show W - 1 = W - 2 + 1 by omega, pow_succ]; ring
  have hSW' : (2 : ℤ) ^ S ≤ 2 ^ (W - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hQz : ((Q : ℕ) : ℤ) + 2 ^ (i + 1) ≤ 2 ^ (W - 2) := by exact_mod_cast hQ
  have hpi : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
  have hpi0 : (0 : ℤ) < 2 ^ i := by positivity
  push_cast at hcSz
  refine ⟨?_, fun u hu => by rw [hF]; exact hlt u hu, by rw [hF]; exact f4, by rw [hF]; exact f6⟩
  refine LLetsIn_of_fix _ _ _ _ hok fun j hj => ?_
  rw [hF]
  have hj7 : j < 7 := by simpa [divStep] using hj
  interval_cases j
  · simp only [divStep, List.getElem_cons_zero, LE.AllIn, WExp.AllIn, inRange_iff', hW2]
    rw [hC]
    and_intros <;> omega
  · simp only [divStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_iff', hW2, hlt r hr, hvr, f0]
    and_intros <;> omega
  · simp only [divStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_iff', hW2, f1, hs]
    split_ifs <;> and_intros <;> omega
  · simp only [divStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, inRange_iff',
      hW2]
    rw [show (if F (t + 2) % 2 = 1 then F t else F Z) = F (t + 3) from (hfix 3 (by omega)).symm, f3]
    split_ifs <;> and_intros <;> omega
  · simp only [divStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_iff', hW2, hlt r hr, hvr, f3]
    split_ifs <;> and_intros <;> omega
  · simp only [divStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, inRange_iff',
      hW2, f2]
    split_ifs <;> and_intros <;> omega
  · simp only [divStep, List.getElem_cons_succ, List.getElem_cons_zero, LE.AllIn, WExp.AllIn,
      WExp.eval, inRange_iff', hW2, hlt qv hq, hvq, f5]
    split_ifs <;> and_intros <;> omega

/-- **`i` division steps**: from a remainder `R < c 2^i` and a quotient `Q`, the remainder
`R mod c` and the quotient `Q + ⌊R / c⌋`. -/
theorem divSteps_spec {W Z c S : ℕ} (hc : 0 < c) (hSW : S + 2 ≤ W) : ∀ (i t r qv R Q : ℕ)
    (v : ℕ → ℤ), r < t → qv < t → Z < t → R < c * 2 ^ i → c * 2 ^ i ≤ 2 ^ S →
    Q + 2 ^ i ≤ 2 ^ (W - 2) → 2 ^ i ∣ Q → v Z = 0 → v r = (R : ℤ) → v qv = (Q : ℤ) →
    LLetsIn W (divSteps Z c S t r qv i) v t ∧
      (∀ u < t, lletsEval (divSteps Z c S t r qv i) v t u = v u) ∧
      lletsEval (divSteps Z c S t r qv i) v t (drPos t r i) = ((R % c : ℕ) : ℤ) ∧
      lletsEval (divSteps Z c S t r qv i) v t (dqPos t qv i) = ((Q + R / c : ℕ) : ℤ)
  | 0, t, r, qv, R, Q, v, hr, hq, hZ, hR, _, _, _, _, hvr, hvq => by
    have hRc : R < c := by simpa using hR
    refine ⟨trivial, fun u _ => rfl, ?_, ?_⟩
    · show v r = _; rw [hvr, Nat.mod_eq_of_lt hRc]
    · show v qv = _; rw [hvq, Nat.div_eq_of_lt hRc, add_zero]
  | i + 1, t, r, qv, R, Q, v, hr, hq, hZ, hR, hcS, hQ, hdv, hvZ, hvr, hvq => by
    obtain ⟨g1, g2, g4, g6⟩ := divStep_spec (W := W) (S := S) (i := i) hr hq hZ hR hcS hSW hQ
      hvZ hvr hvq
    set E := lletsEval (divStep t r qv Z c S i) v t with hE
    have hlen : (divStep t r qv Z c S i).length = 7 := rfl
    have hEZ : E Z = 0 := by rw [g2 Z hZ, hvZ]
    have hpi : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; ring
    obtain ⟨R', hR'⟩ : ∃ R', (if c * 2 ^ i ≤ R then R - c * 2 ^ i else R) = R' := ⟨_, rfl⟩
    obtain ⟨Q', hQ'⟩ : ∃ Q', (Q + if c * 2 ^ i ≤ R then 2 ^ i else 0) = Q' := ⟨_, rfl⟩
    rw [hR'] at g4
    rw [hQ'] at g6
    have e2 : c * 2 ^ (i + 1) = 2 * (c * 2 ^ i) := by rw [pow_succ]; ring
    have hR'lt : R' < c * 2 ^ i := by
      rw [← hR']; rw [e2] at hR; split_ifs <;> omega
    have hcS' : c * 2 ^ i ≤ 2 ^ S :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))).trans hcS
    have hQ'le : Q' + 2 ^ i ≤ 2 ^ (W - 2) := by rw [← hQ']; rw [hpi] at hQ; split_ifs <;> omega
    have hdv' : 2 ^ i ∣ Q' := by
      rw [← hQ']
      have : 2 ^ i ∣ Q := (Nat.pow_dvd_pow 2 (by omega)).trans hdv
      split_ifs
      · exact Nat.dvd_add this (dvd_refl _)
      · simpa using this
    obtain ⟨i1, i2, i3, i4⟩ := divSteps_spec hc hSW i (t + 7) (t + 4) (t + 6) R' Q' E
      (by omega) (by omega) (by omega) hR'lt hcS' hQ'le hdv' hEZ g4 g6
    have hev : ∀ u, lletsEval (divSteps Z c S t r qv (i + 1)) v t u =
        lletsEval (divSteps Z c S (t + 7) (t + 4) (t + 6) i) E (t + 7) u := fun u => by
      rw [divSteps, lletsEval_append, hlen]
    have hmd : R' % c = R % c ∧ Q' + R' / c = Q + R / c := by
      rw [← hR', ← hQ']
      split_ifs with h
      · obtain ⟨R0, rfl⟩ : ∃ R0, R = R0 + c * 2 ^ i := ⟨R - c * 2 ^ i, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hc]
        exact ⟨rfl, by ring⟩
      · exact ⟨rfl, by simp⟩
    refine ⟨?_, fun u hu => ?_, ?_, ?_⟩
    · rw [divSteps]
      exact LLetsIn_append W _ _ _ _ g1 (by rw [hlen]; exact i1)
    · rw [hev, i2 u (by omega), g2 u hu]
    · rw [hev, drPos, i3, hmd.1]
    · rw [hev, dqPos, i4, hmd.2]

end LX

end Refined

end LinearQuerySynthesis
