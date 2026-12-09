/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.OracleSize
import LinearQuerySynthesis.Exec.Angle

/-!
# The angle search `angleIdx` as a let-program block

`AngC.Ang W prec b px py o`: from the words `X`, `Y` at positions `px`, `py` (the numerators of a
Gaussian rational `z = (X + iY)/2^E`), the block at position `o` computes the phase residue
`angleIdx prec b z` exactly as the evaluator:

* the quadrant indicators `[X > 0][Y ≥ 0]`, `[X ≤ 0][Y > 0]`, `[X < 0][Y ≤ 0]` and the rest, and the
  rotated point `z (-i)^q`;
* `b - 1` bisection steps: at step `s` the candidate `w ρ̄_{s+3}` (`ρ_K = rootQ prec K`, numerators at
  scale `2^prec`), its bit `[Im ≥ 0]` and the new residual — the candidate, or the old residual
  scaled by `2^prec`, so that every residual of step `s` has the scale `2^{E + s prec}` and the
  products are exact as in `bisect`;
* the floor `q 2^{b-1} + Σ_s bit_s 2^{b-2-s}` (`angleFloor` at resolution `2^{b+1}`) and the residue
  `⌊(F + 1)/2⌋ mod 2^b`.

**`AIn.idx`**: the last word is `angleIdx prec b z`.
-/

open scoped Matrix ComplexOrder

namespace LinearQuerySynthesis

namespace AngC

open SLC SLC.WExp Exec FbC

variable (W prec b : ℕ)

/-- The numerators of the root `rootQ prec K` at scale `2^prec`. -/
def rre (K : ℕ) : ℤ := numQ prec (rootQ prec K).re
def rim (K : ℕ) : ℤ := numQ prec (rootQ prec K).im

theorem rre_eq (K : ℕ) : ((rre prec K : ℤ) : ℚ) = (rootQ prec K).re * 2 ^ prec :=
  numQ_eq (rootQ_den prec K).1

theorem rim_eq (K : ℕ) : ((rim prec K : ℤ) : ℚ) = (rootQ prec K).im * 2 ^ prec :=
  numQ_eq (rootQ_den prec K).2

/-- The number of bisection steps. -/
abbrev nS : ℕ := b - 1

/-- The number of words of the block. -/
abbrev nA : ℕ := 8 + 3 * nS b

/-- The words of the block (word `u` at position `o + u`). -/
def angE (px py o u : ℕ) : WExp :=
  if u = 0 then mul (geZ W (sub (var px) (cst 1))) (geZ W (var py))
  else if u = 1 then mul (geZ W (sub (cst 0) (var px))) (geZ W (sub (var py) (cst 1)))
  else if u = 2 then mul (geZ W (sub (cst (-1)) (var px))) (geZ W (sub (cst 0) (var py)))
  else if u = 3 then sub (cst 1) (add (var o) (add (var (o + 1)) (var (o + 2))))
  else if u = 4 then
    add (mul (sub (var o) (var (o + 2))) (var px)) (mul (sub (var (o + 1)) (var (o + 3))) (var py))
  else if u = 5 then
    add (mul (sub (var o) (var (o + 2))) (var py)) (mul (sub (var (o + 3)) (var (o + 1))) (var px))
  else if u < 6 + 3 * nS b then
    if (u - 6) % 3 = 0 then
      geZ W (sub (mul (var (o + 3 * ((u - 6) / 3) + 5)) (cst (rre prec ((u - 6) / 3 + 3))))
        (mul (var (o + 3 * ((u - 6) / 3) + 4)) (cst (rim prec ((u - 6) / 3 + 3)))))
    else if (u - 6) % 3 = 1 then
      add (mul (var (o + 3 * ((u - 6) / 3) + 6))
          (add (mul (var (o + 3 * ((u - 6) / 3) + 4)) (cst (rre prec ((u - 6) / 3 + 3))))
            (mul (var (o + 3 * ((u - 6) / 3) + 5)) (cst (rim prec ((u - 6) / 3 + 3))))))
        (mul (sub (cst 1) (var (o + 3 * ((u - 6) / 3) + 6)))
          (mul (var (o + 3 * ((u - 6) / 3) + 4)) (cst (2 ^ prec))))
    else
      add (mul (var (o + 3 * ((u - 6) / 3) + 6))
          (sub (mul (var (o + 3 * ((u - 6) / 3) + 5)) (cst (rre prec ((u - 6) / 3 + 3))))
            (mul (var (o + 3 * ((u - 6) / 3) + 4)) (cst (rim prec ((u - 6) / 3 + 3))))))
        (mul (sub (cst 1) (var (o + 3 * ((u - 6) / 3) + 6)))
          (mul (var (o + 3 * ((u - 6) / 3) + 5)) (cst (2 ^ prec))))
  else if u = 6 + 3 * nS b then
    add (add (mul (var (o + 1)) (cst (2 ^ (b - 1))))
        (add (mul (var (o + 2)) (cst (2 * 2 ^ (b - 1)))) (mul (var (o + 3)) (cst (3 * 2 ^ (b - 1))))))
      (sumE ((List.range (nS b)).map fun s => mul (var (o + 3 * s + 6)) (cst (2 ^ (nS b - 1 - s)))))
  else
    sub (sar (add (var (o + 6 + 3 * nS b)) (cst 1)) 1)
      (mul (cst (2 ^ b)) (sar (add (var (o + 6 + 3 * nS b)) (cst 1)) (b + 1)))

/-- **The angle block.** -/
def Ang (px py o : ℕ) : List WExp := List.ofFn fun u : Fin (nA b) => angE W prec b px py o u

theorem Ang_length (px py o : ℕ) : (Ang W prec b px py o).length = nA b := by simp [Ang]

/-! ### Well-formedness -/

theorem angE_vars {px py o : ℕ} (hpx : px < o) (hpy : py < o) {u : ℕ} (hu : u < nA b) :
    (angE W prec b px py o u).VarsLt (o + u) := by
  have hu' : u < 8 + 3 * (b - 1) := hu
  have h1 := Nat.div_add_mod (u - 6) 3
  have h2 := Nat.mod_lt (u - 6) (show 0 < 3 by norm_num)
  unfold angE
  split_ifs
  all_goals simp only [VarsLt, geZ, and_true, true_and]
  all_goals (repeat' apply And.intro)
  all_goals first
    | omega
    | (apply varsLt_sumE
       intro e he
       obtain ⟨s, hs, rfl⟩ := List.mem_map.1 he
       have := List.mem_range.1 hs
       simp only [VarsLt, and_true]
       omega)

theorem Ang_ok {px py o : ℕ} (hpx : px < o) (hpy : py < o) : LetsOK (Ang W prec b px py o) o :=
  letsOK_ofFn fun u => angE_vars W prec b hpx hpy u.2

/-! ### The value -/

theorem rre_bd {K : ℕ} (hp : 7 ≤ prec) : (rre prec K).natAbs ≤ 2 ^ (prec + 1) := by
  have h := rootQ_norm hp K
  have h1 : |(rootQ prec K).re| ≤ 2 := by
    have := Complex.abs_re_le_norm (QC.toC (rootQ prec K))
    simp only [QC.toC_re] at this
    exact_mod_cast this.trans h
  have e := rre_eq prec K
  have : |((rre prec K : ℤ) : ℚ)| ≤ 2 ^ (prec + 1) := by
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ prec), pow_succ]
    nlinarith [abs_nonneg (rootQ prec K).re, (by positivity : (0 : ℚ) < 2 ^ prec)]
  have : ((rre prec K).natAbs : ℚ) ≤ ((2 ^ (prec + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs]; push_cast; exact_mod_cast this
  exact_mod_cast this

theorem rim_bd {K : ℕ} (hp : 7 ≤ prec) : (rim prec K).natAbs ≤ 2 ^ (prec + 1) := by
  have h := rootQ_norm hp K
  have h1 : |(rootQ prec K).im| ≤ 2 := by
    have := Complex.abs_im_le_norm (QC.toC (rootQ prec K))
    simp only [QC.toC_im] at this
    exact_mod_cast this.trans h
  have e := rim_eq prec K
  have : |((rim prec K : ℤ) : ℚ)| ≤ 2 ^ (prec + 1) := by
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ prec), pow_succ]
    nlinarith [abs_nonneg (rootQ prec K).im, (by positivity : (0 : ℚ) < 2 ^ prec)]
  have : ((rim prec K).natAbs : ℚ) ≤ ((2 ^ (prec + 1) : ℕ) : ℚ) := by
    rw [Nat.cast_natAbs]; push_cast; exact_mod_cast this
  exact_mod_cast this

theorem geZ_one {W : ℕ} {G : ℕ → ℤ} {e : WExp} (h : InRange W (e.eval G)) (hc : 0 ≤ e.eval G) :
    (geZ W e).eval G = 1 := by rw [eval_geZ G e h, ite_eq_left hc]

theorem geZ_zero {W : ℕ} {G : ℕ → ℤ} {e : WExp} (h : InRange W (e.eval G)) (hc : e.eval G < 0) :
    (geZ W e).eval G = 0 := by rw [eval_geZ G e h, ite_eq_right (not_le.2 hc)]

/-- **The inputs of the angle block**: a fixed point of the block, the words `X`, `Y` holding the
numerators of `z` at scale `2^E`, at most `2^M` in absolute value, and the word size. -/
structure AIn (px py o : ℕ) (G : ℕ → ℤ) (z : QC) (E M : ℕ) : Prop where
  fix : IsFix (Ang W prec b px py o) G o
  hx : ((G px : ℤ) : ℚ) = z.re * 2 ^ E
  hy : ((G py : ℤ) : ℚ) = z.im * 2 ^ E
  bx : (G px).natAbs ≤ 2 ^ M
  by' : (G py).natAbs ≤ 2 ^ M
  hprec : 7 ≤ prec
  hb : 1 ≤ b
  hW : M + (prec + 3) * (b + 1) + 4 < W - 1

namespace AIn

variable {W prec b} {px py o : ℕ} {G : ℕ → ℤ} {z : QC} {E M : ℕ}
  (A : AIn W prec b px py o G z E M)
include A

theorem at_ {u : ℕ} (hu : u < nA b) : G (o + u) = (angE W prec b px py o u).eval G := by
  have := A.fix.ofFn ⟨u, hu⟩
  simpa using this

theorem inR {x : ℤ} (h : x.natAbs ≤ 2 ^ (M + (prec + 3) * (b + 1) + 3)) : InRange W x := by
  have hW := A.hW
  have h2 : 2 ^ (M + (prec + 3) * (b + 1) + 3) < 2 ^ (W - 1) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h3 : (x.natAbs : ℤ) < 2 ^ (W - 1) := by exact_mod_cast lt_of_le_of_lt h h2
  rw [Int.natCast_natAbs] at h3
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) h3

theorem X_pos : 0 < G px ↔ 0 < z.re := by
  have h := A.hx
  have hp : (0 : ℚ) < 2 ^ E := by positivity
  constructor
  · intro hx; have : (0 : ℚ) < G px := by exact_mod_cast hx
    rw [h] at this; exact pos_of_mul_pos_left this hp.le
  · intro hz; have : (0 : ℚ) < z.re * 2 ^ E := mul_pos hz hp
    rw [← h] at this; exact_mod_cast this

theorem Y_pos : 0 < G py ↔ 0 < z.im := by
  have h := A.hy
  have hp : (0 : ℚ) < 2 ^ E := by positivity
  constructor
  · intro hx; have : (0 : ℚ) < G py := by exact_mod_cast hx
    rw [h] at this; exact pos_of_mul_pos_left this hp.le
  · intro hz; have : (0 : ℚ) < z.im * 2 ^ E := mul_pos hz hp
    rw [← h] at this; exact_mod_cast this

theorem X_neg : G px < 0 ↔ z.re < 0 := by
  have h := A.hx
  have hp : (0 : ℚ) < 2 ^ E := by positivity
  constructor
  · intro hx; have : (G px : ℚ) < 0 := by exact_mod_cast hx
    rw [h] at this; exact neg_of_mul_neg_left this hp.le
  · intro hz; have : z.re * 2 ^ E < 0 := mul_neg_of_neg_of_pos hz hp
    rw [← h] at this; exact_mod_cast this

theorem Y_neg : G py < 0 ↔ z.im < 0 := by
  have h := A.hy
  have hp : (0 : ℚ) < 2 ^ E := by positivity
  constructor
  · intro hx; have : (G py : ℚ) < 0 := by exact_mod_cast hx
    rw [h] at this; exact neg_of_mul_neg_left this hp.le
  · intro hz; have : z.im * 2 ^ E < 0 := mul_neg_of_neg_of_pos hz hp
    rw [← h] at this; exact_mod_cast this

theorem Mle : 2 ^ M + 1 ≤ 2 ^ (M + (prec + 3) * (b + 1) + 3) := by
  have : 2 ^ (M + 1) ≤ 2 ^ (M + (prec + 3) * (b + 1) + 3) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  rw [pow_succ] at this; have := Nat.one_le_two_pow (n := M); omega

theorem q0 : G o = if 0 < z.re ∧ 0 ≤ z.im then 1 else 0 := by
  have h := A.at_ (u := 0) (by unfold nA; omega)
  rw [Nat.add_zero] at h
  have hM := A.Mle
  have bx := A.bx; have by' := A.by'
  rw [h, angE, ite_eq_left rfl]
  simp only [eval]
  have r1 : InRange W ((sub (var px) (cst 1)).eval G) := A.inR (by simp only [eval]; omega)
  have r2 : InRange W ((var py).eval G) := A.inR (by simp only [eval]; omega)
  have e1 := A.X_pos; have e2 := A.Y_neg
  by_cases c1 : 0 < z.re <;> by_cases c2 : 0 ≤ z.im
  · rw [ite_eq_left ⟨c1, c2⟩, geZ_one r1 (by have := e1.2 c1; simp only [eval]; omega),
      geZ_one r2 (by
        by_contra hc; push Not at hc; exact absurd (e2.1 hc) (not_lt.2 c2))]; norm_num
  · rw [ite_eq_right (by tauto), geZ_zero r2 (by have := e2.2 (lt_of_not_ge c2); simp only [eval]; omega)]
    ring
  · rw [ite_eq_right (by tauto), geZ_zero r1 (by
      have : ¬ 0 < G px := fun h' => c1 (e1.1 h'); simp only [eval]; omega)]; ring
  · rw [ite_eq_right (by tauto), geZ_zero r1 (by
      have : ¬ 0 < G px := fun h' => c1 (e1.1 h'); simp only [eval]; omega)]; ring

theorem q1 : G (o + 1) = if z.re ≤ 0 ∧ 0 < z.im then 1 else 0 := by
  have h := A.at_ (u := 1) (by unfold nA; omega)
  have hM := A.Mle
  have bx := A.bx; have by' := A.by'
  rw [h, angE, ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval]
  have r1 : InRange W ((sub (cst 0) (var px)).eval G) := A.inR (by simp only [eval]; omega)
  have r2 : InRange W ((sub (var py) (cst 1)).eval G) := A.inR (by simp only [eval]; omega)
  have e1 := A.X_pos; have e2 := A.Y_pos
  by_cases c1 : z.re ≤ 0 <;> by_cases c2 : 0 < z.im
  · rw [ite_eq_left ⟨c1, c2⟩, geZ_one r1 (by
        have : ¬ 0 < G px := fun h' => absurd (e1.1 h') (not_lt.2 c1); simp only [eval]; omega),
      geZ_one r2 (by have := e2.2 c2; simp only [eval]; omega)]; norm_num
  · rw [ite_eq_right (by tauto), geZ_zero r2 (by
      have : ¬ 0 < G py := fun h' => c2 (e2.1 h'); simp only [eval]; omega)]; ring
  · rw [ite_eq_right (by tauto), geZ_zero r1 (by
      have := e1.2 (lt_of_not_ge c1); simp only [eval]; omega)]; ring
  · rw [ite_eq_right (by tauto), geZ_zero r1 (by
      have := e1.2 (lt_of_not_ge c1); simp only [eval]; omega)]; ring

theorem q2 : G (o + 2) = if z.re < 0 ∧ z.im ≤ 0 then 1 else 0 := by
  have h := A.at_ (u := 2) (by unfold nA; omega)
  have hM := A.Mle
  have bx := A.bx; have by' := A.by'
  rw [h, angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval]
  have r1 : InRange W ((sub (cst (-1)) (var px)).eval G) := A.inR (by simp only [eval]; omega)
  have r2 : InRange W ((sub (cst 0) (var py)).eval G) := A.inR (by simp only [eval]; omega)
  have e1 := A.X_neg; have e2 := A.Y_pos
  by_cases c1 : z.re < 0 <;> by_cases c2 : z.im ≤ 0
  · rw [ite_eq_left ⟨c1, c2⟩, geZ_one r1 (by have := e1.2 c1; simp only [eval]; omega),
      geZ_one r2 (by
        have : ¬ 0 < G py := fun h' => absurd (e2.1 h') (not_lt.2 c2); simp only [eval]; omega)]
    norm_num
  · rw [ite_eq_right (by tauto), geZ_zero r2 (by
      have := e2.2 (lt_of_not_ge c2); simp only [eval]; omega)]; ring
  · rw [ite_eq_right (by tauto), geZ_zero r1 (by
      have : ¬ G px < 0 := fun h' => c1 (e1.1 h'); simp only [eval]; omega)]; ring
  · rw [ite_eq_right (by tauto), geZ_zero r1 (by
      have : ¬ G px < 0 := fun h' => c1 (e1.1 h'); simp only [eval]; omega)]; ring

theorem q3 : G (o + 3) = 1 - (G o + (G (o + 1) + G (o + 2))) := by
  have h := A.at_ (u := 3) (by unfold nA; omega)
  rw [h, angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval]

/-- The quadrant indicators. -/
theorem quad : G o = (if quadrant z = 0 then 1 else 0) ∧ G (o + 1) = (if quadrant z = 1 then 1 else 0) ∧
    G (o + 2) = (if quadrant z = 2 then 1 else 0) ∧ G (o + 3) = (if quadrant z = 3 then 1 else 0) := by
  rw [A.q3, A.q0, A.q1, A.q2]
  unfold quadrant
  by_cases c0 : 0 < z.re ∧ 0 ≤ z.im
  · have h1 : ¬ (z.re ≤ 0 ∧ 0 < z.im) := fun h => absurd c0.1 (not_lt.2 h.1)
    have h2 : ¬ (z.re < 0 ∧ z.im ≤ 0) := fun h => absurd c0.1 (not_lt.2 h.1.le)
    simp [c0, h1, h2]
  · by_cases c1 : z.re ≤ 0 ∧ 0 < z.im
    · have h2 : ¬ (z.re < 0 ∧ z.im ≤ 0) := fun h => absurd c1.2 (not_lt.2 h.2)
      simp [c0, c1, h2]
    · by_cases c2 : z.re < 0 ∧ z.im ≤ 0
      · simp [c0, c1, c2]
      · simp [c0, c1, c2]

/-- **The rotated point** `z (-i)^q` at scale `2^E`. -/
theorem rot : ((G (o + 4) : ℤ) : ℚ) = (rotQuad (quadrant z) z).re * 2 ^ E ∧
    ((G (o + 5) : ℤ) : ℚ) = (rotQuad (quadrant z) z).im * 2 ^ E ∧
    (G (o + 4)).natAbs ≤ 2 ^ M ∧ (G (o + 5)).natAbs ≤ 2 ^ M := by
  have h4 := A.at_ (u := 4) (by unfold nA; omega)
  have h5 := A.at_ (u := 5) (by unfold nA; omega)
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl] at h4
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl] at h5
  simp only [eval] at h4 h5
  obtain ⟨a0, a1, a2, a3⟩ := A.quad
  have hx := A.hx; have hy := A.hy; have bx := A.bx; have by' := A.by'
  have hq := quadrant_le z
  rcases (show quadrant z = 0 ∨ quadrant z = 1 ∨ quadrant z = 2 ∨ quadrant z = 3 by omega)
    with h | h | h | h
  · have e4 : G (o + 4) = G px := by rw [h4, a0, a1, a2, a3, h]; norm_num
    have e5 : G (o + 5) = G py := by rw [h5, a0, a1, a2, a3, h]; norm_num
    rw [e4, e5, h]; simp only [rotQuad]; exact ⟨hx, hy, bx, by'⟩
  · have e4 : G (o + 4) = G py := by rw [h4, a0, a1, a2, a3, h]; norm_num
    have e5 : G (o + 5) = -G px := by rw [h5, a0, a1, a2, a3, h]; norm_num
    rw [e4, e5, h]; simp only [rotQuad, rotNegI]
    exact ⟨hy, by push_cast; rw [hx]; ring, by', by rw [Int.natAbs_neg]; exact bx⟩
  · have e4 : G (o + 4) = -G px := by rw [h4, a0, a1, a2, a3, h]; norm_num
    have e5 : G (o + 5) = -G py := by rw [h5, a0, a1, a2, a3, h]; norm_num
    rw [e4, e5, h]; simp only [rotQuad, rotNegI]
    exact ⟨by push_cast; rw [hx]; ring, by push_cast; rw [hy]; ring,
      by rw [Int.natAbs_neg]; exact bx, by rw [Int.natAbs_neg]; exact by'⟩
  · have e4 : G (o + 4) = -G py := by rw [h4, a0, a1, a2, a3, h]; norm_num
    have e5 : G (o + 5) = G px := by rw [h5, a0, a1, a2, a3, h]; norm_num
    rw [e4, e5, h]; simp only [rotQuad, rotNegI, neg_neg]
    exact ⟨by push_cast; rw [hy]; ring, hx, by rw [Int.natAbs_neg]; exact by', bx⟩

omit A in
theorem mul_bd {x c : ℤ} {a q : ℕ} (hx : x.natAbs ≤ 2 ^ a) (hc : c.natAbs ≤ 2 ^ q) :
    (x * c).natAbs ≤ 2 ^ (a + q) := by
  rw [Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul hx hc

/-- **One bisection step**: the bit is `[Im(w ρ̄) ≥ 0]`, and the new residual is `w ρ̄` or `w`,
at scale `2^{E + (s+1) prec}`. -/
theorem step {s : ℕ} (hs : s < nS b) {w : QC}
    (h1 : ((G (o + 3 * s + 4) : ℤ) : ℚ) = w.re * 2 ^ (E + prec * s))
    (h2 : ((G (o + 3 * s + 5) : ℤ) : ℚ) = w.im * 2 ^ (E + prec * s))
    (h3 : (G (o + 3 * s + 4)).natAbs ≤ 2 ^ (M + (prec + 2) * s))
    (h4 : (G (o + 3 * s + 5)).natAbs ≤ 2 ^ (M + (prec + 2) * s)) :
    G (o + 3 * s + 6) = (if 0 ≤ (w * star (rootQ prec (s + 3))).im then 1 else 0) ∧
      ((G (o + 3 * (s + 1) + 4) : ℤ) : ℚ) = (if 0 ≤ (w * star (rootQ prec (s + 3))).im then
        w * star (rootQ prec (s + 3)) else w).re * 2 ^ (E + prec * (s + 1)) ∧
      ((G (o + 3 * (s + 1) + 5) : ℤ) : ℚ) = (if 0 ≤ (w * star (rootQ prec (s + 3))).im then
        w * star (rootQ prec (s + 3)) else w).im * 2 ^ (E + prec * (s + 1)) ∧
      (G (o + 3 * (s + 1) + 4)).natAbs ≤ 2 ^ (M + (prec + 2) * (s + 1)) ∧
      (G (o + 3 * (s + 1) + 5)).natAbs ≤ 2 ^ (M + (prec + 2) * (s + 1)) := by
  have hb := A.hb
  have hp := A.hprec
  have hs' : s + 2 ≤ b := by unfold nS at hs; omega
  set x := G (o + 3 * s + 4) with hxdef
  set y := G (o + 3 * s + 5) with hydef
  set ρ := rootQ prec (s + 3) with hρ
  have cr := rre_eq prec (s + 3)
  have ci := rim_eq prec (s + 3)
  have bcr : (rre prec (s + 3)).natAbs ≤ 2 ^ (prec + 1) := rre_bd prec hp
  have bci : (rim prec (s + 3)).natAbs ≤ 2 ^ (prec + 1) := rim_bd prec hp
  -- the words of the step
  have e0 := A.at_ (u := 6 + 3 * s) (by unfold nA; omega)
  have e1 := A.at_ (u := 6 + 3 * s + 1) (by unfold nA; omega)
  have e2 := A.at_ (u := 6 + 3 * s + 2) (by unfold nA; omega)
  have d0 : (6 + 3 * s - 6) / 3 = s := by omega
  have m0 : (6 + 3 * s - 6) % 3 = 0 := by omega
  have d1 : (6 + 3 * s + 1 - 6) / 3 = s := by omega
  have m1 : (6 + 3 * s + 1 - 6) % 3 = 1 := by omega
  have d2 : (6 + 3 * s + 2 - 6) / 3 = s := by omega
  have m2 : (6 + 3 * s + 2 - 6) % 3 = 2 := by omega
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by unfold nS at hs ⊢; omega), d0, m0,
    ite_eq_left rfl, show o + (6 + 3 * s) = o + 3 * s + 6 by ring] at e0
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by unfold nS at hs ⊢; omega), d1, m1,
    ite_eq_right (by omega), ite_eq_left rfl, show o + (6 + 3 * s + 1) = o + 3 * (s + 1) + 4 by ring] at e1
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by unfold nS at hs ⊢; omega), d2, m2,
    ite_eq_right (by omega), ite_eq_right (by omega), show o + (6 + 3 * s + 2) = o + 3 * (s + 1) + 5 by ring]
    at e2
  simp only [eval] at e1 e2
  rw [← hxdef, ← hydef] at e1 e2
  -- the bounds
  set a := M + (prec + 2) * s with ha
  have hexp : a + (prec + 1) + 1 ≤ M + (prec + 3) * (b + 1) + 3 := by
    have h7 : (prec + 2) * (s + 1) ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h8 : (prec + 2) * (s + 1) = (prec + 2) * s + prec + 2 := by ring
    omega
  have bA : (y * rre prec (s + 3) - x * rim prec (s + 3)).natAbs ≤ 2 ^ (a + (prec + 1) + 1) := by
    have k1 := mul_bd h4 bcr; have k2 := mul_bd h3 bci
    have := Int.natAbs_sub_le (y * rre prec (s + 3)) (x * rim prec (s + 3))
    rw [pow_succ]; omega
  have bB : (x * rre prec (s + 3) + y * rim prec (s + 3)).natAbs ≤ 2 ^ (a + (prec + 1) + 1) := by
    have k1 := mul_bd h3 bcr; have k2 := mul_bd h4 bci
    have := Int.natAbs_add_le (x * rre prec (s + 3)) (y * rim prec (s + 3))
    rw [pow_succ]; omega
  have rA : InRange W ((sub (mul (var (o + 3 * s + 5)) (cst (rre prec (s + 3))))
      (mul (var (o + 3 * s + 4)) (cst (rim prec (s + 3))))).eval G) :=
    A.inR (by
      simp only [eval]; rw [← hxdef, ← hydef]
      exact bA.trans (Nat.pow_le_pow_right (by norm_num) hexp))
  -- the condition
  have hS : (0 : ℚ) < 2 ^ (E + prec * s + prec) := by positivity
  have eIm : ((y * rre prec (s + 3) - x * rim prec (s + 3) : ℤ) : ℚ) =
      (w * star ρ).im * 2 ^ (E + prec * s + prec) := by
    push_cast; rw [h1, h2, cr, ci]; simp only [QC.mul_im, QC.star_re, QC.star_im, pow_add]; ring
  have eRe : ((x * rre prec (s + 3) + y * rim prec (s + 3) : ℤ) : ℚ) =
      (w * star ρ).re * 2 ^ (E + prec * s + prec) := by
    push_cast; rw [h1, h2, cr, ci]; simp only [QC.mul_re, QC.star_re, QC.star_im, pow_add]; ring
  have hc : 0 ≤ y * rre prec (s + 3) - x * rim prec (s + 3) ↔ 0 ≤ (w * star ρ).im := by
    constructor
    · intro h
      have : (0 : ℚ) ≤ ((y * rre prec (s + 3) - x * rim prec (s + 3) : ℤ) : ℚ) := by exact_mod_cast h
      rw [eIm] at this; exact nonneg_of_mul_nonneg_left this hS
    · intro h
      have : (0 : ℚ) ≤ (w * star ρ).im * 2 ^ (E + prec * s + prec) := mul_nonneg h hS.le
      rw [← eIm] at this; exact_mod_cast this
  have escale : E + prec * (s + 1) = E + prec * s + prec := by ring
  have eexp : M + (prec + 2) * (s + 1) = a + (prec + 1) + 1 := by rw [ha]; ring
  by_cases cw : 0 ≤ (w * star ρ).im
  · have hbit : G (o + 3 * s + 6) = 1 := by
      rw [e0, geZ_one rA (by simp only [eval]; rw [← hxdef, ← hydef]; exact hc.2 cw)]
    simp only [ite_eq_left cw]
    refine ⟨hbit, ?_, ?_, ?_, ?_⟩
    · rw [e1, hbit, escale]; push_cast; rw [← eRe]; push_cast; ring
    · rw [e2, hbit, escale]; push_cast; rw [← eIm]; push_cast; ring
    · rw [e1, hbit, eexp]; simpa using bB
    · rw [e2, hbit, eexp]; simpa using bA
  · have hbit : G (o + 3 * s + 6) = 0 := by
      rw [e0, geZ_zero rA (by
        simp only [eval]; rw [← hxdef, ← hydef]; by_contra hh; push Not at hh; exact cw (hc.1 hh))]
    simp only [ite_eq_right cw]
    refine ⟨hbit, ?_, ?_, ?_, ?_⟩
    · rw [e1, hbit, escale]; push_cast; rw [h1, pow_add]; ring
    · rw [e2, hbit, escale]; push_cast; rw [h2, pow_add]; ring
    · rw [e1, hbit, eexp]
      have : (x * 2 ^ prec).natAbs ≤ 2 ^ (a + prec) := mul_bd h3 (by simp)
      have h5 : 2 ^ (a + prec) ≤ 2 ^ (a + (prec + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this.trans h5
    · rw [e2, hbit, eexp]
      have : (y * 2 ^ prec).natAbs ≤ 2 ^ (a + prec) := mul_bd h4 (by simp)
      have h5 : 2 ^ (a + prec) ≤ 2 ^ (a + (prec + 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this.trans h5

/-- **The bisection**: the bits of the steps from `s` on, weighted, are `bisect` of the residual
of step `s`. -/
theorem bis : ∀ (r s : ℕ) (w : QC), s + r = nS b →
    ((G (o + 3 * s + 4) : ℤ) : ℚ) = w.re * 2 ^ (E + prec * s) →
    ((G (o + 3 * s + 5) : ℤ) : ℚ) = w.im * 2 ^ (E + prec * s) →
    (G (o + 3 * s + 4)).natAbs ≤ 2 ^ (M + (prec + 2) * s) →
    (G (o + 3 * s + 5)).natAbs ≤ 2 ^ (M + (prec + 2) * s) →
    ∑ i ∈ Finset.range r, G (o + 3 * (s + i) + 6) * 2 ^ (r - 1 - i) =
      (bisect prec (b + 1) r w : ℤ)
  | 0, s, w, _, _, _, _, _ => by simp [bisect]
  | r + 1, s, w, hsr, h1, h2, h3, h4 => by
    have hs : s < nS b := by omega
    obtain ⟨hbit, n1, n2, n3, n4⟩ := A.step hs h1 h2 h3 h4
    have ih := bis r (s + 1) _ (by omega) n1 n2 n3 n4
    rw [Finset.sum_range_succ', bisect]
    have hK : b + 1 - r = s + 3 := by unfold nS at hsr; omega
    rw [hK]
    have e : ∀ i ∈ Finset.range r, G (o + 3 * (s + (i + 1)) + 6) * 2 ^ (r + 1 - 1 - (i + 1)) =
        G (o + 3 * (s + 1 + i) + 6) * 2 ^ (r - 1 - i) := by
      intro i _
      rw [show s + (i + 1) = s + 1 + i by ring, show r + 1 - 1 - (i + 1) = r - 1 - i by omega]
    rw [Finset.sum_congr rfl e, ih, show o + 3 * (s + 0) + 6 = o + 3 * s + 6 by ring,
      show r + 1 - 1 - 0 = r by omega, hbit]
    split_ifs <;> push_cast <;> ring

/-- **The floor residue**: the word `F` is `angleFloor prec (b + 1) z`. -/
theorem floor_val : G (o + 6 + 3 * nS b) = (angleFloor prec (b + 1) z : ℤ) := by
  have hb := A.hb
  have h := A.at_ (u := 6 + 3 * nS b) (by unfold nA; omega)
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl,
    show o + (6 + 3 * nS b) = o + 6 + 3 * nS b by ring] at h
  rw [h]
  simp only [eval]
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  simp only [Function.comp_apply, eval]
  obtain ⟨a0, a1, a2, a3⟩ := A.quad
  obtain ⟨r1, r2, r3, r4⟩ := A.rot
  have hbis := A.bis (nS b) 0 (rotQuad (quadrant z) z) (by omega)
    (by simpa using r1) (by simpa using r2) (by simpa using r3) (by simpa using r4)
  simp only [Nat.zero_add] at hbis
  rw [hbis, a1, a2, a3]
  unfold angleFloor
  rw [show b + 1 - 2 = nS b by unfold nS; omega, show nS b = b - 1 from rfl]
  have hq := quadrant_le z
  push_cast
  rcases (show quadrant z = 0 ∨ quadrant z = 1 ∨ quadrant z = 2 ∨ quadrant z = 3 by omega)
    with hq | hq | hq | hq <;> rw [hq] <;> norm_num

/-- **The phase residue**: the last word is `angleIdx prec b z`. -/
theorem idx : G (o + 7 + 3 * nS b) = (angleIdx prec b z : ℤ) := by
  have h := A.at_ (u := 7 + 3 * nS b) (by unfold nA; omega)
  rw [angE, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    show o + (7 + 3 * nS b) = o + 7 + 3 * nS b by ring] at h
  rw [h]
  simp only [eval]
  rw [A.floor_val]
  unfold angleIdx
  set N := angleFloor prec (b + 1) z + 1 with hN
  have e1 : ((angleFloor prec (b + 1) z : ℤ) + 1) / 2 ^ 1 = ((N / 2 : ℕ) : ℤ) := by
    rw [hN]; push_cast; rfl
  have e2 : ((angleFloor prec (b + 1) z : ℤ) + 1) / 2 ^ (b + 1) = ((N / 2 / 2 ^ b : ℕ) : ℤ) := by
    rw [hN, Nat.div_div_eq_div_mul, ← pow_succ']; push_cast; rfl
  rw [e1, e2, show ((2 : ℤ) ^ b) = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl, Prm.sub_mul_div]

/-- **The residuals of all steps** are represented, with their bounds. -/
theorem res : ∀ s ≤ nS b, ∃ w : QC,
    ((G (o + 3 * s + 4) : ℤ) : ℚ) = w.re * 2 ^ (E + prec * s) ∧
    ((G (o + 3 * s + 5) : ℤ) : ℚ) = w.im * 2 ^ (E + prec * s) ∧
    (G (o + 3 * s + 4)).natAbs ≤ 2 ^ (M + (prec + 2) * s) ∧
    (G (o + 3 * s + 5)).natAbs ≤ 2 ^ (M + (prec + 2) * s)
  | 0, _ => by
    obtain ⟨r1, r2, r3, r4⟩ := A.rot
    exact ⟨_, by simpa using r1, by simpa using r2, by simpa using r3, by simpa using r4⟩
  | s + 1, hs => by
    obtain ⟨w, h1, h2, h3, h4⟩ := res s (by omega)
    obtain ⟨-, n1, n2, n3, n4⟩ := A.step (by omega) h1 h2 h3 h4
    exact ⟨_, n1, n2, n3, n4⟩

theorem bit01 {s : ℕ} (hs : s < nS b) : 0 ≤ G (o + 3 * s + 6) ∧ G (o + 3 * s + 6) ≤ 1 := by
  obtain ⟨w, h1, h2, h3, h4⟩ := A.res s hs.le
  obtain ⟨hb, -⟩ := A.step hs h1 h2 h3 h4
  rw [hb]; split_ifs <;> norm_num

theorem quad01 {k : ℕ} (hk : k < 4) : 0 ≤ G (o + k) ∧ G (o + k) ≤ 1 := by
  obtain ⟨a0, a1, a2, a3⟩ := A.quad
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with h | h | h | h <;> subst h
  · rw [Nat.add_zero, a0]; split_ifs <;> norm_num
  · rw [a1]; split_ifs <;> norm_num
  · rw [a2]; split_ifs <;> norm_num
  · rw [a3]; split_ifs <;> norm_num

omit A in
theorem bisect_lt (B : ℕ) : ∀ (r : ℕ) (w : QC), bisect prec B r w < 2 ^ r
  | 0, _ => by simp [bisect]
  | r + 1, w => by
    rw [bisect]; have := bisect_lt B r; rw [pow_succ]
    split_ifs
    · have := this (w * star (rootQ prec (B - r))); omega
    · have := this w; omega

theorem floor_bd : 0 ≤ G (o + 6 + 3 * nS b) ∧ G (o + 6 + 3 * nS b) ≤ 2 ^ (b + 1) := by
  rw [A.floor_val]
  refine ⟨by positivity, ?_⟩
  have hb := A.hb
  have h1 := quadrant_le z
  have h2 := bisect_lt (prec := prec) (b + 1) (b + 1 - 2) (rotQuad (quadrant z) z)
  have h3 : quadrant z * 2 ^ (b + 1 - 2) ≤ 3 * 2 ^ (b + 1 - 2) := Nat.mul_le_mul_right _ h1
  have h4 : 2 ^ (b + 1) = 4 * 2 ^ (b + 1 - 2) := by
    have e : b + 1 = (b + 1 - 2) + 2 := by omega
    calc 2 ^ (b + 1) = 2 ^ ((b + 1 - 2) + 2) := by rw [← e]
      _ = 4 * 2 ^ (b + 1 - 2) := by rw [pow_add]; ring
  have : angleFloor prec (b + 1) z ≤ 2 ^ (b + 1) := by unfold angleFloor; omega
  exact_mod_cast this

end AIn

/-! ### Ranges and size -/

/-- The variable bounds of the angle block. -/
structure AB (px py o M : ℕ) (B : ℕ → ℕ) : Prop where
  bx : B px ≤ 2 ^ M
  by' : B py ≤ 2 ^ M
  q : ∀ k < 4, B (o + k) ≤ 1
  r : ∀ s ≤ nS b, B (o + 3 * s + 4) ≤ 2 ^ (M + (prec + 2) * s) ∧
    B (o + 3 * s + 5) ≤ 2 ^ (M + (prec + 2) * s)
  bit : ∀ s < nS b, B (o + 3 * s + 6) ≤ 1
  F : B (o + 6 + 3 * nS b) ≤ 2 ^ (b + 1)

theorem AIn.ab {px py o : ℕ} {G : ℕ → ℤ} {z : QC} {E M : ℕ} (A : AIn W prec b px py o G z E M) :
    AB prec b px py o M fun u => (G u).natAbs := by
  refine ⟨A.bx, A.by', fun k hk => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := A.quad01 hk; omega
  · obtain ⟨w, -, -, h3, h4⟩ := A.res s hs; exact ⟨h3, h4⟩
  · obtain ⟨h0, h1⟩ := A.bit01 hs; omega
  · obtain ⟨h0, h1⟩ := A.floor_bd
    have : ((G (o + 6 + 3 * nS b)).natAbs : ℤ) ≤ ((2 ^ (b + 1) : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs, abs_of_nonneg h0]; push_cast; exact h1
    exact_mod_cast this

set_option maxHeartbeats 1600000 in
/-- **The static bounds of the angle block.** -/
theorem MO_ang {px py o M : ℕ} {B : ℕ → ℕ} (hB : AB prec b px py o M B) (hp : 7 ≤ prec)
    (hb : 1 ≤ b) (hW : 2 * M + (prec + 3) * (b + 1) + 8 < W - 1) {u : ℕ} (hu : u < nA b) :
    MO B W (angE W prec b px py o u) (2 ^ (2 * M + (prec + 3) * (b + 1) + 8)) := by
  set Z := 2 ^ (2 * M + (prec + 3) * (b + 1) + 8) with hZ
  have hZS : Z < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) hW
  have hS : ∀ {N : ℕ}, N ≤ Z → N < 2 ^ (W - 1) := fun h => lt_of_le_of_lt h hZS
  have hA1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hAA : 8 * (2 ^ M * 2 ^ M) ≤ Z := by
    rw [← pow_add, hZ, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAZ : 4 * 2 ^ M ≤ Z := by
    have : 2 ^ M ≤ 2 ^ M * 2 ^ M := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hu' : u < 8 + 3 * (b - 1) := hu
  -- the generic shapes
  have hv : ∀ {v N : ℕ}, B v ≤ N → N ≤ Z → MO B W (var v) N := fun h hN => MO.var' h (hS hN)
  unfold angE
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  · unfold geZ
    exact MO.mono (MO.mul' (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
      (MO.sar' (MO.sub' (hv hB.bx (by omega)) (MO.cst' (N := 1) (by simp) (hS (by omega)))
        (hS (by omega))) _) (hS (by omega)))
      (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega))) (MO.sar' (hv hB.by' (by omega)) _)
        (hS (by omega))) (hS (by nlinarith))) (by nlinarith)
  · unfold geZ
    exact MO.mono (MO.mul' (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
      (MO.sar' (MO.sub' (MO.cst' (N := 0) (by simp) (hS (by omega))) (hv hB.bx (by omega))
        (hS (by omega))) _) (hS (by omega)))
      (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
        (MO.sar' (MO.sub' (hv hB.by' (by omega)) (MO.cst' (N := 1) (by simp) (hS (by omega)))
          (hS (by omega))) _) (hS (by omega))) (hS (by nlinarith))) (by nlinarith)
  · unfold geZ
    exact MO.mono (MO.mul' (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
      (MO.sar' (MO.sub' (MO.cst' (N := 1) (by simp) (hS (by omega))) (hv hB.bx (by omega))
        (hS (by omega))) _) (hS (by omega)))
      (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
        (MO.sar' (MO.sub' (MO.cst' (N := 0) (by simp) (hS (by omega))) (hv hB.by' (by omega))
          (hS (by omega))) _) (hS (by omega))) (hS (by nlinarith))) (by nlinarith)
  · exact MO.mono (MO.sub' (MO.cst' (N := 1) (by simp) (hS (by omega)))
      (MO.add' (hv (hB.q 0 (by omega)) (by omega)) (MO.add' (hv (hB.q 1 (by omega)) (by omega))
        (hv (hB.q 2 (by omega)) (by omega)) (hS (by omega))) (hS (by omega))) (hS (by omega)))
      (by omega)
  · have q0 := hB.q 0 (by omega); have q1 := hB.q 1 (by omega)
    have q2 := hB.q 2 (by omega); have q3 := hB.q 3 (by omega)
    rw [Nat.add_zero] at q0
    exact MO.mono (MO.add' (MO.mul' (MO.sub' (hv q0 (by omega)) (hv q2 (by omega)) (hS (by omega)))
        (hv hB.bx (by omega)) (hS (by omega)))
      (MO.mul' (MO.sub' (hv q1 (by omega)) (hv q3 (by omega)) (hS (by omega)))
        (hv hB.by' (by omega)) (hS (by omega))) (hS (by omega))) (by omega)
  · have q0 := hB.q 0 (by omega); have q1 := hB.q 1 (by omega)
    have q2 := hB.q 2 (by omega); have q3 := hB.q 3 (by omega)
    rw [Nat.add_zero] at q0
    exact MO.mono (MO.add' (MO.mul' (MO.sub' (hv q0 (by omega)) (hv q2 (by omega)) (hS (by omega)))
        (hv hB.by' (by omega)) (hS (by omega)))
      (MO.mul' (MO.sub' (hv q3 (by omega)) (hv q1 (by omega)) (hS (by omega)))
        (hv hB.bx (by omega)) (hS (by omega))) (hS (by omega))) (by omega)
  · -- the bit of a step
    set t := (u - 6) / 3 with ht
    have hts : t < nS b := by omega
    have hr := hB.r t hts.le
    have bcr : (rre prec (t + 3)).natAbs ≤ 2 ^ (prec + 1) := rre_bd prec hp
    have bci : (rim prec (t + 3)).natAbs ≤ 2 ^ (prec + 1) := rim_bd prec hp
    set a := 2 ^ (M + (prec + 2) * t) with ha
    have haR : a * 2 ^ (prec + 1) * 4 ≤ Z := by
      rw [ha, ← pow_add, hZ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have : (prec + 2) * t ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
      have : (prec + 2) * (t + 1) ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
      have e : (prec + 2) * (t + 1) = (prec + 2) * t + prec + 2 := by ring
      omega
    have h1a : 1 ≤ a := Nat.one_le_two_pow
    have hR1 : 1 ≤ 2 ^ (prec + 1) := Nat.one_le_two_pow
    have haR1 : a ≤ a * 2 ^ (prec + 1) := Nat.le_mul_of_pos_right _ hR1
    have hR2 : 2 ^ (prec + 1) ≤ a * 2 ^ (prec + 1) := Nat.le_mul_of_pos_left _ h1a
    unfold geZ
    exact MO.mono (MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega)))
      (MO.sar' (MO.sub' (MO.mul' (hv hr.2 (by omega)) (MO.cst' bcr (hS (by omega))) (hS (by omega)))
        (MO.mul' (hv hr.1 (by omega)) (MO.cst' bci (hS (by omega))) (hS (by omega)))
        (hS (by omega))) _) (hS (by omega))) (by omega)
  · -- the new real part
    set t := (u - 6) / 3 with ht
    have hts : t < nS b := by omega
    have hr := hB.r t hts.le
    have hbit := hB.bit t hts
    have bcr : (rre prec (t + 3)).natAbs ≤ 2 ^ (prec + 1) := rre_bd prec hp
    have bci : (rim prec (t + 3)).natAbs ≤ 2 ^ (prec + 1) := rim_bd prec hp
    set a := 2 ^ (M + (prec + 2) * t) with ha
    have haR : a * 2 ^ (prec + 1) * 4 ≤ Z := by
      rw [ha, ← pow_add, hZ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have : (prec + 2) * (t + 1) ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
      have e : (prec + 2) * (t + 1) = (prec + 2) * t + prec + 2 := by ring
      omega
    have h1a : 1 ≤ a := Nat.one_le_two_pow
    have hR1 : 1 ≤ 2 ^ (prec + 1) := Nat.one_le_two_pow
    have haR1 : a ≤ a * 2 ^ (prec + 1) := Nat.le_mul_of_pos_right _ hR1
    have hR2 : 2 ^ (prec + 1) ≤ a * 2 ^ (prec + 1) := Nat.le_mul_of_pos_left _ h1a
    have hp2 : (2 : ℤ) ^ prec = ((2 ^ prec : ℕ) : ℤ) := by push_cast; rfl
    have hpp : 2 ^ prec ≤ 2 ^ (prec + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hap : a * 2 ^ prec ≤ a * 2 ^ (prec + 1) := Nat.mul_le_mul_left _ hpp
    have m1 : MO B W (mul (var (o + 3 * t + 4)) (cst (rre prec (t + 3)))) (a * 2 ^ (prec + 1)) :=
      MO.mul' (hv hr.1 (by omega)) (MO.cst' bcr (hS (by omega))) (hS (by omega))
    have m2 : MO B W (mul (var (o + 3 * t + 5)) (cst (rim prec (t + 3)))) (a * 2 ^ (prec + 1)) :=
      MO.mul' (hv hr.2 (by omega)) (MO.cst' bci (hS (by omega))) (hS (by omega))
    have m3 := MO.add' m1 m2 (hS (by omega))
    have m4 := MO.mul' (hv (N := 1) hbit (by omega)) m3 (hS (by omega))
    have m5 : MO B W (sub (cst 1) (var (o + 3 * t + 6))) (1 + 1) :=
      MO.sub' (MO.cst' (N := 1) (by simp) (hS (by omega))) (hv hbit (by omega)) (hS (by omega))
    have m6 : MO B W (mul (var (o + 3 * t + 4)) (cst (2 ^ prec))) (a * 2 ^ prec) :=
      MO.mul' (hv hr.1 (by omega)) (MO.cst' (by rw [hp2, Int.natAbs_natCast]) (hS (by omega)))
        (hS (by omega))
    have m7 := MO.mul' m5 m6 (hS (by omega))
    exact MO.mono (MO.add' m4 m7 (hS (by omega))) (by omega)
  · -- the new imaginary part
    set t := (u - 6) / 3 with ht
    have hts : t < nS b := by omega
    have hr := hB.r t hts.le
    have hbit := hB.bit t hts
    have bcr : (rre prec (t + 3)).natAbs ≤ 2 ^ (prec + 1) := rre_bd prec hp
    have bci : (rim prec (t + 3)).natAbs ≤ 2 ^ (prec + 1) := rim_bd prec hp
    set a := 2 ^ (M + (prec + 2) * t) with ha
    have haR : a * 2 ^ (prec + 1) * 4 ≤ Z := by
      rw [ha, ← pow_add, hZ, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
      apply Nat.pow_le_pow_right (by norm_num)
      have : (prec + 2) * (t + 1) ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul (by omega) (by omega)
      have e : (prec + 2) * (t + 1) = (prec + 2) * t + prec + 2 := by ring
      omega
    have h1a : 1 ≤ a := Nat.one_le_two_pow
    have hR1 : 1 ≤ 2 ^ (prec + 1) := Nat.one_le_two_pow
    have haR1 : a ≤ a * 2 ^ (prec + 1) := Nat.le_mul_of_pos_right _ hR1
    have hR2 : 2 ^ (prec + 1) ≤ a * 2 ^ (prec + 1) := Nat.le_mul_of_pos_left _ h1a
    have hp2 : (2 : ℤ) ^ prec = ((2 ^ prec : ℕ) : ℤ) := by push_cast; rfl
    have hpp : 2 ^ prec ≤ 2 ^ (prec + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hap : a * 2 ^ prec ≤ a * 2 ^ (prec + 1) := Nat.mul_le_mul_left _ hpp
    have m1 : MO B W (mul (var (o + 3 * t + 5)) (cst (rre prec (t + 3)))) (a * 2 ^ (prec + 1)) :=
      MO.mul' (hv hr.2 (by omega)) (MO.cst' bcr (hS (by omega))) (hS (by omega))
    have m2 : MO B W (mul (var (o + 3 * t + 4)) (cst (rim prec (t + 3)))) (a * 2 ^ (prec + 1)) :=
      MO.mul' (hv hr.1 (by omega)) (MO.cst' bci (hS (by omega))) (hS (by omega))
    have m3 : MO B W (sub (mul (var (o + 3 * t + 5)) (cst (rre prec (t + 3))))
        (mul (var (o + 3 * t + 4)) (cst (rim prec (t + 3)))))
        (a * 2 ^ (prec + 1) + a * 2 ^ (prec + 1)) := MO.sub' m1 m2 (hS (by omega))
    have hb1 : MO B W (var (o + 3 * t + 6)) 1 := hv hbit (by omega)
    have m4 : MO B W (mul (var (o + 3 * t + 6)) (sub (mul (var (o + 3 * t + 5))
        (cst (rre prec (t + 3)))) (mul (var (o + 3 * t + 4)) (cst (rim prec (t + 3))))))
        (1 * (a * 2 ^ (prec + 1) + a * 2 ^ (prec + 1))) := MO.mul' hb1 m3 (hS (by omega))
    have m5 : MO B W (sub (cst 1) (var (o + 3 * t + 6))) (1 + 1) :=
      MO.sub' (MO.cst' (N := 1) (by simp) (hS (by omega))) (hv hbit (by omega)) (hS (by omega))
    have m6 : MO B W (mul (var (o + 3 * t + 5)) (cst (2 ^ prec))) (a * 2 ^ prec) :=
      MO.mul' (hv hr.2 (by omega)) (MO.cst' (by rw [hp2, Int.natAbs_natCast]) (hS (by omega)))
        (hS (by omega))
    have m7 := MO.mul' m5 m6 (hS (by omega))
    exact MO.mono (MO.add' m4 m7 (hS (by omega))) (by omega)
  · -- the floor
    have hbig : 10 * (b + 1) ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul_right _ (by omega)
    have hbZ : 2 ^ (2 * b + 4) ≤ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 2 ^ (2 * b + 4) = 2 * 2 ^ (2 * b + 3) := by rw [pow_succ]; ring
    have hb1 : 2 ^ (b - 1) * 8 ≤ 2 ^ (2 * b + 3) := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnS2 : 2 ^ nS b ≤ 2 ^ (2 * b + 3) := Nat.pow_le_pow_right (by norm_num) (by unfold nS; omega)
    have hnS : nS b * (1 * 2 ^ nS b) ≤ 2 ^ (2 * b + 3) := by
      rw [one_mul]
      have h1 : nS b < 2 ^ nS b := Nat.lt_two_pow_self
      have h2 : nS b * 2 ^ nS b ≤ 2 ^ nS b * 2 ^ nS b := Nat.mul_le_mul_right _ h1.le
      rw [← pow_add] at h2
      exact h2.trans (Nat.pow_le_pow_right (by norm_num) (by unfold nS; omega))
    have hq1 := hB.q 1 (by omega); have hq2 := hB.q 2 (by omega); have hq3 := hB.q 3 (by omega)
    have hsum : MO B W (sumE ((List.range (nS b)).map fun s =>
        mul (var (o + 3 * s + 6)) (cst (2 ^ (nS b - 1 - s))))) (nS b * (1 * 2 ^ nS b)) :=
      MO.sumE_range (fun s hs => MO.mul' (hv (hB.bit s hs) (by omega))
        (MO.cst' (by
          rw [show ((2 : ℤ) ^ (nS b - 1 - s)) = ((2 ^ (nS b - 1 - s) : ℕ) : ℤ) by push_cast; rfl,
            Int.natAbs_natCast]
          exact Nat.pow_le_pow_right (by norm_num) (by omega)) (hS (by omega)))
        (hS (by omega))) (hS (by omega))
    have c1 : ((2 : ℤ) ^ (b - 1)).natAbs = 2 ^ (b - 1) := by
      rw [show ((2 : ℤ) ^ (b - 1)) = ((2 ^ (b - 1) : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    have c2 : ((2 : ℤ) * 2 ^ (b - 1)).natAbs = 2 * 2 ^ (b - 1) := by
      rw [show ((2 : ℤ) * 2 ^ (b - 1)) = ((2 * 2 ^ (b - 1) : ℕ) : ℤ) by push_cast; rfl,
        Int.natAbs_natCast]
    have c3 : ((3 : ℤ) * 2 ^ (b - 1)).natAbs = 3 * 2 ^ (b - 1) := by
      rw [show ((3 : ℤ) * 2 ^ (b - 1)) = ((3 * 2 ^ (b - 1) : ℕ) : ℤ) by push_cast; rfl,
        Int.natAbs_natCast]
    have m1 : MO B W (mul (var (o + 1)) (cst (2 ^ (b - 1)))) (1 * 2 ^ (b - 1)) :=
      MO.mul' (hv hq1 (by omega)) (MO.cst' c1.le (hS (by omega))) (hS (by omega))
    have m2 : MO B W (mul (var (o + 2)) (cst (2 * 2 ^ (b - 1)))) (1 * (2 * 2 ^ (b - 1))) :=
      MO.mul' (hv hq2 (by omega)) (MO.cst' c2.le (hS (by omega))) (hS (by omega))
    have m3 : MO B W (mul (var (o + 3)) (cst (3 * 2 ^ (b - 1)))) (1 * (3 * 2 ^ (b - 1))) :=
      MO.mul' (hv hq3 (by omega)) (MO.cst' c3.le (hS (by omega))) (hS (by omega))
    have m4 := MO.add' m2 m3 (hS (by omega))
    have m5 := MO.add' m1 m4 (hS (by omega))
    exact MO.mono (MO.add' m5 hsum (hS (by omega))) (by omega)
  · -- the residue
    have hF := hB.F
    have hbig : 10 * (b + 1) ≤ (prec + 3) * (b + 1) := Nat.mul_le_mul_right _ (by omega)
    have hbZ : 2 ^ (2 * b + 3) ≤ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hK : 2 ^ (b + 1) + 1 ≤ 2 ^ (b + 2) := by
      have e1 : 2 ^ (b + 2) = 2 * 2 ^ (b + 1) := by rw [pow_succ]; ring
      have := Nat.one_le_two_pow (n := b + 1); omega
    have hK2 : 2 ^ b * (2 ^ (b + 1) + 1) ≤ 2 ^ (2 * b + 2) := by
      calc 2 ^ b * (2 ^ (b + 1) + 1) ≤ 2 ^ b * 2 ^ (b + 2) := Nat.mul_le_mul_left _ hK
        _ = 2 ^ (2 * b + 2) := by rw [← pow_add]; ring_nf
    have hK3 : 2 ^ (b + 2) ≤ 2 ^ (2 * b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ (2 * b + 3) = 2 * 2 ^ (2 * b + 2) := by rw [pow_succ]; ring
    have hb2 : 2 ^ b ≤ 2 ^ (2 * b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb3 : 2 ^ (b + 1) ≤ 2 ^ (b + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hc : ((2 : ℤ) ^ b).natAbs = 2 ^ b := by
      rw [show ((2 : ℤ) ^ b) = ((2 ^ b : ℕ) : ℤ) by push_cast; rfl, Int.natAbs_natCast]
    have hFv : MO B W (var (o + 6 + 3 * nS b)) (2 ^ (b + 1)) := hv hF (by omega)
    have hadd : MO B W (add (var (o + 6 + 3 * nS b)) (cst 1)) (2 ^ (b + 1) + 1) :=
      MO.add' hFv (MO.cst' (N := 1) (by simp) (hS (by omega))) (hS (by omega))
    have hmul : MO B W (mul (cst (2 ^ b)) (sar (add (var (o + 6 + 3 * nS b)) (cst 1)) (b + 1)))
        (2 ^ b * (2 ^ (b + 1) + 1)) :=
      MO.mul' (MO.cst' hc.le (hS (by omega))) (MO.sar' hadd (b + 1)) (hS (by omega))
    exact MO.mono (MO.sub' (MO.sar' hadd 1) hmul (hS (by omega))) (by omega)

/-- **The angle block is in range** at its inputs. -/
theorem AIn.allIn {px py o : ℕ} {G : ℕ → ℤ} {z : QC} {E M : ℕ} (A : AIn W prec b px py o G z E M)
    (hW : 2 * M + (prec + 3) * (b + 1) + 8 < W - 1) :
    ∀ ex ∈ Ang W prec b px py o, ex.AllIn W G := by
  intro ex he
  obtain ⟨u, rfl⟩ := List.mem_ofFn.1 he
  exact allIn_of_MO (MO_ang W prec b A.ab A.hprec A.hb hW u.2)

/-- Every expression of the angle block has at most `3b + 20` nodes. -/
theorem size_angE (px py o u : ℕ) : (angE W prec b px py o u).size ≤ 3 * b + 20 := by
  have hs := SelC.Par.size_sumE_range (m := nS b) (c := 2)
    (f := fun s => mul (var (o + 3 * s + 6)) (cst (2 ^ (nS b - 1 - s)))) fun _ _ => by simp [size]
  have hn : nS b = b - 1 := rfl
  unfold angE
  split_ifs
  all_goals simp only [size, size_geZ]
  all_goals omega

/-- **The size of the angle block**: at most `(3b + 8)(3b + 20)` nodes. -/
theorem letsSize_Ang (px py o : ℕ) : letsSize (Ang W prec b px py o) ≤ (3 * b + 8) * (3 * b + 20) := by
  have h1 := letsSize_ofFn_le (f := fun u : Fin (nA b) => angE W prec b px py o u)
    fun u => size_angE W prec b px py o u
  have h2 : nA b ≤ 3 * b + 8 := by
    have : nA b = 8 + 3 * (b - 1) := rfl
    omega
  calc letsSize (Ang W prec b px py o) ≤ nA b * (3 * b + 20) := h1
    _ ≤ (3 * b + 8) * (3 * b + 20) := Nat.mul_le_mul_right _ h2

end AngC

end LinearQuerySynthesis
