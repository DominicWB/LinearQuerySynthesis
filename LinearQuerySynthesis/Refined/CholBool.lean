/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.CholRange

/-!
# The Boolean circuit of the fixed-point Cholesky solve

* `prog_allIn_pre`: under `Ranges`, positive pivots and nonnegative pivot arguments, every value
  of every entry lies in the word range and every division and square root meets its
  precondition.
* **`chol_circuit`**: the straight-line circuit of the program holds every intended value; it has
  at most `2 + 32W²(4d + 5)(d(2 + 10d) + 20dk)` gates.
-/

open scoped Matrix ComplexConjugate

namespace LinearQuerySynthesis

namespace Refined

namespace CholC

open SLC XC

/-! ### Generic range lemmas -/

theorem inRange_of_abs {W : ℕ} {x : ℤ} (h : |x| < 2 ^ (W - 1)) : InRange W x :=
  ⟨by have := neg_abs_le x; linarith, lt_of_le_of_lt (le_abs_self x) h⟩

theorem two_pow_ge_four {W : ℕ} (hW : 3 ≤ W) : (4 : ℤ) ≤ 2 ^ (W - 1) :=
  calc (4 : ℤ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem inRange_small {W : ℕ} (hW : 3 ≤ W) {x : ℤ} (h : |x| ≤ 2) : InRange W x :=
  inRange_of_abs (by have := two_pow_ge_four hW; linarith)

theorem dotE_allIn {term : ℕ → WExp} {v : ℕ → ℤ} {W : ℕ} {t : ℕ → ℤ} :
    ∀ n, (∀ m < n, (term m).AllIn W v ∧ |(term m).eval v| ≤ t m) →
      ∑ m ∈ Finset.range n, t m < 2 ^ (W - 1) →
      (dotE term n).AllIn W v ∧ |(dotE term n).eval v| ≤ ∑ m ∈ Finset.range n, t m
  | 0, _, _ => ⟨inRange_of_abs (by simp), by simp [dotE, WExp.eval]⟩
  | n + 1, ht, hs => by
    have hnn : 0 ≤ t n := le_trans (abs_nonneg _) (ht n (by omega)).2
    rw [Finset.sum_range_succ] at hs
    obtain ⟨ih1, ih2⟩ := dotE_allIn n (fun m hm => ht m (by omega)) (by linarith)
    have hb : |(dotE term n).eval v + (term n).eval v| ≤ ∑ m ∈ Finset.range n, t m + t n :=
      (abs_add_le _ _).trans (add_le_add ih2 (ht n (by omega)).2)
    refine ⟨?_, by rw [Finset.sum_range_succ]; exact hb⟩
    show (dotE term n).AllIn W v ∧ (term n).AllIn W v ∧
      InRange W ((dotE term n).eval v + (term n).eval v)
    exact ⟨ih1, (ht n (by omega)).1, inRange_of_abs (lt_of_le_of_lt hb hs)⟩

theorem pp_allIn {a b : ℕ} {v : ℕ → ℤ} {W : ℕ} (ha : |v a| < 2 ^ (W - 1))
    (hb : |v b| < 2 ^ (W - 1)) (hab : |v a * v b| < 2 ^ (W - 1)) : (pp a b).AllIn W v := by
  show InRange W (v a) ∧ InRange W (v b) ∧ InRange W (v a * v b)
  exact ⟨inRange_of_abs ha, inRange_of_abs hb, inRange_of_abs hab⟩

/-- A dot-product entry `g - ∑_{m<n} (a_m b_m + c_m e_m)` is in range. -/
theorem dotAdd_allIn {g : WExp} {a b c e : ℕ → ℕ} {v : ℕ → ℤ} {W n : ℕ} {G : ℤ}
    (hg : g.AllIn W v) (hgb : |g.eval v| ≤ G)
    (hf : ∀ m < n, |v (a m)| < 2 ^ (W - 1) ∧ |v (b m)| < 2 ^ (W - 1) ∧
      |v (c m)| < 2 ^ (W - 1) ∧ |v (e m)| < 2 ^ (W - 1))
    (hsum : G + ∑ m ∈ Finset.range n, (|v (a m) * v (b m)| + |v (c m) * v (e m)|) <
      2 ^ (W - 1)) :
    (WExp.sub g (dotE (fun m => .add (pp (a m) (b m)) (pp (c m) (e m))) n)).AllIn W v := by
  have hG : 0 ≤ G := le_trans (abs_nonneg _) hgb
  have hnn : ∀ m, 0 ≤ |v (a m) * v (b m)| + |v (c m) * v (e m)| := fun m => by positivity
  have hone : ∀ m < n, |v (a m) * v (b m)| + |v (c m) * v (e m)| < 2 ^ (W - 1) := by
    intro m hm
    have := Finset.single_le_sum (fun m _ => hnn m) (Finset.mem_range.2 hm)
    linarith
  obtain ⟨h1, h2⟩ := dotE_allIn (term := fun m => .add (pp (a m) (b m)) (pp (c m) (e m)))
    (t := fun m => |v (a m) * v (b m)| + |v (c m) * v (e m)|) n (fun m hm => by
      obtain ⟨fa, fb, fc, fe⟩ := hf m hm
      have h1 := hone m hm
      have hab : |v (a m) * v (b m)| < 2 ^ (W - 1) := by linarith [abs_nonneg (v (c m) * v (e m))]
      have hce : |v (c m) * v (e m)| < 2 ^ (W - 1) := by linarith [abs_nonneg (v (a m) * v (b m))]
      refine ⟨?_, abs_add_le _ _⟩
      show (pp (a m) (b m)).AllIn W v ∧ (pp (c m) (e m)).AllIn W v ∧
        InRange W (v (a m) * v (b m) + v (c m) * v (e m))
      exact ⟨pp_allIn fa fb hab, pp_allIn fc fe hce,
        inRange_of_abs (lt_of_le_of_lt (abs_add_le _ _) h1)⟩) (by linarith)
  show g.AllIn W v ∧ _ ∧ InRange W (g.eval v - _)
  exact ⟨hg, h1, inRange_of_abs (lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add hgb h2)) hsum)⟩

/-- A dot-product entry `g - ∑_{m<n} (a_m b_m - c_m e_m)` is in range. -/
theorem dotSub_allIn {g : WExp} {a b c e : ℕ → ℕ} {v : ℕ → ℤ} {W n : ℕ} {G : ℤ}
    (hg : g.AllIn W v) (hgb : |g.eval v| ≤ G)
    (hf : ∀ m < n, |v (a m)| < 2 ^ (W - 1) ∧ |v (b m)| < 2 ^ (W - 1) ∧
      |v (c m)| < 2 ^ (W - 1) ∧ |v (e m)| < 2 ^ (W - 1))
    (hsum : G + ∑ m ∈ Finset.range n, (|v (a m) * v (b m)| + |v (c m) * v (e m)|) <
      2 ^ (W - 1)) :
    (WExp.sub g (dotE (fun m => .sub (pp (a m) (b m)) (pp (c m) (e m))) n)).AllIn W v := by
  have hG : 0 ≤ G := le_trans (abs_nonneg _) hgb
  have hnn : ∀ m, 0 ≤ |v (a m) * v (b m)| + |v (c m) * v (e m)| := fun m => by positivity
  have hone : ∀ m < n, |v (a m) * v (b m)| + |v (c m) * v (e m)| < 2 ^ (W - 1) := by
    intro m hm
    have := Finset.single_le_sum (fun m _ => hnn m) (Finset.mem_range.2 hm)
    linarith
  obtain ⟨h1, h2⟩ := dotE_allIn (term := fun m => .sub (pp (a m) (b m)) (pp (c m) (e m)))
    (t := fun m => |v (a m) * v (b m)| + |v (c m) * v (e m)|) n (fun m hm => by
      obtain ⟨fa, fb, fc, fe⟩ := hf m hm
      have h1 := hone m hm
      have hab : |v (a m) * v (b m)| < 2 ^ (W - 1) := by linarith [abs_nonneg (v (c m) * v (e m))]
      have hce : |v (c m) * v (e m)| < 2 ^ (W - 1) := by linarith [abs_nonneg (v (a m) * v (b m))]
      refine ⟨?_, abs_sub _ _⟩
      show (pp (a m) (b m)).AllIn W v ∧ (pp (c m) (e m)).AllIn W v ∧
        InRange W (v (a m) * v (b m) - v (c m) * v (e m))
      exact ⟨pp_allIn fa fb hab, pp_allIn fc fe hce,
        inRange_of_abs (lt_of_le_of_lt (abs_sub _ _) h1)⟩) (by linarith)
  show g.AllIn W v ∧ _ ∧ InRange W (g.eval v - _)
  exact ⟨hg, h1, inRange_of_abs (lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add hgb h2)) hsum)⟩

/-- **The signed division is in range and meets its preconditions.** -/
theorem sdivE_allIn {W n p t r : ℕ} {v : ℕ → ℤ} {N P : ℤ} (hW : 3 ≤ W) (hn : v n = N)
    (hp : v p = P) (hP : 1 ≤ P) (hN : |N| < 2 ^ (W - 1))
    (ht : ∀ r < 3, v (t + r) = sdivV W N P r) (hr : r < 4) :
    (sdivE W n p t r).AllIn W v ∧ (sdivE W n p t r).Pre v := by
  have h0 := ht 0 (by norm_num)
  have h1 := ht 1 (by norm_num)
  have h2 := ht 2 (by norm_num)
  rw [add_zero] at h0
  have habs := sdivV_one (P := P) hN
  have hsign := sign_div hN
  have hs01 : N / 2 ^ (W - 1) = 0 ∨ N / 2 ^ (W - 1) = -1 := by rw [hsign]; split_ifs <;> simp
  have hsabs : |N / 2 ^ (W - 1)| ≤ 2 := by rcases hs01 with h | h <;> rw [h] <;> norm_num
  have hsg : 2 * (N / 2 ^ (W - 1)) + 1 = 1 ∨ 2 * (N / 2 ^ (W - 1)) + 1 = -1 := by
    rcases hs01 with h | h <;> rw [h] <;> norm_num
  have hP0 : 0 < P := by omega
  have hq : |N| / P ≤ |N| := Int.ediv_le_self _ (abs_nonneg _)
  have hq0 : 0 ≤ |N| / P := Int.ediv_nonneg (abs_nonneg _) hP0.le
  have hsgnE : (sgnE t).AllIn W v ∧ (sgnE t).eval v = 2 * (N / 2 ^ (W - 1)) + 1 := by
    have hvt : v t = N / 2 ^ (W - 1) := by rw [h0]; rfl
    constructor
    · show (InRange W 2 ∧ InRange W (v t) ∧ InRange W (2 * v t)) ∧ InRange W 1 ∧
        InRange W (2 * v t + 1)
      rw [hvt]
      refine ⟨⟨inRange_small hW (by norm_num), inRange_small hW hsabs,
        inRange_small hW ?_⟩, inRange_small hW (by norm_num), inRange_small hW ?_⟩
      · rcases hs01 with h | h <;> rw [h] <;> norm_num
      · rcases hsg with h | h <;> rw [h] <;> norm_num
    · show 2 * v t + 1 = _
      rw [hvt]
  have hv1 : v (t + 1) = |N| := by rw [h1, habs]
  have hv2 : v (t + 2) = |N| / P := by rw [h2, ← habs]; rfl
  match r, hr with
  | 0, _ =>
    refine ⟨?_, trivial⟩
    show InRange W (v n) ∧ InRange W (v n / 2 ^ (W - 1))
    rw [hn]
    exact ⟨inRange_of_abs hN, inRange_small hW hsabs⟩
  | 1, _ =>
    refine ⟨?_, trivial⟩
    show InRange W (v n) ∧ (sgnE t).AllIn W v ∧ InRange W (v n * (sgnE t).eval v)
    rw [hn, hsgnE.2]
    refine ⟨inRange_of_abs hN, hsgnE.1, ?_⟩
    have : N * (2 * (N / 2 ^ (W - 1)) + 1) = |N| := habs
    rw [this]; exact inRange_of_abs (by rwa [abs_abs])
  | 2, _ =>
    refine ⟨?_, ?_⟩
    · show InRange W (v (t + 1) / v p)
      rw [hv1, hp]
      exact inRange_of_abs (by rw [abs_of_nonneg hq0]; exact lt_of_le_of_lt hq hN)
    · show 0 ≤ v (t + 1) ∧ 1 ≤ v p
      rw [hv1, hp]; exact ⟨abs_nonneg _, hP⟩
  | 3, _ =>
    refine ⟨?_, trivial⟩
    show InRange W (v (t + 2)) ∧ (sgnE t).AllIn W v ∧ InRange W (v (t + 2) * (sgnE t).eval v)
    rw [hv2, hsgnE.2]
    refine ⟨inRange_of_abs (by rw [abs_of_nonneg hq0]; exact lt_of_le_of_lt hq hN), hsgnE.1, ?_⟩
    apply inRange_of_abs
    rcases hsg with h | h <;> rw [h]
    · rw [mul_one, abs_of_nonneg hq0]; exact lt_of_le_of_lt hq hN
    · rw [mul_neg_one, abs_neg, abs_of_nonneg hq0]; exact lt_of_le_of_lt hq hN

/-! ### Every entry in range -/

section Entries

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

theorem Fv_L (G : Good d k f W gr gi br bi) {i m : ℕ} (hmi : m < i) (hi : i < d) :
    Fv d k f W gr gi br bi (lrV d k i m) = Lre d f gr gi i m ∧
      Fv d k f W gr gi br bi (liV d k i m) = Lim d f gr gi i m := by
  obtain ⟨a1, a2⟩ := Fv_lr G hmi hi
  exact ⟨a1.trans (Lre_fin hi (lt_trans hmi hi)).symm, a2.trans (Lim_fin hi (lt_trans hmi hi)).symm⟩

theorem Fv_Y (G : Good d k f W gr gi br bi) {i c : ℕ} (hi : i < d) (hc : c < k) :
    Fv d k f W gr gi br bi (yrV d k i c) = Yre d k f gr gi br bi i c ∧
      Fv d k f W gr gi br bi (yiV d k i c) = Yim d k f gr gi br bi i c := by
  obtain ⟨a1, a2⟩ := Fv_yr G hi hc
  exact ⟨a1.trans (Yre_fin hi hc).symm, a2.trans (Yim_fin hi hc).symm⟩

theorem Fv_X (G : Good d k f W gr gi br bi) {i c : ℕ} (hi : i < d) (hc : c < k) :
    Fv d k f W gr gi br bi (xrV d k i c) = Xre d k f gr gi br bi i c ∧
      Fv d k f W gr gi br bi (xiV d k i c) = Xim d k f gr gi br bi i c := by
  obtain ⟨a1, a2⟩ := Fv_xr G hi hc
  exact ⟨a1.trans (Xre_fin hi hc).symm, a2.trans (Xim_fin hi hc).symm⟩

theorem le_of_sum_bound {g S B : ℤ} (hS : 0 ≤ S) (h : |g| + S < B) : |g| < B := by linarith

theorem row_allIn (G : Good d k f W gr gi br bi) (R : Ranges d k f W gr gi br bi) {i j s : ℕ}
    (hi : i < d) (hj : j < d) (hs : s < 10) :
    (rowE d k W i j s).AllIn W (Fv d k f W gr gi br bi) ∧
      (rowE d k W i j s).Pre (Fv d k f W gr gi br bi) := by
  unfold rowE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      refine ⟨?_, trivial⟩
      have hsum := R.sr i j hji hi
      have hS : 0 ≤ ∑ m ∈ Finset.range j,
          (|Lre d f gr gi i m * Lre d f gr gi j m| + |Lim d f gr gi i m * Lim d f gr gi j m|) :=
        Finset.sum_nonneg fun m _ => by positivity
      refine dotAdd_allIn (G := |gr i j|) ?_ ?_ ?_ ?_
      · show InRange W (Fv d k f W gr gi br bi (grI d i j))
        rw [Fv_gr hi hj]; exact inRange_of_abs (le_of_sum_bound hS hsum)
      · show |Fv d k f W gr gi br bi (grI d i j)| ≤ _
        rw [Fv_gr hi hj]
      · intro m hm
        rw [(Fv_L G (show m < i by omega) hi).1, (Fv_L G (show m < i by omega) hi).2,
          (Fv_L G hm hj).1, (Fv_L G hm hj).2]
        exact ⟨(R.rL i m).1, (R.rL j m).1, (R.rL i m).2, (R.rL j m).2⟩
      · rw [Finset.sum_congr rfl fun m hm => by
          rw [(Fv_L G (show m < i by simp at hm; omega) hi).1,
            (Fv_L G (show m < i by simp at hm; omega) hi).2,
            (Fv_L G (Finset.mem_range.1 hm) hj).1, (Fv_L G (Finset.mem_range.1 hm) hj).2]]
        exact hsum
    · rw [ite_eq_right hji]
      exact ⟨inRange_of_abs (by simp), trivial⟩
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      by_cases hji : j < i
      · rw [ite_eq_left hji]
        refine ⟨?_, trivial⟩
        have hsum := R.si i j hji hi
        have hS : 0 ≤ ∑ m ∈ Finset.range j,
            (|Lim d f gr gi i m * Lre d f gr gi j m| + |Lre d f gr gi i m * Lim d f gr gi j m|) :=
          Finset.sum_nonneg fun m _ => by positivity
        refine dotSub_allIn (G := |gi i j|) ?_ ?_ ?_ ?_
        · show InRange W (Fv d k f W gr gi br bi (giI d i j))
          rw [Fv_gi hi hj]; exact inRange_of_abs (le_of_sum_bound hS hsum)
        · show |Fv d k f W gr gi br bi (giI d i j)| ≤ _
          rw [Fv_gi hi hj]
        · intro m hm
          rw [(Fv_L G (show m < i by omega) hi).1, (Fv_L G (show m < i by omega) hi).2,
            (Fv_L G hm hj).1, (Fv_L G hm hj).2]
          exact ⟨(R.rL i m).2, (R.rL j m).1, (R.rL i m).1, (R.rL j m).2⟩
        · rw [Finset.sum_congr rfl fun m hm => by
            rw [(Fv_L G (show m < i by simp at hm; omega) hi).1,
              (Fv_L G (show m < i by simp at hm; omega) hi).2,
              (Fv_L G (Finset.mem_range.1 hm) hj).1, (Fv_L G (Finset.mem_range.1 hm) hj).2]]
          exact hsum
      · rw [ite_eq_right hji]
        exact ⟨inRange_of_abs (by simp), trivial⟩
    · rw [ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6]
        refine sdivE_allIn (N := nRv d f gr gi i j) (P := pv d f gr gi j) R.hW ?_ (Fv_p hj)
          (G.piv j hj) (G.nR i j) ?_ (by omega)
        · rw [Fv_c hi hj (by norm_num)]; simp [rowV]
        · intro r hr
          rw [show cI d k i j 2 + r = cI d k i j (2 + r) by simp only [cI]; omega,
            Fv_c hi hj (by omega), rowV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show 2 + r - 2 = r by omega]
      · rw [ite_eq_right hs6]
        refine sdivE_allIn (N := nIv d f gr gi i j) (P := pv d f gr gi j) R.hW ?_ (Fv_p hj)
          (G.piv j hj) (G.nI i j) ?_ (by omega)
        · rw [Fv_c hi hj (by norm_num)]; simp [rowV]
        · intro r hr
          rw [show cI d k i j 6 + r = cI d k i j (6 + r) by simp only [cI]; omega,
            Fv_c hi hj (by omega), rowV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show 6 + r - 6 = r by omega]

theorem chol_allIn (G : Good d k f W gr gi br bi) (R : Ranges d k f W gr gi br bi)
    (xn : ∀ j < d, 0 ≤ xNv d f gr gi j) {j q : ℕ} (hj : j < d) (hq : q < bc d) :
    (cholE d k W j q).AllIn W (Fv d k f W gr gi br bi) ∧
      (cholE d k W j q).Pre (Fv d k f W gr gi br bi) := by
  have hsum := R.sx j hj
  have hS : 0 ≤ ∑ m ∈ Finset.range j,
      (|Lre d f gr gi j m * Lre d f gr gi j m| + |Lim d f gr gi j m * Lim d f gr gi j m|) :=
    Finset.sum_nonneg fun m _ => by positivity
  unfold cholE
  by_cases hq0 : q = 0
  · rw [ite_eq_left hq0]
    refine ⟨?_, trivial⟩
    refine dotAdd_allIn (G := |gr j j|) ?_ ?_ ?_ ?_
    · show InRange W (Fv d k f W gr gi br bi (grI d j j))
      rw [Fv_gr hj hj]; exact inRange_of_abs (le_of_sum_bound hS hsum)
    · show |Fv d k f W gr gi br bi (grI d j j)| ≤ _
      rw [Fv_gr hj hj]
    · intro m hm
      rw [(Fv_L G hm hj).1, (Fv_L G hm hj).2]
      exact ⟨(R.rL j m).1, (R.rL j m).1, (R.rL j m).2, (R.rL j m).2⟩
    · rw [Finset.sum_congr rfl fun m hm => by
        rw [(Fv_L G (Finset.mem_range.1 hm) hj).1, (Fv_L G (Finset.mem_range.1 hm) hj).2]]
      exact hsum
  · rw [ite_eq_right hq0]
    by_cases hq1 : q = 1
    · rw [ite_eq_left hq1]
      have hx := Fv_x (k := k) (f := f) (W := W) (gr := gr) (gi := gi) (br := br) (bi := bi) hj
      have hx0 := xn j hj
      have hxb : |xNv d f gr gi j| < 2 ^ (W - 1) := by
        rw [xNv_eq hj]
        refine lt_of_le_of_lt ?_ hsum
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => abs_add_le _ _)
      refine ⟨?_, ?_⟩
      · show InRange W (Nat.sqrt (Fv d k f W gr gi br bi (xI d k j)).toNat : ℤ)
        rw [hx]
        apply inRange_of_abs
        have h1 : (Nat.sqrt (xNv d f gr gi j).toNat : ℤ) ≤ xNv d f gr gi j := by
          have := Nat.sqrt_le_self (xNv d f gr gi j).toNat
          calc (Nat.sqrt (xNv d f gr gi j).toNat : ℤ) ≤ ((xNv d f gr gi j).toNat : ℤ) := by
                exact_mod_cast this
            _ = xNv d f gr gi j := Int.toNat_of_nonneg hx0
        rw [abs_of_nonneg (by positivity)]
        exact lt_of_le_of_lt h1 (lt_of_le_of_lt (le_abs_self _) hxb)
      · show 0 ≤ Fv d k f W gr gi br bi (xI d k j)
        rw [hx]; exact hx0
    · rw [ite_eq_right hq1]
      exact row_allIn G R (by unfold bc at hq; omega) hj (Nat.mod_lt _ (by norm_num))

theorem fwd_allIn (G : Good d k f W gr gi br bi) (R : Ranges d k f W gr gi br bi) {i c s : ℕ}
    (hi : i < d) (hc : c < k) (hs : s < 10) :
    (fwdE d k W i c s).AllIn W (Fv d k f W gr gi br bi) ∧
      (fwdE d k W i c s).Pre (Fv d k f W gr gi br bi) := by
  unfold fwdE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    refine ⟨?_, trivial⟩
    have hsum := R.syr i c hi hc
    have hS : 0 ≤ ∑ m ∈ Finset.range i,
        (|Lre d f gr gi i m * Yre d k f gr gi br bi m c| +
          |Lim d f gr gi i m * Yim d k f gr gi br bi m c|) :=
      Finset.sum_nonneg fun m _ => by positivity
    refine dotSub_allIn (G := |br i c|) ?_ ?_ ?_ ?_
    · show InRange W (Fv d k f W gr gi br bi (brI d k i c))
      rw [Fv_br hi hc]; exact inRange_of_abs (le_of_sum_bound hS hsum)
    · show |Fv d k f W gr gi br bi (brI d k i c)| ≤ _
      rw [Fv_br hi hc]
    · intro m hm
      rw [(Fv_L G hm hi).1, (Fv_L G hm hi).2, (Fv_Y G (lt_trans hm hi) hc).1,
        (Fv_Y G (lt_trans hm hi) hc).2]
      exact ⟨(R.rL i m).1, (R.rY m c).1, (R.rL i m).2, (R.rY m c).2⟩
    · rw [Finset.sum_congr rfl fun m hm => by
        rw [(Fv_L G (Finset.mem_range.1 hm) hi).1, (Fv_L G (Finset.mem_range.1 hm) hi).2,
          (Fv_Y G (lt_trans (Finset.mem_range.1 hm) hi) hc).1,
          (Fv_Y G (lt_trans (Finset.mem_range.1 hm) hi) hc).2]]
      exact hsum
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      refine ⟨?_, trivial⟩
      have hsum := R.syi i c hi hc
      have hS : 0 ≤ ∑ m ∈ Finset.range i,
          (|Lre d f gr gi i m * Yim d k f gr gi br bi m c| +
            |Lim d f gr gi i m * Yre d k f gr gi br bi m c|) :=
        Finset.sum_nonneg fun m _ => by positivity
      refine dotAdd_allIn (G := |bi i c|) ?_ ?_ ?_ ?_
      · show InRange W (Fv d k f W gr gi br bi (biI d k i c))
        rw [Fv_bi hi hc]; exact inRange_of_abs (le_of_sum_bound hS hsum)
      · show |Fv d k f W gr gi br bi (biI d k i c)| ≤ _
        rw [Fv_bi hi hc]
      · intro m hm
        rw [(Fv_L G hm hi).1, (Fv_L G hm hi).2, (Fv_Y G (lt_trans hm hi) hc).1,
          (Fv_Y G (lt_trans hm hi) hc).2]
        exact ⟨(R.rL i m).1, (R.rY m c).2, (R.rL i m).2, (R.rY m c).1⟩
      · rw [Finset.sum_congr rfl fun m hm => by
          rw [(Fv_L G (Finset.mem_range.1 hm) hi).1, (Fv_L G (Finset.mem_range.1 hm) hi).2,
            (Fv_Y G (lt_trans (Finset.mem_range.1 hm) hi) hc).1,
            (Fv_Y G (lt_trans (Finset.mem_range.1 hm) hi) hc).2]]
        exact hsum
    · rw [ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6]
        refine sdivE_allIn (N := yRv d k f gr gi br bi i c) (P := pv d f gr gi i) R.hW ?_
          (Fv_p hi) (G.piv i hi) (G.yR i c) ?_ (by omega)
        · rw [Fv_y hi hc (by norm_num)]; simp [fwdV]
        · intro r hr
          rw [show yI d k i c 2 + r = yI d k i c (2 + r) by simp only [yI]; omega,
            Fv_y hi hc (by omega), fwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show 2 + r - 2 = r by omega]
      · rw [ite_eq_right hs6]
        refine sdivE_allIn (N := yIv d k f gr gi br bi i c) (P := pv d f gr gi i) R.hW ?_
          (Fv_p hi) (G.piv i hi) (G.yI i c) ?_ (by omega)
        · rw [Fv_y hi hc (by norm_num)]; simp [fwdV]
        · intro r hr
          rw [show yI d k i c 6 + r = yI d k i c (6 + r) by simp only [yI]; omega,
            Fv_y hi hc (by omega), fwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show 6 + r - 6 = r by omega]

theorem bwd_allIn (G : Good d k f W gr gi br bi) (R : Ranges d k f W gr gi br bi) {i c s : ℕ}
    (hi : i < d) (hc : c < k) (hs : s < 10) :
    (bwdE d k f W i c s).AllIn W (Fv d k f W gr gi br bi) ∧
      (bwdE d k f W i c s).Pre (Fv d k f W gr gi br bi) := by
  have hL : ∀ n, n < d - 1 - i → Fv d k f W gr gi br bi (lrV d k (i + 1 + n) i) =
      Lre d f gr gi (i + 1 + n) i ∧ Fv d k f W gr gi br bi (liV d k (i + 1 + n) i) =
      Lim d f gr gi (i + 1 + n) i := fun n hn => Fv_L G (by omega) (by omega)
  have hX : ∀ n, n < d - 1 - i → Fv d k f W gr gi br bi (xrV d k (i + 1 + n) c) =
      Xre d k f gr gi br bi (i + 1 + n) c ∧ Fv d k f W gr gi br bi (xiV d k (i + 1 + n) c) =
      Xim d k f gr gi br bi (i + 1 + n) c := fun n hn => Fv_X G (by omega) hc
  have h2f : |(2 : ℤ) ^ f| < 2 ^ (W - 1) := by rw [abs_of_pos (by positivity)]; exact R.hf
  unfold bwdE
  by_cases hs0 : s = 0
  · rw [ite_eq_left hs0]
    refine ⟨?_, trivial⟩
    have hsum := R.sxr i c hi hc
    have hS : 0 ≤ ∑ n ∈ Finset.range (d - 1 - i),
        (|Lre d f gr gi (i + 1 + n) i * Xre d k f gr gi br bi (i + 1 + n) c| +
          |Lim d f gr gi (i + 1 + n) i * Xim d k f gr gi br bi (i + 1 + n) c|) :=
      Finset.sum_nonneg fun m _ => by positivity
    refine dotAdd_allIn (G := |Yre d k f gr gi br bi i c * 2 ^ f|) ?_ ?_ ?_ ?_
    · show InRange W (Fv d k f W gr gi br bi (yrV d k i c)) ∧ InRange W (2 ^ f) ∧
        InRange W (Fv d k f W gr gi br bi (yrV d k i c) * 2 ^ f)
      rw [(Fv_Y G hi hc).1]
      exact ⟨inRange_of_abs (R.rY i c).1, inRange_of_abs h2f,
        inRange_of_abs (le_of_sum_bound hS hsum)⟩
    · show |Fv d k f W gr gi br bi (yrV d k i c) * 2 ^ f| ≤ _
      rw [(Fv_Y G hi hc).1]
    · intro n hn
      rw [(hL n hn).1, (hL n hn).2, (hX n hn).1, (hX n hn).2]
      exact ⟨(R.rL _ _).1, (R.rX _ _).1, (R.rL _ _).2, (R.rX _ _).2⟩
    · rw [Finset.sum_congr rfl fun n hn => by
        rw [(hL n (Finset.mem_range.1 hn)).1, (hL n (Finset.mem_range.1 hn)).2,
          (hX n (Finset.mem_range.1 hn)).1, (hX n (Finset.mem_range.1 hn)).2]]
      exact hsum
  · rw [ite_eq_right hs0]
    by_cases hs1 : s = 1
    · rw [ite_eq_left hs1]
      refine ⟨?_, trivial⟩
      have hsum := R.sxi i c hi hc
      have hS : 0 ≤ ∑ n ∈ Finset.range (d - 1 - i),
          (|Lre d f gr gi (i + 1 + n) i * Xim d k f gr gi br bi (i + 1 + n) c| +
            |Lim d f gr gi (i + 1 + n) i * Xre d k f gr gi br bi (i + 1 + n) c|) :=
        Finset.sum_nonneg fun m _ => by positivity
      refine dotSub_allIn (G := |Yim d k f gr gi br bi i c * 2 ^ f|) ?_ ?_ ?_ ?_
      · show InRange W (Fv d k f W gr gi br bi (yiV d k i c)) ∧ InRange W (2 ^ f) ∧
          InRange W (Fv d k f W gr gi br bi (yiV d k i c) * 2 ^ f)
        rw [(Fv_Y G hi hc).2]
        exact ⟨inRange_of_abs (R.rY i c).2, inRange_of_abs h2f,
          inRange_of_abs (le_of_sum_bound hS hsum)⟩
      · show |Fv d k f W gr gi br bi (yiV d k i c) * 2 ^ f| ≤ _
        rw [(Fv_Y G hi hc).2]
      · intro n hn
        rw [(hL n hn).1, (hL n hn).2, (hX n hn).1, (hX n hn).2]
        exact ⟨(R.rL _ _).1, (R.rX _ _).2, (R.rL _ _).2, (R.rX _ _).1⟩
      · rw [Finset.sum_congr rfl fun n hn => by
          rw [(hL n (Finset.mem_range.1 hn)).1, (hL n (Finset.mem_range.1 hn)).2,
            (hX n (Finset.mem_range.1 hn)).1, (hX n (Finset.mem_range.1 hn)).2]]
        exact hsum
    · rw [ite_eq_right hs1]
      by_cases hs6 : s < 6
      · rw [ite_eq_left hs6]
        refine sdivE_allIn (N := xRv d k f gr gi br bi i c) (P := pv d f gr gi i) R.hW ?_
          (Fv_p hi) (G.piv i hi) (G.xR i c) ?_ (by omega)
        · rw [Fv_z hi hc (by norm_num)]; simp [bwdV]
        · intro r hr
          rw [show zI d k i c 2 + r = zI d k i c (2 + r) by simp only [zI]; omega,
            Fv_z hi hc (by omega), bwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega), show 2 + r - 2 = r by omega]
      · rw [ite_eq_right hs6]
        refine sdivE_allIn (N := xIv d k f gr gi br bi i c) (P := pv d f gr gi i) R.hW ?_
          (Fv_p hi) (G.piv i hi) (G.xI i c) ?_ (by omega)
        · rw [Fv_z hi hc (by norm_num)]; simp [bwdV]
        · intro r hr
          rw [show zI d k i c 6 + r = zI d k i c (6 + r) by simp only [zI]; omega,
            Fv_z hi hc (by omega), bwdV, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), show 6 + r - 6 = r by omega]

/-- **Every entry is in range and meets its preconditions.** -/
theorem prog_allIn_pre (G : Good d k f W gr gi br bi) (R : Ranges d k f W gr gi br bi)
    (xn : ∀ j < d, 0 ≤ xNv d f gr gi j) (p : ℕ) (hp : p < (prog d k f W).length) :
    ((prog d k f W)[p]).AllIn W (Fv d k f W gr gi br bi) ∧
      ((prog d k f W)[p]).Pre (Fv d k f W gr gi br bi) := by
  have hp' : p < nEnt d k := by rwa [prog_length] at hp
  rw [prog_get]
  unfold entryAt
  by_cases h1 : p < d * bc d
  · rw [ite_eq_left h1]
    exact chol_allIn G R xn (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at h1)) (Nat.mod_lt _ bc_pos)
  · rw [ite_eq_right h1]
    by_cases h2 : p < d * bc d + 10 * (d * k)
    · rw [ite_eq_left h2]
      have hq : p - d * bc d < 10 * (d * k) := by omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      have hq10 : (p - d * bc d) / 10 < k * d :=
        lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hq) (mul_comm d k)
      exact fwd_allIn G R (Nat.div_lt_of_lt_mul hq10) (Nat.mod_lt _ hk)
        (Nat.mod_lt _ (by norm_num))
    · rw [ite_eq_right h2]
      have hq : p - d * bc d - 10 * (d * k) < 10 * (d * k) := by unfold nEnt at hp'; omega
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · rw [h] at hq; simp at hq
        · exact h
      have hq10 : (p - d * bc d - 10 * (d * k)) / 10 < k * d :=
        lt_of_lt_of_eq (Nat.div_lt_of_lt_mul hq) (mul_comm d k)
      have ht := Nat.div_lt_of_lt_mul hq10
      have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le _) ht
      exact bwd_allIn G R (lt_of_le_of_lt (Nat.sub_le (d - 1) _) (Nat.sub_lt hd one_pos))
        (Nat.mod_lt _ hk) (Nat.mod_lt _ (by norm_num))

end Entries

/-! ### The circuit -/

theorem inBits_congr {W nIn : ℕ} {x y : ℕ → ℤ} (h : ∀ u < nIn, x u = y u) :
    inBits W nIn x = inBits W nIn y := by
  funext t
  unfold inBits
  split_ifs with ht
  · rw [h (t / W) (Nat.div_lt_of_lt_mul (by rwa [mul_comm] at ht))]
  · rfl

section Circuit

variable {d k f W : ℕ} {gr gi br bi : ℕ → ℕ → ℤ}

/-- The circuit of the fixed-point Cholesky solve. -/
def cholCirc (d k f W : ℕ) : List Gt := xwcirc W (nIn d k) (xletsProg (nIn d k) (prog d k f W))

/-- The output word of variable `u`. -/
def cholOut (d k f W u : ℕ) : List ℕ :=
  xwout W (nIn d k) (xletsProg (nIn d k) (prog d k f W)) (xletsReg (nIn d k) (prog d k f W) u)

/-- **The circuit of the fixed-point Cholesky solve holds every intended value.** Under the word
ranges, positive pivots and nonnegative pivot arguments, after running the circuit on the input
numerators the word of every variable holds its value in `W`-bit two's complement; the circuit has
at most `2 + 32W²(4d + 5)(d(2 + 10d) + 20dk)` gates. -/
theorem chol_circuit (R : Ranges d k f W gr gi br bi) (piv : ∀ j < d, 1 ≤ pv d f gr gi j)
    (xn : ∀ j < d, 0 ≤ xNv d f gr gi j) :
    WF (nIn d k * W) (cholCirc d k f W) ∧
      (cholCirc d k f W).length ≤ 2 + 32 * W ^ 2 * ((4 * d + 5) * nEnt d k) ∧
      ∀ u < nIn d k + nEnt d k,
        Holds (run (inBits W (nIn d k) (inp d k gr gi br bi)) (nIn d k * W) (cholCirc d k f W))
          (cholOut d k f W u) W (Fv d k f W gr gi br bi u) := by
  have G := Good.ofRanges R piv
  have hW : 1 ≤ W := by have := R.hW; omega
  have hfix := prog_fix G
  have hin : ∀ i < nIn d k, InRange W (Fv d k f W gr gi br bi i) := fun i hi => by
    rw [Fv, ite_eq_left hi]; exact inRange_of_abs (R.rin i hi)
  have hlets := xletsIn_of_fix _ _ _ W hfix (fun j hj => (prog_allIn_pre G R xn j hj).1)
  have hpre := xletsPre_of_fix _ _ _ hfix (fun j hj => (prog_allIn_pre G R xn j hj).2)
  obtain ⟨c1, c2, c3⟩ := xletCirc_spec hW prog_ok (Fv d k f W gr gi br bi) hin hlets hpre
  have hbits : inBits W (nIn d k) (Fv d k f W gr gi br bi) =
      inBits W (nIn d k) (inp d k gr gi br bi) :=
    inBits_congr fun u hu => by rw [Fv, ite_eq_left hu]
  have heval := xletsEval_eq_self _ _ _ hfix
  refine ⟨c1, c3.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ prog_size_le) 2), fun u hu => ?_⟩
  have := c2 u (by rw [prog_length]; exact hu)
  rwa [heval, hbits] at this

/-- **The outputs of the circuit**: the integer parts of the factor below the diagonal, the pivots,
and the integer parts of both solutions, `W`-bit two's complement. -/
theorem chol_circuit_out (R : Ranges d k f W gr gi br bi) (piv : ∀ j < d, 1 ≤ pv d f gr gi j)
    (xn : ∀ j < d, 0 ≤ xNv d f gr gi j) :
    let w := run (inBits W (nIn d k) (inp d k gr gi br bi)) (nIn d k * W) (cholCirc d k f W)
    (∀ (i j : ℕ) (hji : j < i) (hi : i < d),
      Holds w (cholOut d k f W (lrV d k i j)) W
        (dre f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨j, lt_trans hji hi⟩)) ∧
      Holds w (cholOut d k f W (liV d k i j)) W
        (dim f (LF f (gF d gr) (gF d gi) ⟨i, hi⟩ ⟨j, lt_trans hji hi⟩))) ∧
    (∀ (j : ℕ) (hj : j < d), Holds w (cholOut d k f W (pI d k j)) W
      (dre f (LF f (gF d gr) (gF d gi) ⟨j, hj⟩ ⟨j, hj⟩))) ∧
    (∀ (i c : ℕ) (hi : i < d) (hc : c < k),
      Holds w (cholOut d k f W (yrV d k i c)) W
        (dre f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩)) ∧
      Holds w (cholOut d k f W (yiV d k i c)) W
        (dim f (YF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩))) ∧
    (∀ (i c : ℕ) (hi : i < d) (hc : c < k),
      Holds w (cholOut d k f W (xrV d k i c)) W
        (dre f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩)) ∧
      Holds w (cholOut d k f W (xiV d k i c)) W
        (dim f (XF f (gF d gr) (gF d gi) (bF d k br) (bF d k bi) ⟨i, hi⟩ ⟨c, hc⟩))) := by
  intro w
  have G := Good.ofRanges R piv
  obtain ⟨-, -, hout⟩ := chol_circuit R piv xn
  have hE : nIn d k + d * bc d ≤ nIn d k + nEnt d k := by unfold nEnt; omega
  have hEy : ∀ {i c s : ℕ}, i < d → c < k → s < 10 → yI d k i c s < nIn d k + nEnt d k := by
    intro i c s hi hc hs
    have := lt_block hi hc
    unfold yI nEnt; omega
  have hEz : ∀ {i c s : ℕ}, i < d → c < k → s < 10 → zI d k i c s < nIn d k + nEnt d k := by
    intro i c s hi hc hs
    have := lt_block (show d - 1 - i < d by omega) hc
    unfold zI nEnt; omega
  refine ⟨fun i j hji hi => ⟨?_, ?_⟩, fun j hj => ?_, fun i c hi hc => ⟨?_, ?_⟩,
    fun i c hi hc => ⟨?_, ?_⟩⟩
  · have := hout (lrV d k i j) (lt_of_lt_of_le (lrV_lt hi (lt_trans hji hi)) hE)
    rwa [(Fv_lr G hji hi).1] at this
  · have := hout (liV d k i j) (lt_of_lt_of_le (liV_lt hi (lt_trans hji hi)) hE)
    rwa [(Fv_lr G hji hi).2] at this
  · have hp : pI d k j < nIn d k + nEnt d k := by
      have := lt_block (B := bc d) hj (show 1 < bc d by unfold bc; omega)
      unfold pI; omega
    have := hout (pI d k j) hp
    rwa [Fv_p hj, pv_eq hj] at this
  · have := hout (yrV d k i c) (hEy hi hc (by norm_num))
    rwa [(Fv_yr G hi hc).1] at this
  · have := hout (yiV d k i c) (hEy hi hc (by norm_num))
    rwa [(Fv_yr G hi hc).2] at this
  · have := hout (xrV d k i c) (hEz hi hc (by norm_num))
    rwa [(Fv_xr G hi hc).1] at this
  · have := hout (xiV d k i c) (hEz hi hc (by norm_num))
    rwa [(Fv_xr G hi hc).2] at this

end Circuit

end CholC

end Refined

end LinearQuerySynthesis
