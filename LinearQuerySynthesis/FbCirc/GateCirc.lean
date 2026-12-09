/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.IsqrtCirc

/-!
# The gate fields of a record as a let-program block

`GtC.Gate W q b pd o`: from the word `d` at position `pd` (`0 ≤ d ≤ 2^q`), the block at position
`o` computes the gate fields of a record of length `d`:

* the comparisons `c_k = [2^k ≤ d - 1]` (`k ≤ q`), the interval width `h_d = ∑ c_k` (`flagH`), the
  power `2^{h_d} = 1 + ∑ c_k 2^k` and `[d ≥ 1]`;
* the point `flagZ s d` (`s = 2b + 10`): its real part `(2d - 2^{h_d}) 2^s` and, by the square root
  block, `⌊√(2^{h_d}(4d - 2^{h_d}) 4^s)⌋`;
* the flag residue `flagRes b d = [d ≥ 1] angleIdx (2b + 12) b (flagZ s d)` by the angle block.

**`GIn.h_val`, `GIn.fr_val`**: the words of `flagH d` and `flagRes b d`.
-/

namespace LinearQuerySynthesis

namespace GtC

open SLC SLC.WExp Exec FbC

/-! ### Counting the powers of two below a number -/

theorem sum_ind_one (s : ℕ) : ∀ N, ∑ k ∈ Finset.range N, (if k < s then (1 : ℕ) else 0) = min N s
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_ind_one s N]
    split_ifs <;> omega

theorem sum_ind_pow (s : ℕ) : ∀ N,
    ∑ k ∈ Finset.range N, (if k < s then 2 ^ k else 0) = 2 ^ min N s - 1
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_ind_pow s N]
    have h1 := Nat.one_le_two_pow (n := min N s)
    split_ifs with h
    · rw [show min (N + 1) s = min N s + 1 by omega, show min N s = N by omega, pow_succ]
      omega
    · rw [show min (N + 1) s = min N s by omega]; omega

variable (W q b : ℕ)

/-- The scale of the point `flagZ`. -/
abbrev sF : ℕ := 2 * b + 10
/-- The precision of the angle search of the flag residue. -/
abbrev pF : ℕ := 2 * b + 12
/-- The number of comparisons. -/
abbrev nC : ℕ := q + 1
/-- The bits of the square root. -/
abbrev Ks : ℕ := q + sF b + 2
/-- The number of the first words. -/
abbrev n1 : ℕ := nC q + 6

/-- The first words: comparisons, `h`, `2^h`, `[d ≥ 1]`, `X = (2d - 2^h) 2^s`,
`Y₄ = [d ≥ 1](4d - 2^h)`, `N = 2^h Y₄ 4^s`. -/
def g1E (pd o u : ℕ) : WExp :=
  if u < nC q then geZ W (sub (sub (var pd) (cst 1)) (cst (2 ^ u)))
  else if u = nC q then sumE ((List.range (nC q)).map fun k => var (o + k))
  else if u = nC q + 1 then
    add (cst 1) (sumE ((List.range (nC q)).map fun k => mul (var (o + k)) (cst (2 ^ k))))
  else if u = nC q + 2 then geZ W (sub (var pd) (cst 1))
  else if u = nC q + 3 then
    mul (sub (mul (cst 2) (var pd)) (var (o + nC q + 1))) (cst (2 ^ sF b))
  else if u = nC q + 4 then
    mul (var (o + nC q + 2)) (sub (mul (cst 4) (var pd)) (var (o + nC q + 1)))
  else mul (mul (var (o + nC q + 1)) (var (o + nC q + 4))) (cst (4 ^ sF b))

/-- The start of the square root block. -/
abbrev oS (o : ℕ) : ℕ := o + n1 q
/-- The start of the angle block. -/
abbrev oA (o : ℕ) : ℕ := o + n1 q + Ks q b
/-- The position of `flagH d`. -/
abbrev pH (o : ℕ) : ℕ := o + nC q
/-- The position of `flagRes b d`. -/
abbrev pR (o : ℕ) : ℕ := o + n1 q + Ks q b + AngC.nA b

/-- The number of words of the block. -/
abbrev nG : ℕ := n1 q + Ks q b + AngC.nA b + 1

/-- `omega` after unfolding the layout of the gate field block. -/
macro "gomega" : tactic => `(tactic| (try simp only [GtC.oS, GtC.oA, GtC.n1, GtC.nC, GtC.Ks,
  GtC.sF, GtC.pF, GtC.pH, GtC.pR, GtC.nG, AngC.nA, AngC.nS] at *) <;> omega)

/-- **The gate field block.** -/
def Gate (pd o : ℕ) : List WExp :=
  List.ofFn (fun u : Fin (n1 q) => g1E W q b pd o u) ++
    SqC.Sq W (Ks q b) (o + nC q + 5) (oS q o) ++
    AngC.Ang W (pF b) b (o + nC q + 3) (oS q o + (Ks q b - 1)) (oA q b o) ++
    [mul (var (o + nC q + 2)) (var (oA q b o + 7 + 3 * AngC.nS b))]

theorem Gate_length (pd o : ℕ) : (Gate W q b pd o).length = nG q b := by
  simp only [Gate, List.length_append, List.length_ofFn, SqC.Sq_length, AngC.Ang_length,
    List.length_singleton]

/-! ### Well-formedness -/

theorem g1E_vars {pd o : ℕ} (hpd : pd < o) (u : ℕ) (hu : u < n1 q) :
    (g1E W q b pd o u).VarsLt (o + u) := by
  unfold g1E
  split_ifs
  all_goals try simp only [VarsLt, geZ, and_true, true_and]
  all_goals (repeat' apply And.intro)
  all_goals first
    | gomega
    | (apply varsLt_sumE
       intro e he
       obtain ⟨k, hk, rfl⟩ := List.mem_map.1 he
       have := List.mem_range.1 hk
       simp only [VarsLt, and_true]
       gomega)

theorem Gate_ok {pd o : ℕ} (hpd : pd < o) (hb : 1 ≤ b) : LetsOK (Gate W q b pd o) o := by
  unfold Gate
  refine LetsOK_append (LetsOK_append (LetsOK_append
    (letsOK_ofFn fun u => g1E_vars W q b hpd u u.2) ?_) ?_) ?_
  · rw [List.length_ofFn]
    exact SqC.Sq_ok W (Ks q b) (by gomega)
  · rw [List.length_append, List.length_ofFn, SqC.Sq_length]
    exact FPar.letsOK_eq (AngC.Ang_ok W (pF b) b (by gomega) (by gomega)) (by gomega)
  · rw [List.length_append, List.length_append, List.length_ofFn, SqC.Sq_length, AngC.Ang_length]
    intro j hj
    simp only [List.length_singleton] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [List.getElem_singleton, VarsLt]
    exact ⟨by gomega, by gomega⟩

/-! ### The value -/

/-- **The inputs of the gate field block.** -/
structure GIn (pd o : ℕ) (G : ℕ → ℤ) (d : ℕ) : Prop where
  fix : IsFix (Gate W q b pd o) G o
  hd : G pd = (d : ℤ)
  hdQ : d ≤ 2 ^ q
  hb : 1 ≤ b
  hW : 3 * Ks q b + (pF b + 3) * (b + 1) + 8 < W - 1

/-- The point of the angle block: the words at scale `2^s`. -/
def zG (o : ℕ) (G : ℕ → ℤ) : QC :=
  ⟨((G (o + nC q + 3) : ℤ) : ℚ) / 2 ^ sF b, ((G (oS q o + (Ks q b - 1)) : ℤ) : ℚ) / 2 ^ sF b⟩

namespace GIn

variable {W q b} {pd o : ℕ} {G : ℕ → ℤ} {d : ℕ} (S : GIn W q b pd o G d)
include S

theorem fix1 : IsFix (List.ofFn fun u : Fin (n1 q) => g1E W q b pd o u) G o :=
  S.fix.left.left.left

theorem fixS : IsFix (SqC.Sq W (Ks q b) (o + nC q + 5) (oS q o)) G (oS q o) := by
  have := S.fix.left.left.right
  rw [List.length_ofFn] at this
  exact IsFix.congr_t this rfl

theorem fixA : IsFix (AngC.Ang W (pF b) b (o + nC q + 3) (oS q o + (Ks q b - 1)) (oA q b o)) G
    (oA q b o) := by
  have := S.fix.left.right
  rw [List.length_append, List.length_ofFn, SqC.Sq_length] at this
  exact IsFix.congr_t this (by gomega)

theorem fixR : G (pR q b o) = G (o + nC q + 2) * G (oA q b o + 7 + 3 * AngC.nS b) := by
  have := S.fix.right 0 (by simp)
  rw [List.length_append, List.length_append, List.length_ofFn, SqC.Sq_length,
    AngC.Ang_length] at this
  rw [show pR q b o = o + (n1 q + Ks q b + AngC.nA b) + 0 by gomega]
  simpa [eval] using this

theorem at1 {u v : ℕ} (hu : u < n1 q) (hv : v = o + u) : G v = (g1E W q b pd o u).eval G := by
  subst hv; exact S.fix1.ofFn ⟨u, hu⟩

theorem hW' : 2 ^ (q + 3) < 2 ^ (W - 1) := by
  have := S.hW
  exact Nat.pow_lt_pow_right (by norm_num) (by gomega)

theorem inR {x : ℤ} (h : x.natAbs ≤ 2 ^ (q + 3)) : InRange W x := by
  have h3 : (x.natAbs : ℤ) < 2 ^ (W - 1) := by exact_mod_cast lt_of_le_of_lt h S.hW'
  rw [Int.natCast_natAbs] at h3
  constructor
  · have := neg_abs_le x; linarith
  · exact lt_of_le_of_lt (le_abs_self x) h3

theorem q8 : 2 ^ (q + 3) = 8 * 2 ^ q := by rw [pow_add]; ring

/-- The comparisons. -/
theorem cmp {k : ℕ} (hk : k < nC q) :
    G (o + k) = if k < flagH d then 1 else 0 := by
  rw [S.at1 (u := k) (by gomega) rfl, g1E, ite_eq_left hk]
  have hq : 2 ^ k ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by gomega)
  have hev : (sub (sub (var pd) (cst 1)) (cst (2 ^ k))).eval G = (d : ℤ) - 1 - 2 ^ k := by
    simp only [eval, S.hd]
  have hR : InRange W ((sub (sub (var pd) (cst 1)) (cst (2 ^ k))).eval G) := by
    rw [hev]
    apply S.inR
    have hdQ := S.hdQ
    have h1 : ((d : ℤ) - 1 - 2 ^ k).natAbs ≤ d + 1 + 2 ^ k := by
      have := Int.natAbs_sub_le ((d : ℤ) - 1) (2 ^ k)
      have h2 := Int.natAbs_sub_le (d : ℤ) 1
      rw [show ((2 : ℤ) ^ k).natAbs = 2 ^ k by rw [Int.natAbs_pow]; rfl] at this
      simp only [Int.natAbs_natCast, Int.natAbs_one] at h2
      omega
    have h8 := S.q8
    have := Nat.one_le_two_pow (n := q)
    omega
  have key : (0 ≤ (d : ℤ) - 1 - 2 ^ k) ↔ k < flagH d := by
    rw [flagH, Nat.lt_size]
    constructor
    · intro h
      have : (2 ^ k : ℤ) + 1 ≤ d := by linarith
      have : 2 ^ k + 1 ≤ d := by exact_mod_cast this
      omega
    · intro h
      have : 2 ^ k + 1 ≤ d := by
        have := Nat.one_le_two_pow (n := k)
        omega
      have : (2 ^ k : ℤ) + 1 ≤ d := by exact_mod_cast this
      linarith
  by_cases hc : k < flagH d
  · rw [ite_eq_left hc, AngC.geZ_one hR (by rw [hev]; exact key.2 hc)]
  · rw [ite_eq_right hc, AngC.geZ_zero hR (by rw [hev]; exact not_le.1 (fun h => hc (key.1 h)))]

theorem flagH_le' : flagH d ≤ q := flagH_le S.hdQ

/-- **The interval width.** -/
theorem h_val : G (pH q o) = (flagH d : ℤ) := by
  rw [S.at1 (u := nC q) (by gomega) rfl, g1E, ite_eq_right (by omega), ite_eq_left rfl,
    eval_sumE, List.map_map, SelC.listSum_range]
  have e : ∀ k ∈ Finset.range (nC q), ((eval G ∘ fun k => var (o + k)) k) =
      (((if k < flagH d then 1 else 0 : ℕ)) : ℤ) := fun k hk => by
    simp only [Function.comp, eval]
    rw [S.cmp (Finset.mem_range.1 hk)]
    split_ifs <;> rfl
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, sum_ind_one]
  have := S.flagH_le'
  congr 1; gomega

/-- **The power `2^{h_d}`.** -/
theorem pow_val : G (o + nC q + 1) = ((2 ^ flagH d : ℕ) : ℤ) := by
  rw [S.at1 (u := nC q + 1) (by gomega) (by ring), g1E, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]
  simp only [eval]
  rw [eval_sumE, List.map_map, SelC.listSum_range]
  have e : ∀ k ∈ Finset.range (nC q), ((eval G ∘ fun k => mul (var (o + k)) (cst (2 ^ k))) k) =
      (((if k < flagH d then 2 ^ k else 0 : ℕ)) : ℤ) := fun k hk => by
    simp only [Function.comp, eval]
    rw [S.cmp (Finset.mem_range.1 hk)]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl e, ← Nat.cast_sum, sum_ind_pow]
  have := S.flagH_le'
  rw [show min (nC q) (flagH d) = flagH d by gomega]
  have := Nat.one_le_two_pow (n := flagH d)
  push_cast [Nat.cast_sub this]
  ring

/-- `[d ≥ 1]`. -/
theorem pos_val : G (o + nC q + 2) = if 1 ≤ d then 1 else 0 := by
  rw [S.at1 (u := nC q + 2) (by gomega) (by ring), g1E, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]
  have hev : (sub (var pd) (cst 1)).eval G = (d : ℤ) - 1 := by simp only [eval, S.hd]
  have hR : InRange W ((sub (var pd) (cst 1)).eval G) := by
    rw [hev]
    apply S.inR
    have h1 : ((d : ℤ) - 1).natAbs ≤ d + 1 := by
      have := Int.natAbs_sub_le (d : ℤ) 1
      simpa using this
    have hdQ := S.hdQ
    have h8 := S.q8
    have := Nat.one_le_two_pow (n := q)
    omega
  by_cases hd1 : 1 ≤ d
  · have h1 : (0 : ℤ) ≤ (d : ℤ) - 1 := by
      have : (1 : ℤ) ≤ d := by exact_mod_cast hd1
      linarith
    rw [ite_eq_left hd1, AngC.geZ_one hR (by rw [hev]; exact h1)]
  · have h0 : (d : ℤ) - 1 < 0 := by
      have : d = 0 := by omega
      subst this; norm_num
    rw [ite_eq_right hd1, AngC.geZ_zero hR (by rw [hev]; exact h0)]

/-- The real part of the point, scaled by `2^s`. -/
theorem x_val : G (o + nC q + 3) = (2 * (d : ℤ) - 2 ^ flagH d) * 2 ^ sF b := by
  rw [S.at1 (u := nC q + 3) (by gomega) (by ring), g1E, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, S.hd, S.pow_val]
  push_cast; ring

/-- `Y₄ = [d ≥ 1](4d - 2^h)`. -/
theorem y4_val : G (o + nC q + 4) = if 1 ≤ d then 4 * (d : ℤ) - 2 ^ flagH d else 0 := by
  rw [S.at1 (u := nC q + 4) (by gomega) (by ring), g1E, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
  simp only [eval, S.hd, S.pow_val, S.pos_val]
  split_ifs <;> push_cast <;> ring

/-- The radicand of the imaginary part. -/
def rad (s d : ℕ) : ℕ := 2 ^ flagH d * (4 * d - 2 ^ flagH d) * 4 ^ s

theorem n_val : G (o + nC q + 5) = (rad (sF b) d : ℤ) := by
  rw [S.at1 (u := nC q + 5) (by gomega) (by ring), g1E, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [eval, S.pow_val, S.y4_val]
  unfold rad
  split_ifs with hd1
  · have h1 := two_pow_flagH_lt hd1
    push_cast [show 2 ^ flagH d ≤ 4 * d by omega]
    ring
  · have : d = 0 := by omega
    subst this
    simp

theorem rad_lt : rad (sF b) d < 4 ^ Ks q b := by
  unfold rad
  have h1 : 2 ^ flagH d ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) S.flagH_le'
  have h2 : 4 * d - 2 ^ flagH d < 2 ^ (q + 3) := by
    have := S.hdQ
    have := S.q8
    have := Nat.one_le_two_pow (n := q)
    have : 4 * d - 2 ^ flagH d ≤ 4 * d := Nat.sub_le _ _
    omega
  have e : 4 ^ Ks q b = 2 ^ q * 2 ^ (q + 3) * 2 * 4 ^ sF b := by
    rw [show Ks q b = q + 1 + sF b + 1 by gomega, pow_add, pow_add, pow_add,
      show (4 : ℕ) ^ q = 2 ^ q * 2 ^ q by rw [← mul_pow]; norm_num]
    ring
  rw [e]
  have h4 : 0 < 4 ^ sF b := by positivity
  have h5 : 0 < 2 ^ q * 2 ^ (q + 3) := by positivity
  calc 2 ^ flagH d * (4 * d - 2 ^ flagH d) * 4 ^ sF b < 2 ^ q * 2 ^ (q + 3) * 4 ^ sF b := by
        apply Nat.mul_lt_mul_of_pos_right _ h4
        calc 2 ^ flagH d * (4 * d - 2 ^ flagH d) ≤ 2 ^ q * (4 * d - 2 ^ flagH d) :=
              Nat.mul_le_mul_right _ h1
          _ < 2 ^ q * 2 ^ (q + 3) := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
    _ ≤ 2 ^ q * 2 ^ (q + 3) * 2 * 4 ^ sF b := by
        apply Nat.mul_le_mul_right; omega

theorem sqIn : SqC.SIn W (Ks q b) (o + nC q + 5) (oS q o) G (rad (sF b) d) :=
  ⟨S.fixS, S.n_val, S.rad_lt, by have := S.hW; gomega⟩

theorem y_val : G (oS q o + (Ks q b - 1)) = (Nat.sqrt (rad (sF b) d) : ℤ) :=
  S.sqIn.sqrt_val (by gomega)

theorem x_bd : (G (o + nC q + 3)).natAbs ≤ 2 ^ Ks q b := by
  rw [S.x_val, Int.natAbs_mul]
  have hp : 2 ^ flagH d ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) S.flagH_le'
  have hdQ := S.hdQ
  have e : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [pow_succ]; ring
  have hpos := Nat.one_le_two_pow (n := flagH d)
  have h1 : (2 * (d : ℤ) - 2 ^ flagH d).natAbs ≤ 2 ^ (q + 1) := by
    rcases le_or_gt (2 ^ flagH d) (2 * d) with h | h
    · have : (2 * (d : ℤ) - 2 ^ flagH d).natAbs = 2 * d - 2 ^ flagH d := by
        rw [show (2 * (d : ℤ) - 2 ^ flagH d) = ((2 * d - 2 ^ flagH d : ℕ) : ℤ) by
          push_cast [h]; ring, Int.natAbs_natCast]
      omega
    · have : (2 * (d : ℤ) - 2 ^ flagH d).natAbs = 2 ^ flagH d - 2 * d := by
        rw [show (2 * (d : ℤ) - 2 ^ flagH d) = -((2 ^ flagH d - 2 * d : ℕ) : ℤ) by
          push_cast [h.le]; ring, Int.natAbs_neg, Int.natAbs_natCast]
      omega
  rw [show ((2 : ℤ) ^ sF b).natAbs = 2 ^ sF b by rw [Int.natAbs_pow]; rfl]
  calc (2 * (d : ℤ) - 2 ^ flagH d).natAbs * 2 ^ sF b ≤ 2 ^ (q + 1) * 2 ^ sF b :=
        Nat.mul_le_mul_right _ h1
    _ = 2 ^ (q + 1 + sF b) := by rw [← pow_add]
    _ ≤ 2 ^ Ks q b := Nat.pow_le_pow_right (by norm_num) (by gomega)

theorem y_bd : (G (oS q o + (Ks q b - 1))).natAbs ≤ 2 ^ Ks q b :=
  S.sqIn.bd (u := Ks q b - 1) (by gomega)

theorem angIn : AngC.AIn W (pF b) b (o + nC q + 3) (oS q o + (Ks q b - 1)) (oA q b o) G
    (zG q b o G) (sF b) (Ks q b) := by
  refine ⟨S.fixA, ?_, ?_, S.x_bd, S.y_bd, by gomega, S.hb, by have := S.hW; gomega⟩
  · show _ = (((G (o + nC q + 3) : ℤ) : ℚ) / 2 ^ sF b) * 2 ^ sF b
    field_simp
  · show _ = (((G (oS q o + (Ks q b - 1)) : ℤ) : ℚ) / 2 ^ sF b) * 2 ^ sF b
    field_simp

theorem zG_eq (hd1 : 1 ≤ d) : zG q b o G = flagZ (sF b) d := by
  have h1 := two_pow_flagH_lt hd1
  unfold zG flagZ
  rw [S.x_val, S.y_val]
  congr 1
  push_cast [show 2 ^ flagH d ≤ 2 * d by omega]
  field_simp

/-- **The flag residue.** -/
theorem fr_val : G (pR q b o) = (flagRes b d : ℤ) := by
  rw [S.fixR, S.pos_val, S.angIn.idx]
  unfold flagRes
  by_cases hd1 : 1 ≤ d
  · rw [ite_eq_left hd1, ite_eq_right (by omega), S.zG_eq hd1]; ring
  · rw [ite_eq_right hd1, ite_eq_left (by omega)]; simp

/-! ### Ranges -/

theorem pow_bd : (G (o + nC q + 1)).natAbs ≤ 2 ^ q := by
  rw [S.pow_val, Int.natAbs_natCast]; exact Nat.pow_le_pow_right (by norm_num) S.flagH_le'

theorem pos_bd : (G (o + nC q + 2)).natAbs ≤ 1 := by
  rw [S.pos_val]; split_ifs <;> simp

theorem y4_bd : (G (o + nC q + 4)).natAbs ≤ 4 * 2 ^ q := by
  rw [S.y4_val]
  split_ifs with hd1
  · have h1 := two_pow_flagH_lt hd1
    rw [show 4 * (d : ℤ) - 2 ^ flagH d = ((4 * d - 2 ^ flagH d : ℕ) : ℤ) by
      push_cast [show 2 ^ flagH d ≤ 4 * d by omega]; ring, Int.natAbs_natCast]
    have := S.hdQ
    have := Nat.sub_le (4 * d) (2 ^ flagH d)
    omega
  · simp

theorem cmp_bd {k : ℕ} (hk : k < nC q) : (G (o + k)).natAbs ≤ 1 := by
  rw [S.cmp hk]; split_ifs <;> simp

theorem hZ1 : 2 ^ (2 * q + 2 * sF b + 6) < 2 ^ (W - 1) :=
  Nat.pow_lt_pow_right (by norm_num) (by have := S.hW; gomega)

theorem MO_g1 {u : ℕ} (hu : u < n1 q) :
    MO (fun v => (G v).natAbs) W (g1E W q b pd o u) (2 ^ (2 * q + 2 * sF b + 6)) := by
  have _ := hu  -- not needed by this proof; kept in the statement
  set Z := 2 ^ (2 * q + 2 * sF b + 6) with hZ
  have hS : ∀ {N : ℕ}, N ≤ Z → N < 2 ^ (W - 1) := fun h => lt_of_le_of_lt h S.hZ1
  have hdQ := S.hdQ
  have hdb : (G pd).natAbs ≤ 2 ^ q := by rw [S.hd, Int.natAbs_natCast]; exact hdQ
  have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  set X := 2 ^ q * 8 * 4 ^ sF b * 2 ^ q with hXd
  have hX : 2 * X ≤ Z := by
    rw [hXd, hZ, show (8 : ℕ) = 2 ^ 3 by norm_num, show (4 : ℕ) ^ sF b = 2 ^ (2 * sF b) by
      rw [pow_mul]; norm_num, ← pow_add, ← pow_add, ← pow_add, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hF1 : 1 ≤ 4 ^ sF b := Nat.one_le_pow _ _ (by norm_num)
  have h4s : 2 ^ sF b ≤ 4 ^ sF b := Nat.pow_le_pow_left (by norm_num) _
  have hB0 : 2 ^ q * 8 ≤ X := by
    rw [hXd]; exact Nat.le_mul_of_pos_right _ hq1 |>.trans' (Nat.le_mul_of_pos_right _ hF1)
  have hB1 : 2 ^ q * 8 * 2 ^ q ≤ X := by
    rw [hXd]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hF1)
  have hB2 : (2 * 2 ^ q + 2 ^ q) * 2 ^ sF b ≤ X := by
    calc (2 * 2 ^ q + 2 ^ q) * 2 ^ sF b ≤ (2 ^ q * 8) * 4 ^ sF b := Nat.mul_le_mul (by omega) h4s
      _ ≤ X := by rw [hXd]; exact Nat.le_mul_of_pos_right _ hq1
  have hB3 : 2 ^ q * (4 * 2 ^ q) * 4 ^ sF b ≤ X := by
    have e1 : 2 ^ q * (4 * 2 ^ q) * 4 ^ sF b = 4 * (4 ^ sF b * (2 ^ q * 2 ^ q)) := by ring
    have e2 : X = 8 * (4 ^ sF b * (2 ^ q * 2 ^ q)) := by rw [hXd]; ring
    omega
  have hB4 : 4 ^ sF b ≤ X := by
    have e2 : X = 4 ^ sF b * (8 * (2 ^ q * 2 ^ q)) := by rw [hXd]; ring
    rw [e2]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hB5 : 2 ^ q * (4 * 2 ^ q) ≤ X := by
    have e1 : 2 ^ q * (4 * 2 ^ q) = 4 * (2 ^ q * 2 ^ q) := by ring
    have e2 : X = 4 ^ sF b * (8 * (2 ^ q * 2 ^ q)) := by rw [hXd]; ring
    rw [e1, e2]
    calc 4 * (2 ^ q * 2 ^ q) ≤ 8 * (2 ^ q * 2 ^ q) := by omega
      _ ≤ 4 ^ sF b * (8 * (2 ^ q * 2 ^ q)) := Nat.le_mul_of_pos_left _ (by positivity)
  have hv : ∀ {v N : ℕ}, (G v).natAbs ≤ N → N ≤ Z → MO (fun v => (G v).natAbs) W (var v) N :=
    fun h hN => MO.var' h (hS hN)
  have hc : ∀ {c : ℤ} {N : ℕ}, c.natAbs ≤ N → N ≤ Z → MO (fun v => (G v).natAbs) W (cst c) N :=
    fun h hN => MO.cst' h (hS hN)
  have p2 : ∀ k : ℕ, ((2 : ℤ) ^ k).natAbs = 2 ^ k := fun k => by rw [Int.natAbs_pow]; rfl
  have hnC : nC q ≤ 2 ^ q * 8 := by
    have := Nat.lt_two_pow_self (n := q); gomega
  unfold g1E
  split_ifs with h0 h1 h2 h3 h4 h5
  · have hk : 2 ^ u ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by gomega)
    unfold geZ
    exact MO.mono (MO.add' (hc (N := 1) (by simp) (by omega))
      (MO.sar' (MO.sub' (MO.sub' (hv hdb (by omega)) (hc (N := 1) (by simp) (by omega))
        (hS (by omega))) (hc (p2 u).le (by omega)) (hS (by omega))) _) (hS (by omega))) (by omega)
  · have := MO.sumE_range (B := fun v => (G v).natAbs) (W := W) (n := nC q) (N := 1)
      (f := fun k => var (o + k)) (fun k hk => hv (S.cmp_bd hk) (by omega)) (hS (by omega))
    exact MO.mono this (by omega)
  · have hk : ∀ k < nC q, MO (fun v => (G v).natAbs) W (mul (var (o + k)) (cst (2 ^ k)))
        (1 * 2 ^ q) := fun k hk =>
      MO.mul' (hv (S.cmp_bd hk) (by omega))
        (hc ((p2 k).le.trans (Nat.pow_le_pow_right (by norm_num) (by gomega))) (by omega))
        (hS (by omega))
    have hm : nC q * (1 * 2 ^ q) ≤ 2 ^ q * 8 * 2 ^ q := by
      rw [one_mul]; exact Nat.mul_le_mul_right _ hnC
    have hsum := MO.sumE_range (B := fun v => (G v).natAbs) (W := W) hk (hS (by omega))
    exact MO.mono (MO.add' (hc (N := 1) (by simp) (by omega)) hsum (hS (by omega))) (by omega)
  · unfold geZ
    exact MO.mono (MO.add' (hc (N := 1) (by simp) (by omega))
      (MO.sar' (MO.sub' (hv hdb (by omega)) (hc (N := 1) (by simp) (by omega))
        (hS (by omega))) _) (hS (by omega))) (by omega)
  · have m1 : MO (fun v => (G v).natAbs) W (sub (mul (cst 2) (var pd)) (var (o + nC q + 1)))
        (2 * 2 ^ q + 2 ^ q) :=
      MO.sub' (MO.mul' (hc (N := 2) (by simp) (by omega)) (hv hdb (by omega)) (hS (by omega)))
        (hv S.pow_bd (by omega)) (hS (by omega))
    have m2 := MO.mul' m1 (hc (p2 (sF b)).le (by omega)) (hS (by omega))
    exact MO.mono m2 (by omega)
  · have m1 : MO (fun v => (G v).natAbs) W (sub (mul (cst 4) (var pd)) (var (o + nC q + 1)))
        (4 * 2 ^ q + 2 ^ q) :=
      MO.sub' (MO.mul' (hc (N := 4) (by simp) (by omega)) (hv hdb (by omega)) (hS (by omega)))
        (hv S.pow_bd (by omega)) (hS (by omega))
    exact MO.mono (MO.mul' (hv S.pos_bd (by omega)) m1 (hS (by omega))) (by omega)
  · have m1 := MO.mul' (hv S.pow_bd (by omega)) (hv S.y4_bd (by omega)) (hS (by omega))
    have h4 : ((4 : ℤ) ^ sF b).natAbs = 4 ^ sF b := by rw [Int.natAbs_pow]; rfl
    exact MO.mono (MO.mul' m1 (hc h4.le (by omega)) (hS (by omega))) (by omega)

/-- **The gate field block is in range** at its inputs. -/
theorem allIn : ∀ ex ∈ Gate W q b pd o, ex.AllIn W G := by
  intro ex he
  simp only [Gate, List.mem_append, List.mem_singleton] at he
  rcases he with ((h1 | h2) | h3) | h4
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h1
    exact allIn_of_MO (S.MO_g1 u.2)
  · obtain ⟨u, rfl⟩ := List.mem_ofFn.1 h2
    have hN : (G (o + nC q + 5)).natAbs ≤ 4 ^ Ks q b := by
      rw [S.n_val, Int.natAbs_natCast]; exact S.rad_lt.le
    exact allIn_of_MO (SqC.MO_sq W (Ks q b) hN (fun v hv => S.sqIn.bd hv)
      (by have := S.hW; gomega) u.2)
  · exact AngC.AIn.allIn W (pF b) b S.angIn (by have := S.hW; gomega) ex h3
  · subst h4
    have hidx : (G (oA q b o + 7 + 3 * AngC.nS b)).natAbs ≤ 2 ^ b := by
      rw [S.angIn.idx, Int.natAbs_natCast]
      exact (Nat.mod_lt _ (by positivity)).le
    have hb2 : 2 ^ b < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) (by have := S.hW; nlinarith)
    have := Nat.one_le_two_pow (n := b)
    exact allIn_of_MO (MO.mul' (MO.var' S.pos_bd (by omega)) (MO.var' hidx hb2) (by omega))

end GIn

/-! ### Size -/

theorem size_g1E (pd o u : ℕ) : (g1E W q b pd o u).size ≤ 3 * q + 7 := by
  unfold g1E
  split_ifs
  all_goals simp only [size, size_geZ, size_sumE, List.map_map, Function.comp_def]
  all_goals try simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  all_goals gomega

theorem letsSize_Gate (pd o : ℕ) :
    letsSize (Gate W q b pd o) ≤ (q + 7) * (3 * q + 7) + 15 * (q + 2 * b + 12) +
      (3 * b + 8) * (3 * b + 20) + 2 := by
  unfold Gate
  rw [letsSize_append, letsSize_append, letsSize_append]
  have h1 := letsSize_ofFn_le (f := fun u : Fin (n1 q) => g1E W q b pd o u)
    fun u => size_g1E W q b pd o u
  have h2 := SqC.letsSize_Sq W (Ks q b) (o + nC q + 5) (oS q o)
  have h3 := AngC.letsSize_Ang W (pF b) b (o + nC q + 3) (oS q o + (Ks q b - 1)) (oA q b o)
  have h4 : letsSize [mul (var (o + nC q + 2)) (var (oA q b o + 7 + 3 * AngC.nS b))] = 1 := rfl
  have e1 : n1 q * (3 * q + 7) = (q + 7) * (3 * q + 7) := by unfold n1 nC; ring
  have e2 : Ks q b * 15 = 15 * (q + 2 * b + 12) := by unfold Ks sF; ring
  omega

end GtC

end LinearQuerySynthesis
