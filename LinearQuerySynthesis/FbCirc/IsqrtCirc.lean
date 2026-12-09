/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.FbCirc.AngleCirc

/-!
# The integer square root as a let-program block

`SqC.Sq W K px o`: from the word `N` at position `px` (`0 ≤ N < 4^K`), the block at position `o`
decides the bits of `⌊√N⌋` from the top: word `u` is `r_u = r_{u-1} + 2^k [(r_{u-1} + 2^k)² ≤ N]`
with `k = K - 1 - u` and `r_{-1} = 0`. **`SIn.val`**: word `u` is `⌊√N⌋` rounded down to a
multiple of `2^k`, so the last word is `Nat.sqrt N`.
-/

namespace LinearQuerySynthesis

namespace SqC

open SLC SLC.WExp Exec FbC

variable (W K : ℕ)

/-- The previous partial root. -/
def prevE (o u : ℕ) : WExp := if u = 0 then cst 0 else var (o + u - 1)

/-- Word `u`: the partial root with the bit `2^{K-1-u}` decided. -/
def sqE (px o u : ℕ) : WExp :=
  add (prevE o u) (mul (cst (2 ^ (K - 1 - u)))
    (geZ W (sub (var px) (mul (add (prevE o u) (cst (2 ^ (K - 1 - u))))
      (add (prevE o u) (cst (2 ^ (K - 1 - u))))))))

/-- **The integer square root block.** -/
def Sq (px o : ℕ) : List WExp := List.ofFn fun u : Fin K => sqE W K px o u

theorem Sq_length (px o : ℕ) : (Sq W K px o).length = K := by simp [Sq]

theorem sqE_vars {px o : ℕ} (hpx : px < o) (u : ℕ) : (sqE W K px o u).VarsLt (o + u) := by
  unfold sqE prevE
  split_ifs
  all_goals simp only [VarsLt, geZ, and_true, true_and]
  all_goals (repeat' apply And.intro)
  all_goals omega

theorem Sq_ok {px o : ℕ} (hpx : px < o) : LetsOK (Sq W K px o) o :=
  letsOK_ofFn fun u => sqE_vars W K hpx u

/-! ### The value -/

/-- The partial root: `⌊√N⌋` rounded down to a multiple of `2^k`. -/
def part (N k : ℕ) : ℕ := Nat.sqrt N / 2 ^ k * 2 ^ k

theorem part_le (N k : ℕ) : part N k ≤ Nat.sqrt N := Nat.div_mul_le_self _ _

theorem part_zero (N : ℕ) : part N 0 = Nat.sqrt N := by simp [part]

theorem sqrt_lt_pow {N K : ℕ} (h : N < 4 ^ K) : Nat.sqrt N < 2 ^ K := by
  rw [Nat.sqrt_lt']
  calc N < 4 ^ K := h
    _ = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem part_top {N K : ℕ} (h : N < 4 ^ K) : part N K = 0 := by
  simp [part, Nat.div_eq_of_lt (sqrt_lt_pow h)]

/-- **One step of the digit recursion.** -/
theorem part_succ (N k : ℕ) :
    part N k = part N (k + 1) + if part N (k + 1) + 2 ^ k ≤ Nat.sqrt N then 2 ^ k else 0 := by
  set s := Nat.sqrt N
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have e1 : s / 2 ^ (k + 1) = s / 2 ^ k / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  have e2 := Nat.div_add_mod (s / 2 ^ k) 2
  have hb := Nat.mod_lt (s / 2 ^ k) (show 0 < 2 by norm_num)
  set q := s / 2 ^ k / 2
  set bit := s / 2 ^ k % 2
  have hp1 : part N (k + 1) = q * 2 * 2 ^ k := by
    unfold part; rw [e1, pow_succ]; ring
  have hp0 : part N k = (2 * q + bit) * 2 ^ k := by unfold part; rw [e2]
  rw [hp0, hp1]
  have key : q * 2 * 2 ^ k + 2 ^ k ≤ s ↔ bit = 1 := by
    constructor
    · intro h
      have : (2 * q + 1) * 2 ^ k ≤ s := by nlinarith
      have h2 := (Nat.le_div_iff_mul_le hk).2 this
      omega
    · intro h
      have h3 : (2 * q + 1) * 2 ^ k ≤ s := by
        rw [← h]
        rw [e2]
        exact Nat.div_mul_le_self s (2 ^ k)
      nlinarith
  by_cases hc : q * 2 * 2 ^ k + 2 ^ k ≤ s
  · rw [ite_eq_left hc, key.1 hc]; ring
  · rw [ite_eq_right hc]
    have : bit = 0 := by have := key.not.1 hc; omega
    rw [this]; ring

/-- **The inputs of the square root block**: a fixed point of the block, the word `N`, and the
word size. -/
structure SIn (px o : ℕ) (G : ℕ → ℤ) (N : ℕ) : Prop where
  fix : IsFix (Sq W K px o) G o
  hN : G px = (N : ℤ)
  hNK : N < 4 ^ K
  hW : 2 * K + 3 < W - 1

namespace SIn

variable {W K} {px o : ℕ} {G : ℕ → ℤ} {N : ℕ} (S : SIn W K px o G N)
include S

theorem at_ {u : ℕ} (hu : u < K) : G (o + u) = (sqE W K px o u).eval G := S.fix.ofFn ⟨u, hu⟩

theorem prev_val {u : ℕ} (hu : u < K) (ih : ∀ v < u, G (o + v) = (part N (K - 1 - v) : ℤ)) :
    (prevE o u).eval G = (part N (K - 1 - u + 1) : ℤ) := by
  unfold prevE
  split_ifs with h0
  · subst h0
    rw [show K - 1 - 0 + 1 = K by omega, part_top S.hNK]
    rfl
  · show G (o + u - 1) = _
    rw [show o + u - 1 = o + (u - 1) by omega, ih (u - 1) (by omega)]
    congr 2
    omega

/-- **The value**: word `u` is `⌊√N⌋` rounded down to a multiple of `2^{K-1-u}`. -/
theorem val : ∀ u < K, G (o + u) = (part N (K - 1 - u) : ℤ) := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu
    have hP := S.prev_val hu (fun v hv => ih v hv (by omega))
    set k := K - 1 - u with hk
    set P := part N (k + 1) with hPdef
    rw [S.at_ hu]
    have hPs : P ≤ Nat.sqrt N := part_le N (k + 1)
    have hsK : Nat.sqrt N < 2 ^ K := sqrt_lt_pow S.hNK
    have hkK : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    -- the comparison is in range
    have hsq : (P + 2 ^ k) * (P + 2 ^ k) < 2 ^ (2 * K + 2) := by
      have : P + 2 ^ k < 2 ^ (K + 1) := by rw [pow_succ]; omega
      calc (P + 2 ^ k) * (P + 2 ^ k) < 2 ^ (K + 1) * 2 ^ (K + 1) := Nat.mul_lt_mul'' this this
        _ = 2 ^ (2 * K + 2) := by rw [← pow_add]; ring_nf
    have hN4 : N < 2 ^ (2 * K + 2) := by
      have : 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
      have : 2 ^ (2 * K) ≤ 2 ^ (2 * K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := S.hNK
      omega
    have hWr : 2 ^ (2 * K + 2) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by have := S.hW; omega)
    have hev : (sub (var px) (mul (add (prevE o u) (cst (2 ^ k))) (add (prevE o u) (cst (2 ^ k))))).eval G
        = (N : ℤ) - ((P + 2 ^ k) * (P + 2 ^ k) : ℕ) := by
      simp only [eval, hP, S.hN]
      push_cast; ring
    have hR : InRange W ((sub (var px) (mul (add (prevE o u) (cst (2 ^ k)))
        (add (prevE o u) (cst (2 ^ k))))).eval G) := by
      rw [hev]
      constructor
      · have : (((P + 2 ^ k) * (P + 2 ^ k) : ℕ) : ℤ) < 2 ^ (W - 1) := by exact_mod_cast lt_of_lt_of_le hsq hWr
        have : (0 : ℤ) ≤ N := Nat.cast_nonneg _
        linarith
      · have : ((N : ℕ) : ℤ) < 2 ^ (W - 1) := by exact_mod_cast lt_of_lt_of_le hN4 hWr
        have : (0 : ℤ) ≤ ((P + 2 ^ k) * (P + 2 ^ k) : ℕ) := Nat.cast_nonneg _
        linarith
    rw [part_succ N k, ← hPdef]
    unfold sqE
    simp only [eval]
    rw [hP]
    by_cases hc : P + 2 ^ k ≤ Nat.sqrt N
    · have hc' : (P + 2 ^ k) * (P + 2 ^ k) ≤ N := Nat.le_sqrt.1 hc
      have hnn : 0 ≤ (sub (var px) (mul (add (prevE o u) (cst (2 ^ k)))
          (add (prevE o u) (cst (2 ^ k))))).eval G := by
        rw [hev]
        have : (((P + 2 ^ k) * (P + 2 ^ k) : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hc'
        linarith
      rw [AngC.geZ_one hR hnn, ite_eq_left hc]
      push_cast; ring
    · have hc' : N < (P + 2 ^ k) * (P + 2 ^ k) := by
        by_contra h
        exact hc (Nat.le_sqrt.2 (by omega))
      have hneg : (sub (var px) (mul (add (prevE o u) (cst (2 ^ k)))
          (add (prevE o u) (cst (2 ^ k))))).eval G < 0 := by
        rw [hev]
        have : (N : ℤ) < (((P + 2 ^ k) * (P + 2 ^ k) : ℕ) : ℤ) := by exact_mod_cast hc'
        linarith
      rw [AngC.geZ_zero hR hneg, ite_eq_right hc]
      push_cast; ring

/-- **The last word is the integer square root.** -/
theorem sqrt_val (hK : 1 ≤ K) : G (o + (K - 1)) = (Nat.sqrt N : ℤ) := by
  rw [S.val (K - 1) (by omega), show K - 1 - (K - 1) = 0 by omega, part_zero]

theorem bd {u : ℕ} (hu : u < K) : (G (o + u)).natAbs ≤ 2 ^ K := by
  rw [S.val u hu, Int.natAbs_natCast]
  exact (part_le N _).trans (sqrt_lt_pow S.hNK).le

end SIn

/-! ### Ranges and size -/

theorem MO_sq {px o : ℕ} {B : ℕ → ℕ} (hB : B px ≤ 4 ^ K) (hB' : ∀ v < K, B (o + v) ≤ 2 ^ K)
    (hW : 3 * K + 6 < W - 1) {u : ℕ} (hu : u < K) :
    MO B W (sqE W K px o u) (2 ^ (3 * K + 5)) := by
  set Z := 2 ^ (3 * K + 5) with hZ
  have hZS : Z < 2 ^ (W - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hS : ∀ {N : ℕ}, N ≤ Z → N < 2 ^ (W - 1) := fun h => lt_of_le_of_lt h hZS
  have h4 : 4 ^ K = 2 ^ (2 * K) := by rw [pow_mul]; norm_num
  have h4' : 2 ^ (2 * K) ≤ 2 ^ (2 * K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk : 2 ^ (K - 1 - u) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hKZ : 2 ^ K ≤ 2 ^ (2 * K + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZ1 : 2 ^ (2 * K + 3) ≤ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1 : 2 ^ (2 * K + 3) = 2 * 2 ^ (2 * K + 2) := by rw [pow_succ]; ring
  have hZ2 : 2 ^ (2 * K + 4) ≤ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
  have e1' : 2 ^ (2 * K + 4) = 2 * 2 ^ (2 * K + 3) := by rw [pow_succ]; ring
  have hpos : 1 ≤ 2 ^ (2 * K + 3) := Nat.one_le_two_pow
  have e2 : (2 ^ K + 2 ^ K) * (2 ^ K + 2 ^ K) = 2 ^ (2 * K + 2) := by
    rw [← two_mul, show 2 * 2 ^ K = 2 ^ (K + 1) by rw [pow_succ]; ring, ← pow_add]; ring_nf
  have hp : MO B W (prevE o u) (2 ^ K) := by
    unfold prevE
    split_ifs with h0
    · exact MO.cst' (by simp) (hS (by omega))
    · have := hB' (u - 1) (by omega)
      rw [show o + (u - 1) = o + u - 1 by omega] at this
      exact MO.var' this (hS (by omega))
  have hc : ((2 : ℤ) ^ (K - 1 - u)).natAbs ≤ 2 ^ K := by
    rw [show ((2 : ℤ) ^ (K - 1 - u)) = ((2 ^ (K - 1 - u) : ℕ) : ℤ) by push_cast; rfl,
      Int.natAbs_natCast]
    exact hk
  have m1 : MO B W (add (prevE o u) (cst (2 ^ (K - 1 - u)))) (2 ^ K + 2 ^ K) :=
    MO.add' hp (MO.cst' hc (hS (by omega))) (hS (by omega))
  have m2 := MO.mul' m1 m1 (hS (by omega))
  have m3 : MO B W (sub (var px) (mul (add (prevE o u) (cst (2 ^ (K - 1 - u))))
      (add (prevE o u) (cst (2 ^ (K - 1 - u)))))) (2 ^ (2 * K + 3)) :=
    MO.mono (MO.sub' (MO.var' hB (hS (by omega))) m2 (hS (by omega))) (by omega)
  have m4 : MO B W (geZ W (sub (var px) (mul (add (prevE o u) (cst (2 ^ (K - 1 - u))))
      (add (prevE o u) (cst (2 ^ (K - 1 - u))))))) (1 + 2 ^ (2 * K + 3)) :=
    MO.add' (MO.cst' (N := 1) (by simp) (hS (by omega))) (MO.sar' m3 _) (hS (by omega))
  have hprod : 2 ^ K * (1 + 2 ^ (2 * K + 3)) ≤ 2 ^ (3 * K + 4) := by
    have : 1 + 2 ^ (2 * K + 3) ≤ 2 ^ (2 * K + 4) := by
      have : 2 ^ (2 * K + 4) = 2 * 2 ^ (2 * K + 3) := by rw [pow_succ]; ring
      have := Nat.one_le_two_pow (n := 2 * K + 3)
      omega
    calc 2 ^ K * (1 + 2 ^ (2 * K + 3)) ≤ 2 ^ K * 2 ^ (2 * K + 4) := Nat.mul_le_mul_left _ this
      _ = 2 ^ (3 * K + 4) := by rw [← pow_add]; ring_nf
  have e5 : Z = 2 * 2 ^ (3 * K + 4) := by rw [hZ, pow_succ]; ring
  have hK3 : 2 ^ K ≤ 2 ^ (3 * K + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have m5 := MO.mul' (MO.cst' hc (hS (by omega))) m4 (hS (by omega))
  exact MO.mono (MO.add' hp m5 (hS (by omega))) (by omega)

theorem size_sqE (px o u : ℕ) : (sqE W K px o u).size ≤ 15 := by
  unfold sqE prevE
  split_ifs <;> simp only [size, size_geZ] <;> omega

theorem letsSize_Sq (px o : ℕ) : letsSize (Sq W K px o) ≤ K * 15 :=
  letsSize_ofFn_le fun u => size_sqE W K px o u

end SqC

end LinearQuerySynthesis
