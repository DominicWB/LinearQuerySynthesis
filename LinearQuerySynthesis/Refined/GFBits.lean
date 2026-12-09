/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.DecoderGF

set_option autoImplicit false

/-!
# The bits of the field `𝔽_{2^m}` used by the decoder circuit

`GFB.bz n x h ∈ {0, 1}` is bit `h` of the bit vector of `x : Fld n`, as an integer.

* `bz_add`, `bz_sum`: bits of sums are sums of bits modulo `2`;
* `expand`: every element is the sum of the basis vectors `e u` (`u < m`) at its set bits;
* **`bz_mul`**: bit `h` of `a b` is `∑_{u,v} a_u b_v [e_u e_v]_h mod 2`, and `bz_cmul`: bit `h`
  of `κ y` is `∑_v y_v [κ e_v]_h mod 2`;
* `bz_ofBits`: the bits of `ofBits n v` are `v`;
* `inv_eq_pow`: `x⁻¹ = x^{2^m - 2}` for `x ≠ 0`.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace GFB

open GF2 Finset

variable (n : ℕ)

/-- Bit `h` of a field element, as an integer. -/
def bz (x : Fld n) (h : ℕ) : ℤ := if x.val.testBit h then 1 else 0

variable {n}

theorem bz01 (x : Fld n) (h : ℕ) : bz n x h = 0 ∨ bz n x h = 1 := by
  unfold bz; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem bz_nonneg (x : Fld n) (h : ℕ) : 0 ≤ bz n x h := by
  rcases bz01 x h with e | e <;> rw [e]
  norm_num

theorem bz_le_one (x : Fld n) (h : ℕ) : bz n x h ≤ 1 := by
  rcases bz01 x h with e | e <;> rw [e]
  norm_num

theorem val_lt (x : Fld n) : x.val < 2 ^ fieldDeg n := by
  have := x.isLt
  rwa [deg_modulus] at this

theorem bz_ge (x : Fld n) {h : ℕ} (hh : fieldDeg n ≤ h) : bz n x h = 0 := by
  unfold bz
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (val_lt x) (Nat.pow_le_pow_right (by norm_num) hh))]
  simp

theorem zero_val' : (0 : Fld n).val = 0 := GF.zero_val

theorem bz_zero (h : ℕ) : bz n 0 h = 0 := by
  unfold bz; rw [zero_val']; simp

theorem add_val' (x y : Fld n) : (x + y).val = x.val ^^^ y.val := rfl

theorem bz_add (x y : Fld n) (h : ℕ) : bz n (x + y) h = (bz n x h + bz n y h) % 2 := by
  unfold bz
  rw [add_val', Nat.testBit_xor]
  cases x.val.testBit h <;> cases y.val.testBit h <;> decide

theorem bz_mod (x : Fld n) (h : ℕ) : bz n x h % 2 = bz n x h := by
  rcases bz01 x h with e | e <;> rw [e] <;> norm_num

theorem bz_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Fld n) (h : ℕ) :
    bz n (∑ k ∈ s, f k) h = (∑ k ∈ s, bz n (f k) h) % 2 := by
  induction s using Finset.induction_on with
  | empty => simp [bz_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, bz_add, ih, Int.add_emod_emod]

/-- Two elements with the same low `m` bits are equal. -/
theorem ext_bz {x y : Fld n} (H : ∀ h < fieldDeg n, bz n x h = bz n y h) : x = y := by
  apply GF.ext
  apply Nat.eq_of_testBit_eq
  intro h
  by_cases hh : h < fieldDeg n
  · have := H h hh
    unfold bz at this
    cases hx : x.val.testBit h <;> cases hy : y.val.testBit h <;> simp_all
  · have h1 := bz_ge x (not_lt.1 hh)
    have h2 := bz_ge y (not_lt.1 hh)
    unfold bz at h1 h2
    cases hx : x.val.testBit h <;> cases hy : y.val.testBit h <;> simp_all

variable (n) in
/-- The basis vector `X^u` (`u < m`). -/
def e (u : ℕ) : Fld n := GF.ofNat' (2 ^ u)

theorem bz_e {u : ℕ} (hu : u < fieldDeg n) (h : ℕ) : bz n (e n u) h = if h = u then 1 else 0 := by
  unfold bz e
  rw [GF.ofNat'_val_of_lt (by rw [deg_modulus]; exact Nat.pow_lt_pow_right (by norm_num) hu),
    Nat.testBit_two_pow]
  by_cases hh : h = u
  · subst hh; simp
  · rw [ite_eq_right hh]; simp [Ne.symm hh]

/-- **The expansion in the polynomial basis.** -/
theorem expand (x : Fld n) :
    x = ∑ u ∈ range (fieldDeg n), (if x.val.testBit u then e n u else 0) := by
  apply ext_bz
  intro h hh
  rw [bz_sum, sum_eq_single h]
  · by_cases hb : x.val.testBit h
    · rw [ite_eq_left hb, bz_e hh, ite_eq_left rfl]; unfold bz; rw [ite_eq_left hb]; norm_num
    · rw [ite_eq_right hb, bz_zero]; unfold bz; rw [ite_eq_right hb]; norm_num
  · intro u hu hne
    split_ifs
    · rw [bz_e (mem_range.1 hu), ite_eq_right (Ne.symm hne)]
    · exact bz_zero h
  · intro h'; exact absurd (mem_range.2 hh) h'

/-- The expansion with integer bits. -/
theorem expand' (x : Fld n) :
    x = ∑ u ∈ range (fieldDeg n), (if bz n x u = 1 then e n u else 0) := by
  conv_lhs => rw [expand x]
  refine sum_congr rfl fun u _ => ?_
  unfold bz
  by_cases hb : x.val.testBit u <;> simp [hb]

variable (n) in
/-- The multiplication table: bit `h` of `e_u e_v`. -/
def rt (u v h : ℕ) : ℤ := bz n (e n u * e n v) h

theorem rt01 (u v h : ℕ) : rt n u v h = 0 ∨ rt n u v h = 1 := bz01 _ _

theorem ite_mul_ite {a b : Prop} [Decidable a] [Decidable b] (x y : Fld n) :
    (if a then x else 0) * (if b then y else 0) = if a ∧ b then x * y else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

theorem bz_ite {a : Prop} [Decidable a] (x : Fld n) (h : ℕ) :
    bz n (if a then x else 0) h = (if a then 1 else 0) * bz n x h := by
  by_cases ha : a <;> simp [ha, bz_zero]

theorem ind_eq (x : Fld n) (u : ℕ) : (if bz n x u = 1 then (1 : ℤ) else 0) = bz n x u := by
  rcases bz01 x u with e | e <;> rw [e] <;> norm_num

theorem bz_sum2 {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : ι → κ → Fld n) (h : ℕ) :
    bz n (∑ u ∈ s, ∑ v ∈ t, f u v) h = (∑ u ∈ s, ∑ v ∈ t, bz n (f u v) h) % 2 := by
  rw [bz_sum, Finset.sum_int_mod s 2 (fun u => ∑ v ∈ t, bz n (f u v) h)]
  congr 1
  exact sum_congr rfl fun u _ => bz_sum t (f u) h

/-- **The bits of a product.** -/
theorem bz_mul (a b : Fld n) (h : ℕ) :
    bz n (a * b) h = (∑ u ∈ range (fieldDeg n), ∑ v ∈ range (fieldDeg n),
      bz n a u * bz n b v * rt n u v h) % 2 := by
  conv_lhs => rw [expand' a, expand' b, sum_mul_sum]
  simp only [ite_mul_ite]
  rw [bz_sum2]
  congr 1
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [bz_ite, ← ind_eq a u, ← ind_eq b v]
  unfold rt
  by_cases ha : bz n a u = 1 <;> by_cases hb : bz n b v = 1 <;> simp [ha, hb]

/-- **The bits of a product with a fixed factor** `κ`. -/
theorem bz_cmul (κ y : Fld n) (h : ℕ) :
    bz n (κ * y) h = (∑ v ∈ range (fieldDeg n), bz n y v * bz n (κ * e n v) h) % 2 := by
  conv_lhs => rw [expand' y, mul_sum]
  rw [bz_sum]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [mul_ite, mul_zero, bz_ite, ind_eq]

/-- The bits of a sum of basis vectors with bits `b_h`. -/
theorem testBit_sum (m : ℕ) (b : ℕ → ℕ) (hb : ∀ h, b h ≤ 1) (h : ℕ) :
    (∑ k ∈ range m, b k * 2 ^ k).testBit h = true ↔ (h < m ∧ b h = 1) := by
  induction m generalizing b h with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', Finset.sum_congr rfl (fun k _ => show b (k + 1) * 2 ^ (k + 1) =
      2 * (b (k + 1) * 2 ^ k) by ring), ← mul_sum, pow_zero, mul_one]
    cases h with
    | zero =>
      rw [Nat.testBit_zero]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hb 0) with e0 | e0 <;> simp [e0]
    | succ h =>
      rw [show 2 * (∑ k ∈ range m, b (k + 1) * 2 ^ k) + b 0 =
          b 0 + (∑ k ∈ range m, b (k + 1) * 2 ^ k) * 2 by ring,
        Nat.testBit_succ, Nat.add_mul_div_right _ _ (by norm_num),
        Nat.div_eq_of_lt (by have := hb 0; omega), zero_add, ih (fun k => b (k + 1))
          (fun k => hb (k + 1)) h]
      simp

theorem sum_bits_lt (b : ℕ → ℕ) (hb : ∀ h, b h ≤ 1) :
    ∀ m, ∑ k ∈ range m, b k * 2 ^ k < 2 ^ m
  | 0 => by simp
  | m + 1 => by
    rw [sum_range_succ, pow_succ]
    have := sum_bits_lt b hb m
    have h1 : b m * 2 ^ m ≤ 2 ^ m := by
      have := hb m
      calc b m * 2 ^ m ≤ 1 * 2 ^ m := Nat.mul_le_mul_right _ this
        _ = 2 ^ m := one_mul _
    omega

/-- **The bits of `ofBits n v`** are `v`. -/
theorem bz_ofBits (v : Fin (fieldDeg n) → ZMod 2) {h : ℕ} (hh : h < fieldDeg n) :
    bz n (ofBits n v) h = ((v ⟨h, hh⟩).val : ℤ) := by
  set b : ℕ → ℕ := fun k => if hk : k < fieldDeg n then (v ⟨k, hk⟩).val else 0 with hbdef
  have hb : ∀ k, b k ≤ 1 := fun k => by
    simp only [hbdef]; split_ifs
    · have := ZMod.val_lt (v ⟨k, by assumption⟩); omega
    · omega
  have hsum : ∑ k : Fin (fieldDeg n), (v k).val * 2 ^ (k : ℕ) =
      ∑ k ∈ range (fieldDeg n), b k * 2 ^ k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => b k * 2 ^ k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hbdef, k.2, dite_true, Fin.eta]
  have hlt := sum_bits_lt b hb (fieldDeg n)
  have key := testBit_sum (fieldDeg n) b hb h
  unfold bz ofBits
  rw [GF.ofNat'_val_of_lt (by rw [deg_modulus, hsum]; exact hlt), hsum]
  have hv : b h = (v ⟨h, hh⟩).val := by simp only [hbdef, hh, dite_true]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hb h) with e0 | e0
  · rw [ite_eq_right (fun hc => by have := (key.1 hc).2; omega)]
    rw [← hv, e0]; rfl
  · rw [ite_eq_left (key.2 ⟨hh, e0⟩), ← hv, e0]; rfl

/-- The coordinates of `bits` are the integer bits. -/
theorem bits_val (x : Fld n) (h : Fin (fieldDeg n)) : ((bits n x h).val : ℤ) = bz n x h := by
  rw [bits_apply]
  unfold bz
  by_cases hb : x.val.testBit h
  · rw [ite_eq_left hb, ite_eq_left hb]; rfl
  · rw [ite_eq_right hb, ite_eq_right hb]; rfl

/-- **The inverse** of a nonzero element is its power `2^m - 2`. -/
theorem inv_eq_pow {x : Fld n} (hx : x ≠ 0) : x⁻¹ = x ^ (2 ^ fieldDeg n - 2) := by
  have hq : Fintype.card (Fld n) = 2 ^ fieldDeg n := by rw [GF.card_GF, deg_modulus]
  have h1 := FiniteField.pow_card_sub_one_eq_one x hx
  rw [hq] at h1
  have h2 : 2 ≤ 2 ^ fieldDeg n := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (one_le_fieldDeg n); simpa using this
  rw [show 2 ^ fieldDeg n - 1 = (2 ^ fieldDeg n - 2) + 1 by omega, pow_succ] at h1
  exact inv_eq_of_mul_eq_one_left h1

end GFB

end Refined

end LinearQuerySynthesis
