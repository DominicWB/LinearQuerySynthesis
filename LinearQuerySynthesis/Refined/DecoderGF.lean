/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.Decoder
import LinearQuerySynthesis.Refined.GF2

/-!
# The binary-grid decoder over `𝔽_{2^m}` (Appendix H.3)

The concrete instance of the H.3 construction: `m = max(1, n)`, the field `𝔽_{2^m}` is the
computable residue field `GF2.GF f` of the first irreducible bit vector `f` of degree `m`
(`GF2.findIrr_spec`), a field element has the `m` bits of its polynomial-basis representation, and
the label of eliminated coordinate `i` (`0 ≤ i < s`) is the binary expansion of `i + 1`. The labels
are distinct and nonzero when `s < 2^m`.

* `gridFreq_injective`: multisets of at most `L` labels are determined by their frequencies
  (multiset recovery through `L`), and `gridFreq_ne_of_card_ne` (degree separation through `2L`).
* **`gridDecode_eq_some_iff`**: the decoder returns `some μ` exactly when `|μ| ≤ L` and the input is
  the frequency of `μ`; `gridDecode_eq_none_iff`: it returns the default `none` exactly at the other
  addresses. In particular `gridDecode_freq`: every valid frequency is inverted.
-/

namespace LinearQuerySynthesis

namespace Refined

open GF2

/-- The field degree `m = max(1, n)`. -/
def fieldDeg (n : ℕ) : ℕ := max 1 n

theorem one_le_fieldDeg (n : ℕ) : 1 ≤ fieldDeg n := le_max_left 1 n

/-- The modulus of `𝔽_{2^m}`: the first irreducible bit vector of degree `m`. -/
def modulus (n : ℕ) : ℕ := findIrr (fieldDeg n)

instance modulus_irreducible (n : ℕ) : Fact (Irreducible (toPoly (modulus n))) :=
  ⟨(findIrr_spec (one_le_fieldDeg n)).2⟩

theorem deg_modulus (n : ℕ) : (modulus n).size - 1 = fieldDeg n := by
  have := (findIrr_spec (one_le_fieldDeg n)).1
  unfold modulus
  omega

/-- The field `𝔽_{2^m}`, `m = max(1, n)`, in the polynomial basis. -/
abbrev Fld (n : ℕ) := GF (modulus n)

/-- The `m` bits `[a]_h` of a field element. -/
def bits (n : ℕ) : Fld n →+ (Fin (fieldDeg n) → ZMod 2) where
  toFun x h := GF.coord x (Fin.cast (deg_modulus n).symm h)
  map_zero' := by
    funext h
    simp
  map_add' x y := by
    funext h
    simp

theorem bits_apply (n : ℕ) (x : Fld n) (h : Fin (fieldDeg n)) :
    bits n x h = if x.val.testBit h then 1 else 0 := rfl

theorem bits_injective (n : ℕ) : Function.Injective (bits n) := by
  intro x y hxy
  apply GF.coord_injective
  funext h
  have := congrFun hxy (Fin.cast (deg_modulus n) h)
  simpa [bits] using this

/-- The field element with the given bits. -/
def ofBits (n : ℕ) (v : Fin (fieldDeg n) → ZMod 2) : Fld n :=
  GF.ofNat' (∑ h : Fin (fieldDeg n), (v h).val * 2 ^ (h : ℕ))

/-- The low `d` bits of a natural number. -/
theorem sum_testBit (a d : ℕ) :
    ∑ h ∈ Finset.range d, (if a.testBit h then 1 else 0) * 2 ^ h = a % 2 ^ d := by
  induction d with
  | zero => simp [Nat.mod_one]
  | succ d ih =>
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ d) with h0 | h1
    · simp [h0]
    · simp [h1, mul_comm]

theorem ofBits_bits (n : ℕ) (x : Fld n) : ofBits n (bits n x) = x := by
  have hval : ∀ b : Bool, ((if b then (1 : ZMod 2) else 0).val) = if b then 1 else 0 := by
    intro b; cases b <;> rfl
  have hlt : x.val < 2 ^ fieldDeg n := by
    have := x.isLt
    rwa [deg_modulus] at this
  unfold ofBits
  simp only [bits_apply, hval]
  rw [Fin.sum_univ_eq_sum_range (fun h => (if x.val.testBit h then 1 else 0) * 2 ^ h),
    sum_testBit, Nat.mod_eq_of_lt hlt]
  ext
  exact GF.ofNat'_val_of_lt x.isLt

/-- The label `α_i` of eliminated coordinate `i`: the binary expansion of `i + 1`. -/
def label (n s : ℕ) (i : Fin s) : Fld n := GF.ofNat' ((i : ℕ) + 1)

variable {n s : ℕ}

theorem label_val (hs : s < 2 ^ fieldDeg n) (i : Fin s) : (label n s i).val = (i : ℕ) + 1 := by
  apply GF.ofNat'_val_of_lt
  rw [deg_modulus]
  omega

theorem label_injective (hs : s < 2 ^ fieldDeg n) : Function.Injective (label n s) := by
  intro i j hij
  have := congrArg GF.val hij
  rw [label_val hs, label_val hs] at this
  exact Fin.ext (by omega)

theorem label_ne_zero (hs : s < 2 ^ fieldDeg n) (i : Fin s) : label n s i ≠ 0 := by
  intro h
  have := congrArg GF.val h
  rw [label_val hs] at this
  have h0 : (0 : Fld n).val = 0 := GF.zero_val
  omega

/-- The frequency of a multiset of labels on the binary grid with `m` registers per visit. -/
def gridFreq (n s L : ℕ) (μ : Multiset (Fin s)) : BGrid L (fieldDeg n) :=
  msFreqB (bits n) (label n s) μ

/-- The labels, stored once. -/
def labelArr (n s : ℕ) : Array (Fld n) := Array.ofFn (label n s)

theorem labelArr_getD (n s : ℕ) : (fun i : Fin s => (labelArr n s).getD i 0) = label n s := by
  funext i
  simp [labelArr, Array.getD, i.2]

/-- **The decoder of the binary grid** over `𝔽_{2^m}` (the labels are computed once). -/
def gridDecode (n s L : ℕ) (w : BGrid L (fieldDeg n)) : Option (Multiset (Fin s)) :=
  let A := labelArr n s
  Decoder.decodeB (bits n) (ofBits n) (fun i => A.getD i 0) L w

theorem gridDecode_eq (n s L : ℕ) (w : BGrid L (fieldDeg n)) :
    gridDecode n s L w = Decoder.decodeB (bits n) (ofBits n) (label n s) L w := by
  unfold gridDecode
  dsimp only
  rw [labelArr_getD]

variable {L : ℕ}

/-- **Multiset recovery through `L`.** -/
theorem gridFreq_injective (hs : s < 2 ^ fieldDeg n) {μ ν : Multiset (Fin s)}
    (hμ : Multiset.card μ ≤ L) (hν : Multiset.card ν ≤ L)
    (h : gridFreq n s L μ = gridFreq n s L ν) : μ = ν :=
  msFreqB_injective (bits n) (label n s) (bits_injective n) (label_injective hs)
    (label_ne_zero hs) hμ hν h

/-- **Degree separation through `2L`.** -/
theorem gridFreq_ne_of_card_ne {μ ν : Multiset (Fin s)} (hμ : Multiset.card μ ≤ 2 * L)
    (hν : Multiset.card ν ≤ 2 * L) (hne : Multiset.card μ ≠ Multiset.card ν) :
    gridFreq n s L μ ≠ gridFreq n s L ν :=
  msFreqB_ne_of_card_ne (bits n) (label n s) hμ hν hne

/-- **The all-input specification of the decoder.** -/
theorem gridDecode_eq_some_iff (hs : s < 2 ^ fieldDeg n) {w : BGrid L (fieldDeg n)}
    {μ : Multiset (Fin s)} :
    gridDecode n s L w = some μ ↔ Multiset.card μ ≤ L ∧ gridFreq n s L μ = w := by
  rw [gridDecode_eq]
  exact Decoder.decodeB_eq_some_iff (bits n) (ofBits n) (ofBits_bits n) (label_injective hs)
    (label_ne_zero hs)

/-- **The valid-frequency inverse.** -/
theorem gridDecode_freq (hs : s < 2 ^ fieldDeg n) {μ : Multiset (Fin s)}
    (hμ : Multiset.card μ ≤ L) : gridDecode n s L (gridFreq n s L μ) = some μ :=
  (gridDecode_eq_some_iff hs).2 ⟨hμ, rfl⟩

/-- The default `none` is returned exactly at the addresses that are not valid frequencies. -/
theorem gridDecode_eq_none_iff (hs : s < 2 ^ fieldDeg n) {w : BGrid L (fieldDeg n)} :
    gridDecode n s L w = none ↔
      ∀ μ : Multiset (Fin s), Multiset.card μ ≤ L → gridFreq n s L μ ≠ w := by
  rw [gridDecode_eq]
  exact Decoder.decodeB_eq_none_iff (bits n) (ofBits n) (ofBits_bits n) (label_injective hs)
    (label_ne_zero hs)

end Refined

end LinearQuerySynthesis
