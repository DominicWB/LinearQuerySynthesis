/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Bitwise

/-!
# Executable binary fields `𝔽_{2^d}` (Appendices H.1 and H.3)

The decoder of the binary grid works in a field `𝔽_{2^m}` with a polynomial basis. This file builds
that field executably.

* Polynomials over `𝔽₂` are bit vectors `a : ℕ` (bit `i` is the coefficient of `X^i`);
  `toPoly a : 𝔽₂[X]` is the polynomial they represent. Addition is `xor` (`toPoly_xor`),
  `pmul` is schoolbook carry-less multiplication (`toPoly_pmul`) and `pmod` schoolbook reduction
  (`pmod_spec`: same class modulo `f`, degree below `deg f`).
* `GF f` (`f` a bit vector of degree `d`): the residues of degree `< d`, with executable field
  operations; the inverse is `x^(2^d - 2)` by square-and-multiply. For irreducible `toPoly f`,
  `GF.field` makes `GF f` a field, by pulling back the field `AdjoinRoot (toPoly f)` along the
  injective map `x ↦ [toPoly x]`.
* `irrTest`, `findIrr d`: trial division by all polynomials of degree `1, …, ⌊d/2⌋`, and the first
  bit vector of degree `d` that passes. `irrTest_iff` proves the test exact, and
  `exists_irreducible` (from the Galois field of order `2^d`) that the search succeeds; thus
  `findIrr_spec`: `toPoly (findIrr d)` is irreducible of degree `d` for `d ≥ 1`.
* `GF.coord`: the `d` binary coordinates, an injective additive map (`coord_injective`).
-/

open Polynomial

namespace LinearQuerySynthesis

namespace Refined

namespace GF2

/-! ### Bit vectors as polynomials over `𝔽₂` -/

/-- The polynomial over `𝔽₂` with coefficient `1` at the set bits of `a`. -/
noncomputable def toPoly (a : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range a.size, monomial i (if a.testBit i then (1 : ZMod 2) else 0)

theorem testBit_ge_size {a i : ℕ} (h : a.size ≤ i) : a.testBit i = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right
    (by norm_num) h))

theorem coeff_toPoly (a i : ℕ) : (toPoly a).coeff i = if a.testBit i then 1 else 0 := by
  rw [toPoly, finsetSum_coeff]
  by_cases hi : i < a.size
  · rw [Finset.sum_eq_single i (fun j _ hj => by rw [coeff_monomial, ite_eq_right hj])
      (fun h => absurd (Finset.mem_range.2 hi) h), coeff_monomial, ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun j hj => by
      rw [coeff_monomial, ite_eq_right]; intro h; subst h; exact hi (Finset.mem_range.1 hj)]
    rw [testBit_ge_size (not_lt.1 hi)]; simp

theorem toPoly_injective : Function.Injective toPoly := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_toPoly] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

@[simp] theorem toPoly_zero : toPoly 0 = 0 := by
  ext i; simp [coeff_toPoly]

theorem toPoly_one : toPoly 1 = 1 := by
  ext i
  rw [coeff_toPoly, coeff_one]
  rcases i with _ | i
  · simp
  · simp [Nat.testBit_succ]

theorem toPoly_xor (a b : ℕ) : toPoly (a ^^^ b) = toPoly a + toPoly b := by
  ext i
  rw [coeff_add, coeff_toPoly, coeff_toPoly, coeff_toPoly, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem toPoly_shiftLeft (a k : ℕ) : toPoly (a <<< k) = X ^ k * toPoly a := by
  ext i
  rw [coeff_toPoly, coeff_X_pow_mul', Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h, coeff_toPoly]
  · simp [h]

/-- `toPoly a = (a mod 2) + X · toPoly ⌊a/2⌋`. -/
theorem toPoly_bit (a : ℕ) :
    toPoly a = C (if a % 2 = 1 then 1 else 0) + X * toPoly (a / 2) := by
  ext i
  rw [coeff_add, coeff_C, coeff_toPoly]
  rcases i with _ | i
  · simp [Nat.testBit_zero]
  · rw [coeff_X_mul, coeff_toPoly, Nat.testBit_succ]
    simp

theorem degree_toPoly_lt {a k : ℕ} (h : a < 2 ^ k) : (toPoly a).degree < k := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_toPoly, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right
    (by norm_num) hi))]
  simp

theorem lt_of_degree_toPoly_lt {a k : ℕ} (h : (toPoly a).degree < k) : a < 2 ^ k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  have := (degree_lt_iff_coeff_zero _ _).1 h i (by exact_mod_cast hi)
  rw [coeff_toPoly] at this
  cases hb : a.testBit i
  · rfl
  · simp [hb] at this

theorem natDegree_toPoly {a : ℕ} (ha : a ≠ 0) : (toPoly a).natDegree = a.size - 1 := by
  have hs : 0 < a.size := Nat.pos_of_ne_zero (fun h => ha (Nat.size_eq_zero.1 h))
  have hlt : (toPoly a).degree < (a.size : WithBot ℕ) := degree_toPoly_lt (Nat.lt_size_self a)
  have htop : a.testBit (a.size - 1) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.1 (by omega)
    have h2 : a < 2 ^ (a.size - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hs]; exact Nat.lt_size_self a
    have h3 : a / 2 ^ (a.size - 1) = 1 := by
      have hp : 0 < 2 ^ (a.size - 1) := Nat.two_pow_pos _
      have h4 : a / 2 ^ (a.size - 1) < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
      have h5 : 1 ≤ a / 2 ^ (a.size - 1) := (Nat.le_div_iff_mul_le hp).2 (by linarith)
      omega
    simp [h3]
  have hc : (toPoly a).coeff (a.size - 1) ≠ 0 := by rw [coeff_toPoly, htop]; simp
  have hne : toPoly a ≠ 0 := fun h => hc (by rw [h, coeff_zero])
  apply le_antisymm
  · have := (natDegree_lt_iff_degree_lt hne).2 hlt
    omega
  · exact le_natDegree_of_ne_zero hc

/-- Every polynomial over `𝔽₂` is represented by a bit vector. -/
theorem exists_toPoly_eq (p : (ZMod 2)[X]) : ∃ a, toPoly a = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a ^^^ b, toPoly_xor a b⟩
  | monomial n c =>
    have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h01 c with rfl | rfl
    · exact ⟨0, by simp⟩
    · refine ⟨1 <<< n, ?_⟩
      rw [toPoly_shiftLeft, toPoly_one, mul_one, ← monomial_one_right_eq_X_pow]

theorem testBit_size_sub_one {a : ℕ} (ha : a ≠ 0) : a.testBit (a.size - 1) = true := by
  have hs : 0 < a.size := Nat.pos_of_ne_zero (fun h => ha (Nat.size_eq_zero.1 h))
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have h1 : 2 ^ (a.size - 1) ≤ a := Nat.lt_size.1 (by omega)
  have h2 : a < 2 ^ (a.size - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hs]; exact Nat.lt_size_self a
  have hp : 0 < 2 ^ (a.size - 1) := Nat.two_pow_pos _
  have h4 : a / 2 ^ (a.size - 1) < 2 := (Nat.div_lt_iff_lt_mul hp).2 (by linarith)
  have h5 : 1 ≤ a / 2 ^ (a.size - 1) := (Nat.le_div_iff_mul_le hp).2 (by linarith)
  have h3 : a / 2 ^ (a.size - 1) = 1 := by omega
  simp [h3]

theorem lt_two_pow_size_sub_one {r f : ℕ} (h : r.size < f.size) : r < 2 ^ (f.size - 1) :=
  Nat.size_le.1 (by omega)

theorem toPoly_ne_zero {a : ℕ} (ha : a ≠ 0) : toPoly a ≠ 0 := by
  intro h
  apply ha
  apply toPoly_injective
  rw [h, toPoly_zero]

/-! ### Schoolbook multiplication and reduction -/

/-- The carry-less (schoolbook) product of two bit vectors. -/
def pmul (a b : ℕ) : ℕ :=
  if _h : b = 0 then 0 else (if b % 2 = 1 then a else 0) ^^^ pmul (a <<< 1) (b / 2)
termination_by b
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by norm_num)

theorem toPoly_pmul (a b : ℕ) : toPoly (pmul a b) = toPoly a * toPoly b := by
  induction b using Nat.strong_induction_on generalizing a with
  | _ b ih =>
    rw [pmul]
    by_cases h0 : b = 0
    · subst h0; simp
    · rw [dite_eq_right h0, toPoly_xor, ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0)
        (by norm_num)), toPoly_shiftLeft, pow_one]
      conv_rhs => rw [toPoly_bit b]
      by_cases h1 : b % 2 = 1
      · simp only [h1, ite_true, map_one]; ring
      · simp only [h1, ite_false, toPoly_zero, map_zero]; ring

/-- One reduction step: clear the top bit of `a` with the copy of `f` shifted under it. -/
def pmodStep (f a : ℕ) : ℕ := a ^^^ (f <<< (a.size - f.size))

/-- Schoolbook reduction modulo `f`, with fuel. -/
def pmodAux (f : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | fuel + 1, a => if a.size < f.size then a else pmodAux f fuel (pmodStep f a)

/-- Schoolbook reduction of `a` modulo `f`. -/
def pmod (a f : ℕ) : ℕ := pmodAux f a.size a

theorem size_pmodStep {f a : ℕ} (hf : f ≠ 0) (hfa : f.size ≤ a.size) :
    (pmodStep f a).size < a.size := by
  have ha : a ≠ 0 := by
    intro h; subst h
    have : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
    simp at hfa; omega
  have hs : 0 < a.size := Nat.pos_of_ne_zero (fun h => ha (Nat.size_eq_zero.1 h))
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  suffices hlt : pmodStep f a < 2 ^ (a.size - 1) by
    have := Nat.size_le.2 hlt
    omega
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [pmodStep, Nat.testBit_xor, Nat.testBit_shiftLeft]
  rcases Nat.eq_or_lt_of_le hi with h | h
  · -- the top bit cancels
    subst h
    rw [testBit_size_sub_one ha]
    have hk : a.size - 1 - (a.size - f.size) = f.size - 1 := by omega
    simp [hk, testBit_size_sub_one hf]
    omega
  · rw [testBit_ge_size (by omega : a.size ≤ i)]
    have : f.testBit (i - (a.size - f.size)) = false := testBit_ge_size (by omega)
    simp [this]

theorem pmodAux_size {f : ℕ} (hf : f ≠ 0) :
    ∀ fuel a, a.size ≤ fuel → (pmodAux f fuel a).size < f.size := by
  have hfs : 0 < f.size := Nat.pos_of_ne_zero (fun h => hf (Nat.size_eq_zero.1 h))
  intro fuel
  induction fuel with
  | zero =>
    intro a ha
    simp only [pmodAux]
    omega
  | succ fuel ih =>
    intro a ha
    simp only [pmodAux]
    split_ifs with h
    · exact h
    · exact ih _ (by have := size_pmodStep hf (not_lt.1 h); omega)

theorem pmodAux_dvd (f : ℕ) :
    ∀ fuel a, toPoly f ∣ toPoly a + toPoly (pmodAux f fuel a) := by
  intro fuel
  induction fuel with
  | zero => intro a; simp [pmodAux, CharTwo.add_self_eq_zero]
  | succ fuel ih =>
    intro a
    simp only [pmodAux]
    split_ifs with h
    · simp [CharTwo.add_self_eq_zero]
    · have h1 := ih (pmodStep f a)
      have e : toPoly (pmodStep f a) = toPoly a + X ^ (a.size - f.size) * toPoly f := by
        rw [pmodStep, toPoly_xor, toPoly_shiftLeft]
      rw [e] at h1
      have h2 : toPoly a + toPoly (pmodAux f fuel (pmodStep f a)) =
          (toPoly a + X ^ (a.size - f.size) * toPoly f + toPoly (pmodAux f fuel (pmodStep f a)))
            - X ^ (a.size - f.size) * toPoly f := by ring
      rw [h2]
      exact dvd_sub h1 (dvd_mul_left _ _)

/-- **Schoolbook reduction is correct**: `pmod a f` has degree below `deg f` and represents the
class of `a` modulo `f`. -/
theorem pmod_spec {f : ℕ} (hf : f ≠ 0) (a : ℕ) :
    pmod a f < 2 ^ (f.size - 1) ∧ toPoly f ∣ toPoly a + toPoly (pmod a f) :=
  ⟨lt_two_pow_size_sub_one (pmodAux_size hf _ _ le_rfl), pmodAux_dvd f _ _⟩

/-- `pmod a g = 0` exactly when `toPoly g` divides `toPoly a`. -/
theorem pmod_eq_zero_iff {g : ℕ} (hg : g ≠ 0) (a : ℕ) : pmod a g = 0 ↔ toPoly g ∣ toPoly a := by
  obtain ⟨hlt, hdvd⟩ := pmod_spec hg a
  constructor
  · intro h
    rw [h, toPoly_zero, add_zero] at hdvd
    exact hdvd
  · intro h
    have h2 : toPoly g ∣ toPoly (pmod a g) := by
      have := dvd_sub hdvd h
      rwa [add_sub_cancel_left] at this
    by_contra hne
    have hdeg : (toPoly (pmod a g)).degree < (toPoly g).degree := by
      rw [degree_eq_natDegree (toPoly_ne_zero hg), natDegree_toPoly hg]
      exact degree_toPoly_lt hlt
    exact toPoly_ne_zero hne (eq_zero_of_dvd_of_degree_lt h2 hdeg)

/-! ### Irreducible moduli -/

theorem leadingCoeff_toPoly {f : ℕ} (hf : f ≠ 0) : (toPoly f).leadingCoeff = 1 := by
  rw [leadingCoeff, natDegree_toPoly hf, coeff_toPoly, testBit_size_sub_one hf]; rfl

theorem monic_toPoly {f : ℕ} (hf : f ≠ 0) : (toPoly f).Monic := leadingCoeff_toPoly hf

theorem irreducible_size {f : ℕ} (h : Irreducible (toPoly f)) : f ≠ 0 ∧ 1 ≤ f.size - 1 := by
  have hf : f ≠ 0 := by
    rintro rfl
    rw [toPoly_zero] at h
    exact not_irreducible_zero h
  refine ⟨hf, ?_⟩
  have := degree_pos_of_irreducible h
  rw [degree_eq_natDegree (toPoly_ne_zero hf), natDegree_toPoly hf] at this
  exact_mod_cast this

/-! ### The residue field `GF f` -/

/-- Residues modulo `f`: bit vectors of degree below `deg f = f.size - 1`. -/
structure GF (f : ℕ) where
  /-- The bit vector of the residue. -/
  val : ℕ
  isLt : val < 2 ^ (f.size - 1)
  deriving DecidableEq

namespace GF

variable {f : ℕ}

@[ext] theorem ext {x y : GF f} (h : x.val = y.val) : x = y := by
  cases x; cases y; simp only at h; subst h; rfl

/-- Reduce a bit vector into the range of `GF f` (the identity on residues). -/
def ofNat' (a : ℕ) : GF f := ⟨a % 2 ^ (f.size - 1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem ofNat'_val_of_lt {a : ℕ} (h : a < 2 ^ (f.size - 1)) : (ofNat' a : GF f).val = a :=
  Nat.mod_eq_of_lt h

instance : Zero (GF f) := ⟨ofNat' 0⟩
instance : One (GF f) := ⟨ofNat' 1⟩
instance : Add (GF f) := ⟨fun x y => ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩⟩
instance : Neg (GF f) := ⟨fun x => x⟩
instance : Sub (GF f) := ⟨fun x y => x + y⟩
instance : Mul (GF f) := ⟨fun x y => ofNat' (pmod (pmul x.val y.val) f)⟩

theorem zero_val : (0 : GF f).val = 0 := by simp [OfNat.ofNat, Zero.zero, ofNat']
theorem add_val (x y : GF f) : (x + y).val = x.val ^^^ y.val := rfl
theorem mul_val (x y : GF f) : (x * y).val = pmod (pmul x.val y.val) f % 2 ^ (f.size - 1) := rfl

/-- Square-and-multiply. -/
def gpow (x : GF f) (n : ℕ) : GF f :=
  if _h : n = 0 then 1 else
    if n % 2 = 1 then x * gpow (x * x) (n / 2) else gpow (x * x) (n / 2)
termination_by n
decreasing_by
  all_goals exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by norm_num)

instance : Pow (GF f) ℕ := ⟨gpow⟩
instance : Inv (GF f) := ⟨fun x => if x = 0 then 0 else gpow x (2 ^ (f.size - 1) - 2)⟩
instance : Div (GF f) := ⟨fun x y => x * y⁻¹⟩
instance : NatCast (GF f) := ⟨fun n => if n % 2 = 0 then 0 else 1⟩
instance : IntCast (GF f) := ⟨fun n => if n % 2 = 0 then 0 else 1⟩
instance : SMul ℕ (GF f) := ⟨fun n x => if n % 2 = 0 then 0 else x⟩
instance : SMul ℤ (GF f) := ⟨fun n x => if n % 2 = 0 then 0 else x⟩
instance : Pow (GF f) ℤ := ⟨fun x n => match n with
  | Int.ofNat k => gpow x k
  | Int.negSucc k => (gpow x (k + 1))⁻¹⟩
instance : NNRatCast (GF f) := ⟨fun q => (q.num : GF f) / (q.den : GF f)⟩
instance : RatCast (GF f) := ⟨fun q => (q.num : GF f) / (q.den : GF f)⟩
instance : SMul ℚ≥0 (GF f) := ⟨fun q x => (q : GF f) * x⟩
instance : SMul ℚ (GF f) := ⟨fun q x => (q : GF f) * x⟩

/-- `GF f` has `2^{deg f}` elements. -/
def equivFin : GF f ≃ Fin (2 ^ (f.size - 1)) where
  toFun x := ⟨x.val, x.isLt⟩
  invFun i := ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (GF f) := Fintype.ofEquiv _ equivFin.symm

theorem card_GF : Fintype.card (GF f) = 2 ^ (f.size - 1) := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

/-! #### The class map into `𝔽₂[X]/(f)` -/

/-- The class of a residue in `𝔽₂[X]/(f)`. -/
noncomputable def toK (x : GF f) : AdjoinRoot (toPoly f) := AdjoinRoot.mk (toPoly f) (toPoly x.val)

theorem charTwo_sub (p q : (ZMod 2)[X]) : p - q = p + q := by
  rw [sub_eq_add_neg, CharTwo.neg_eq]

theorem toK_injective (hf : f ≠ 0) : Function.Injective (toK (f := f)) := by
  intro x y h
  rw [toK, toK, AdjoinRoot.mk_eq_mk] at h
  have hdeg : (toPoly x.val - toPoly y.val).degree < (toPoly f).degree := by
    rw [degree_eq_natDegree (toPoly_ne_zero hf), natDegree_toPoly hf]
    exact lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_toPoly_lt x.isLt)
      (degree_toPoly_lt y.isLt))
  have h0 := eq_zero_of_dvd_of_degree_lt h hdeg
  ext
  exact toPoly_injective (sub_eq_zero.1 h0)

theorem toK_surjective (hf : f ≠ 0) : Function.Surjective (toK (f := f)) := by
  intro z
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    have hr : (p %ₘ toPoly f).degree < (toPoly f).degree :=
      degree_modByMonic_lt _ (monic_toPoly hf)
    obtain ⟨a, ha⟩ := exists_toPoly_eq (p %ₘ toPoly f)
    have hlt : a < 2 ^ (f.size - 1) := by
      apply lt_of_degree_toPoly_lt
      rw [ha]
      rw [degree_eq_natDegree (toPoly_ne_zero hf), natDegree_toPoly hf] at hr
      exact hr
    refine ⟨⟨a, hlt⟩, ?_⟩
    rw [toK, AdjoinRoot.mk_eq_mk]
    simp only
    rw [ha]
    have hp := modByMonic_add_div p (toPoly f)
    exact ⟨-(p /ₘ toPoly f), by linear_combination hp⟩

theorem toK_zero : toK (0 : GF f) = 0 := by
  rw [toK, zero_val, toPoly_zero, map_zero]

theorem toK_one (hd : 1 ≤ f.size - 1) : toK (1 : GF f) = 1 := by
  have h : (1 : GF f).val = 1 := by
    show 1 % 2 ^ (f.size - 1) = 1
    exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
  rw [toK, h, toPoly_one, map_one]

theorem toK_add (x y : GF f) : toK (x + y) = toK x + toK y := by
  rw [toK, add_val, toPoly_xor, map_add]; rfl

theorem toK_mul (hf : f ≠ 0) (x y : GF f) : toK (x * y) = toK x * toK y := by
  obtain ⟨hlt, hdvd⟩ := pmod_spec hf (pmul x.val y.val)
  rw [toK, mul_val, Nat.mod_eq_of_lt hlt, toK, toK, ← map_mul, AdjoinRoot.mk_eq_mk,
    ← toPoly_pmul, charTwo_sub, add_comm]
  exact hdvd

theorem toK_neg (x : GF f) : toK (-x) = -toK x := by
  show toK x = -toK x
  rw [toK, ← map_neg, CharTwo.neg_eq]

theorem toK_sub (x y : GF f) : toK (x - y) = toK x - toK y := by
  show toK (x + y) = _
  rw [toK_add, sub_eq_add_neg, ← toK_neg]; rfl

theorem gpow_eq (x : GF f) (n : ℕ) : gpow x n = if n = 0 then 1 else
    if n % 2 = 1 then x * gpow (x * x) (n / 2) else gpow (x * x) (n / 2) := by
  rw [gpow]; simp only [dite_eq_ite]

theorem toK_gpow (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) (x : GF f) (n : ℕ) :
    toK (gpow x n) = toK x ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [gpow_eq]
    by_cases h0 : n = 0
    · subst h0; simp [toK_one hd]
    · have hlt : n / 2 < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num)
      have hn : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      by_cases h1 : n % 2 = 1
      · rw [ite_eq_right h0, ite_eq_left h1, toK_mul hf, ih _ hlt, toK_mul hf, ← sq, ← pow_mul]
        conv_rhs => rw [hn, h1, pow_succ]
        ring
      · rw [ite_eq_right h0, ite_eq_right h1, ih _ hlt, toK_mul hf, ← sq, ← pow_mul]
        have h1' : n % 2 = 0 := by omega
        conv_rhs => rw [hn, h1', add_zero]

theorem toK_npow (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) (x : GF f) (n : ℕ) :
    toK (x ^ n) = toK x ^ n :=
  toK_gpow hf hd x n

theorem two_eq_zero_K : (2 : AdjoinRoot (toPoly f)) = 0 := by
  have h1 : (2 : AdjoinRoot (toPoly f)) = AdjoinRoot.mk (toPoly f) 2 := (map_ofNat _ 2).symm
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    rw [show (2 : (ZMod 2)[X]) = C 2 from (map_ofNat C 2).symm]
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rw [h1, h2, map_zero]

theorem natCast_K (n : ℕ) : (n : AdjoinRoot (toPoly f)) = if n % 2 = 0 then 0 else 1 := by
  conv_lhs => rw [← Nat.div_add_mod n 2]
  push_cast
  rw [two_eq_zero_K, zero_mul, zero_add]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem intCast_K (n : ℤ) : (n : AdjoinRoot (toPoly f)) = if n % 2 = 0 then 0 else 1 := by
  have hn : n = 2 * (n / 2) + n % 2 := by omega
  conv_lhs => rw [hn]
  push_cast
  rw [two_eq_zero_K, zero_mul, zero_add]
  rcases Int.emod_two_eq n with h | h <;> simp [h]

theorem toK_natCast (hd : 1 ≤ f.size - 1) (n : ℕ) : toK (n : GF f) = n := by
  rw [natCast_K]
  show toK (if n % 2 = 0 then 0 else 1) = _
  split_ifs
  · exact toK_zero
  · exact toK_one hd

theorem toK_intCast (hd : 1 ≤ f.size - 1) (n : ℤ) : toK (n : GF f) = n := by
  rw [intCast_K]
  show toK (if n % 2 = 0 then 0 else 1) = _
  split_ifs
  · exact toK_zero
  · exact toK_one hd

theorem toK_nsmul (n : ℕ) (x : GF f) : toK (n • x) = n • toK x := by
  rw [nsmul_eq_mul, natCast_K]
  show toK (if n % 2 = 0 then 0 else x) = _
  split_ifs <;> simp [toK_zero]

theorem toK_zsmul (n : ℤ) (x : GF f) : toK (n • x) = n • toK x := by
  rw [zsmul_eq_mul, intCast_K]
  show toK (if n % 2 = 0 then 0 else x) = _
  split_ifs <;> simp [toK_zero]

section Irr

variable [hirr : Fact (Irreducible (toPoly f))]

theorem f_ne_zero : f ≠ 0 := (irreducible_size hirr.out).1
theorem one_le_deg : 1 ≤ f.size - 1 := (irreducible_size hirr.out).2

theorem toK_inv (x : GF f) : toK x⁻¹ = (toK x)⁻¹ := by
  have hf := f_ne_zero (f := f)
  have hd := one_le_deg (f := f)
  by_cases hx : x = 0
  · show toK (if x = 0 then 0 else _) = _
    rw [ite_eq_left hx, hx, toK_zero, inv_zero]
  · show toK (if x = 0 then 0 else _) = _
    rw [ite_eq_right hx, toK_gpow hf hd]
    let _ : Fintype (AdjoinRoot (toPoly f)) :=
      Fintype.ofBijective toK ⟨toK_injective hf, toK_surjective hf⟩
    have hcard : Fintype.card (AdjoinRoot (toPoly f)) = 2 ^ (f.size - 1) := by
      rw [← card_GF (f := f)]
      exact (Fintype.card_of_bijective ⟨toK_injective hf, toK_surjective hf⟩).symm
    have hne : toK x ≠ 0 := fun h => hx (toK_injective hf (by rw [h, toK_zero]))
    have hF := FiniteField.pow_card_sub_one_eq_one (toK x) hne
    rw [hcard] at hF
    have h2 : 2 ≤ 2 ^ (f.size - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (f.size - 1) := Nat.pow_le_pow_right (by norm_num) hd
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, show 2 ^ (f.size - 1) - 2 + 1 = 2 ^ (f.size - 1) - 1 by omega]
    exact hF

theorem toK_div (x y : GF f) : toK (x / y) = toK x / toK y := by
  show toK (x * y⁻¹) = _
  rw [toK_mul f_ne_zero, toK_inv, div_eq_mul_inv]

theorem toK_zpow (x : GF f) (n : ℤ) : toK (x ^ n) = toK x ^ n := by
  rcases n with k | k
  · show toK (gpow x k) = _
    rw [toK_gpow f_ne_zero one_le_deg, Int.ofNat_eq_natCast, zpow_natCast]
  · show toK (gpow x (k + 1))⁻¹ = _
    rw [toK_inv, toK_gpow f_ne_zero one_le_deg, zpow_negSucc]

theorem toK_nnratCast (q : ℚ≥0) : toK (q : GF f) = q := by
  show toK ((q.num : GF f) / (q.den : GF f)) = _
  rw [toK_div, toK_natCast one_le_deg, toK_natCast one_le_deg, NNRat.cast_def]

theorem toK_ratCast (q : ℚ) : toK (q : GF f) = q := by
  show toK ((q.num : GF f) / (q.den : GF f)) = _
  rw [toK_div, toK_intCast one_le_deg, toK_natCast one_le_deg, Rat.cast_def]

theorem toK_nnqsmul (q : ℚ≥0) (x : GF f) : toK (q • x) = q • toK x := by
  show toK ((q : GF f) * x) = _
  rw [toK_mul f_ne_zero, toK_nnratCast, NNRat.smul_def]

theorem toK_qsmul (q : ℚ) (x : GF f) : toK (q • x) = q • toK x := by
  show toK ((q : GF f) * x) = _
  rw [toK_mul f_ne_zero, toK_ratCast, Rat.smul_def]

set_option warn.classDefReducibility false in
/-- The field structure of `𝔽₂[X]/(f)` pulled back along the injective class map. Its data are the
executable operations above; it is used only for its proofs. -/
noncomputable def fieldAux : Field (GF f) :=
  (toK_injective f_ne_zero).field toK toK_zero (toK_one one_le_deg) toK_add (toK_mul f_ne_zero)
    toK_neg toK_sub toK_inv toK_div toK_nsmul toK_zsmul toK_nnqsmul
    toK_qsmul (toK_npow f_ne_zero one_le_deg) toK_zpow (toK_natCast one_le_deg)
    (toK_intCast one_le_deg) toK_nnratCast toK_ratCast

/-- **`GF f` is a field** when `toPoly f` is irreducible, with the executable operations above;
the axioms are those of `fieldAux`. -/
instance field : Field (GF f) where
  zero := 0
  add := (· + ·)
  add_assoc := by exact (fieldAux (f := f)).add_assoc
  zero_add := by exact (fieldAux (f := f)).zero_add
  add_zero := by exact (fieldAux (f := f)).add_zero
  nsmul := fun n x => n • x
  nsmul_zero := by exact (fieldAux (f := f)).nsmul_zero
  nsmul_succ := by exact (fieldAux (f := f)).nsmul_succ
  add_comm := by exact (fieldAux (f := f)).add_comm
  one := 1
  mul := (· * ·)
  mul_assoc := by exact (fieldAux (f := f)).mul_assoc
  one_mul := by exact (fieldAux (f := f)).one_mul
  mul_one := by exact (fieldAux (f := f)).mul_one
  npow := fun n x => x ^ n
  npow_zero := by exact (fieldAux (f := f)).npow_zero
  npow_succ := by exact (fieldAux (f := f)).npow_succ
  zero_mul := by exact (fieldAux (f := f)).zero_mul
  mul_zero := by exact (fieldAux (f := f)).mul_zero
  left_distrib := by exact (fieldAux (f := f)).left_distrib
  right_distrib := by exact (fieldAux (f := f)).right_distrib
  natCast := fun n => (n : GF f)
  natCast_zero := by exact (fieldAux (f := f)).natCast_zero
  natCast_succ := by exact (fieldAux (f := f)).natCast_succ
  neg := Neg.neg
  sub := fun x y => x - y
  zsmul := fun n x => n • x
  sub_eq_add_neg := by exact (fieldAux (f := f)).sub_eq_add_neg
  zsmul_zero' := by exact (fieldAux (f := f)).zsmul_zero'
  zsmul_succ' := by exact (fieldAux (f := f)).zsmul_succ'
  zsmul_neg' := by exact (fieldAux (f := f)).zsmul_neg'
  neg_add_cancel := by exact (fieldAux (f := f)).neg_add_cancel
  intCast := fun n => (n : GF f)
  intCast_ofNat := by exact (fieldAux (f := f)).intCast_ofNat
  intCast_negSucc := by exact (fieldAux (f := f)).intCast_negSucc
  mul_comm := by exact (fieldAux (f := f)).mul_comm
  inv := fun x => x⁻¹
  div := fun x y => x / y
  zpow := fun n x => x ^ n
  div_eq_mul_inv := by exact (fieldAux (f := f)).div_eq_mul_inv
  zpow_zero' := by exact (fieldAux (f := f)).zpow_zero'
  zpow_succ' := by exact (fieldAux (f := f)).zpow_succ'
  zpow_neg' := by exact (fieldAux (f := f)).zpow_neg'
  exists_pair_ne := by exact (fieldAux (f := f)).exists_pair_ne
  nnratCast := fun q => (q : GF f)
  ratCast := fun q => (q : GF f)
  mul_inv_cancel := by exact (fieldAux (f := f)).mul_inv_cancel
  inv_zero := by exact (fieldAux (f := f)).inv_zero
  nnratCast_def := by exact (fieldAux (f := f)).nnratCast_def
  nnqsmul := fun q x => q • x
  nnqsmul_def := by exact (fieldAux (f := f)).nnqsmul_def
  ratCast_def := by exact (fieldAux (f := f)).ratCast_def
  qsmul := fun q x => q • x
  qsmul_def := by exact (fieldAux (f := f)).qsmul_def

instance charP : CharP (GF f) 2 := by
  refine CharTwo.of_one_ne_zero_of_two_eq_zero ?_ ?_
  · intro h
    have := congrArg toK h
    rw [toK_one one_le_deg, toK_zero] at this
    exact one_ne_zero this
  · show ((2 : ℕ) : GF f) = 0
    show (if 2 % 2 = 0 then 0 else 1 : GF f) = 0
    rfl

/-- The `d` binary coordinates of a residue (`d = deg f`). -/
def coord : GF f →+ (Fin (f.size - 1) → ZMod 2) where
  toFun x h := if x.val.testBit h then 1 else 0
  map_zero' := by
    funext h
    show (if (0 : GF f).val.testBit h then (1 : ZMod 2) else 0) = 0
    rw [zero_val]; simp
  map_add' x y := by
    funext h
    show (if (x + y).val.testBit h then (1 : ZMod 2) else 0) =
      (if x.val.testBit h then 1 else 0) + (if y.val.testBit h then 1 else 0)
    rw [add_val, Nat.testBit_xor]
    cases x.val.testBit h <;> cases y.val.testBit h <;> decide

theorem coord_injective : Function.Injective (coord (f := f)) := by
  intro x y h
  ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < f.size - 1
  · have := congrFun h ⟨i, hi⟩
    simp only [coord, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    cases hx : x.val.testBit i <;> cases hy : y.val.testBit i <;> simp_all
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by norm_num)
      (not_lt.1 hi))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le y.isLt
      (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]

end Irr

end GF

/-! ### Finding an irreducible modulus -/

/-- **Trial division**: no bit vector of degree `1, …, ⌊d/2⌋` divides `f` (`d = f.size - 1`). -/
def irrTest (f : ℕ) : Bool :=
  (List.range (2 ^ ((f.size - 1) / 2 + 1))).all fun g => decide (g < 2) || decide (pmod f g ≠ 0)

theorem irrTest_iff {f : ℕ} (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) :
    irrTest f = true ↔ Irreducible (toPoly f) := by
  have hf0 : toPoly f ≠ 0 := toPoly_ne_zero hf
  have hfu : ¬ IsUnit (toPoly f) := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_toPoly hf] at this
    omega
  rw [irreducible_iff_degree_lt (toPoly f) hf0 hfu, natDegree_toPoly hf]
  simp only [irrTest, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h q hq hdvd
    -- `q` is a nonzero polynomial of degree at most `d/2`
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hf0 (zero_dvd_iff.1 hdvd)
    obtain ⟨g, rfl⟩ := exists_toPoly_eq q
    have hg0 : g ≠ 0 := by rintro rfl; exact hq0 toPoly_zero
    have hglt : g < 2 ^ ((f.size - 1) / 2 + 1) := by
      apply lt_of_degree_toPoly_lt
      calc (toPoly g).degree ≤ ((f.size - 1) / 2 : ℕ) := hq
        _ < ((f.size - 1) / 2 + 1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
    rcases h g hglt with h1 | h1
    · -- degree zero: a unit
      have hg1 : g = 1 := by omega
      rw [hg1, toPoly_one]; exact isUnit_one
    · exact absurd ((pmod_eq_zero_iff hg0 f).2 hdvd) h1
  · intro h g hg
    by_cases hg2 : g < 2
    · exact Or.inl hg2
    · right
      intro hmod
      have hg0 : g ≠ 0 := by omega
      have hdvd := (pmod_eq_zero_iff hg0 f).1 hmod
      have hdeg : (toPoly g).degree ≤ ((f.size - 1) / 2 : ℕ) := by
        have := degree_toPoly_lt hg
        rw [Nat.cast_add, Nat.cast_one] at this
        exact Order.le_of_lt_succ this
      have hunit := h _ hdeg hdvd
      have := natDegree_eq_zero_of_isUnit hunit
      rw [natDegree_toPoly hg0] at this
      have hs : 2 ≤ g := by omega
      have : 2 ≤ g.size := by
        have := Nat.lt_size.2 (by simpa using hs : 2 ^ 1 ≤ g)
        omega
      omega

/-- An irreducible polynomial of every positive degree over `𝔽₂` (the minimal polynomial of a
primitive element of the Galois field of order `2^d`). -/
theorem exists_irreducible {d : ℕ} (hd : 1 ≤ d) :
    ∃ g : (ZMod 2)[X], Irreducible g ∧ g.natDegree = d := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 d)
  have h := (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) α).1 hα
  rw [GaloisField.finrank 2 (by omega)] at h
  exact ⟨minpoly (ZMod 2) α, minpoly.irreducible (IsIntegral.of_finite _ _), h⟩

/-- The first bit vector of degree `d` passing the trial-division test (`2^d` if there were none). -/
def findIrr (d : ℕ) : ℕ :=
  match (List.range (2 ^ d)).find? (fun t => irrTest (2 ^ d + t)) with
  | some t => 2 ^ d + t
  | none => 2 ^ d

theorem size_two_pow_add {d t : ℕ} (ht : t < 2 ^ d) : (2 ^ d + t).size = d + 1 := by
  apply le_antisymm
  · apply Nat.size_le.2
    rw [pow_succ]; omega
  · apply Nat.lt_size.2
    omega

/-- **The modulus is irreducible of degree `d`.** -/
theorem findIrr_spec {d : ℕ} (hd : 1 ≤ d) :
    (findIrr d).size = d + 1 ∧ Irreducible (toPoly (findIrr d)) := by
  obtain ⟨g, hg, hgd⟩ := exists_irreducible hd
  obtain ⟨a, rfl⟩ := exists_toPoly_eq g
  have ha0 : a ≠ 0 := by rintro rfl; rw [toPoly_zero] at hg; exact not_irreducible_zero hg
  rw [natDegree_toPoly ha0] at hgd
  have hlo : 2 ^ d ≤ a := Nat.lt_size.1 (by omega)
  have hhi : a < 2 ^ (d + 1) := by
    have := Nat.lt_size_self a
    rwa [show a.size = d + 1 by omega] at this
  have hta : a - 2 ^ d < 2 ^ d := by rw [pow_succ] at hhi; omega
  have htest : irrTest (2 ^ d + (a - 2 ^ d)) = true := by
    rw [show 2 ^ d + (a - 2 ^ d) = a by omega]
    exact (irrTest_iff ha0 (by omega)).2 hg
  have hsome : ((List.range (2 ^ d)).find? (fun t => irrTest (2 ^ d + t))).isSome := by
    rw [List.find?_isSome]
    exact ⟨a - 2 ^ d, List.mem_range.2 hta, htest⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hsome
  have htd : t < 2 ^ d := List.mem_range.1 (List.mem_of_find?_eq_some ht)
  have htt : irrTest (2 ^ d + t) = true := by
    have := List.find?_some ht
    simpa using this
  have hsize : (2 ^ d + t).size = d + 1 := size_two_pow_add htd
  have hf : findIrr d = 2 ^ d + t := by rw [findIrr, ht]
  rw [hf]
  refine ⟨hsize, (irrTest_iff (by positivity) (by omega)).1 htt⟩

end GF2

end Refined

end LinearQuerySynthesis
