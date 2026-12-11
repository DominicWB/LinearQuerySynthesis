/-
Defines the polynomial-gcd irreducibility test (`pgcdAux`, `pgcd`, `sqStep`, `gcdLoop`, `gcdTest`)
and search `findIrrG`, and proves equivalence with `findIrr`.

The cited fact used for "an irreducible polynomial passes all the tests" and "that factor divides
`X^{2^i} - X` at its degree `i`" is Mathlib's
`Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X` (for irreducible `g` over a finite field
`k`: `deg g ∣ n ↔ g ∣ X^{|k|^n} - X`).
-/
import LinearQuerySynthesis.Refined.GF2
import Mathlib.FieldTheory.Finite.Extension

/-! # Appendix H.5: the gcd irreducibility test is exact -/

namespace LinearQuerySynthesis

namespace Refined

namespace GF2

open Polynomial

/-!  ### The test (definitions of `Consistency.FieldGcd`) -/

/-- Euclid's algorithm on bit vectors, with fuel. -/
def pgcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | fuel + 1, a, b => if b = 0 then a else pgcdAux fuel b (pmod a b)

/-- **The gcd of two bit vectors** (`size (pmod a b) < size b`, so `size b + 1` steps suffice). -/
def pgcd (a b : ℕ) : ℕ := pgcdAux (b.size + 1) a b

/-- One squaring modulo `f`. -/
def sqStep (f x : ℕ) : ℕ := pmod (pmul x x) f

/-- The loop of the test: after `i` rounds the state holds `X^{2^i} mod f` and whether all the
gcds `gcd(f, X^{2^j} - X)`, `1 ≤ j ≤ i`, were one. -/
def gcdLoop (f : ℕ) : ℕ → ℕ × Bool
  | 0 => (pmod 2 f, true)
  | i + 1 =>
    let x := sqStep f (gcdLoop f i).1
    (x, (gcdLoop f i).2 && decide (pgcd f (x ^^^ 2) = 1))

/-- **The gcd irreducibility test of H.5**: iterated squaring of `X` modulo `f` and
`gcd(f, X^{2^i} - X) = 1` for `1 ≤ i ≤ ⌊d/2⌋`, `d = deg f = f.size - 1`. -/
def gcdTest (f : ℕ) : Bool := (gcdLoop f ((f.size - 1) / 2)).2

/-! ### Helper facts -/

theorem toPoly_two : toPoly 2 = X := by
  have h := toPoly_shiftLeft 1 1
  rw [toPoly_one, mul_one, pow_one] at h
  exact h

/-- A bit vector is a unit polynomial exactly when it is `1`. -/
theorem isUnit_toPoly_iff {a : ℕ} : IsUnit (toPoly a) ↔ a = 1 := by
  constructor
  · intro h
    have ha : a ≠ 0 := by
      rintro rfl
      rw [toPoly_zero] at h
      exact not_isUnit_zero h
    have h0 := natDegree_eq_zero_of_isUnit h
    rw [natDegree_toPoly ha] at h0
    have hs : 0 < a.size := Nat.pos_of_ne_zero (fun h => ha (Nat.size_eq_zero.1 h))
    have hlt : a < 2 ^ a.size := Nat.lt_size_self a
    rw [show a.size = 1 by omega] at hlt
    omega
  · rintro rfl
    rw [toPoly_one]
    exact isUnit_one

theorem pmod_size_lt {a b : ℕ} (hb : b ≠ 0) : (pmod a b).size + 1 ≤ b.size := by
  have h1 := Nat.size_le.2 (pmod_spec hb a).1
  have hs : 0 < b.size := Nat.pos_of_ne_zero (fun h => hb (Nat.size_eq_zero.1 h))
  omega

/-- One step of Euclid's algorithm keeps coprimality. -/
theorem isCoprime_pmod_iff {a b : ℕ} (hb : b ≠ 0) :
    IsCoprime (toPoly a) (toPoly b) ↔ IsCoprime (toPoly b) (toPoly (pmod a b)) := by
  obtain ⟨q, hq⟩ := (pmod_spec hb a).2
  have e : toPoly a = toPoly (pmod a b) + toPoly b * q := by
    rw [← hq, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
  rw [e, IsCoprime.add_mul_left_left_iff, isCoprime_comm]

theorem pgcdAux_eq_one_iff : ∀ fuel a b, b.size + 1 ≤ fuel →
    (pgcdAux fuel a b = 1 ↔ IsCoprime (toPoly a) (toPoly b))
  | 0, a, b, h => by omega
  | fuel + 1, a, b, h => by
    by_cases hb : b = 0
    · subst hb
      simp only [pgcdAux, ↓reduceIte, toPoly_zero, isCoprime_zero_right]
      exact isUnit_toPoly_iff.symm
    · have hs := pmod_size_lt (a := a) hb
      simp only [pgcdAux, hb, ↓reduceIte]
      rw [pgcdAux_eq_one_iff fuel b (pmod a b) (by omega), isCoprime_pmod_iff hb]

/-!  ### The gcd test is exact -/

/-- Euclid's algorithm on bit vectors computes coprimality, for every `a` (the target form
`pgcd_eq_one_iff` below assumes `a ≠ 0`, which is not needed). -/
theorem pgcd_eq_one_iff' (a b : ℕ) : pgcd a b = 1 ↔ IsCoprime (toPoly a) (toPoly b) :=
  pgcdAux_eq_one_iff _ a b le_rfl

/-- Euclid's algorithm on bit vectors computes coprimality. -/
theorem pgcd_eq_one_iff {a b : ℕ} (ha : a ≠ 0) :
    pgcd a b = 1 ↔ IsCoprime (toPoly a) (toPoly b) := by
  have _h := ha
  exact pgcd_eq_one_iff' a b

/-- The loop holds `X^{2^i} mod f`, for every nonzero `f` (the target form `gcdLoop_fst` below
also assumes `deg f ≥ 1`, which is not needed). -/
theorem gcdLoop_fst' {f : ℕ} (hf : f ≠ 0) (i : ℕ) :
    toPoly f ∣ toPoly (gcdLoop f i).1 - X ^ 2 ^ i ∧ (gcdLoop f i).1 < 2 ^ (f.size - 1) := by
  induction i with
  | zero =>
    obtain ⟨hlt, hdvd⟩ := pmod_spec hf 2
    refine ⟨?_, hlt⟩
    simp only [gcdLoop, pow_zero, pow_one]
    rw [CharTwo.sub_eq_add, add_comm, ← toPoly_two]
    exact hdvd
  | succ i ih =>
    obtain ⟨hlt, hdvd⟩ := pmod_spec hf (pmul (gcdLoop f i).1 (gcdLoop f i).1)
    refine ⟨?_, hlt⟩
    simp only [gcdLoop, sqStep]
    set x := toPoly (gcdLoop f i).1
    set x' := toPoly (pmod (pmul (gcdLoop f i).1 (gcdLoop f i).1) f)
    rw [toPoly_pmul] at hdvd
    have h2 : toPoly f ∣ x ^ 2 - (X ^ 2 ^ i) ^ 2 := by
      rw [show x ^ 2 - (X ^ 2 ^ i) ^ 2 = (x - X ^ 2 ^ i) * (x + X ^ 2 ^ i) by ring]
      exact Dvd.dvd.mul_right ih.1 _
    have e : x' - X ^ 2 ^ (i + 1) = (x * x + x') - (x ^ 2 - (X ^ 2 ^ i) ^ 2) := by
      rw [CharTwo.sub_eq_add, pow_succ, pow_mul]
      ring
    rw [e]
    exact dvd_sub hdvd h2

/-- "iterated squaring of `X` modulo that polynomial": after `i` rounds the loop holds
`X^{2^i} mod f`. -/
theorem gcdLoop_fst {f : ℕ} (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) (i : ℕ) :
    toPoly f ∣ toPoly (gcdLoop f i).1 - X ^ 2 ^ i ∧ (gcdLoop f i).1 < 2 ^ (f.size - 1) := by
  have _h := hd
  exact gcdLoop_fst' hf i

/-- The flag of the loop: all the gcds with `X^{2^i} - X`, `1 ≤ i ≤ m`, are one. -/
theorem gcdLoop_snd {f : ℕ} (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) : ∀ m,
    (gcdLoop f m).2 = true ↔ ∀ i, 1 ≤ i → i ≤ m → IsCoprime (toPoly f) (X ^ 2 ^ i - X)
  | 0 => by
    simp only [gcdLoop, true_iff]
    intro i h1 h2
    omega
  | m + 1 => by
    have ih := gcdLoop_snd hf hd m
    have hfst := (gcdLoop_fst hf hd (m + 1)).1
    simp only [gcdLoop] at hfst
    obtain ⟨q, hq⟩ := hfst
    have hstep : pgcd f (sqStep f (gcdLoop f m).1 ^^^ 2) = 1 ↔
        IsCoprime (toPoly f) (X ^ 2 ^ (m + 1) - X) := by
      rw [pgcd_eq_one_iff hf, toPoly_xor, toPoly_two]
      have e : toPoly (sqStep f (gcdLoop f m).1) + X =
          (X ^ 2 ^ (m + 1) - X) + toPoly f * q := by
        rw [← hq, CharTwo.sub_eq_add]
        ring
      rw [e, IsCoprime.add_mul_left_right_iff]
    simp only [gcdLoop, Bool.and_eq_true, decide_eq_true_eq]
    rw [ih, hstep]
    constructor
    · rintro ⟨h1, h2⟩ i hi1 hi2
      rcases Nat.lt_or_ge i (m + 1) with h | h
      · exact h1 i hi1 (by omega)
      · rw [show i = m + 1 by omega]
        exact h2
    · intro h
      exact ⟨fun i hi1 hi2 => h i hi1 (by omega), h (m + 1) (by omega) le_rfl⟩

/-- An irreducible `g` over `𝔽₂` divides `X^{2^n} - X` exactly when its degree divides `n`
(Mathlib, `Irreducible.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X`, at `k = 𝔽₂`). -/
theorem irreducible_dvd_X_pow_two_pow_sub_X_iff {g : (ZMod 2)[X]} (hg : Irreducible g) (n : ℕ) :
    g.natDegree ∣ n ↔ g ∣ X ^ 2 ^ n - X := by
  have h := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
  rwa [Nat.card_zmod] at h

/-- **Appendix H.5, “Decoding at the requested depth”**: "For each candidate test irreducibility by iterated squaring of `X` modulo that
polynomial and taking gcds with `X^{2^i} - X` for `i ≤ ⌊m/2⌋`. Every reducible polynomial has an
irreducible factor of degree at most `m/2`; that factor divides `X^{2^i} - X` at its degree `i`.
An irreducible polynomial passes all the tests."  Same hypotheses as `irrTest_iff`. -/
theorem gcdTest_iff {f : ℕ} (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) :
    gcdTest f = true ↔ Irreducible (toPoly f) := by
  have hf0 : toPoly f ≠ 0 := toPoly_ne_zero hf
  have hfu : ¬ IsUnit (toPoly f) := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_toPoly hf] at this
    omega
  rw [gcdTest, gcdLoop_snd hf hd]
  constructor
  · -- every reducible polynomial has an irreducible factor of degree at most `d/2`
    intro h
    rw [irreducible_iff_degree_lt (toPoly f) hf0 hfu, natDegree_toPoly hf]
    intro q hq hdvd
    by_contra hqu
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact hf0 (zero_dvd_iff.1 hdvd)
    obtain ⟨g, hg, hgq⟩ := WfDvdMonoid.exists_irreducible_factor hqu hq0
    have hk1 : 0 < g.natDegree := hg.natDegree_pos
    have hqd : q.natDegree ≤ (f.size - 1) / 2 := natDegree_le_iff_degree_le.2 hq
    have hkq : g.natDegree ≤ q.natDegree := natDegree_le_of_dvd hgq hq0
    have hcop := h g.natDegree hk1 (by omega)
    have hgX : g ∣ X ^ 2 ^ g.natDegree - X := (irreducible_dvd_X_pow_two_pow_sub_X_iff hg _).1 dvd_rfl
    exact hg.not_isUnit (hcop.isUnit_of_dvd' (dvd_trans hgq hdvd) hgX)
  · -- an irreducible polynomial passes all the tests
    intro hirr i hi1 hi2
    rw [hirr.coprime_iff_not_dvd]
    intro hdvd
    have hdi := (irreducible_dvd_X_pow_two_pow_sub_X_iff hirr i).2 hdvd
    rw [natDegree_toPoly hf] at hdi
    have := Nat.le_of_dvd (by omega) hdi
    omega

/-- The gcd test and trial division agree (corollary of `gcdTest_iff` and `irrTest_iff`). -/
theorem gcdTest_eq_irrTest {f : ℕ} (hf : f ≠ 0) (hd : 1 ≤ f.size - 1) :
    gcdTest f = irrTest f :=
  Bool.eq_iff_iff.2 ((gcdTest_iff hf hd).trans (irrTest_iff hf hd).symm)

/-- The first bit vector of degree `d` passing the gcd test (`2^d` if there were none). -/
def findIrrG (d : ℕ) : ℕ :=
  match (List.range (2 ^ d)).find? (fun t => gcdTest (2 ^ d + t)) with
  | some t => 2 ^ d + t
  | none => 2 ^ d

/-- **The modulus is unchanged**: the gcd search finds the same polynomial as `findIrr`, so every
theorem about `findIrr` (`findIrr_spec`, the field `GF (findIrr d)`, the generator values) keeps
its statement. -/
theorem findIrrG_eq (d : ℕ) : findIrrG d = findIrr d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · decide +kernel
  · have e : (fun t => gcdTest (2 ^ d + t)) = (fun t => irrTest (2 ^ d + t)) := by
      funext t
      have h2 : 2 ≤ 2 ^ d + t := by
        have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
        omega
      have hs := Nat.lt_size.2 (by simpa using h2 : 2 ^ 1 ≤ 2 ^ d + t)
      exact gcdTest_eq_irrTest (by omega) (by omega)
    unfold findIrrG findIrr
    rw [e]
    cases (List.range (2 ^ d)).find? (fun t => irrTest (2 ^ d + t)) <;> rfl

end GF2

end Refined

end LinearQuerySynthesis
