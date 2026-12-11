/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Refined.BinaryGrid
import LinearQuerySynthesis.Refined.Gauss
import Mathlib.Algebra.Polynomial.Roots

/-!
# The multiplicity-bit decoder of the binary grid (Appendix H.3)

`decodeB` recovers a multiset of at most `L` labels from its frequency on the binary grid, and
returns `none` on every other input. It follows the bitwise reconstruction of H.3:

* at bit `j` it subtracts the contribution `∑_i d_i [α_i^{2u-1}]_h` of the multiplicities known
  modulo `2^j` from each register with `e_u > j`, reduces modulo `2^{j+1}` and keeps bit `j`
  (`parity`); the `m` parities of index `u` are the coordinates of the field sum `S_{2u-1}` over
  the labels whose multiplicity has bit `j` set (Eq. (H.22));
* the even power sums are squares, `S_{2u} = S_u²` (Eq. (H.23), `psum`);
* the row reduction of the Hankel matrix `(S_{a+b+1})_{a<t, b≤t}`, `t = min(s, ⌊L/2^j⌋)`, finds
  the first column depending on the earlier ones; its index is the number `r` of such labels and the
  dependency gives the coefficients of the locator `∏(X - α_i)` (Eq. (H.24));
* the labels where the locator vanishes get bit `j`.

After the bits `j ≤ L` the candidate multiset is re-encoded; it is returned only if its size is at
most `L` and its frequency is the input.

* `decodeB_sound`: every returned multiset has size at most `L` and the given frequency (all
  inputs, including malformed ones).
* **`decodeB_complete`**: every multiset of at most `L` labels is recovered from its frequency
  (in characteristic two, with injective nonzero labels and coordinates inverted by `ofCoord`).
  The steps are `parity_eq` (Eq. (H.22)), `psum_eq` (Eq. (H.23)), `bitFromHankel_get` (the first
  column without a pivot is column `|A_j|`, and its polynomial is the locator, Eq. (H.24)),
  `decodeBit_get` (bit invariant `d_i = c_i mod 2^j`) and `decodeCounts_eq`.
* `decodeB_eq_some_iff`: `decodeB w = some μ ↔ |μ| ≤ L ∧ freq μ = w`, and `decodeB_eq_none_iff`:
  the default `none` is returned exactly off the valid frequencies.
-/

open Finset Polynomial

namespace LinearQuerySynthesis

namespace Refined

namespace Decoder

variable {F : Type*} [Field F] [DecidableEq F] {m s : ℕ}

/-! ### The algorithm -/

/-- A vector stored in an array. -/
structure VArr (s : ℕ) where
  /-- The entries. -/
  data : Array ℕ

/-- Store a vector: every entry is evaluated once. -/
def VArr.ofFn (d : Fin s → ℕ) : VArr s := ⟨Array.ofFn d⟩

/-- Read a stored vector. -/
def VArr.get (A : VArr s) : Fin s → ℕ := fun i => A.data.getD i.1 0

@[simp] theorem VArr.get_ofFn (d : Fin s → ℕ) : (VArr.ofFn d).get = d := by
  funext i; simp [VArr.get, VArr.ofFn, Array.getD, i.2]

/-- The value of register `(u, h)` (`u` standing for `u + 1`), zero outside the grid. -/
def wv {L : ℕ} (w : BGrid L m) (u : ℕ) (h : Fin m) : ℕ :=
  if hu : u < L then (w.2 ⟨u, hu⟩ h).val else 0

/-- The bit `[α_i^{2u+1}]_h`. -/
def bitN (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) (u : ℕ) (h : Fin m) (i : Fin s) : ℕ :=
  (coord (α i ^ (2 * u + 1)) h).val

/-- The parity at bit `j` of register `(u, h)` after removing the multiplicities `d` known
modulo `2^j`. -/
def parity (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) {L : ℕ} (w : BGrid L m)
    (d : Fin s → ℕ) (j u : ℕ) (h : Fin m) : ZMod 2 :=
  ((((wv w u h : ℤ) - ∑ i, (d i : ℤ) * bitN coord α u h i) % 2 ^ (j + 1)) / 2 ^ j : ℤ)

/-- The power sums `S_k`, `k ≥ 1`, from the odd ones `so u = S_{2u+1}`, using `S_{2k} = S_k²`. -/
def psum (so : ℕ → F) (k : ℕ) : F :=
  if _h : k = 0 then 0 else if k % 2 = 1 then so (k / 2) else psum so (k / 2) ^ 2
termination_by k
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by norm_num)

/-- The Hankel matrix `(S_{a+b+1})_{a<t, b≤t}`. -/
def hankel (ps : ℕ → F) (t : ℕ) : Fin t → Fin (t + 1) → F := fun a b => ps (a + b + 1)

/-- The value at `x` of the monic polynomial read off the reduced matrix at column `k`:
`x^k - ∑_{b<k} R_{b,k} x^b`. -/
def locEval {t : ℕ} (R : Fin t → Fin (t + 1) → F) (k : Fin (t + 1)) (x : F) : F :=
  x ^ (k : ℕ) + ∑ b ∈ range k, -Gauss.getRow R b k * x ^ b

/-- One bit of the decoder from the Hankel matrix `H` of the power sums: row-reduce, take the first
column without a pivot, and add `2^j` at the labels where the polynomial read off that column
vanishes (`d` unchanged if every column has a pivot). -/
def bitFromHankel {t : ℕ} (H : Fin t → Fin (t + 1) → F) (α : Fin s → F) (d : VArr s) (j : ℕ) :
    VArr s :=
  let st := Gauss.rref H
  match (List.finRange (t + 1)).find? (fun c => decide (c ∉ st.piv)) with
  | none => d
  | some k => VArr.ofFn fun i => d.get i + if locEval st.M k (α i) = 0 then 2 ^ j else 0

/-- **One bit of the decoder**, on the multiplicities `d` known modulo `2^j` (stored in an array, so
that each bit is computed once). -/
def decodeBit (coord : F →+ (Fin m → ZMod 2)) (ofCoord : (Fin m → ZMod 2) → F) (α : Fin s → F)
    (L : ℕ) (w : BGrid L m) (d : VArr s) (j : ℕ) : VArr s :=
  let t := min s (L / 2 ^ j)
  let so : ℕ → F := fun u => ofCoord (fun h => parity coord α w d.get j u h)
  let PS : Array F := Array.ofFn (n := 2 * t + 2) fun k => psum so k
  bitFromHankel (hankel (fun k => PS.getD k 0) t) α d j

/-- The multiplicities found from the bits `0, …, L`. -/
def decodeCounts (coord : F →+ (Fin m → ZMod 2)) (ofCoord : (Fin m → ZMod 2) → F)
    (α : Fin s → F) (L : ℕ) (w : BGrid L m) : Fin s → ℕ :=
  ((List.range (L + 1)).foldl (decodeBit coord ofCoord α L w) (VArr.ofFn fun _ => 0)).get

/-- The multiset with the given multiplicities. -/
def countsMS (d : Fin s → ℕ) : Multiset (Fin s) := ∑ i, Multiset.replicate (d i) i

/-- **The decoder**: the candidate multiset, if its size is at most `L` and it re-encodes to the
input; `none` otherwise. -/
def decodeB (coord : F →+ (Fin m → ZMod 2)) (ofCoord : (Fin m → ZMod 2) → F) (α : Fin s → F)
    (L : ℕ) (w : BGrid L m) : Option (Multiset (Fin s)) :=
  let μ := countsMS (decodeCounts coord ofCoord α L w)
  if Multiset.card μ ≤ L ∧ msFreqB coord α μ = w then some μ else none

/-- **Soundness on all inputs.** -/
theorem decodeB_sound (coord : F →+ (Fin m → ZMod 2)) (ofCoord : (Fin m → ZMod 2) → F)
    (α : Fin s → F) {L : ℕ} {w : BGrid L m} {μ : Multiset (Fin s)}
    (h : decodeB coord ofCoord α L w = some μ) :
    Multiset.card μ ≤ L ∧ msFreqB coord α μ = w := by
  unfold decodeB at h
  simp only at h
  split_ifs at h with hc
  cases h
  exact hc

/-! ### Vandermonde facts on a set of labels -/

section Vandermonde

variable {α : Fin s → F}

omit [DecidableEq F] in
/-- The rows of a Vandermonde system on the labels of `A` are independent. -/
theorem vand_rows (hα : Function.Injective α) (A : Finset (Fin s)) (v : Fin s → F)
    (h : ∀ a < A.card, ∑ i ∈ A, α i ^ a * v i = 0) : ∀ i ∈ A, v i = 0 := by
  classical
  set r := A.card
  let e : Fin r ≃ A := A.equivFin.symm
  let x : Fin r → F := fun k => α (e k)
  have hx : Function.Injective x := fun a b hab => e.injective (Subtype.ext (hα hab))
  have hdet : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.2 hx
  have hz : (Matrix.vandermonde x).transpose.mulVec (fun k => v (e k)) = 0 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [← h a a.isLt, ← Finset.sum_coe_sort A]
    exact Fintype.sum_equiv e _ _ fun k => rfl
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hz
  intro i hi
  have := congrFun h0 (e.symm ⟨i, hi⟩)
  simpa using this

omit [DecidableEq F] in
/-- The columns of a Vandermonde system on the labels of `A` are independent. -/
theorem vand_cols (hα : Function.Injective α) (A : Finset (Fin s)) (z : ℕ → F)
    (h : ∀ i ∈ A, ∑ b ∈ range A.card, z b * α i ^ b = 0) : ∀ b < A.card, z b = 0 := by
  classical
  set r := A.card
  let e : Fin r ≃ A := A.equivFin.symm
  let x : Fin r → F := fun k => α (e k)
  have hx : Function.Injective x := fun a b hab => e.injective (Subtype.ext (hα hab))
  have hdet : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.2 hx
  have hz : (Matrix.vandermonde x).mulVec (fun b => z b) = 0 := by
    funext k
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply]
    rw [← h (e k) (e k).2, Fin.sum_univ_eq_sum_range (fun b => x k ^ b * z b)]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hz
  intro b hb
  exact congrFun h0 ⟨b, hb⟩

end Vandermonde

/-! ### The Hankel matrix of a set of labels -/

section Hankel

variable {α : Fin s → F}

/-- The locator `∏_{i∈A}(X - α_i)`. -/
noncomputable def locator (α : Fin s → F) (A : Finset (Fin s)) : F[X] := ∏ i ∈ A, (X - C (α i))

omit [DecidableEq F] in
theorem locator_monic (α : Fin s → F) (A : Finset (Fin s)) : (locator α A).Monic :=
  monic_prod_X_sub_C _ _

omit [DecidableEq F] in
theorem locator_natDegree (α : Fin s → F) (A : Finset (Fin s)) :
    (locator α A).natDegree = A.card :=
  natDegree_finsetProd_X_sub_C_eq_card _ _

omit [DecidableEq F] in
theorem locator_eval_of_mem (A : Finset (Fin s)) {i : Fin s} (hi : i ∈ A) :
    (locator α A).eval (α i) = 0 := by
  rw [locator, eval_prod]
  exact Finset.prod_eq_zero hi (by simp)

omit [DecidableEq F] in
theorem locator_eval_eq_zero_iff (hα : Function.Injective α) (A : Finset (Fin s)) (i : Fin s) :
    (locator α A).eval (α i) = 0 ↔ i ∈ A := by
  refine ⟨fun h => ?_, locator_eval_of_mem A⟩
  rw [locator, eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨k, hk, hik⟩ := h
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hik
  rwa [hα hik]

variable {t : ℕ}

/-- The Hankel matrix `(∑_{i∈A} α_i^{a+b+1})_{a<t, b≤t}`. -/
def hank (α : Fin s → F) (A : Finset (Fin s)) (t : ℕ) : Matrix (Fin t) (Fin (t + 1)) F :=
  Matrix.of fun a b => ∑ i ∈ A, α i ^ ((a : ℕ) + b + 1)

omit [DecidableEq F] in
/-- The coefficients of the locator lie in the kernel of the Hankel matrix. -/
theorem hank_mulVec_locator (A : Finset (Fin s)) (hr : A.card ≤ t) :
    (hank α A t).mulVec (fun b => (locator α A).coeff b) = 0 := by
  funext a
  simp only [hank, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
  have hev : ∀ i ∈ A, ∑ b : Fin (t + 1), (locator α A).coeff b * α i ^ (b : ℕ) = 0 := by
    intro i hi
    rw [Fin.sum_univ_eq_sum_range (fun b => (locator α A).coeff b * α i ^ b),
      ← eval_eq_sum_range' (by rw [locator_natDegree]; omega)]
    exact locator_eval_of_mem A hi
  calc ∑ b : Fin (t + 1), (∑ i ∈ A, α i ^ ((a : ℕ) + b + 1)) * (locator α A).coeff b
      = ∑ i ∈ A, α i ^ ((a : ℕ) + 1) *
          ∑ b : Fin (t + 1), (locator α A).coeff b * α i ^ (b : ℕ) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
        ring
    _ = 0 := Finset.sum_eq_zero fun i hi => by rw [hev i hi, mul_zero]

omit [DecidableEq F] in
/-- The columns `0, …, |A| - 1` of the Hankel matrix are independent. -/
theorem hank_cols_indep (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) (A : Finset (Fin s))
    (hr : A.card ≤ t) (v : Fin (t + 1) → F) (hv : ∀ b : Fin (t + 1), A.card ≤ b → v b = 0)
    (h : (hank α A t).mulVec v = 0) : v = 0 := by
  set Z : Fin s → F := fun i => ∑ b : Fin (t + 1), v b * α i ^ (b : ℕ) with hZ
  -- rows `a < |A|` of the product
  have hrow : ∀ a < A.card, ∑ i ∈ A, α i ^ a * (α i * Z i) = 0 := by
    intro a ha
    have := congrFun h ⟨a, by omega⟩
    simp only [hank, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    rw [← this]
    simp_rw [hZ, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hZ0 : ∀ i ∈ A, Z i = 0 := fun i hi =>
    (mul_eq_zero.1 (vand_rows hα A (fun i => α i * Z i) hrow i hi)).resolve_left (hα0 i)
  -- the coefficients below `|A|`
  set z : ℕ → F := fun b => if hb : b < t + 1 then v ⟨b, hb⟩ else 0 with hzdef
  have hzZ : ∀ i, ∑ b ∈ range A.card, z b * α i ^ b = Z i := by
    intro i
    have e1 : Z i = ∑ b : Fin (t + 1), z b * α i ^ (b : ℕ) := by
      simp only [hZ]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hb' : (b : ℕ) ≤ t := Fin.is_le b
      simp [hzdef, hb']
    rw [e1, Fin.sum_univ_eq_sum_range (fun b => z b * α i ^ b)]
    · refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun b hb hbn => ?_
      have hb' : b < t + 1 := Finset.mem_range.1 hb
      have : z b = 0 := by
        rw [hzdef]; simp only [dite_eq_left hb']
        exact hv ⟨b, hb'⟩ (by simp at hbn; simpa using hbn)
      rw [this, zero_mul]
  have hz0 := vand_cols hα A z fun i hi => by rw [hzZ i, hZ0 i hi]
  funext b
  by_cases hb : A.card ≤ b
  · exact hv b hb
  · have hb' : (b : ℕ) ≤ t := Fin.is_le b
    simpa [hzdef, hb'] using hz0 b (by omega)

end Hankel

/-! ### One bit on a valid Hankel matrix -/

section Bit

variable {α : Fin s → F}

/-- **One bit on a valid Hankel matrix.** If `H` is the Hankel matrix of the power sums of a set
`A` of at most `t` injective nonzero labels, the bit step adds `2^j` exactly on `A`: the first column
without a pivot is column `|A|`, and the polynomial read off it is the locator of `A`. -/
theorem bitFromHankel_get (hα : Function.Injective α) (hα0 : ∀ i, α i ≠ 0) {t : ℕ}
    (A : Finset (Fin s)) (hA : A.card ≤ t) (H : Fin t → Fin (t + 1) → F) (hH : H = hank α A t)
    (d : VArr s) (j : ℕ) :
    (bitFromHankel H α d j).get = fun i => d.get i + if i ∈ A then 2 ^ j else 0 := by
  subst hH
  have hI := Gauss.rinv_rref (hank α A t)
  have hnd : (Gauss.rref (hank α A t)).piv.Nodup := hI.sub.nodup (List.nodup_finRange _)
  -- some column has no pivot
  have hex : ∃ c : Fin (t + 1), c ∉ (Gauss.rref (hank α A t)).piv := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (t + 1))) ⊆ (Gauss.rref (hank α A t)).piv.toFinset :=
      fun c _ => List.mem_toFinset.2 (hall c)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup hnd] at h1
    have := hI.len
    omega
  -- the first one, `k`
  obtain ⟨k, hk⟩ : ∃ k, (List.finRange (t + 1)).find?
      (fun c => decide (c ∉ (Gauss.rref (hank α A t)).piv)) = some k := by
    cases hf : (List.finRange (t + 1)).find?
        (fun c => decide (c ∉ (Gauss.rref (hank α A t)).piv)) with
    | none =>
      obtain ⟨c, hc⟩ := hex
      have := List.find?_eq_none.1 hf c (List.mem_finRange c)
      simp only [decide_eq_true_eq] at this
      exact absurd hc this
    | some k => exact ⟨k, rfl⟩
  obtain ⟨hk1, i0, hi0, hki, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hk
  simp only [decide_eq_true_eq] at hk1
  have hkval : (k : ℕ) = i0 := by
    have := congrArg Fin.val hki
    simp at this
    omega
  have hk2 : ∀ b : Fin (t + 1), b < k → b ∈ (Gauss.rref (hank α A t)).piv := by
    intro b hb
    have hb' : (b : ℕ) < i0 := by
      have : (b : ℕ) < k := hb
      omega
    have := hbefore b hb'
    simpa using this
  obtain ⟨hind, hker⟩ := Gauss.rref_dep (hank α A t) k hk1 hk2
  have hcoefA : (locator α A).coeff A.card = 1 := by
    have := (locator_monic α A).coeff_natDegree
    rwa [locator_natDegree] at this
  -- `k` is the number of labels
  have hkA : (k : ℕ) = A.card := by
    rcases lt_trichotomy (k : ℕ) A.card with hlt | heq | hgt
    · exfalso
      have h0 := hank_cols_indep hα hα0 A hA _ (fun b hb => ?_) hker
      · have := congrFun h0 k
        simp at this
      · have hbk : b ≠ k := by
          intro hbk
          rw [hbk] at hb
          omega
        have hbk' : ¬ b < k := by
          intro hbk'
          have : (b : ℕ) < k := hbk'
          omega
        simp [hbk, hbk']
    · exact heq
    · exfalso
      have h0 := hind (fun b => (locator α A).coeff b) (fun b hb => ?_)
        (hank_mulVec_locator A hA)
      · have := congrFun h0 ⟨A.card, by omega⟩
        simp only [Pi.zero_apply] at this
        rw [hcoefA] at this
        exact one_ne_zero this
      · apply coeff_eq_zero_of_natDegree_lt
        rw [locator_natDegree]
        have : (k : ℕ) ≤ b := hb
        omega
  -- the coefficients read off column `k` are those of the locator
  have hcoef : ∀ b : Fin (t + 1), b < k →
      -Gauss.getRow (Gauss.rref (hank α A t)).M b k = (locator α A).coeff b := by
    set v1 : Fin (t + 1) → F := fun b => if b = k then 1 else if b < k then
      -Gauss.getRow (Gauss.rref (hank α A t)).M b k else 0 with hv1
    set v2 : Fin (t + 1) → F := fun b => (locator α A).coeff b with hv2
    have h0 := hind (v1 - v2) (fun b hb => ?_) ?_
    · intro b hb
      have := congrFun h0 b
      have hbk : b ≠ k := ne_of_lt hb
      simp only [Pi.sub_apply, Pi.zero_apply, hv1, hv2, hbk, hb, ite_false, ite_true] at this
      exact sub_eq_zero.1 this
    · rcases eq_or_lt_of_le hb with hbk | hbk
      · rw [← hbk]
        simp [hv1, hv2, hkA, hcoefA]
      · have h1 : b ≠ k := ne_of_gt hbk
        have h2 : ¬ b < k := not_lt.2 hb
        simp only [Pi.sub_apply, hv1, hv2, h1, h2, ite_false, zero_sub, neg_eq_zero]
        apply coeff_eq_zero_of_natDegree_lt
        rw [locator_natDegree, ← hkA]
        exact hbk
    · rw [Matrix.mulVec_sub, hker, hank_mulVec_locator A hA, sub_zero]
  -- so the test polynomial is the locator
  have hloc : ∀ x, locEval (Gauss.rref (hank α A t)).M k x = (locator α A).eval x := by
    intro x
    unfold locEval
    rw [eval_eq_sum_range' (n := (k : ℕ) + 1) (by rw [locator_natDegree]; omega) x,
      Finset.sum_range_succ]
    rw [hkA, hcoefA, one_mul, add_comm (x ^ A.card)]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' : b < A.card := Finset.mem_range.1 hb
    have := hcoef ⟨b, by omega⟩ (by show b < (k : ℕ); omega)
    rw [← this]
  unfold bitFromHankel
  dsimp only
  rw [hk]
  dsimp only
  rw [VArr.get_ofFn]
  funext i
  simp only [hloc, locator_eval_eq_zero_iff hα]

end Bit

/-! ### The parities, power sums and Hankel matrix of a valid frequency -/

/-- The integer step of the parity extraction: if `X = D + 2^j Q` and `j < e`, then reducing
`(X mod 2^e) - D` modulo `2^{j+1}` and dividing by `2^j` gives the parity of `Q`. -/
theorem int_parity_aux {X D Q e j : ℕ} (hje : j < e) (hXDQ : X = D + 2 ^ j * Q) :
    ((((X % 2 ^ e : ℕ) : ℤ) - (D : ℤ)) % 2 ^ (j + 1)) / 2 ^ j = ((Q % 2 : ℕ) : ℤ) := by
  have hX' := Nat.mod_add_div X (2 ^ e)
  have h2e : (2 : ℤ) ^ e = 2 ^ (j + 1) * 2 ^ (e - (j + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  have hXz : ((X % 2 ^ e : ℕ) : ℤ) + (2 : ℤ) ^ e * ((X / 2 ^ e : ℕ) : ℤ) = (X : ℤ) := by
    exact_mod_cast hX'
  have hXDQz : (X : ℤ) = (D : ℤ) + 2 ^ j * (Q : ℤ) := by exact_mod_cast hXDQ
  have h1 : ((X % 2 ^ e : ℕ) : ℤ) - (D : ℤ) =
      2 ^ j * (Q : ℤ) + 2 ^ (j + 1) * (-(2 ^ (e - (j + 1)) * ((X / 2 ^ e : ℕ) : ℤ))) := by
    rw [h2e] at hXz
    linear_combination hXz + hXDQz
  rw [h1, Int.add_mul_emod_self_left, show (2 : ℤ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j,
    Int.mul_emod_mul_of_pos _ _ (by positivity), Int.mul_ediv_cancel_left _ (by positivity)]
  norm_cast

omit [DecidableEq F] in
/-- **The parities of a valid frequency** (Eq. (H.22)): with the multiplicities known modulo `2^j`,
coordinate `(u + 1, h)` with `(u + 1) 2^j ≤ L` yields bit `h` of `S_{2u+1}` over the labels whose
multiplicity has bit `j` set. -/
theorem parity_eq (coord : F →+ (Fin m → ZMod 2)) (α : Fin s → F) {L : ℕ}
    (μ : Multiset (Fin s)) {j u : ℕ} (hu : (u + 1) * 2 ^ j ≤ L) (h : Fin m) :
    parity coord α (msFreqB (L := L) coord α μ) (fun i => μ.count i % 2 ^ j) j u h =
      coord (∑ i ∈ univ.filter (fun i => μ.count i / 2 ^ j % 2 = 1), α i ^ (2 * u + 1)) h := by
  have hpj : 0 < 2 ^ j := Nat.two_pow_pos j
  have huL : u < L := by
    have : u + 1 ≤ (u + 1) * 2 ^ j := Nat.le_mul_of_pos_right _ hpj
    omega
  have hje : j < eu L (u + 1) := (lt_eu_iff (by omega) (by omega) j).2 hu
  -- the register value
  have hbit : ∀ i, bitB coord α i ⟨u, huL⟩ h = bitN coord α u h i := by
    intro i
    show ((coord (α i ^ (2 * (u + 1) - 1))) h).val = ((coord (α i ^ (2 * u + 1))) h).val
    rw [show 2 * (u + 1) - 1 = 2 * u + 1 by omega]
  have hw : wv (msFreqB (L := L) coord α μ) u h =
      (∑ i, μ.count i * bitN coord α u h i) % 2 ^ eu L (u + 1) := by
    unfold wv
    rw [dite_eq_left huL, msFreqB_snd, msFreqB_snd_count, ZMod.val_natCast]
    simp only [hbit]
  have hXDQ : ∑ i, μ.count i * bitN coord α u h i =
      ∑ i, (μ.count i % 2 ^ j) * bitN coord α u h i +
        2 ^ j * ∑ i, (μ.count i / 2 ^ j) * bitN coord α u h i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Nat.mod_add_div (μ.count i) (2 ^ j)
    calc μ.count i * bitN coord α u h i
        = (μ.count i % 2 ^ j + 2 ^ j * (μ.count i / 2 ^ j)) * bitN coord α u h i := by
          rw [this]
      _ = _ := by ring
  have hDz : ∑ i, ((μ.count i % 2 ^ j : ℕ) : ℤ) * ((bitN coord α u h i : ℕ) : ℤ) =
      ((∑ i, (μ.count i % 2 ^ j) * bitN coord α u h i : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Nat.cast_mul]
  show ((((((wv (msFreqB (L := L) coord α μ) u h : ℕ) : ℤ) -
      ∑ i, ((μ.count i % 2 ^ j : ℕ) : ℤ) * ((bitN coord α u h i : ℕ) : ℤ)) % 2 ^ (j + 1)) /
      2 ^ j : ℤ) : ZMod 2) = _
  rw [hw, hDz, int_parity_aux hje hXDQ, Int.cast_natCast, ZMod.natCast_mod, map_sum,
    Finset.sum_apply, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bitN, ZMod.natCast_zmod_val, ← ZMod.natCast_mod (μ.count i / 2 ^ j) 2]
  rcases Nat.mod_two_eq_zero_or_one (μ.count i / 2 ^ j) with h0 | h1
  · simp [h0]
  · simp [h1]

omit [DecidableEq F] in
/-- **The power sums from the odd ones** (Eq. (H.23)): in characteristic two,
`S_{2k} = S_k²`, so `psum` recovers `S_k` for `1 ≤ k ≤ 2T` from `S_{2u+1}`, `u + 1 ≤ T`. -/
theorem psum_eq [CharP F 2] (α : Fin s → F) (so : ℕ → F) (A : Finset (Fin s)) (T : ℕ)
    (hso : ∀ u, u + 1 ≤ T → so u = ∑ i ∈ A, α i ^ (2 * u + 1)) :
    ∀ k, 1 ≤ k → k ≤ 2 * T → psum so k = ∑ i ∈ A, α i ^ k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk1 hk2
    rw [psum, dite_eq_right (by omega)]
    split_ifs with hodd
    · rw [hso (k / 2) (by omega), show 2 * (k / 2) + 1 = k by omega]
    · rw [ih (k / 2) (by omega) (by omega) (by omega), sum_pow_char 2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← pow_mul, show k / 2 * 2 = k by omega]

omit [DecidableEq F] in
/-- The Hankel matrix of the power sums of `A`. -/
theorem hankel_eq_hank (α : Fin s → F) (ps : ℕ → F) (A : Finset (Fin s)) (t : ℕ)
    (hps : ∀ k, 1 ≤ k → k ≤ 2 * t → ps k = ∑ i ∈ A, α i ^ k) :
    hankel ps t = hank α A t := by
  funext a b
  have ha := a.isLt
  have hb := b.isLt
  simp only [hankel, hank, Matrix.of_apply]
  exact hps _ (by omega) (by omega)

omit [DecidableEq F] in
theorem getD_ofFn {n : ℕ} (f : ℕ → F) {k : ℕ} (hk : k < n) :
    (Array.ofFn (n := n) fun i => f i).getD k 0 = f k := by
  simp [Array.getD, hk]

/-! ### Completeness -/

section Complete

variable [CharP F 2] (coord : F →+ (Fin m → ZMod 2)) (ofCoord : (Fin m → ZMod 2) → F)
  {α : Fin s → F} {L : ℕ}

/-- **One bit on a valid frequency.** If the multiplicities are known modulo `2^j`, the bit step
gives them modulo `2^{j+1}`. -/
theorem decodeBit_get (hof : ∀ x, ofCoord (coord x) = x) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (μ : Multiset (Fin s)) (hμ : Multiset.card μ ≤ L) (d : VArr s) (j : ℕ)
    (hd : d.get = fun i => μ.count i % 2 ^ j) :
    (decodeBit coord ofCoord α L (msFreqB coord α μ) d j).get =
      fun i => μ.count i % 2 ^ (j + 1) := by
  set A := univ.filter (fun i => μ.count i / 2 ^ j % 2 = 1) with hA
  have hAs : A.card ≤ s := by
    calc A.card ≤ (univ : Finset (Fin s)).card := card_filter_le _ _
      _ = s := by simp
  have hAL : A.card ≤ L / 2 ^ j := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos j)]
    exact (card_filter_bit_le μ j).trans hμ
  have hso : ∀ u, u + 1 ≤ L / 2 ^ j →
      ofCoord (fun h => parity coord α (msFreqB (L := L) coord α μ) d.get j u h) =
        ∑ i ∈ A, α i ^ (2 * u + 1) := by
    intro u hu
    have hu' : (u + 1) * 2 ^ j ≤ L := (Nat.le_div_iff_mul_le (Nat.two_pow_pos j)).1 hu
    have : (fun h => parity coord α (msFreqB (L := L) coord α μ) d.get j u h) =
        coord (∑ i ∈ A, α i ^ (2 * u + 1)) := by
      funext h
      rw [hd]
      exact parity_eq coord α μ hu' h
    rw [this, hof]
  have hH := hankel_eq_hank α (fun k => (Array.ofFn (n := 2 * min s (L / 2 ^ j) + 2)
      fun k => psum (fun u => ofCoord
        (fun h => parity coord α (msFreqB (L := L) coord α μ) d.get j u h)) k).getD k 0)
    A (min s (L / 2 ^ j)) (fun k hk1 hk2 => by
      rw [getD_ofFn _ (by omega)]
      exact psum_eq α _ A (L / 2 ^ j) hso k hk1 (by omega))
  refine (bitFromHankel_get hα hα0 A (le_min hAs hAL) _ hH d j).trans ?_
  funext i
  rw [hd, Nat.mod_pow_succ]
  simp only [hA, mem_filter, mem_univ, true_and]
  rcases Nat.mod_two_eq_zero_or_one (μ.count i / 2 ^ j) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The bits `0, …, J - 1` give the multiplicities modulo `2^J`. -/
theorem foldl_decodeBit (hof : ∀ x, ofCoord (coord x) = x) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (μ : Multiset (Fin s)) (hμ : Multiset.card μ ≤ L) (J : ℕ) :
    ((List.range J).foldl (decodeBit coord ofCoord α L (msFreqB coord α μ))
      (VArr.ofFn fun _ => 0)).get = fun i => μ.count i % 2 ^ J := by
  induction J with
  | zero => funext i; simp [Nat.mod_one]
  | succ J ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact decodeBit_get coord ofCoord hof hα hα0 μ hμ _ J ih

theorem decodeCounts_eq (hof : ∀ x, ofCoord (coord x) = x) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) (μ : Multiset (Fin s)) (hμ : Multiset.card μ ≤ L) :
    decodeCounts coord ofCoord α L (msFreqB coord α μ) = fun i => μ.count i := by
  unfold decodeCounts
  rw [foldl_decodeBit coord ofCoord hof hα hα0 μ hμ (L + 1)]
  funext i
  apply Nat.mod_eq_of_lt
  calc μ.count i ≤ Multiset.card μ := Multiset.count_le_card i μ
    _ ≤ L := hμ
    _ < 2 ^ L := Nat.lt_two_pow_self
    _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

omit [CharP F 2] in
theorem countsMS_count (μ : Multiset (Fin s)) : countsMS (fun i => μ.count i) = μ := by
  ext a
  simp [countsMS, Multiset.count_sum', Multiset.count_replicate]

/-- **Completeness**: every multiset of at most `L` labels is recovered from its frequency. -/
theorem decodeB_complete (hof : ∀ x, ofCoord (coord x) = x) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {μ : Multiset (Fin s)} (hμ : Multiset.card μ ≤ L) :
    decodeB coord ofCoord α L (msFreqB coord α μ) = some μ := by
  unfold decodeB
  simp only []
  rw [decodeCounts_eq coord ofCoord hof hα hα0 μ hμ, countsMS_count]
  simp [hμ]

/-- **The all-input specification**: `decodeB w = some μ` exactly when `μ` has at most `L` labels
and frequency `w`. -/
theorem decodeB_eq_some_iff (hof : ∀ x, ofCoord (coord x) = x) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {w : BGrid L m} {μ : Multiset (Fin s)} :
    decodeB coord ofCoord α L w = some μ ↔ Multiset.card μ ≤ L ∧ msFreqB coord α μ = w := by
  constructor
  · exact decodeB_sound coord ofCoord α
  · rintro ⟨hμ, rfl⟩
    exact decodeB_complete coord ofCoord hof hα hα0 hμ

/-- The decoder returns the default `none` exactly at the addresses that are not the frequency of a
multiset of at most `L` labels. -/
theorem decodeB_eq_none_iff (hof : ∀ x, ofCoord (coord x) = x) (hα : Function.Injective α)
    (hα0 : ∀ i, α i ≠ 0) {w : BGrid L m} :
    decodeB coord ofCoord α L w = none ↔
      ∀ μ : Multiset (Fin s), Multiset.card μ ≤ L → msFreqB coord α μ ≠ w := by
  constructor
  · intro h μ hμ hw
    rw [← hw, decodeB_complete coord ofCoord hof hα hα0 hμ] at h
    exact Option.some_ne_none _ h
  · intro h
    cases hd : decodeB coord ofCoord α L w with
    | none => rfl
    | some μ =>
      obtain ⟨hμ, hw⟩ := decodeB_sound coord ofCoord α hd
      exact absurd hw (h μ hμ)

end Complete

end Decoder

end Refined

end LinearQuerySynthesis
