/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PhaseGrid
import LinearQuerySynthesis.PowerSums
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# The executable phase-grid decoder (Appendix C.2)

The decoder of `PhaseGrid.lean` (`decode`) is defined by a choice: the multiset of size at most
`L` whose frequency is `w`, if there is one. This file computes it by the manuscript's algorithm.

* `psumQ`: the power sums `p_k = ∑_{j∈μ} (j+1)^k` in `𝔽_P`, read from the coordinates of `w`
  (they do not wrap modulo `M` because `L(P - 1) < M`).
* `esymQ`: the elementary symmetric functions `e_0, …, e_k` from the power sums by Newton's
  identities, dividing by `k ≤ L < P` in `𝔽_P` (`esymQ_spec`).
* `charEval`: the polynomial `∏_{j∈μ} (x - (j+1)) = ∑_k (-1)^k e_k x^{m-k}` (Vieta, `charEval_spec`).
* `peel`: scan the labels `1, …, s` for a root, remove it from the frequency, repeat `m` times
  (`peel_spec`). No enumeration of the `s^m` histories.
* **`decodeQ`**: the degree `m` from the common coordinate, the candidate from `peel`, and a
  re-encoding check of every coordinate before accepting. **`decodeQ_eq`**: for a prime `P` with
  `s < P` and `L < P` and for `L(P - 1) < M`, `decodeQ P w = decode P w` for every `w`, malformed
  frequencies included.
-/

open Polynomial Finset

namespace LinearQuerySynthesis

namespace Exec

section Newton

variable (P : ℕ)

/-- The elementary symmetric functions `e_0, …, e_k` in `𝔽_P` from the power sums `p` by Newton's
identities `(k+1) e_{k+1} = (-1)^{k+2} ∑_{i ≤ k} (-1)^i e_i p_{k+1-i}`. -/
def esymQ (p : ℕ → ZMod P) : (k : ℕ) → Fin (k + 1) → ZMod P
  | 0 => fun _ => 1
  | k + 1 =>
    let t := esymQ p k
    Fin.snoc t (((k + 1 : ℕ) : ZMod P)⁻¹ *
      ((-1) ^ (k + 2) * ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * t i * p (k + 1 - i)))

/-- The polynomial `∑_{j ≤ m} (-1)^j e_j x^{m-j}` at `x`. -/
def charEval (m : ℕ) (e : Fin (m + 1) → ZMod P) (x : ZMod P) : ZMod P :=
  ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * e j * x ^ (m - j)

theorem sum_antidiagonal_filter_lt {R : Type*} [AddCommMonoid R] (g : ℕ → ℕ → R) (n : ℕ) :
    ∑ a ∈ antidiagonal n with a.1 < n, g a.1 a.2 = ∑ i : Fin n, g i (n - i) := by
  rw [Finset.sum_filter, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => if i < n then g i j else 0) n, Finset.sum_range_succ, ite_eq_right (lt_irrefl n),
    add_zero, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.2

/-- **Newton's identities compute the elementary symmetric functions**: if `p_k` is the `k`-th
power sum of `F` for `1 ≤ k ≤ K` and `K < P`, then `esymQ p k j = e_j(F)` for `j ≤ k ≤ K`. -/
theorem esymQ_spec (hP : P.Prime) {F : Multiset (ZMod P)} {p : ℕ → ZMod P} {K : ℕ} (hK : K < P)
    (hp : ∀ k, 1 ≤ k → k ≤ K → p k = (F.map (· ^ k)).sum) :
    ∀ k ≤ K, ∀ j : Fin (k + 1), esymQ P p k j = F.esymm j := by
  have := Fact.mk hP
  intro k
  induction k with
  | zero =>
    intro _ j
    have hj : (j : ℕ) = 0 := by omega
    simp [esymQ]
  | succ k ih =>
    intro hk j
    have ih' := ih (by omega)
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp only [esymQ, Fin.snoc_last, Fin.val_last]
      have hnz : ((k + 1 : ℕ) : ZMod P) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro hdvd
        exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
      have hN := multiset_newton F (k + 1)
      rw [sum_antidiagonal_filter_lt (fun a b => (-1) ^ a * F.esymm a * (F.map (· ^ b)).sum)
        (k + 1)] at hN
      have hsum : ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * esymQ P p k i * p (k + 1 - i) =
          ∑ i : Fin (k + 1), (-1) ^ (i : ℕ) * F.esymm i * (F.map (· ^ (k + 1 - i))).sum := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ih' i, hp (k + 1 - i) (by omega) (by omega)]
      rw [hsum, ← hN, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    · simp only [esymQ, Fin.snoc_castSucc, Fin.val_castSucc]
      exact ih' j'

/-- **Vieta at a point**: `∑_{j ≤ m} (-1)^j e_j(F) x^{m-j} = ∏_{t∈F} (x - t)` for `|F| = m`. -/
theorem charEval_spec {R : Type*} [CommRing R] (F : Multiset R) (x : R) {m : ℕ}
    (hm : Multiset.card F = m) :
    ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * F.esymm j * x ^ (m - j) = (F.map fun t => x - t).prod := by
  have h := congrArg (Polynomial.eval x) (Multiset.prod_X_sub_X_eq_sum_esymm F)
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg,
    Polynomial.eval_one] at h
  rw [h, hm, ← Fin.sum_univ_eq_sum_range (fun j => (-1) ^ j * (F.esymm j * x ^ (m - j)))]
  exact Finset.sum_congr rfl fun j _ => by ring

end Newton

section Decoder

variable {M L s : ℕ} [NeZero M] (P : ℕ)

/-- The power sum `p_k` (`1 ≤ k ≤ L`) of a frequency, in `𝔽_P`. -/
def psumQ (w : Grid M L) (k : ℕ) : ZMod P :=
  if h : k - 1 < L then (((w.2 ⟨k - 1, h⟩).val : ℕ) : ZMod P) else 0

/-- Remove `m` labels from the frequency `w` one at a time: the first label `a` (in the order
`0, …, s-1`) that is a root of the polynomial of `w`, then the frequency `w - v_a`. -/
def peel : ℕ → Grid M L → List (Fin s) → List (Fin s)
  | 0, _, acc => acc
  | m + 1, w, acc =>
    match (List.finRange s).find? (fun a : Fin s =>
        charEval P (m + 1) (esymQ P (psumQ P w) (m + 1)) (((a : ℕ) + 1 : ℕ) : ZMod P) = 0) with
    | some a => peel m (w - freqVec P a) (a :: acc)
    | none => acc

/-- **The executable decoder**: the degree `m` from the common coordinate, the labels from `peel`,
and a re-encoding check of all coordinates. -/
def decodeQ (w : Grid M L) : Option (Multiset (Fin s)) :=
  if w.1.val ≤ L then
    if multisetFreq P ((peel (s := s) P w.1.val w [] : List (Fin s)) : Multiset (Fin s)) = w then
      some ((peel (s := s) P w.1.val w [] : List (Fin s)) : Multiset (Fin s))
    else none
  else none

variable {P}

/-- The power sums of a frequency are the power sums of its labels in `𝔽_P`. -/
theorem psumQ_multisetFreq (hP : P.Prime) (hM : L * (P - 1) < M) {μ : Multiset (Fin s)}
    (hμ : Multiset.card μ ≤ L) {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    psumQ P (multisetFreq (M := M) (L := L) P μ) k =
      ((μ.map fun j : Fin s => (((j : ℕ) + 1 : ℕ) : ZMod P)).map (· ^ k)).sum := by
  have hkL' : k - 1 < L := by omega
  unfold psumQ
  rw [dite_eq_left hkL', multisetFreq_snd]
  dsimp only
  have hb := multiset_sum_mod_le P hP.pos μ (fun j => ((j : ℕ) + 1) ^ (k - 1 + 1))
  have hμM : Multiset.card μ * (P - 1) < M := lt_of_le_of_lt (Nat.mul_le_mul_right _ hμ) hM
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have hk : k - 1 + 1 = k := by omega
  rw [hk]
  simp only [Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, ZMod.natCast_mod,
    Nat.cast_pow]

theorem multisetFreq_erase {μ : Multiset (Fin s)} {a : Fin s} (ha : a ∈ μ) :
    multisetFreq (M := M) (L := L) P μ - freqVec P a = multisetFreq P (μ.erase a) := by
  conv_lhs => rw [← Multiset.cons_erase ha, multisetFreq_cons]
  abel

/-- **The peeling recovers the multiset**: for `|μ| = m ≤ L`, `peel m (freq μ) acc` lists `μ`
followed by `acc`. -/
theorem peel_spec (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M) :
    ∀ (m : ℕ) (μ : Multiset (Fin s)) (acc : List (Fin s)), Multiset.card μ = m → m ≤ L →
      ((peel P m (multisetFreq (M := M) (L := L) P μ) acc : List (Fin s)) : Multiset (Fin s)) =
        μ + (acc : Multiset (Fin s)) := by
  have := Fact.mk hP
  set f : Fin s → ZMod P := fun j => (((j : ℕ) + 1 : ℕ) : ZMod P) with hfdef
  have hf : Function.Injective f := by
    intro a b hab
    have := (ZMod.natCast_eq_natCast_iff' _ _ P).1 hab
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  intro m
  induction m with
  | zero =>
    intro μ acc hμ _
    rw [Multiset.card_eq_zero.1 hμ]
    simp [peel]
  | succ m ih =>
    intro μ acc hμ hmL
    set F := μ.map f with hF
    have hFc : Multiset.card F = m + 1 := by rw [hF, Multiset.card_map, hμ]
    -- the computed symmetric functions are those of `F`
    have hesym : ∀ j : Fin (m + 1 + 1),
        esymQ P (psumQ P (multisetFreq (M := M) (L := L) P μ)) (m + 1) j = F.esymm j :=
      esymQ_spec P hP (K := m + 1) (by omega)
        (fun k hk1 hk2 => psumQ_multisetFreq hP hM (by omega) hk1 (by omega)) (m + 1) le_rfl
    -- the root test
    have hroot : ∀ a : Fin s, charEval P (m + 1)
        (esymQ P (psumQ P (multisetFreq (M := M) (L := L) P μ)) (m + 1)) (f a) = 0 ↔ a ∈ μ := by
      intro a
      unfold charEval
      simp only [hesym]
      rw [charEval_spec F (f a) hFc, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      constructor
      · rintro ⟨t, ht, h0⟩
        rw [hF, Multiset.mem_map] at ht
        obtain ⟨b, hb, rfl⟩ := ht
        rw [sub_eq_zero] at h0
        rwa [hf h0]
      · intro ha
        exact ⟨f a, Multiset.mem_map_of_mem f ha, sub_self _⟩
    have hne : μ ≠ 0 := by
      intro h0; rw [h0, Multiset.card_zero] at hμ; omega
    obtain ⟨a₀, ha₀⟩ := Multiset.exists_mem_of_ne_zero hne
    -- the scan finds a label of `μ`
    obtain ⟨a, hfind, haμ⟩ : ∃ a : Fin s, (List.finRange s).find? (fun a : Fin s =>
        charEval P (m + 1) (esymQ P (psumQ P (multisetFreq (M := M) (L := L) P μ)) (m + 1))
          (((a : ℕ) + 1 : ℕ) : ZMod P) = 0) = some a ∧ a ∈ μ := by
      cases hc : (List.finRange s).find? (fun a : Fin s =>
          charEval P (m + 1) (esymQ P (psumQ P (multisetFreq (M := M) (L := L) P μ)) (m + 1))
            (((a : ℕ) + 1 : ℕ) : ZMod P) = 0) with
      | none =>
        rw [List.find?_eq_none] at hc
        have := hc a₀ (List.mem_finRange a₀)
        simp only [decide_eq_true_eq] at this
        exact absurd ((hroot a₀).2 ha₀) this
      | some a =>
        refine ⟨a, rfl, ?_⟩
        have := List.find?_some hc
        simp only [decide_eq_true_eq] at this
        exact (hroot a).1 this
    simp only [peel, hfind]
    rw [multisetFreq_erase haμ]
    have hcard : Multiset.card (μ.erase a) = m := by
      rw [Multiset.card_erase_of_mem haμ, hμ]; rfl
    rw [ih (μ.erase a) (a :: acc) hcard (by omega)]
    rw [← Multiset.cons_coe, Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_erase haμ]

/-- **The executable decoder is the decoder**: under the hypotheses of Appendix C.2 it returns the
multiset of size at most `L` with frequency `w` if there is one, and `none` otherwise. -/
theorem decodeQ_eq (hP : P.Prime) (hs : s < P) (hLP : L < P) (hM : L * (P - 1) < M)
    (w : Grid M L) : decodeQ (s := s) P w = decode P w := by
  have hP1 : 1 ≤ P - 1 := by have := hP.two_le; omega
  have hLM : L < M := lt_of_le_of_lt (Nat.le_mul_of_pos_right L hP1) hM
  -- soundness: an accepted candidate is the decoded multiset
  have hsound : ∀ μ, decodeQ (s := s) P w = some μ → decode P w = some μ := by
    intro μ h
    unfold decodeQ at h
    split_ifs at h with h1 h2
    cases h
    -- the candidate has at most `w.1.val ≤ L` labels
    have hlen : ∀ (k : ℕ) (w' : Grid M L) (acc : List (Fin s)),
        (peel P k w' acc).length ≤ k + acc.length := by
      intro k
      induction k with
      | zero => intro w' acc; simp [peel]
      | succ k ihk =>
        intro w' acc
        simp only [peel]
        split
        · exact (ihk _ _).trans (by simp; omega)
        · omega
    have hc : Multiset.card ((peel (s := s) P w.1.val w [] : List (Fin s)) : Multiset (Fin s)) ≤ L := by
      simp only [Multiset.coe_card]
      exact (hlen _ _ _).trans (by simpa using h1)
    have := decode_multisetFreq (M := M) hP hs hLP hM hc
    rwa [h2] at this
  cases hd : decode (M := M) (L := L) (s := s) P w with
  | some μ =>
    -- completeness
    obtain ⟨hμL, hμw⟩ := decode_eq_some hd
    have hm : w.1.val = Multiset.card μ := by
      rw [← hμw, multisetFreq_fst, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hpeel := peel_spec hP hs hLP hM (Multiset.card μ) μ [] rfl hμL
    rw [hμw] at hpeel
    simp only [Multiset.coe_nil, add_zero] at hpeel
    unfold decodeQ
    rw [hm, ite_eq_left hμL, hpeel, ite_eq_left hμw]
  | none =>
    cases hq : decodeQ (s := s) P w with
    | none => rfl
    | some μ => rw [hsound μ hq] at hd; exact absurd hd (by simp)

end Decoder

end Exec

end LinearQuerySynthesis
