/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Exec.Decode

/-!
# The frequency decoder as a fixed number of rounds

The decoder `decodeQ` of the row records peels at most `L` labels, a data-dependent number. A
straight-line circuit runs `L` rounds with an activity flag instead. This file states that model
and proves it equal to `decodeQ`, malformed frequencies included.

* `esymT`, `hornT`: the elementary symmetric functions of all orders from the power sums
  (`esymQ_eq_esymT`: `esymQ p k j = esymT p j` for `j ≤ k`), and the polynomial of degree `m`
  by Horner's rule (`charEval_eq_hornT`).
* `roundF`: one round at degree `m₀ - r` with its activity flag; `runF m₀ r₀ j`: the rounds
  `r₀, …, r₀ + j - 1`.
* `runF_peel`: started active at round `r₀` with `r₀ + k = m₀` and run for `j ≥ k` rounds, the
  labels are `peel k`. `runF_freq`: the frequency plus the frequency of the labels is invariant.
* **`decodeQ_runF`**: for `m₀ = w.1.val ≤ L`, after `L` rounds from `(w, [], [1 ≤ m₀])` the decoder
  returns the labels if the frequency is `0`, and `none` otherwise.
-/

namespace LinearQuerySynthesis

namespace Exec

section Model

variable (P : ℕ)

/-! ### Newton's identities and Horner's rule -/

/-- The elementary symmetric function of order `j`, the last entry of `esymQ p j`. -/
def esymT (p : ℕ → ZMod P) (j : ℕ) : ZMod P := esymQ P p j (Fin.last j)

theorem esymQ_castSucc (p : ℕ → ZMod P) (k : ℕ) (j : Fin (k + 1)) :
    esymQ P p (k + 1) (Fin.castSucc j) = esymQ P p k j := by
  simp only [esymQ, Fin.snoc_castSucc]

/-- **The prefix property**: the entries of `esymQ p k` do not depend on `k`. -/
theorem esymQ_eq_esymT (p : ℕ → ZMod P) : ∀ (k : ℕ) (j : Fin (k + 1)), esymQ P p k j = esymT P p j
  | 0, j => by
    have hj : j = Fin.last 0 := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
    rw [hj]; rfl
  | k + 1, j => by
    by_cases hj : (j : ℕ) = k + 1
    · have : j = Fin.last (k + 1) := Fin.ext hj
      rw [this]; unfold esymT; rw [Fin.val_last]
    · have hlt : (j : ℕ) < k + 1 := by have := j.2; omega
      have e : j = Fin.castSucc ⟨j, hlt⟩ := Fin.ext rfl
      rw [e, esymQ_castSucc, esymQ_eq_esymT p k]
      rfl

theorem esymT_zero (p : ℕ → ZMod P) : esymT P p 0 = 1 := rfl

/-- **Newton's recursion** for `esymT`. -/
theorem esymT_succ (p : ℕ → ZMod P) (j : ℕ) :
    esymT P p (j + 1) = ((j + 1 : ℕ) : ZMod P)⁻¹ *
      ((-1) ^ (j + 2) * ∑ i ∈ Finset.range (j + 1), (-1) ^ i * esymT P p i * p (j + 1 - i)) := by
  show esymQ P p (j + 1) (Fin.last (j + 1)) = _
  simp only [esymQ, Fin.snoc_last]
  congr 2
  rw [← Fin.sum_univ_eq_sum_range (fun i => (-1) ^ i * esymT P p i * p (j + 1 - i)) (j + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [esymQ_eq_esymT]

/-- The polynomial `∑_{j ≤ m} (-1)^j e_j x^{m-j}` by Horner's rule. -/
def hornT (p : ℕ → ZMod P) (x : ZMod P) : ℕ → ZMod P
  | 0 => 1
  | m + 1 => hornT p x m * x + (-1) ^ (m + 1) * esymT P p (m + 1)

/-- **Horner's rule computes the polynomial of a frequency.** -/
theorem charEval_eq_hornT (p : ℕ → ZMod P) (x : ZMod P) :
    ∀ m, charEval P m (esymQ P p m) x = hornT P p x m
  | 0 => by simp [charEval, hornT, esymQ]
  | m + 1 => by
    rw [hornT, ← charEval_eq_hornT p x m]
    unfold charEval
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, mul_one]
    rw [esymQ_eq_esymT, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [esymQ_eq_esymT, esymQ_eq_esymT, show m + 1 - (j : ℕ) = m - j + 1 by omega, pow_succ]
    simp only [Fin.val_castSucc]
    ring

/-! ### The rounds -/

variable {M L s : ℕ}

/-- The state of the rounds: the frequency, the labels found, the activity flag. -/
abbrev St (M L s : ℕ) := Grid M L × List (Fin s) × Bool

/-- The root test of the label `a` at degree `k` for the frequency `w`. -/
def rootB (k : ℕ) (w : Grid M L) (a : Fin s) : Bool :=
  decide (charEval P k (esymQ P (psumQ P w) k) (((a : ℕ) + 1 : ℕ) : ZMod P) = 0)

/-- **One round** at degree `m₀ - r`: if active, the first label that is a root of the polynomial
of the frequency is removed (and the round after is active iff `r + 2 ≤ m₀`); if there is none,
the rounds stop. -/
def roundF (m₀ r : ℕ) (st : St M L s) : St M L s :=
  if st.2.2 then
    match (List.finRange s).find? (rootB P (m₀ - r) st.1) with
    | some a => (st.1 - freqVec P a, a :: st.2.1, decide (r + 2 ≤ m₀))
    | none => (st.1, st.2.1, false)
  else st

/-- The rounds `r₀, …, r₀ + j - 1`. -/
def runF (m₀ r₀ : ℕ) : ℕ → St M L s → St M L s
  | 0, st => st
  | j + 1, st => roundF P m₀ (r₀ + j) (runF m₀ r₀ j st)

theorem runF_succ' (m₀ : ℕ) : ∀ (j r₀ : ℕ) (st : St M L s),
    runF P m₀ r₀ (j + 1) st = runF P m₀ (r₀ + 1) j (roundF P m₀ r₀ st)
  | 0, r₀, st => rfl
  | j + 1, r₀, st => by
    rw [runF, runF_succ' m₀ j r₀ st, runF, show r₀ + (j + 1) = r₀ + 1 + j by omega]

theorem runF_inactive (m₀ : ℕ) : ∀ (j r₀ : ℕ) (w : Grid M L) (acc : List (Fin s)),
    runF P m₀ r₀ j (w, acc, false) = (w, acc, false)
  | 0, _, _, _ => rfl
  | j + 1, r₀, w, acc => by rw [runF, runF_inactive m₀ j r₀ w acc]; rfl

/-- **The rounds peel**: started active at round `r₀` with `k = m₀ - r₀` labels to go, `j ≥ k`
rounds list the labels of `peel k`. -/
theorem runF_peel (m₀ : ℕ) : ∀ (k r₀ : ℕ) (w : Grid M L) (acc : List (Fin s)), r₀ + k = m₀ →
    ∀ j, k ≤ j → (runF P m₀ r₀ j (w, acc, decide (1 ≤ k))).2.1 = peel P k w acc
  | 0, r₀, w, acc, _, j, _ => by
    rw [show decide (1 ≤ 0) = false from rfl, runF_inactive]; rfl
  | k + 1, r₀, w, acc, hk, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [runF_succ']
    have hm : m₀ - r₀ = k + 1 := by omega
    have hpeel : peel P (k + 1) w acc = match (List.finRange s).find? (rootB P (k + 1) w) with
        | some a => peel P k (w - freqVec P a) (a :: acc)
        | none => acc := rfl
    have hround : roundF P m₀ r₀ (w, acc, decide (1 ≤ k + 1)) =
        match (List.finRange s).find? (rootB P (k + 1) w) with
        | some a => (w - freqVec P a, a :: acc, decide (r₀ + 2 ≤ m₀))
        | none => (w, acc, false) := by
      unfold roundF
      rw [ite_eq_left (by simp), hm]
    rw [hround, hpeel]
    cases h : (List.finRange s).find? (rootB P (k + 1) w) with
    | none => simp only; rw [runF_inactive]
    | some a =>
      simp only
      rw [show decide (r₀ + 2 ≤ m₀) = decide (1 ≤ k) from decide_eq_decide.2 (by omega)]
      exact runF_peel m₀ k (r₀ + 1) _ _ (by omega) j' (by omega)

/-- **The frequency plus the frequency of the labels is invariant.** -/
theorem runF_freq [NeZero M] (m₀ : ℕ) : ∀ (j r₀ : ℕ) (st : St M L s),
    (runF P m₀ r₀ j st).1 + multisetFreq P ((runF P m₀ r₀ j st).2.1 : Multiset (Fin s)) =
      st.1 + multisetFreq P (st.2.1 : Multiset (Fin s))
  | 0, _, _ => rfl
  | j + 1, r₀, st => by
    rw [runF, ← runF_freq m₀ j r₀ st]
    generalize runF P m₀ r₀ j st = st'
    unfold roundF
    split_ifs
    · split
      · next a ha =>
        simp only
        rw [← Multiset.cons_coe, multisetFreq_cons]
        abel
      · rfl
    · rfl

/-- The rounds add at most one label each. -/
theorem runF_length (m₀ : ℕ) : ∀ (j r₀ : ℕ) (st : St M L s),
    (runF P m₀ r₀ j st).2.1.length ≤ st.2.1.length + j
  | 0, _, _ => le_rfl
  | j + 1, r₀, st => by
    rw [runF]
    have ih := runF_length m₀ j r₀ st
    generalize runF P m₀ r₀ j st = st' at ih
    unfold roundF
    split_ifs
    · split
      · simp only [List.length_cons]; omega
      · simp only; omega
    · omega

/-- **The decoder after `L` rounds**: for `m₀ = w.1.val ≤ L`, the decoder returns the labels of
the rounds if the frequency left is `0`, and `none` otherwise. -/
theorem decodeQ_runF [NeZero M] (w : Grid M L) (hm : w.1.val ≤ L) :
    decodeQ (s := s) P w =
      if (runF P w.1.val 0 L (w, ([] : List (Fin s)), decide (1 ≤ w.1.val))).1 = 0 then
        some (((runF P w.1.val 0 L (w, ([] : List (Fin s)), decide (1 ≤ w.1.val))).2.1 :
          List (Fin s)) : Multiset (Fin s))
      else none := by
  have hpeel := runF_peel (s := s) P w.1.val w.1.val 0 w [] (by omega) L hm
  have hfreq := runF_freq (s := s) P w.1.val L 0 (w, [], decide (1 ≤ w.1.val))
  simp only [multisetFreq_zero, add_zero, Multiset.coe_nil] at hfreq
  rw [hpeel] at hfreq ⊢
  unfold decodeQ
  rw [ite_eq_left hm]
  have key : multisetFreq (M := M) (L := L) P ((peel (s := s) P w.1.val w [] : List (Fin s)) :
      Multiset (Fin s)) = w ↔
        (runF P w.1.val 0 L (w, ([] : List (Fin s)), decide (1 ≤ w.1.val))).1 = 0 := by
    constructor
    · intro h; rw [h] at hfreq; exact add_eq_right.1 hfreq
    · intro h; rw [h, zero_add] at hfreq; exact hfreq
  by_cases h : (runF P w.1.val 0 L (w, ([] : List (Fin s)), decide (1 ≤ w.1.val))).1 = 0
  · rw [ite_eq_left (key.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (key.1 h')), ite_eq_right h]

theorem decodeQ_none (w : Grid M L) (hm : L < w.1.val) : decodeQ (s := s) P w = none := by
  unfold decodeQ; rw [ite_eq_right (by omega)]

/-- An accepted multiset has `w.1.val` labels. -/
theorem card_of_decodeQ [NeZero M] {w : Grid M L} {μ : Multiset (Fin s)} (hLM : L < M)
    (h : decodeQ (s := s) P w = some μ) : Multiset.card μ = w.1.val := by
  unfold decodeQ at h
  split_ifs at h with h1 h2
  cases h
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
  have hc := hlen w.1.val w []
  simp only [List.length_nil, add_zero] at hc
  have := congrArg Prod.fst h2
  rw [multisetFreq_fst] at this
  have hv := congrArg ZMod.val this
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by simp only [Multiset.coe_card]; omega)] at hv
  simpa using hv

end Model

end Exec

end LinearQuerySynthesis
