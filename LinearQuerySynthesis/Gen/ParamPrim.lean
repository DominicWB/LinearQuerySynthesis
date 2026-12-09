/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.AExpr
import LinearQuerySynthesis.Gen.GenD

/-!
# Counted generation: the primitives of the parameters

The counted computations behind the parameters of the program of one oracle bit that are not closed-form expressions:

* loops: `mapC f i k` (the values `f i, …, f (i + k - 1)`), `recC step i x k` (the values of a recursion), with their
  counters charged;
* the schedule `schedC` (the dimensions `2^n, S(2^n), …` down to the first one below `256`: the number of stages `J`
  and every dimension);
* the prime `nextPrimeC` (the least prime above a bound, by trial division);
* modular powers `mpowC` (the frequency coordinates, the coefficients and, by Fermat, the inverses modulo the prime);
* numerators of dyadic rationals `numQC` and the roots of unity `rootsC` (the tables of the angle searches), the powers
  of two `powsC`.

Every primitive comes with its value (`_val`) and a bound of its cost (`_cost_le`).
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec

namespace PrmC

/-! ### Loops -/

/-- **The values `f i, …, f (i + k - 1)`**, counted with the counter. -/
def mapC {α : Type} (f : ℕ → Cnt α) : ℕ → ℕ → Cnt (List α)
  | _, 0 => pure []
  | i, k + 1 => do
    let x ← f i
    let i' ← addN i 1
    let xs ← mapC f i' k
    pure (x :: xs)

theorem mapC_val {α : Type} (f : ℕ → Cnt α) : ∀ i k, (mapC f i k).val = (List.range' i k).map fun j => (f j).val
  | _, 0 => rfl
  | i, k + 1 => by simp only [mapC, val_bind, val_pure, addN_val, mapC_val f (i + 1) k, List.range'_succ,
      List.map_cons]

theorem mapC_val0 {α : Type} (f : ℕ → Cnt α) (k : ℕ) : (mapC f 0 k).val = (List.range k).map fun j => (f j).val := by
  rw [mapC_val, List.range_eq_range']

theorem mapC_cost_le {α : Type} (f : ℕ → Cnt α) {c Z : ℕ} (hZ : 1 ≤ Z) :
    ∀ i k, i + k < 2 ^ Z → (∀ j, i ≤ j → j < i + k → (f j).cost ≤ c) → (mapC f i k).cost ≤ k * (c + cB Z)
  | _, 0, _, _ => by simp [mapC]
  | i, k + 1, hk, hf => by
    simp only [mapC, cost_bind, cost_pure, addN_cost, addN_val]
    have h1 := hf i le_rfl (by omega)
    have h2 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (Nat.one_lt_two_pow (by omega))
    have h3 := mapC_cost_le f hZ (i + 1) k (by omega) (fun j hj1 hj2 => hf j (by omega) (by omega))
    rw [Nat.succ_mul]; omega

/-- **The values `x, step i x, …` of a recursion from `i`**: `k + 1` values, counted with the counter. -/
def recC (step : ℕ → ℕ → Cnt ℕ) : ℕ → ℕ → ℕ → Cnt (List ℕ)
  | _, x, 0 => pure [x]
  | i, x, k + 1 => do
    let y ← step i x
    let i' ← addN i 1
    let ys ← recC step i' y k
    pure (x :: ys)

theorem recC_val (step : ℕ → ℕ → Cnt ℕ) (h : ℕ → ℕ) : ∀ i k,
    (∀ j, i ≤ j → j < i + k → h (j + 1) = (step j (h j)).val) →
      (recC step i (h i) k).val = (List.range' i (k + 1)).map h
  | _, 0, _ => rfl
  | i, k + 1, hs => by
    simp only [recC, val_bind, val_pure, addN_val]
    rw [← hs i le_rfl (by omega), recC_val step h (i + 1) k (fun j hj1 hj2 => hs j (by omega) (by omega)),
      List.range'_succ (s := i) (n := k + 1), List.map_cons]

theorem recC_val0 (step : ℕ → ℕ → Cnt ℕ) (h : ℕ → ℕ) (k : ℕ)
    (hs : ∀ j < k, h (j + 1) = (step j (h j)).val) :
    (recC step 0 (h 0) k).val = (List.range (k + 1)).map h := by
  rw [recC_val step h 0 k (fun j _ hj => hs j (by omega)), List.range_eq_range']

theorem recC_cost_le (step : ℕ → ℕ → Cnt ℕ) {c Z : ℕ} (hZ : 1 ≤ Z) :
    ∀ i x k, i + k < 2 ^ Z → (∀ j y, (step j y).cost ≤ c) → (recC step i x k).cost ≤ k * (c + cB Z)
  | _, _, 0, _, _ => by simp [recC]
  | i, x, k + 1, hk, hf => by
    simp only [recC, cost_bind, cost_pure, addN_cost, addN_val]
    have h1 := hf i x
    have h2 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (Nat.one_lt_two_pow (by omega))
    have h3 := recC_cost_le step hZ (i + 1) (step i x).val k (by omega) hf
    rw [Nat.succ_mul]; omega

theorem recC_cost_le' (step : ℕ → ℕ → Cnt ℕ) (h : ℕ → ℕ) {c Z : ℕ} (hZ : 1 ≤ Z) : ∀ i k, i + k < 2 ^ Z →
    (∀ j, i ≤ j → j < i + k → h (j + 1) = (step j (h j)).val) →
    (∀ j, i ≤ j → j < i + k → (step j (h j)).cost ≤ c) → (recC step i (h i) k).cost ≤ k * (c + cB Z)
  | _, 0, _, _, _ => by simp [recC]
  | i, k + 1, hk, hs, hf => by
    simp only [recC, cost_bind, cost_pure, addN_cost, addN_val]
    have h1 := hf i le_rfl (by omega)
    have h2 : cN i 1 ≤ cB Z := cN_le_cB (by omega) (Nat.one_lt_two_pow (by omega))
    rw [← hs i le_rfl (by omega)]
    have h3 := recC_cost_le' step h hZ (i + 1) k (by omega) (fun j hj1 hj2 => hs j (by omega) (by omega))
      (fun j hj1 hj2 => hf j (by omega) (by omega))
    rw [Nat.succ_mul]; omega

/-- The sum of a list, counted. -/
def sumC : List ℕ → Cnt ℕ
  | [] => pure 0
  | x :: xs => do
    let s ← sumC xs
    addN x s

theorem sumC_val : ∀ xs : List ℕ, (sumC xs).val = xs.sum
  | [] => rfl
  | x :: xs => by simp only [sumC, val_bind, addN_val, sumC_val xs, List.sum_cons]

theorem sumC_cost_le {Z : ℕ} : ∀ xs : List ℕ, xs.sum < 2 ^ Z → (sumC xs).cost ≤ xs.length * cB Z
  | [], _ => by simp [sumC]
  | x :: xs, h => by
    simp only [List.sum_cons] at h
    simp only [sumC, cost_bind, addN_cost, sumC_val, List.length_cons]
    have h1 := sumC_cost_le (Z := Z) xs (by omega)
    have h2 : cN x xs.sum ≤ cB Z := cN_le_cB (Z := Z) (by omega) (by omega)
    rw [Nat.succ_mul]; omega

theorem sum_range_eq (f : ℕ → ℕ) : ∀ m, ∑ i ∈ Finset.range m, f i = ((List.range m).map f).sum
  | 0 => rfl
  | m + 1 => by rw [Finset.sum_range_succ, sum_range_eq f m, List.range_succ, List.map_append, List.sum_append]; simp

/-- **The positions of the blocks `c - 1, …, 0` from `b`**, the lengths `ls`: the block `c - 1` at `b`, every next
one after the one before. -/
def bposC (ls : List ℕ) : ℕ → ℕ → Cnt (List ℕ)
  | 0, _ => pure []
  | c + 1, b => do
    let b' ← addN b (ls.getD c 0)
    let rest ← bposC ls c b'
    pure (rest ++ [b])

theorem bposC_val (n p W E1 : ℕ) (ls : List ℕ) : ∀ c b, (∀ k < c, ls.getD k 0 = (Prm.trF n p W E1 k).o2) →
    (bposC ls c b).val = (List.range c).map (Prm.bAt n p W E1 c b)
  | 0, _, _ => rfl
  | c + 1, b, h => by
    simp only [bposC, val_bind, val_pure, addN_val]
    rw [h c (by omega), bposC_val n p W E1 ls c _ (fun k hk => h k (by omega))]
    rw [List.range_succ, List.map_append, List.map_singleton, Prm.bAt_self]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Prm.bAt_ne n p W E1 c b (by have := List.mem_range.1 hi; omega)]

theorem take_succ_sum (ls : List ℕ) (c : ℕ) : (ls.take (c + 1)).sum = (ls.take c).sum + ls.getD c 0 := by
  rcases Nat.lt_or_ge c ls.length with hl | hl
  · rw [List.take_add_one, List.sum_append, List.getD_eq_getElem _ _ hl]; simp [hl]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega), List.getD_eq_default _ _ hl]; simp

theorem bposC_cost_le (ls : List ℕ) {Z : ℕ} : ∀ c b, b + (ls.take c).sum < 2 ^ Z →
    (bposC ls c b).cost ≤ c * cB Z
  | 0, _, _ => by simp [bposC]
  | c + 1, b, h => by
    simp only [bposC, cost_bind, cost_pure, addN_cost, addN_val]
    have e := take_succ_sum ls c
    have h1 : cN b (ls.getD c 0) ≤ cB Z := cN_le_cB (by omega) (by omega)
    have h2 := bposC_cost_le ls (Z := Z) c (b + ls.getD c 0) (by omega)
    rw [Nat.succ_mul]; omega

/-! ### The schedule -/

/-- The schedule from `x` with fuel `f`: `x, S x, …` up to the first value below `256`. -/
def schedL : ℕ → ℕ → List ℕ
  | 0, x => [x]
  | f + 1, x => if x < 256 then [x] else x :: schedL f (x - x / 128)

/-- **The counted schedule.** -/
def schedC : ℕ → ℕ → Cnt (List ℕ)
  | 0, x => pure [x]
  | f + 1, x => do
    let c ← ltN x 256
    if c then pure [x] else do
      let q ← divN x 128
      let y ← subN x q
      let r ← schedC f y
      pure (x :: r)

theorem schedC_val : ∀ f x, (schedC f x).val = schedL f x
  | 0, _ => rfl
  | f + 1, x => by
    simp only [schedC, schedL, val_bind, ltN_val]
    by_cases h : x < 256
    · simp [h]
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, divN_val, subN_val, val_pure,
        schedC_val f]

theorem schedL_eq : ∀ (f x k : ℕ), (∀ j < k, 256 ≤ scheduleNext^[j] x) → scheduleNext^[k] x < 256 → k ≤ f →
    schedL f x = (List.range (k + 1)).map fun j => scheduleNext^[j] x
  | 0, x, k, _, hk, hf => by
    obtain rfl : k = 0 := by omega
    rfl
  | f + 1, x, k, hj, hk, hf => by
    by_cases hx : x < 256
    · obtain rfl : k = 0 := by
        by_contra h; have := hj 0 (by omega); simp at this; omega
      simp [schedL, hx]
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        by_contra h
        have : k = 0 := by omega
        subst this; simp at hk; omega⟩
      have hS : x - x / 128 = scheduleNext x := by
        unfold scheduleNext; simp [show (256 : ℕ) ≤ x by omega]
      simp only [schedL, hx, ↓reduceIte, hS]
      rw [schedL_eq f (scheduleNext x) k (fun j hj' => by
          have := hj (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
        (by rwa [Function.iterate_succ_apply] at hk) (by omega)]
      rw [List.range_succ_eq_map (n := k + 1), List.map_cons, List.map_map]
      rfl

/-- The cost of the schedule: at most `3` operations a step on numbers below `2^Z`. -/
theorem schedC_cost_le {Z : ℕ} (hZ : 9 ≤ Z) : ∀ f x, x < 2 ^ Z → (schedC f x).cost ≤ f * (3 * cB Z)
  | 0, _, _ => by simp [schedC]
  | f + 1, x, hx => by
    have h256 : 256 < 2 ^ Z := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ)
    have h128 : 128 < 2 ^ Z := by omega
    have h1 : cN x 256 ≤ cB Z := cN_le_cB hx h256
    have h2 : cN x 128 ≤ cB Z := cN_le_cB hx h128
    have h3 : cN x (x / 128) ≤ cB Z := cN_le_cB hx (lt_of_le_of_lt (Nat.div_le_self _ _) hx)
    simp only [schedC, cost_bind, ltN_cost, ltN_val]
    by_cases h : x < 256
    · simp only [h, decide_true, ↓reduceIte, cost_pure]; nlinarith
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, divN_cost, divN_val, subN_cost,
        subN_val, cost_pure]
      have h4 := schedC_cost_le hZ f (x - x / 128) (lt_of_le_of_lt (Nat.sub_le _ _) hx)
      nlinarith

/-! ### The prime -/

/-- Trial division of `q` from `d` with fuel `f`: no divisor `d' ≥ d` of `q` with `d'² ≤ q`. -/
def tdL (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if q < d * d then true else if q % d = 0 then false else tdL q f (d + 1)

/-- **The counted trial division.** -/
def tdC (q : ℕ) : ℕ → ℕ → Cnt Bool
  | 0, _ => pure true
  | f + 1, d => do
    let dd ← mulN d d
    let c ← ltN q dd
    if c then pure true else do
      let r ← modN q d
      let z ← eqN r 0
      if z then pure false else do
        let d' ← addN d 1
        tdC q f d'

theorem tdC_val (q : ℕ) : ∀ f d, (tdC q f d).val = tdL q f d
  | 0, _ => rfl
  | f + 1, d => by
    simp only [tdC, tdL, val_bind, mulN_val, ltN_val]
    by_cases h1 : q < d * d
    · simp [h1]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, modN_val, eqN_val]
      by_cases h2 : q % d = 0
      · simp [h2]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte, val_bind, addN_val, tdC_val q f]

theorem tdL_iff (q : ℕ) : ∀ f d, q < (d + f) * (d + f) →
    (tdL q f d = true ↔ ∀ m, d ≤ m → m * m ≤ q → ¬ m ∣ q)
  | 0, d, hq => by
    simp only [Nat.add_zero] at hq
    simp only [tdL, true_iff]
    intro m hm hmm
    have : d * d ≤ m * m := Nat.mul_le_mul hm hm
    omega
  | f + 1, d, hq => by
    unfold tdL
    by_cases h1 : q < d * d
    · simp only [h1, ↓reduceIte, true_iff]
      intro m hm hmm
      have : d * d ≤ m * m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : q % d = 0
      · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff, not_forall]
        exact ⟨d, le_rfl, by omega, not_not.mpr (Nat.dvd_of_mod_eq_zero h2)⟩
      · simp only [h2, ↓reduceIte]
        rw [tdL_iff q f (d + 1) (by rw [show d + 1 + f = d + (f + 1) by omega]; exact hq)]
        constructor
        · intro h m hm hmm
          rcases Nat.eq_or_lt_of_le hm with rfl | hm'
          · exact fun hd => h2 (Nat.mod_eq_zero_of_dvd hd)
          · exact h m hm' hmm
        · intro h m hm hmm
          exact h m (by omega) hmm

/-- The primality test. -/
def isPrimeL (q : ℕ) : Bool := if q < 2 then false else tdL q q 2

theorem isPrimeL_iff (q : ℕ) : isPrimeL q = true ↔ q.Prime := by
  unfold isPrimeL
  by_cases hq : q < 2
  · simp only [hq, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun h => absurd h.two_le (by omega)
  · simp only [hq, ↓reduceIte]
    rw [tdL_iff q q 2 (by nlinarith), Nat.prime_def_le_sqrt]
    constructor
    · intro h
      exact ⟨by omega, fun m hm hm' => h m hm (Nat.le_sqrt.1 hm')⟩
    · intro h m hm hmm
      exact h.2 m hm (Nat.le_sqrt.2 hmm)

/-- **The counted primality test.** -/
def isPrimeC (q : ℕ) : Cnt Bool := do
  let c ← ltN q 2
  if c then pure false else tdC q q 2

theorem isPrimeC_val (q : ℕ) : (isPrimeC q).val = isPrimeL q := by
  simp only [isPrimeC, isPrimeL, val_bind, ltN_val]
  by_cases h : q < 2
  · simp [h]
  · simp [h, tdC_val]

/-- The first prime from `q` with fuel `f`. -/
def nextPrimeL : ℕ → ℕ → ℕ
  | 0, q => q
  | f + 1, q => if isPrimeL q then q else nextPrimeL f (q + 1)

/-- **The counted search of the first prime.** -/
def nextPrimeC : ℕ → ℕ → Cnt ℕ
  | 0, q => pure q
  | f + 1, q => do
    let b ← isPrimeC q
    if b then pure q else do
      let q' ← addN q 1
      nextPrimeC f q'

theorem nextPrimeC_val : ∀ f q, (nextPrimeC f q).val = nextPrimeL f q
  | 0, _ => rfl
  | f + 1, q => by
    simp only [nextPrimeC, nextPrimeL, val_bind, isPrimeC_val]
    by_cases h : isPrimeL q = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, val_bind, addN_val, nextPrimeC_val f]

theorem nextPrimeL_spec : ∀ (f q r : ℕ), r.Prime → q ≤ r → r ≤ q + f →
    (nextPrimeL f q).Prime ∧ q ≤ nextPrimeL f q ∧ ∀ q', q ≤ q' → q' < nextPrimeL f q → ¬ q'.Prime
  | 0, q, r, hr, h1, h2 => by
    obtain rfl : r = q := by omega
    exact ⟨hr, le_rfl, fun q' h1 h2 => by simp [nextPrimeL] at h2; omega⟩
  | f + 1, q, r, hr, h1, h2 => by
    unfold nextPrimeL
    by_cases hq : isPrimeL q = true
    · simp only [hq, ↓reduceIte]
      exact ⟨(isPrimeL_iff q).1 hq, le_rfl, fun q' h1 h2 => by omega⟩
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      have hqp : ¬ q.Prime := fun h => hq ((isPrimeL_iff q).2 h)
      have hqr : q + 1 ≤ r := by
        rcases Nat.eq_or_lt_of_le h1 with rfl | h
        · exact absurd hr hqp
        · omega
      obtain ⟨a, b, c⟩ := nextPrimeL_spec f (q + 1) r hr hqr (by omega)
      refine ⟨a, by omega, fun q' h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h
      · exact hqp
      · exact c q' (by omega) h2

theorem nextPrimeL_le : ∀ (f q r : ℕ), r.Prime → q ≤ r → r ≤ q + f → nextPrimeL f q ≤ r := by
  intro f q r hr h1 h2
  obtain ⟨a, b, c⟩ := nextPrimeL_spec f q r hr h1 h2
  by_contra h
  exact c r h1 (by omega) hr

/-- The cost of the trial division: at most `5` operations a step, the numbers below `2^Z`. -/
theorem tdC_cost_le {q Z : ℕ} (hZ : 1 ≤ Z) (hq : (q + 1) * (q + 1) < 2 ^ Z) :
    ∀ f d, d ≤ q + 1 → (tdC q f d).cost ≤ f * (5 * cB Z)
  | 0, _, _ => by simp [tdC]
  | f + 1, d, hd => by
    have hq' : q < 2 ^ Z := lt_of_le_of_lt (by nlinarith) hq
    have hdd : d * d < 2 ^ Z := lt_of_le_of_lt (Nat.mul_le_mul hd hd) hq
    have hd' : d < 2 ^ Z := lt_of_le_of_lt (by nlinarith) hq
    have h1 : cN d d ≤ cB Z := cN_le_cB hd' hd'
    have h2 : cN q (d * d) ≤ cB Z := cN_le_cB hq' hdd
    have h3 : cN q d ≤ cB Z := cN_le_cB hq' hd'
    have h4 : cN (q % d) 0 ≤ cB Z := cN_le_cB (lt_of_le_of_lt (Nat.mod_le _ _) hq') (Nat.two_pow_pos Z)
    have h5 : cN d 1 ≤ cB Z := cN_le_cB hd' (Nat.one_lt_two_pow (by omega))
    have h0 : cN 0 0 ≤ cB Z := cN_le_cB (Nat.two_pow_pos Z) (Nat.two_pow_pos Z)
    simp only [tdC, cost_bind, mulN_cost, mulN_val, ltN_cost, ltN_val]
    rw [Nat.succ_mul]
    by_cases hc : q < d * d
    · simp only [hc, decide_true, ↓reduceIte, cost_pure]; omega
    · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, modN_cost, modN_val, eqN_cost,
        eqN_val]
      by_cases hz : q % d = 0
      · simp only [hz, decide_true, ↓reduceIte, cost_pure]; omega
      · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte, cost_bind, addN_cost, addN_val]
        have hd2 : d + 1 ≤ q + 1 := by
          by_contra h
          have h7 : q + 1 ≤ d := by omega
          have : (q + 1) * (q + 1) ≤ d * d := Nat.mul_le_mul h7 h7
          have : q < (q + 1) * (q + 1) := by nlinarith
          omega
        have h6 := tdC_cost_le hZ hq f (d + 1) hd2
        omega

theorem isPrimeC_cost_le {q Z : ℕ} (hZ : 2 ≤ Z) (hq : (q + 1) * (q + 1) < 2 ^ Z) :
    (isPrimeC q).cost ≤ (q + 1) * (5 * cB Z) := by
  have hq' : q < 2 ^ Z := lt_of_le_of_lt (by nlinarith) hq
  have h1 : cN q 2 ≤ cB Z := cN_le_cB hq' (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hZ))
  simp only [isPrimeC, cost_bind, ltN_cost, ltN_val]
  rw [Nat.succ_mul]
  by_cases h : q < 2
  · simp only [h, decide_true, ↓reduceIte, cost_pure]; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have := tdC_cost_le (by omega) hq q 2 (by omega)
    omega

theorem nextPrimeC_cost_le {Z : ℕ} (hZ : 2 ≤ Z) :
    ∀ f q, (q + f + 1) * (q + f + 1) < 2 ^ Z → (nextPrimeC f q).cost ≤ f * ((q + f + 1) * (6 * cB Z))
  | 0, _, _ => by simp [nextPrimeC]
  | f + 1, q, h => by
    simp only [nextPrimeC, cost_bind, isPrimeC_val]
    have h1 := isPrimeC_cost_le (q := q) hZ (lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) h)
    have hq : q < 2 ^ Z := lt_of_le_of_lt (by nlinarith) h
    have h2 : cN q 1 ≤ cB Z := cN_le_cB hq (Nat.one_lt_two_pow (by omega))
    have h4 : (q + 1) * (5 * cB Z) + cB Z ≤ (q + (f + 1) + 1) * (6 * cB Z) := by
      have : (q + 1) * (5 * cB Z) ≤ (q + (f + 1) + 1) * (5 * cB Z) := Nat.mul_le_mul_right _ (by omega)
      have : cB Z ≤ (q + (f + 1) + 1) * cB Z := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    rw [Nat.succ_mul]
    by_cases hb : isPrimeL q = true
    · simp only [hb, ↓reduceIte, cost_pure]
      omega
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, cost_bind, addN_cost, addN_val]
      have h3 := nextPrimeC_cost_le hZ f (q + 1) (by rw [show q + 1 + f + 1 = q + (f + 1) + 1 by omega]; exact h)
      rw [show q + 1 + f + 1 = q + (f + 1) + 1 by omega] at h3
      omega

/-! ### Modular powers -/

/-- `a^k mod m`. -/
def mpowL (a m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | k + 1 => mpowL a m k * a % m

theorem mpowL_eq (a m : ℕ) : ∀ k, mpowL a m k = a ^ k % m
  | 0 => rfl
  | k + 1 => by rw [mpowL, mpowL_eq a m k, pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-- **The counted modular power**, by `k` multiplications. -/
def mpowC (a m : ℕ) : ℕ → Cnt ℕ
  | 0 => modN 1 m
  | k + 1 => do
    let x ← mpowC a m k
    let y ← mulN x a
    modN y m

theorem mpowC_val (a m : ℕ) : ∀ k, (mpowC a m k).val = a ^ k % m
  | 0 => rfl
  | k + 1 => by simp only [mpowC, val_bind, mulN_val, modN_val, mpowC_val a m k]; rw [← mpowL_eq, ← mpowL_eq]; rfl

theorem mpowC_cost_le {a m Z : ℕ} (hZ : 1 ≤ Z) (hm0 : 0 < m) (ha : a < 2 ^ Z) (hm : m < 2 ^ Z)
    (hma : m * a < 2 ^ Z) : ∀ k, (mpowC a m k).cost ≤ (2 * k + 1) * cB Z
  | 0 => by
    simp only [mpowC, modN_cost]
    have := cN_le_cB (Nat.one_lt_two_pow (by omega)) hm
    omega
  | k + 1 => by
    simp only [mpowC, cost_bind, mulN_cost, mulN_val, modN_cost, mpowC_val]
    have hx : a ^ k % m < 2 ^ Z := lt_of_lt_of_le (Nat.mod_lt _ hm0) hm.le
    have hxa : a ^ k % m * a < 2 ^ Z := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_lt _ hm0).le) hma
    have ih := mpowC_cost_le hZ hm0 ha hm hma k
    have h1 := cN_le_cB hx ha
    have h2 := cN_le_cB hxa hm
    nlinarith

/-- The inverse modulo a prime, by Fermat. -/
theorem inv_val_eq {P : ℕ} (hP : P.Prime) (h3 : 3 ≤ P) (j : ℕ) :
    ((j : ZMod P)⁻¹).val = j ^ (P - 2) % P := by
  have := Fact.mk hP
  by_cases h0 : (j : ZMod P) = 0
  · rw [h0, inv_zero, ZMod.val_zero]
    have : P ∣ j := (ZMod.natCast_eq_zero_iff j P).1 h0
    obtain ⟨k, rfl⟩ := this
    rw [mul_pow, Nat.mul_mod]
    have : P ^ (P - 2) % P = 0 := by
      obtain ⟨t, ht⟩ : ∃ t, P - 2 = t + 1 := ⟨P - 3, by omega⟩
      rw [ht, pow_succ, Nat.mul_mod_left]
    simp [this]
  · have h1 : (j : ZMod P) ^ (P - 1) = 1 := ZMod.pow_card_sub_one_eq_one h0
    have h2 : (j : ZMod P) * (j : ZMod P) ^ (P - 2) = 1 := by
      rw [← pow_succ', show P - 2 + 1 = P - 1 by omega, h1]
    rw [inv_eq_of_mul_eq_one_right h2, ← Nat.cast_pow, ZMod.val_natCast]

/-! ### Numerators of dyadic rationals and the roots -/

/-- **The counted numerator** of a rational at scale `2^b`. -/
def numQC (b : ℕ) (q : ℚ) : Cnt ℤ := do
  let pw ← pw2C b
  let d ← divN pw q.den
  mulI q.num d

theorem numQ_eq_num {b : ℕ} {q : ℚ} (h : q.den ∣ 2 ^ b) : numQ b q = q.num * ((2 ^ b / q.den : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := h
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hk' : 2 ^ b / q.den = k := by rw [hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero q.den_nz)]
  unfold numQ
  rw [hk']
  have e : q * 2 ^ b = ((q.num * k : ℤ) : ℚ) := by
    have h2 : ((2 : ℚ) ^ b) = (q.den : ℚ) * k := by exact_mod_cast hk
    rw [h2]
    push_cast
    rw [← mul_assoc]
    congr 1
    nth_rewrite 1 [← Rat.num_div_den q]
    field_simp
  rw [e, Int.floor_intCast]

theorem numQC_val {b : ℕ} {q : ℚ} (h : q.den ∣ 2 ^ b) : (numQC b q).val = numQ b q := by
  simp only [numQC, val_bind, pw2C_val, divN_val, mulI_val]
  rw [numQ_eq_num h]

/-- The roots `rre prec (s + 3)`, `rim prec (s + 3)`, `s < m`, counted. -/
def rootsC (prec m : ℕ) : Cnt (List (ℤ × ℤ)) :=
  mapC (fun s => do
    let q ← rootQC prec (s + 3)
    let a ← numQC prec q.re
    let b ← numQC prec q.im
    pure (a, b)) 0 m

theorem rootsC_val (prec m : ℕ) :
    (rootsC prec m).val = (List.range m).map fun s => (AngC.rre prec (s + 3), AngC.rim prec (s + 3)) := by
  rw [rootsC, mapC_val0]
  refine List.map_congr_left fun s _ => ?_
  simp only [val_bind, val_pure, rootQC_val]
  rw [numQC_val (rootQ_den prec (s + 3)).1, numQC_val (rootQ_den prec (s + 3)).2]
  rfl

theorem numQC_cost_le {b : ℕ} {q : ℚ} (hd : q.den ∣ 2 ^ b) (hs : szQ q ≤ 2 * b + 4) :
    (numQC b q).cost ≤ (b + 2) * cB (2 * b + 5) := by
  simp only [numQC, cost_bind, pw2C_val, divN_val, mulI_cost, divN_cost]
  have h1 := pw2C_cost_le b
  have hden : q.den ≤ 2 ^ b := Nat.le_of_dvd (Nat.two_pow_pos b) hd
  have h2b : 2 ^ b < 2 ^ (2 * b + 5) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : cN (2 ^ b) q.den ≤ cB (2 * b + 5) := cN_le_cB h2b (by omega)
  have hnum : q.num.natAbs < 2 ^ (2 * b + 5) := by
    have : q.num.natAbs < 2 ^ q.num.natAbs.size := Nat.lt_size_self _
    refine lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) ?_)
    unfold szQ at hs; omega
  have h3 : cI q.num ((2 ^ b / q.den : ℕ) : ℤ) ≤ cB (2 * b + 5) := by
    unfold cI
    rw [Int.natAbs_natCast]
    exact cN_le_cB hnum (lt_of_le_of_lt (Nat.div_le_self _ _) h2b)
  have h4 : b * cB (b + 1) ≤ b * cB (2 * b + 5) := Nat.mul_le_mul_left _ (cB_mono (by omega))
  rw [Nat.add_mul]; omega

theorem rootQ_sz {b : ℕ} (hb : 7 ≤ b) (K : ℕ) :
    szQ (rootQ b K).re ≤ 2 * b + 4 ∧ szQ (rootQ b K).im ≤ 2 * b + 4 := by
  obtain ⟨⟨hd1, hd2⟩, hn⟩ := rootQ_bd hb K
  refine ⟨szQ_le_of_bd hd1 ?_, szQ_le_of_bd hd2 ?_⟩
  · exact le_trans (Complex.abs_re_le_norm (QC.toC (rootQ b K))) hn
  · exact le_trans (Complex.abs_im_le_norm (QC.toC (rootQ b K))) hn

theorem rootsC_cost_le {prec m Z : ℕ} (hb : 7 ≤ prec) (hZ : 1 ≤ Z) (hm : m < 2 ^ Z) :
    (rootsC prec m).cost ≤ m * ((m + 3) * cHA prec + 2 * ((prec + 2) * cB (2 * prec + 5)) + cB Z) := by
  refine mapC_cost_le _ hZ 0 m (by omega) (fun s _ hs => ?_)
  simp only [cost_bind, cost_pure, rootQC_val]
  have h1 := rootQC_cost hb (s + 3)
  obtain ⟨s1, s2⟩ := rootQ_sz hb (s + 3)
  have h2 := numQC_cost_le (rootQ_den prec (s + 3)).1 s1
  have h3 := numQC_cost_le (rootQ_den prec (s + 3)).2 s2
  have h4 : (s + 3) * cHA prec ≤ (m + 3) * cHA prec := Nat.mul_le_mul_right _ (by omega)
  omega

theorem mpow_cost_simple {a m Z k : ℕ} (hZ : 1 ≤ Z) (hm0 : 0 < m) (ha : a < 2 ^ Z) (hm : m < 2 ^ Z)
    (hma : m * a < 2 ^ Z) : (mpowC a m k).cost ≤ (2 * k + 1) * cB Z := mpowC_cost_le hZ hm0 ha hm hma k

/-! ### The powers of two -/

/-- **The powers `2^i`, `i ≤ m`**, counted by doubling. -/
def powsC (m : ℕ) : Cnt (List ℕ) := recC (fun _ x => addN x x) 0 1 m

theorem powsC_val (m : ℕ) : (powsC m).val = (List.range (m + 1)).map fun i => 2 ^ i := by
  have := recC_val0 (fun _ x => addN x x) (fun i => 2 ^ i) m (fun j _ => by simp [pow_succ]; ring)
  rw [powsC]; simpa using this

end PrmC

end Gen

end LinearQuerySynthesis
