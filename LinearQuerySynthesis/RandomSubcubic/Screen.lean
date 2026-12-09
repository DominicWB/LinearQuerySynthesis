import Std

/-!
# Test margins and finite sampling for the randomised compiler

There are three separate inputs from matrix analysis: the good-block upper bound on
the rounded trace moment, the large-block lower bound on it, and the upper bound on
the mean design moment. This file proves the comparisons and finite-probability
deductions from these inputs. It does not assume that a Haar net or a design is
a finite list that the compiler enumerates: lists below describe *laws*.

We use the equivalent integer test `64^e * numerator < 24^e * denominator`
with `e = 2u = 8k`, `k = ceil(log₂(s+1))`. For the sampling step one may draw
an entire walk index with one string of fair bits. This avoids summing per-step
rounding errors; a base-M expansion of that index specifies the word.
-/
namespace LinearQuerySynthesis.RandomSubcubic.Screen
universe u
variable {α : Type u}

/-- Exact comparison to (3/8)^e, with no matrix roots and no rounded comparison. -/
def accepts (e num den : Nat) : Bool := decide (64^e * num < 24^e * den)

private theorem pow_lt_pos_exp {x y k : Nat} (hlt : x < y) (hk : 0 < k) :
    x^k < y^k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using hlt
    | succ k ih =>
      rw [Nat.pow_succ x, Nat.pow_succ y]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hlt))
        (Nat.mul_lt_mul_of_pos_right (ih (by omega)) (by omega))

private theorem pow_mono_base {x y : Nat} (h : x ≤ y) (k : Nat) : x^k ≤ y^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.mul_le_mul_left _ h)

/-- A trace estimate for a 17/64-bounded matrix suffices even after summing s
singular values. In contrast, the threshold itself is 24/64. -/
theorem goodTrace_accept {s k num den : Nat} (hk : 0 < k) (hs : s ≤ 2^k)
    (hd : 0 < den)
    (htrace : 64^(8*k) * num ≤ s * 17^(8*k) * den) :
    accepts (8*k) num den = true := by
  have hlt : s * 17^(8*k) < 24^(8*k) := by
    calc
      s * 17^(8*k) ≤ 2^k * 17^(8*k) := Nat.mul_le_mul_right _ hs
      _ = (2 * 17^8)^k := by rw [Nat.mul_pow, Nat.pow_mul]
      _ < (24^8)^k := pow_lt_pos_exp (by decide) hk
      _ = 24^(8*k) := (Nat.pow_mul 24 8 k).symm
  have h := Nat.lt_of_le_of_lt htrace (Nat.mul_lt_mul_of_pos_right hlt hd)
  simpa [accepts] using h

/-- A 1/2-or-larger exact block with norm perturbation at most 1/64 has rounded
norm at least 31/64. Its single largest singular value forces rejection. -/
theorem largeTrace_reject {e num den : Nat}
    (htrace : 31^e * den ≤ 64^e * num) : accepts e num den = false := by
  have hle := Nat.le_trans (Nat.mul_le_mul_right den (pow_mono_base (by decide : 24 ≤ 31) e)) htrace
  simp [accepts, Nat.not_lt_of_ge hle]

/-- Count the bad positions, including any repetitions in a description of the
law (different words need not give different matrices). -/
def badCount (bad : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if bad x then 1 else 0) + badCount bad xs

def scoreSum (score : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => score x + scoreSum score xs

/-- Unnormalised finite Markov inequality. It suffices that bad candidates meet
the threshold; good candidates need not have score zero. -/
theorem count_mul_threshold_le {bad : α → Bool} {score : α → Nat} (xs : List α)
    (threshold : Nat) (h : ∀ x ∈ xs, bad x = true → threshold ≤ score x) :
    badCount bad xs * threshold ≤ scoreSum score xs := by
  induction xs with
  | nil => simp [badCount, scoreSum]
  | cons x xs ih =>
    have hrest := ih (fun y hy hb => h y (by simp [hy]) hb)
    cases hx : bad x with
    | false => simp [badCount, scoreSum, hx] <;> omega
    | true =>
      have hhead := h x (by simp) hx
      simp [badCount, scoreSum, hx, Nat.add_mul]
      omega

/-- The only elementary size estimate needed to turn the design moment
bound into failure probability at most 1/4. -/
theorem designSlack {s k : Nat} (hs : s ≤ 2^k) (hk : 0 < k) :
    4*(2*s+1) ≤ 4^(3*k) := by
  have h32 : 12 ≤ 32^k := by
    cases k with
    | zero => omega
    | succ j =>
      have hpos := Nat.pow_pos (by decide : 0 < 32) (n := j)
      rw [Nat.pow_succ]
      omega
  have h2 := Nat.pow_pos (by decide : 0 < 2) (n := k)
  calc
    4*(2*s+1) ≤ 2^k * 12 := by omega
    _ ≤ 2^k * 32^k := Nat.mul_le_mul_left _ h32
    _ = (2*32)^k := (Nat.mul_pow 2 32 k).symm
    _ = (4^3)^k := by rfl
    _ = 4^(3*k) := (Nat.pow_mul 4 3 k).symm

/-- A sufficient *unnormalised* moment estimate for a finite design-word law.
Specifically, if the Haar tail term is <= 64^(-t), the design contributes at
most (2s+1)64^(-t) to the mean trace. Take `score` to be the floor of
64^t times the ideal trace moment. A bad norm >1/4 forces score >=4^t.
The real trace need not lie on a dyadic grid. -/
theorem design_bad_quarter (xs : List α) (bad : α → Bool) (score : α → Nat)
    {s k : Nat} (hs : s ≤ 2^k) (hk : 0 < k)
    (hm : scoreSum score xs ≤ (2*s+1)*xs.length)
    (hlarge : ∀ x ∈ xs, bad x = true → 4^(3*k) ≤ score x) :
    4 * badCount bad xs ≤ xs.length := by
  have hcount := count_mul_threshold_le xs (4^(3*k)) hlarge
  have h1 := Nat.le_trans hcount hm
  have ht := designSlack hs hk
  have h2 := Nat.mul_le_mul_left (badCount bad xs) ht
  have h3 : (4 * badCount bad xs) * (2*s+1) ≤ xs.length * (2*s+1) := by
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using Nat.le_trans h2 h1
  by_cases hh : 4 * badCount bad xs ≤ xs.length
  · exact hh
  · have hn : xs.length < 4 * badCount bad xs := by omega
    have hbad := Nat.mul_lt_mul_of_pos_right hn (by omega : 0 < 2*s+1)
    omega

/-- Complete cycles through the ideal word alphabet, with one arbitrary
fallback word for every seed in the leftover tail. No unbounded rejection. -/
def cycles (xs : List α) : Nat → List α
  | 0 => []
  | j+1 => cycles xs j ++ xs

private theorem count_append (bad : α → Bool) (xs ys : List α) :
    badCount bad (xs ++ ys) = badCount bad xs + badCount bad ys := by
  induction xs with
  | nil => simp [badCount]
  | cons x xs ih => simp [badCount, ih, Nat.add_assoc]

private theorem count_cycles (bad : α → Bool) (xs : List α) (j : Nat) :
    badCount bad (cycles xs j) = j * badCount bad xs := by
  induction j with
  | zero => simp [cycles, badCount]
  | succ j ih => simp [cycles, count_append, ih, Nat.succ_mul]

private theorem count_le_length (bad : α → Bool) (xs : List α) :
    badCount bad xs ≤ xs.length := by
  induction xs with
  | nil => simp [badCount]
  | cons x xs ih => cases hx : bad x <;> simp [badCount, hx] <;> omega

/-- A fair-bit experiment with B = 2^r positions. The mathematical law below
need never be materialised; the quotient, remainder, and base-M word digits
give its indexed implementation. Empty alphabets are excluded in the guarantees. -/
def bitLaw (B : Nat) (xs : List α) (fallback : α) : List α :=
  cycles xs (B / xs.length) ++ List.replicate (B % xs.length) fallback

private theorem length_cycles (xs : List α) (j : Nat) :
    (cycles xs j).length = j * xs.length := by
  induction j with
  | zero => simp [cycles]
  | succ j ih => simp [cycles, ih, Nat.succ_mul]

theorem length_bitLaw (B : Nat) (xs : List α) (fallback : α) :
    (bitLaw B xs fallback).length = B := by
  simp only [bitLaw, List.length_append, length_cycles, List.length_replicate]
  have h := Nat.mod_add_div B xs.length
  simpa [Nat.add_comm, Nat.mul_comm] using h

/-- With B >= 4M slots for M ideal words, a 1/4 bad fraction in the exactly
uniform distribution gives at most a 1/2 bad fraction of the B fair seeds,
even when every leftover seed is bad. -/
theorem dyadic_bad_half (B : Nat) (xs : List α) (fallback : α) (bad : α → Bool)
    (hpos : 0 < xs.length) (hbudget : 4*xs.length ≤ B)
    (hideal : 4 * badCount bad xs ≤ xs.length) :
    2 * badCount bad (bitLaw B xs fallback) ≤ B := by
  have htail := count_le_length bad (List.replicate (B % xs.length) fallback)
  simp only [List.length_replicate] at htail
  have hr := Nat.mod_lt B hpos
  have hdiv := Nat.mod_add_div B xs.length
  have hmass := Nat.mul_le_mul_left (B/xs.length) hideal
  have hmass' : 4 * ((B/xs.length) * badCount bad xs) ≤ B := by
    calc
      _ = (B/xs.length) * (4*badCount bad xs) := by ac_rfl
      _ ≤ (B/xs.length) * xs.length := hmass
      _ ≤ B := by rw [Nat.mul_comm]; omega
  simp only [bitLaw, count_append, count_cycles]
  omega

/-- From a finite ideal-word moment bound to a finite exactly bounded fair
sampler with a per-fixed-matrix success probability of at least one half. -/
theorem finite_screen (bits : Nat) (xs : List α) (fallback : α)
    (bad : α → Bool) (score : α → Nat) {s k : Nat} (hs : s ≤ 2^k) (hk : 0 < k)
    (hpos : 0 < xs.length) (hbudget : 4*xs.length ≤ 2^bits)
    (hm : scoreSum score xs ≤ (2*s+1)*xs.length)
    (hlarge : ∀ x ∈ xs, bad x = true → 4^(3*k) ≤ score x) :
    (bitLaw (2^bits) xs fallback).length = 2^bits ∧
      2 * badCount bad (bitLaw (2^bits) xs fallback) ≤ 2^bits :=
  ⟨length_bitLaw .., dyadic_bad_half _ xs fallback bad hpos hbudget
      (design_bad_quarter xs bad score hs hk hm hlarge)⟩

/-- The complete-word sampler: the incomplete cycle sends every excess seed to
index zero. This uses bounded integer arithmetic without traversing the law. -/
def seedIndex (B M seed : Nat) : Nat :=
  if seed < B / M * M then seed % M else 0

theorem seedIndex_lt (B M i : Nat) (hM : 0 < M) : seedIndex B M i < M := by
  unfold seedIndex
  split <;> first | exact Nat.mod_lt _ hM | exact hM

private theorem cycles_at (xs : List α) (hp : 0 < xs.length) (j i : Nat)
    (hi : i < (cycles xs j).length) :
    (cycles xs j)[i] = xs[i % xs.length]'(Nat.mod_lt _ hp) := by
  induction j with
  | zero => simp [cycles] at hi
  | succ j ih =>
    simp only [cycles] at hi ⊢
    by_cases hbefore : i < (cycles xs j).length
    · rw [List.getElem_append_left hbefore]
      exact ih hbefore
    · have hafter : (cycles xs j).length ≤ i := by omega
      rw [List.getElem_append_right hafter]
      simp only [List.length_append, length_cycles] at hi hafter ⊢
      have htail : i - j*xs.length < xs.length := by omega
      have hadd : (i-j*xs.length) + j*xs.length = i := by omega
      have hrem := Nat.add_mul_mod_self_right (i-j*xs.length) j xs.length
      rw [hadd, Nat.mod_eq_of_lt htail] at hrem
      congr 1
      exact hrem.symm

/-- The law analysed above is exactly the law of the indexed implementation,
including the output of the incomplete cycle. -/
theorem bitLaw_at (B : Nat) (xs : List α) (hp : 0 < xs.length) (i : Fin B) :
    let x₀ := xs[0]'hp
    (bitLaw B xs x₀)[i.val]'(by rw [length_bitLaw]; exact i.isLt) =
      xs[seedIndex B xs.length i.val]'(seedIndex_lt _ _ _ hp) := by
  dsimp only
  unfold bitLaw
  by_cases h : i.val < B / xs.length * xs.length
  · rw [List.getElem_append_left (by simpa [length_cycles] using h), cycles_at xs hp]
    congr 1
    simp [seedIndex, h]
  · rw [List.getElem_append_right (by simpa [length_cycles] using Nat.le_of_not_gt h),
        List.getElem_replicate]
    congr 1
    simp [seedIndex, h]

/-- Decode a rank (least-significant letter first) by exactly g successive
divisions by the size of the step alphabet. No walk enumeration. -/
def wordDigits (m : Nat) : (g i : Nat) → List Nat
  | 0, _ => []
  | g+1, i => (i % m) :: wordDigits m g (i / m)

def wordRank (m : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + m * wordRank m xs

theorem wordDigits_length (m g i : Nat) : (wordDigits m g i).length = g := by
  induction g generalizing i <;> simp [wordDigits, *]

theorem wordDigits_bounded {m : Nat} (hm : 0 < m) (g i : Nat) :
    ∀ a ∈ wordDigits m g i, a < m := by
  induction g generalizing i with
  | zero => simp [wordDigits]
  | succ g ih =>
    intro a ha
    simp only [wordDigits, List.mem_cons] at ha
    rcases ha with h|h
    · exact h ▸ Nat.mod_lt _ hm
    · exact ih _ _ h

theorem wordDigits_rank {m : Nat} (hm : 0 < m) (g i : Nat) (hi : i < m^g) :
    wordRank m (wordDigits m g i) = i := by
  induction g generalizing i with
  | zero => simp at hi; simp [wordDigits, wordRank]; omega
  | succ g ih =>
    rw [wordDigits, wordRank, ih (i/m) (by
      apply (Nat.div_lt_iff_lt_mul hm).2
      simpa [Nat.pow_succ] using hi)]
    exact Nat.mod_add_div .. 

/-- Every legal word is enumerated exactly once by the ranks 0,...,m^g−1. -/
theorem rank_wordDigits (m : Nat) (hm : 0 < m) (xs : List Nat)
    (hlegal : ∀ a ∈ xs, a < m) :
    wordRank m xs < m^xs.length ∧ wordDigits m xs.length (wordRank m xs) = xs := by
  induction xs with
  | nil => simp [wordRank, wordDigits]
  | cons a xs ih =>
    have ha := hlegal a (by simp)
    obtain ⟨hi, hinv⟩ := ih (by intro t ht; exact hlegal t (by simp [ht]))
    have hi' := Nat.mul_le_mul_left m (Nat.succ_le_of_lt hi)
    constructor
    · simp only [wordRank, List.length_cons, Nat.pow_succ]
      rw [Nat.mul_comm (m^xs.length)]
      rw [Nat.mul_succ] at hi'
      omega
    · simp [wordRank, wordDigits, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, hinv]

/-- If m ≤ 2^b, g*b+2 unbiased bits suffice for the whole length-g walk.
A design with g polynomial in the logarithmic input parameters still uses
only polynomially many bits for one candidate. -/
theorem wordSeed_budget {m b : Nat} (hm : m ≤ 2^b) (g : Nat) :
    4 * m^g ≤ 2^(b*g+2) := by
  rw [Nat.pow_add, Nat.pow_mul]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm g)

end LinearQuerySynthesis.RandomSubcubic.Screen
