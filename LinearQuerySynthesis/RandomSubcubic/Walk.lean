import LinearQuerySynthesis.RandomSubcubic.History

/-!
# Bounded fair bits for each random-walk step

If the ideal one-step sampler has m symbols, represent one step using B=2^b
seeds. Give each symbol ⌊B/m⌋ seeds and give one extra seed to the first
B % m symbols. For *every* bad event on a g-step word, the increase in
probability is at most g·(B % m)/B. The proof counts complete draws; it
does not require independent outcomes after mapping the word to a matrix.

A list in this file is a mathematical representation of a finite law. The
sampler need only take the seed modulo m, not construct a list of length B.
-/

namespace LinearQuerySynthesis.RandomSubcubic.Walk

open LinearQuerySynthesis.RandomSubcubic.History

universe u v
variable {α : Type u} {β : Type v}

theorem mass_append (xs ys : List α) (f : α → Nat) :
    mass (xs ++ ys) f = mass xs f + mass ys f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append, mass, ih, Nat.add_assoc]

def copies (symbols : List α) : Nat → List α
  | 0 => []
  | k+1 => symbols ++ copies symbols k

theorem copies_size (symbols : List α) (k : Nat) :
    (copies symbols k).length = k * symbols.length := by
  induction k with
  | zero => simp [copies]
  | succ k ih => simp [copies, ih, Nat.add_mul, Nat.add_comm]

theorem mass_copies (symbols : List α) (k : Nat) (f : α → Nat) :
    mass (copies symbols k) f = k * mass symbols f := by
  induction k with
  | zero => simp [copies, mass]
  | succ k ih => simp [copies, mass_append, ih, Nat.add_mul, Nat.add_comm]

theorem draws_copies (symbols : List α) (k g : Nat) (f : List α → Nat) :
    draws (copies symbols k) g f = k ^ g * draws symbols g f := by
  induction g generalizing f with
  | zero => simp [draws]
  | succ g ih =>
    simp only [draws, mass_copies, ih, mass_scale, Nat.pow_succ]
    ac_rfl

theorem draws_at_most_one (xs : List α) (g : Nat) (f : List α → Nat)
    (bounded : ∀ w, f w ≤ 1) : draws xs g f ≤ xs.length ^ g := by
  have h := draws_mono xs g bounded
  simpa [draws_const] using h

/-- At any first position drawn in the tail, charge every completion to
the error budget. The comparison on the right is with the unnormalised law
on the bulk, so it applies even when different symbols denote the same gate. -/
theorem word_perturbation (bulk tail : List α) (g : Nat) (f : List α → Nat)
    (bounded : ∀ w, f w ≤ 1) :
    let B := (bulk ++ tail).length
    B * draws (bulk ++ tail) g f ≤
      B * draws bulk g f + g * tail.length * B ^ g := by
  let B := (bulk ++ tail).length
  change B * draws (bulk ++ tail) g f ≤ _
  induction g generalizing f with
  | zero => simp [draws, B]
  | succ g ih =>
    let full := fun x => draws (bulk ++ tail) g (fun w => f (x :: w))
    let good := fun x => draws bulk g (fun w => f (x :: w))
    let c := g * tail.length * B ^ g
    have hc : B * mass bulk full ≤ B * mass bulk good + bulk.length * c := calc
      _ = mass bulk (fun x => B * full x) := (mass_scale _ _ _).symm
      _ ≤ _ := mass_mono bulk (g := fun x => B * good x + c)
        (fun x => ih _ (fun w => bounded (x :: w)))
      _ = _ := by rw [mass_add, mass_scale, mass_const]
    have ht : mass tail full ≤ tail.length * B ^ g := calc
      _ ≤ mass tail (fun _ => B ^ g) :=
        mass_mono tail (fun x => draws_at_most_one _ _ _ (fun w => bounded (x :: w)))
      _ = _ := mass_const ..
    have hb : bulk.length ≤ B := by simp [B]
    change B * mass (bulk ++ tail) full ≤
      B * mass bulk good + (g+1) * tail.length * B ^ (g+1)
    rw [mass_append, Nat.mul_add]
    calc
      _ ≤ _ := Nat.add_le_add hc (Nat.mul_le_mul_left B ht)
      _ ≤ (B * mass bulk good + B * c) + B * (tail.length * B ^ g) :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _) _
      _ = _ := by
        simp only [c, Nat.add_mul, Nat.one_mul, Nat.pow_succ]
        ac_rfl

/-- Actual law of the fair step: seed number i in [0,B) returns symbol i % m
in the listed order (the definition lays out the full cycles then the tail). -/
def fairAlphabet (symbols : List α) (B : Nat) : List α :=
  copies symbols (B / symbols.length) ++ symbols.take (B % symbols.length)

theorem fairAlphabet_size (symbols : List α) (B : Nat) (nonempty : 0 < symbols.length) :
    (fairAlphabet symbols B).length = B := by
  simp only [fairAlphabet, List.length_append, copies_size, List.length_take]
  rw [Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ nonempty))]
  exact Nat.div_add_mod' ..

private theorem cycles_getElem (symbols : List α) (k t : Nat) (hm : 0 < symbols.length)
    (i : Nat) (h : i < (copies symbols k ++ symbols.take t).length) :
    (copies symbols k ++ symbols.take t)[i] =
      symbols[i % symbols.length]'(Nat.mod_lt _ hm) := by
  induction k generalizing i with
  | zero =>
    simp only [copies, List.nil_append] at *
    have lt : i < min t symbols.length := by simpa [copies] using h
    have hi := Nat.lt_of_lt_of_le lt (Nat.min_le_right ..)
    simp [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    simp only [copies, List.append_assoc] at *
    by_cases hi : i < symbols.length
    · rw [List.getElem_append_left hi]
      simp [Nat.mod_eq_of_lt hi]
    · have ge := Nat.le_of_not_gt hi
      rw [List.getElem_append_right ge]
      have rem : i - symbols.length <
          (copies symbols k ++ symbols.take t).length := by
        have hsize : i < symbols.length + ((copies symbols k).length + (symbols.take t).length) := by
          simpa only [copies, List.length_append, Nat.add_assoc] using h
        simp only [List.length_append]
        omega
      simpa [← Nat.mod_eq_sub_mod ge] using ih (i - symbols.length) rem

/-- A b-bit seed can actually be decoded by one residue lookup, regardless
of the size of the mathematical list describing its law. -/
theorem fairAlphabet_getElem (symbols : List α) (B : Nat) (nonempty : 0 < symbols.length)
    (i : Fin B) :
    (fairAlphabet symbols B)[i.val]'(by rw [fairAlphabet_size symbols B nonempty]; exact i.isLt) =
    symbols[i.val % symbols.length]'(Nat.mod_lt _ nonempty) := by
  apply cycles_getElem _ _ _ nonempty

/-- The fair sampler changes the bad probability by at most g·(B % m)/B in
the one-sided sense needed by the compiler. Ideal failure ≤1/4 and B≥8gm
therefore imply actual failure ≤3/8 (<1/2). All probabilities are integer
counts; no unproved design estimate is being asserted here. -/
theorem fair_word_failure (symbols : List α) (B g : Nat) (bad : List α → Nat)
    (nonempty : 0 < symbols.length) (Bpos : 0 < B)
    (bounded : ∀ w, bad w ≤ 1)
    (ideal : 4 * draws symbols g bad ≤ symbols.length ^ g)
    (bits : 8 * g * symbols.length ≤ B) :
    8 * draws (fairAlphabet symbols B) g bad ≤ 3 * B ^ g := by
  let k := B / symbols.length
  let bulk := copies symbols k
  let tail := symbols.take (B % symbols.length)
  have bsz : (bulk ++ tail).length = B := fairAlphabet_size symbols B nonempty
  have first := word_perturbation bulk tail g bad bounded
  dsimp only at first
  rw [bsz] at first
  have kt : k * symbols.length ≤ B := by
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  have tc : tail.length ≤ symbols.length := by
    simp only [tail, List.length_take]
    exact Nat.min_le_right ..
  have htail : 8 * g * tail.length ≤ B :=
    Nat.le_trans (Nat.mul_le_mul_left _ tc) bits
  have hi : 4 * draws bulk g bad ≤ B ^ g := calc
    _ = k ^ g * (4 * draws symbols g bad) := by
      simp only [bulk, draws_copies]; ac_rfl
    _ ≤ k ^ g * symbols.length ^ g := Nat.mul_le_mul_left _ ideal
    _ = (k * symbols.length) ^ g := (Nat.mul_pow ..).symm
    _ ≤ _ := Nat.pow_le_pow_left kt g
  have hsum : B * (8 * draws (bulk ++ tail) g bad) ≤ B * (3 * B ^ g) := calc
    _ = 8 * (B * draws (bulk ++ tail) g bad) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 8 first
    _ = (2*B) * (4 * draws bulk g bad) + (8*g*tail.length) * B ^ g := by
      rw [Nat.mul_add]
      congr 1
      · change (2*4) * _ = _
        ac_rfl
      · ac_rfl
    _ ≤ 2*B * B ^ g + B * B ^ g :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_right _ htail)
    _ = _ := by
      change _ = B * ((2 + 1) * B ^ g)
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      ac_rfl
  exact Nat.le_of_mul_le_mul_left hsum Bpos

/-- Enumeration of the *law*, not a list ever constructed by the compiler. -/
def wordSeeds (steps : List α) : Nat → List (List α)
  | 0 => [[]]
  | g+1 => steps.flatMap (fun x => (wordSeeds steps g).map (x :: ·))

private theorem mass_map (xs : List α) (φ : α → β) (f : β → Nat) :
    mass (xs.map φ) f = mass xs (fun x => f (φ x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass, ih]

private theorem mass_flatMap (xs : List α) (φ : α → List β) (f : β → Nat) :
    mass (xs.flatMap φ) f = mass xs (fun x => mass (φ x) f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass, mass_append, ih]

theorem mass_wordSeeds (steps : List α) (g : Nat) (f : List α → Nat) :
    mass (wordSeeds steps g) f = draws steps g f := by
  induction g generalizing f with
  | zero => simp [wordSeeds, mass, draws]
  | succ g ih => simp [wordSeeds, mass_flatMap, mass_map, ih, draws]

theorem wordSeeds_size (steps : List α) (g : Nat) :
    (wordSeeds steps g).length = steps.length ^ g := by
  simpa [mass_const, draws_const] using mass_wordSeeds steps g (fun _ => 1)

/-- This conclusion has the exact form of the per-history hypothesis in
`History.appendix_confidence`. Each length-g word is drawn by g independent
b-bit samples. Duplicates have their proper multiplicities. -/
theorem fair_word_seeds_half (symbols : List α) (b g : Nat) (bad : List α → Bool)
    (nonempty : 0 < symbols.length)
    (ideal : 4 * draws symbols g (fun w => bit (bad w)) ≤ symbols.length ^ g)
    (bits : 8 * g * symbols.length ≤ 2 ^ b) :
    let seeds := wordSeeds (fairAlphabet symbols (2 ^ b)) g
    2 * mass seeds (fun w => bit (bad w)) ≤ seeds.length := by
  have bounded (w : List α) : bit (bad w) ≤ 1 := by cases bad w <;> decide
  have hh := fair_word_failure symbols (2 ^ b) g _ nonempty (Nat.two_pow_pos b)
    bounded ideal bits
  dsimp only
  rw [mass_wordSeeds, wordSeeds_size, fairAlphabet_size symbols _ nonempty]
  omega

end LinearQuerySynthesis.RandomSubcubic.Walk
