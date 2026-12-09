import LinearQuerySynthesis.RandomSubcubic.Walk
import LinearQuerySynthesis.RandomSubcubic.Pipeline

/-! A direct rank decoder for local words over a nonempty public alphabet `letters`
(`0 < letters.length`, `readWord_eq_sample`; repeated symbols are allowed and their ordered slots
give the uniform product law on ranks `0 .. m^g - 1`, `m = letters.length`). A candidate is decoded
from one fixed-size fair seed without constructing the exponential list of words.
In `sample`, `seedIndex B (m^g) seed` reduces `seed < B` against `M = m^g` (computing `B / M`,
comparing `seed` with `(B / M) * M`, mapping complete cycles uniformly via `seed % M`, and sending
the incomplete trailing cycle to rank `0`; exact uniformity over distinct slots requires `M ∣ B` or
rejection of the incomplete cycle; for `B ≥ 4 M`, valid seeds can exceed `M = m^g`, and `b*g + 2` bits
suffice whenever the per-slot bit width `b` satisfies `m ≤ 2^b`, `sufficient_bits`);
`unrank` computes strides `m^g` and uses divisions by them with lookups in the small *one-step* alphabet. -/

namespace LinearQuerySynthesis.RandomSubcubic.PublicWalk
universe u
variable {α : Type u}

private def blocks (words : List (List α)) (letters : List α) : List (List α) :=
  letters.flatMap (fun x => words.map (x :: ·))

private theorem blocks_length (words : List (List α)) (letters : List α) :
    (blocks words letters).length = letters.length * words.length := by
  induction letters with
  | nil => simp [blocks]
  | cons x xs ih =>
    change (words.map (x :: ·) ++ blocks words xs).length = _
    simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem block_get (words : List (List α)) (letters : List α)
    (j t : Nat) (hj : j < letters.length) (ht : t < words.length) :
    (blocks words letters)[j*words.length+t]? = some (letters[j] :: words[t]) := by
  induction letters generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero =>
      change (words.map (x :: ·) ++ blocks words xs)[0*words.length+t]? = _
      have hin : t < (words.map (x :: ·)).length := by simpa using ht
      have hin' : t < (words.map (x :: ·) ++ blocks words xs).length := by
        simp only [List.length_append]; omega
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem?_eq_getElem hin',
        List.getElem_append_left hin, List.getElem_map, List.getElem_cons_zero]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      have hrec := ih j hj'
      let len := words.length
      have hin : j*len+t < (blocks words xs).length := by
        rw [blocks_length]; change j*len+t < xs.length*len
        have hmul := Nat.mul_le_mul_right len (Nat.succ_le_of_lt hj')
        rw [Nat.succ_mul] at hmul
        omega
      have hl : (words.map (x :: ·)).length = len := by simp [len]
      have hidx : (j+1)*len+t = len+(j*len+t) := by rw [Nat.succ_mul]; omega
      have hfull : len+(j*len+t) < (words.map (x :: ·) ++ blocks words xs).length := by
        rw [List.length_append, hl]; omega
      change (words.map (x :: ·) ++ blocks words xs)[(j+1)*len+t]? = _
      rw [hidx, List.getElem?_eq_getElem hfull, List.getElem_append_right (by rw [hl]; omega)]
      simpa [hl, len, List.getElem?_eq_getElem hin] using hrec

/-- High-order letter first: this matches the enumeration of independent
steps in `Walk.wordSeeds`, including the order, not just a permutation. -/
def unrank (letters : List α) (fallback : α) : Nat → Nat → List α
  | 0, _ => []
  | g+1, i =>
    let stride := letters.length^g
    (letters[i / stride]?.getD fallback) :: unrank letters fallback g (i % stride)

theorem unrank_length (letters : List α) (fallback : α) (g i : Nat) :
    (unrank letters fallback g i).length = g := by
  induction g generalizing i <;> simp [unrank, *]

theorem wordSeeds_get (letters : List α) (fallback : α) (pos : 0 < letters.length)
    (g i : Nat) (hi : i < letters.length^g) :
    (Walk.wordSeeds letters g)[i]? = some (unrank letters fallback g i) := by
  induction g generalizing i with
  | zero =>
    have hh : i = 0 := by simp at hi; omega
    simp [Walk.wordSeeds, unrank, hh]
  | succ g ih =>
    let l := letters.length^g
    have pl : 0 < l := Nat.pow_pos pos
    have hi' : i < letters.length * l := by simpa [l, Nat.pow_succ, Nat.mul_comm] using hi
    have hj : i/l < letters.length := (Nat.div_lt_iff_lt_mul pl).2 hi'
    have ht := Nat.mod_lt i pl
    have hl : (Walk.wordSeeds letters g).length = l := Walk.wordSeeds_size .. 
    have ht' : i%l < (Walk.wordSeeds letters g).length := hl ▸ ht
    have h := block_get (Walk.wordSeeds letters g) letters (i/l) (i%l) hj ht'
    have hb : i/l*l+i%l = i := Nat.div_add_mod' ..
    have htail : (Walk.wordSeeds letters g)[i%l] = unrank letters fallback g (i%l) := by
      have he := ih (i%l) ht
      rwa [List.getElem?_eq_getElem ht', Option.some.injEq] at he
    rw [show i/l*(Walk.wordSeeds letters g).length+i%l = i by rw [hl,hb], htail] at h
    change (blocks (Walk.wordSeeds letters g) letters)[i]? =
      some ((letters[i/l]?.getD fallback) :: unrank letters fallback g (i%l))
    simpa only [List.getElem?_eq_getElem hj, Option.getD_some] using h

/-- The incomplete final cycle is treated exactly as in the whole-tape
confidence theorem. In particular it decodes rank zero, not an unrelated
hardwired identity. -/
def sample (letters : List α) (fallback : α) (B g seed : Nat) : List α :=
  unrank letters fallback g (Screen.seedIndex B (letters.length^g) seed)

theorem readWord_eq_sample (letters : List α) (fallback : α) (dflt : List α)
    (B g seed : Nat) (pos : 0 < letters.length) :
    Pipeline.readWord B (Walk.wordSeeds letters g) dflt seed =
      sample letters fallback B g seed := by
  unfold Pipeline.readWord sample
  rw [Walk.wordSeeds_size, wordSeeds_get letters fallback pos _ _
    (Screen.seedIndex_lt _ _ _ (Nat.pow_pos pos))]
  rfl

theorem mem_word {letters : List α} {g : Nat} {w : List α}
    (hw : w ∈ Walk.wordSeeds letters g) : ∀ x ∈ w, x ∈ letters := by
  induction g generalizing w with
  | zero =>
    have : w = [] := by simpa [Walk.wordSeeds] using hw
    simp [this]
  | succ g ih =>
    obtain ⟨a, ha, htail⟩ := List.mem_flatMap.mp hw
    obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp htail
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hs
    · exact ha
    · exact ih ht x hs

theorem sample_letters (letters : List α) (fallback : α) (B g seed : Nat)
    (pos : 0 < letters.length) : ∀ x ∈ sample letters fallback B g seed, x ∈ letters := by
  let i := Screen.seedIndex B (letters.length^g) seed
  have hi := Screen.seedIndex_lt B _ seed (Nat.pow_pos (n := g) pos)
  have h := wordSeeds_get letters fallback pos g i hi
  have hl : i < (Walk.wordSeeds letters g).length := by rw [Walk.wordSeeds_size]; exact hi
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at h
  apply mem_word (g := g)
  change unrank letters fallback g i ∈ _
  rw [← h]
  exact List.getElem_mem hl

/-- Easy-to-check budget: `b*g + 2` public seed bits suffice (`4 * (Walk.wordSeeds letters g).length ≤ 2^(b*g + 2)`)
whenever one letter slot fits in `b` bits (the scheduled sampler in `ScheduledBank` uses `symbolBits n * maxSteps C₀ n + 2`; seeds may also be padded). -/
theorem sufficient_bits (letters : List α) {b : Nat} (hb : letters.length ≤ 2^b)
    (g : Nat) : 4*(Walk.wordSeeds letters g).length ≤ 2^(b*g+2) := by
  rw [Walk.wordSeeds_size]
  exact Screen.wordSeed_budget hb g

end LinearQuerySynthesis.RandomSubcubic.PublicWalk
