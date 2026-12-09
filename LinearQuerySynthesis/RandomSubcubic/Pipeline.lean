import LinearQuerySynthesis.RandomSubcubic.History
import LinearQuerySynthesis.RandomSubcubic.Screen

/-! A single public seed domain can drive different finite word alphabets at different
depths. The law is used to count seeds only. On a supplied seed the classifier reads
one word by its modular index. The first numerical test which passes decides the
actual word, not just its action up to scalar phase. -/
namespace LinearQuerySynthesis.RandomSubcubic.Pipeline
open History

universe u v
variable {α : Type u} {β : Type v}

def firstPass (reject : α → Bool) : List α → Option α
  | [] => none
  | a::as => if reject a then firstPass reject as else some a

theorem firstPass_none (reject : α → Bool) (as : List α) :
    firstPass reject as = none ↔ miss reject as = true := by
  induction as with
  | nil => simp [firstPass, miss]
  | cons a as ih => cases h : reject a <;> simp [firstPass, miss, h, ih]

theorem firstPass_sound (reject : α → Bool) (as : List α) {a : α}
    (h : firstPass reject as = some a) : a ∈ as ∧ reject a = false := by
  induction as with
  | nil => simp [firstPass] at h
  | cons x xs ih =>
    cases hx : reject x with
    | true =>
      have hr := ih (by simpa [firstPass, hx] using h)
      exact ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩
    | false =>
      have eq : x = a := by simpa [firstPass, hx] using h
      subst a
      exact ⟨by simp, hx⟩

theorem firstPass_some_of_covered (hist : List β) (reject : β → α → Bool)
    (draw : List α) (h : anyMiss reject draw hist = false) :
    ∀ y ∈ hist, ∃ a ∈ draw, firstPass (reject y) draw = some a ∧ reject y a = false := by
  induction hist with
  | nil => simp
  | cons z zs ih =>
    have hh : miss (reject z) draw = false ∧ anyMiss reject draw zs = false := by
      simpa [anyMiss] using h
    intro y hy
    rcases List.mem_cons.mp hy with heq | hy
    · subst y
      cases hv : firstPass (reject z) draw with
      | none => have := (firstPass_none _ _).mp hv; simp_all
      | some a =>
        have hr := firstPass_sound _ _ hv
        exact ⟨a, hr.1, rfl, hr.2⟩
    · exact ih hh.2 _ hy

theorem mass_bad (xs : List α) (bad : α → Bool) :
    mass xs (fun x => bit (bad x)) = Screen.badCount bad xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (fun t => bit (bad x) + t) ih

theorem mass_map (f : α → β) (xs : List α) (g : β → Nat) :
    mass xs (fun x => g (f x)) = mass (xs.map f) g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass, ih]

/-- No table indexed by phase history is generated. 'words' denotes the mathematical
enumeration of the ideal equiprobable words, with repetitions if appropriate. -/
def readWord (B : Nat) (words : List α) (defaultWord : α) (j : Nat) : α :=
  words[Screen.seedIndex B words.length j]?.getD defaultWord

theorem range_readWord (B : Nat) (ws : List α) (dflt : α) (hw : 0 < ws.length) :
    (List.range B).map (readWord B ws dflt) = Screen.bitLaw B ws ws[0] := by
  apply List.ext_getElem
  · simp [Screen.length_bitLaw]
  · intro i hl hr
    have hi : i < B := by simpa using hl
    have hj := Screen.seedIndex_lt B ws.length i hw
    simpa [readWord, List.getElem?_eq_getElem hj] using (Screen.bitLaw_at B ws hw ⟨i,hi⟩).symm

/-- Single-history bound for the *indexed* word decoder used below; no need to
enumerate all words to apply it. The fee for the finite conversion is two bits
beyond the size of the complete word alphabet. -/
theorem indexed_half (bits : Nat) (ws : List α) (dflt : α)
    (bad : α → Bool) (score : α → Nat) {s k : Nat} (hs : s ≤ 2^k) (hk : 0 < k)
    (hw : 0 < ws.length) (hbudget : 4*ws.length ≤ 2^bits)
    (hm : Screen.scoreSum score ws ≤ (2*s+1)*ws.length)
    (hlarge : ∀ x ∈ ws, bad x = true → 4^(3*k) ≤ score x) :
    2 * mass (List.range (2^bits)) (fun i => bit (bad (readWord (2^bits) ws dflt i)))
      ≤ (List.range (2^bits)).length := by
  rw [mass_map (readWord (2^bits) ws dflt) _ (fun x => bit (bad x)),
    range_readWord _ _ _ hw, mass_bad, List.length_range]
  exact (Screen.finite_screen bits ws ws[0] bad score hs hk hw hbudget hm hlarge).2

abbrev SeedPrefix := History.Prefix Nat

/-- Unnormalised probability over *entire* seed tapes. A run does not abort
at a failure; the terminal statistic can inspect all its sampled lists. -/
def paths (seeds : List α) (R : Nat) (stat : History.Prefix α → Nat) :
    Nat → History.Prefix α → Nat
  | 0, p => stat p
  | j+1, p => draws seeds R (fun w => paths seeds R stat j (w::p))

theorem paths_cap (seeds : List α) (R : Nat) (hit : History.Prefix α → Bool)
    (j : Nat) (p : History.Prefix α) :
    paths seeds R (fun v => bit (hit v)) j p ≤ (seeds.length^R)^j := by
  induction j generalizing p with
  | zero => cases h : hit p <;> simp [paths, bit, h]
  | succ j ih =>
    calc _ ≤ draws seeds R (fun _ => (seeds.length^R)^j) :=
           draws_mono _ _ (fun w => ih (w::p))
         _ = _ := by rw [draws_const, Nat.pow_succ, Nat.mul_comm]

theorem paths_bad_le_failed (seeds : List α) (R : Nat) (hist : History.Prefix α → List β)
    (bad : History.Prefix α → β → α → Bool)
    (ok : History.Prefix α → Prop) (endBad : History.Prefix α → Bool)
    (hEnd : ∀ p, ok p → endBad p = false)
    (next : ∀ p w, ok p → anyMiss (bad p) w (hist p) = false → ok (w::p))
    (j : Nat) (p : History.Prefix α) (hp : ok p) :
    paths seeds R (fun v => bit (endBad v)) j p ≤ failed seeds R hist bad j p := by
  induction j generalizing p with
  | zero => simp [paths, failed, hEnd p hp, bit]
  | succ j ih =>
    apply draws_mono
    intro w
    cases h : anyMiss (bad p) w (hist p) with
    | false => simpa only [h, Bool.false_eq_true, ite_false] using ih _ (next p w hp h)
    | true => simpa only [h, ite_true] using paths_cap seeds R endBad j (w::p)

/-- Simultaneous success for a fixed target, even when all tests and local word
distributions depend on the preceding *actual selected seeds*. Inputs are
per-history moment certificates and preservation of admissibility for each
actual first-passing selection. No independence assumption between histories. -/
theorem screened_all_histories (bits H e r J : Nat) (hj : J ≤ 2^e)
    (hist : SeedPrefix → List β) (words : SeedPrefix → List α) (dflt : α)
    (reject : SeedPrefix → β → α → Bool) (score : SeedPrefix → β → α → Nat)
    (s k : SeedPrefix → Nat) (ok : SeedPrefix → Prop) (root : ok [])
    (nHist : ∀ p, ok p → (hist p).length ≤ 2^H)
    (hSize : ∀ p, ok p → s p ≤ 2^(k p) ∧ 0 < k p ∧ 0 < (words p).length ∧
      4*(words p).length ≤ 2^bits)
    (hMom : ∀ p, ok p → ∀ y ∈ hist p,
      Screen.scoreSum (score p y) (words p) ≤ (2*s p+1)*(words p).length)
    (hMarkov : ∀ p, ok p → ∀ y ∈ hist p, ∀ x ∈ words p,
      reject p y x = true → 4^(3*k p) ≤ score p y x)
    (next : ∀ p w, ok p →
      (∀ y ∈ hist p, ∃ i ∈ w,
        firstPass (fun i => reject p y (readWord (2^bits) (words p) dflt i)) w = some i ∧
        reject p y (readWord (2^bits) (words p) dflt i) = false) → ok (w :: p)) :
    let seeds := List.range (2^bits)
    let bad := fun p y i => reject p y (readWord (2^bits) (words p) dflt i)
    let R := H+e+r+2
    2^r * failed seeds R hist bad J [] ≤ (seeds.length^R)^J := by
  apply appendix_confidence _ _ _ _ _ hj _ _ ok root nHist
  · intro p hp y hy
    obtain ⟨hs,hk,hw,hb⟩ := hSize p hp
    exact indexed_half _ _ _ _ _ hs hk hw hb (hMom p hp y hy) (hMarkov p hp y hy)
  · intro p w hp h
    exact next p w hp (firstPass_some_of_covered _ _ _ h)

end LinearQuerySynthesis.RandomSubcubic.Pipeline
