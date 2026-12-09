import LinearQuerySynthesis.RandomSubcubic.PublicWalk
import LinearQuerySynthesis.RandomSubcubic.SelectedOracle

/-! Materialise exactly the polynomial list of sampled words at each depth
before any address is read. No expanded walk law and no candidate list per
history is built. The addressed evaluator reads those actual words, using
the same unaltered tests and the same first-passing tie break as the reference
probability theorem. -/
namespace LinearQuerySynthesis.RandomSubcubic.PublicSelection
open History Pipeline PublicWalk

universe u v
variable {α : Type u} {Y : Type v}

/-- The letter alphabet and word length are public functions of depth only. -/
structure Schedule (α : Type u) where
  letters : Nat → List α
  fallback : α
  steps : Nat → Nat
  nonempty : ∀ j, 0 < (letters j).length

def candidate (S : Schedule α) (bits j seed : Nat) : List α :=
  sample (S.letters j) S.fallback (2^bits) (S.steps j) seed

theorem candidate_length (S : Schedule α) (bits j seed : Nat) :
    (candidate S bits j seed).length = S.steps j := unrank_length ..

/-- The word table is built on the *sampled tape*, not on the set of legal
histories. Prefixes and candidate lists have the reference's original order. -/
def prepare (S : Schedule α) (bits : Nat) : SeedPrefix → List (List (List α))
  | [] => []
  | seeds :: p => seeds.map (candidate S bits p.length) :: prepare S bits p

theorem count_levels (S : Schedule α) (bits : Nat) (p : SeedPrefix) :
    (prepare S bits p).map List.length = p.map List.length := by
  induction p with
  | nil => rfl
  | cons seeds p ih => simp [prepare, ih]

/-- Exact number of letters emitted in one physical candidate list. -/
theorem count_letters (S : Schedule α) (bits j : Nat) (seeds : List Nat) :
    ((seeds.map (candidate S bits j)).map List.length).sum =
      seeds.length * S.steps j := by
  induction seeds with
  | nil => simp
  | cons seed seeds ih =>
    simp only [List.map_cons, List.sum_cons, candidate_length, ih, List.length_cons, Nat.succ_mul]
    omega

theorem firstPass_map {α β : Type*} (f : α → β) (reject : β → Bool) (xs : List α) :
    firstPass reject (xs.map f) = (firstPass (fun x => reject (f x)) xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : reject (f x) <;> simp [firstPass, h, ih]

/-- For any malformed address/list shape return none. The matching proof
below is for all tapes and addresses, not restricted to the good event. -/
def readCached (D : Certified.Data (List α) Y) :
    SeedPrefix → List (List (List α)) → List Y → Option (List (List α))
  | [], [], [] => some []
  | _::p, ws::tab, y::ys =>
    match readCached D p tab ys, firstPass (Certified.rejectWord D p y) ws with
    | some prev, some w => some (w :: prev)
    | _, _ => none
  | _, _, _ => none

theorem actual_candidate (D : Certified.Data (List α) Y) (S : Schedule α)
    (hlaw : ∀ p : SeedPrefix, D.ws p = Walk.wordSeeds (S.letters p.length) (S.steps p.length))
    (p : SeedPrefix) (i : Nat) : Certified.actual D p i = candidate S D.bits p.length i := by
  unfold Certified.actual candidate
  rw [hlaw]
  exact readWord_eq_sample _ _ _ _ _ _ (S.nonempty _)

/-- The exponential reference alphabet is absent from `prepare` and
`readCached`; equality includes repeated seeds and the case of no pass. -/
theorem readCached_eq (D : Certified.Data (List α) Y) (S : Schedule α)
    (hlaw : ∀ p : SeedPrefix, D.ws p = Walk.wordSeeds (S.letters p.length) (S.steps p.length))
    (p : SeedPrefix) (ys : List Y) :
    readCached D p (prepare S D.bits p) ys = Addressed.read D p ys := by
  induction p generalizing ys with
  | nil => cases ys <;> rfl
  | cons seeds p ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hsel : (fun i => Certified.rejectWord D p y (candidate S D.bits p.length i)) =
          Certified.rejectSeed D p y := by
        funext i
        simp only [Certified.rejectSeed, actual_candidate D S hlaw]
      simp only [prepare, readCached, Addressed.read, ih, firstPass_map, hsel]
      cases Addressed.read D p ys <;> cases firstPass (Certified.rejectSeed D p y) seeds <;>
        simp [actual_candidate D S hlaw]

/-- Same failure fraction as the reference all-history bound, now for the
actual cached candidate words. Neither the design hypothesis nor the
numerical hypotheses of the reference theorem have been removed. -/
theorem simultaneous {α Y : Type} (D : Certified.Data (List α) Y) (S : Schedule α)
    (hlaw : ∀ p : SeedPrefix, D.ws p = Walk.wordSeeds (S.letters p.length) (S.steps p.length))
    {H : ℕ} (I : SelectedOracle.Inputs D H) (e r J : ℕ) (hj : J ≤ 2^e) :
    let seeds := List.range (2^D.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (∃ ys, Addressed.Legal D p ys ∧
      ¬ ∃ xs, readCached D p (prepare S D.bits p) ys = some xs ∧ Addressed.Contracts D p ys xs)
      (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) J [] ≤ (seeds.length^R)^J := by
  dsimp only
  let E := fun p => ∃ ys, Addressed.Legal D p ys ∧
    ¬ ∃ xs, readCached D p (prepare S D.bits p) ys = some xs ∧ Addressed.Contracts D p ys xs
  let F := fun p => ∃ ys, Addressed.Legal D p ys ∧
    ¬ ∃ xs, Addressed.read D p ys = some xs ∧ Addressed.Contracts D p ys xs
  have he : E = F := by
    funext p
    apply propext
    dsimp only [E,F]
    simp only [readCached_eq D S hlaw]
  change 2^r * paths _ _ (fun p => bit (@decide (E p) (Classical.propDecidable _))) _ _ ≤ _
  rw [he]
  exact SelectedOracle.simultaneous D I e r J hj

end LinearQuerySynthesis.RandomSubcubic.PublicSelection
