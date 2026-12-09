import LinearQuerySynthesis.RandomSubcubic.SampledCodes
import LinearQuerySynthesis.RandomSubcubic.SampledRecords

/-! One typed construction ties the eleven-slot random walk, the nine-code
record format, the classical sparse row updater and the actually selected
code. The public embedding and permutation specify the rows of this step;
there is no input family of candidate matrices or independently generated
word bit strings. -/
namespace LinearQuerySynthesis.RandomSubcubic.SampledCodeBank
open OracleRecords SampledRecords PublicSelection GateFields
open scoped Matrix Matrix.Norms.L2Operator

/-- Convert from the evaluator's level ordering to the tape's depth ordering. -/
def depth (C : Config) (i : Nat) := C.J - (i+1)

theorem depth_level {C : Config} {p : Pipeline.SeedPrefix} (hp : p.length < C.J) :
    depth C (level C p) = p.length := by unfold depth level; omega

structure Layout (C : Config) where
  qubits : Nat → Nat
  steps : Nat → Nat
  tail : Nat → Nat
  split : (i : Nat) → Fin (dim C (i+1)) ≃ Elem.St (Fin (qubits (depth C i))) ⊕ Fin (tail i)
  perm : (i : Nat) → Equiv.Perm (Split C i)
  fitsWord : ∀ j < C.J, (radix (qubits j))^(steps j) ≤ 2^(C.K₁+C.K₂)

variable {C : Config}

def setup (L : Layout C) (bits : Nat) (root : ArrayAt C C.J) : Setup C where
  bank := {
    codes := fun _ => []
    rows := fun i w =>
      (GateFields.decode (L.qubits (depth C i)) (L.steps (depth C i)) w).map (GateRows.row (L.split i))
    perm := L.perm }
  schedule := SampledCodes.schedule L.qubits L.steps
  bits := bits
  encode := fun j w => code (L.qubits j) (C.K₁+C.K₂) w
  root := root

/-- The wire code at an active level decodes to precisely the physical
local operations of the seeded walk, removing only its idle slots. -/
theorem decode_actual (L : Layout C) (bits : Nat) (root : ArrayAt C C.J)
    {p : Pipeline.SeedPrefix} (hp : p.length < C.J) (a : Nat) :
    GateFields.decode (L.qubits p.length) (L.steps p.length)
        (codeAt (setup L bits root) p a) =
      (candidate (SampledCodes.schedule L.qubits L.steps) bits p.length a).filterMap
        (localGate (L.qubits p.length)) := by
  exact SampledCodes.read_code L.qubits L.steps bits p.length a (C.K₁+C.K₂) (L.fitsWord _ hp)

/-- Fetch the sole candidate seed list for depth j. Tapes are stored
most-recent first; earlier addresses never choose a new proposal list. -/
def seedsAt : Pipeline.SeedPrefix → Nat → List Nat
  | [], _ => []
  | xs :: p, j => if j=p.length then xs else seedsAt p j

theorem seedsAt_prefix (later : Pipeline.SeedPrefix) (seeds : List Nat)
    (p : Pipeline.SeedPrefix) : seedsAt (later ++ (seeds::p)) p.length = seeds := by
  induction later with
  | nil => simp [seedsAt]
  | cons x xs ih =>
    change (if p.length = (xs++seeds::p).length then x else _) = _
    rw [ite_eq_right (by simp; omega)]
    exact ih

/-- The filled bank for the actual complete addressed evaluator. Code lists
are determined entirely by the finite random tape and public layout. -/
def fill (S : Setup C) (tape : Pipeline.SeedPrefix) : Bank C :=
  { S.bank with codes := fun i => let j := depth C i
      (seedsAt tape j).map fun a => S.encode j (candidate S.schedule S.bits j a) }

private theorem eq_chooseList (S : Setup C) (tape : Pipeline.SeedPrefix)
    (i : ℕ) (X : ArrayAt C (i+1)) (ws : List (Code C)) :
    chooseList (fill S tape) i X ws = chooseList S.bank i X ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [chooseList, ih]
    rfl

/-- On every sampled prefix of the fixed tape, the whole-tape bank queried
by the oracle retains both the same code and the same complete mixed array
as the proof comparator. The later suffix of the random tape is arbitrary. -/
theorem bank_choose_eq (S : Setup C) (later : Pipeline.SeedPrefix)
    (seeds : List Nat) (p : Pipeline.SeedPrefix) (hp : p.length < C.J)
    (X : ArrayAt C (level C p + 1)) :
    choose (fill S (later++seeds::p)) (level C p) X =
      chooseList S.bank (level C p) X (seeds.map (codeAt S p)) := by
  unfold choose
  rw [eq_chooseList]
  congr 1
  change ((seedsAt (later++seeds::p) (depth C (level C p))).map _) = _
  simp only [depth_level hp, seedsAt_prefix]
  rfl

theorem good_suffix (S : Setup C) (target : Exact C) (later p : Pipeline.SeedPrefix)
    (good : Certified.Good (data S target) (later++p)) :
    Certified.Good (data S target) p := by
  induction later with
  | nil => exact good
  | cons x xs ih => exact ih good.1

theorem selected_in_filled_bank (S : Setup C) (target : Exact C) (later : Pipeline.SeedPrefix)
    {p : Pipeline.SeedPrefix} {seeds : List Nat}
    (good : Certified.Good (data S target) (later++seeds::p)) (hp : p.length < C.J)
    {ys : List (Phase C)} (hlen : ys.length=p.length)
    {X : ArrayAt C (level C p+1)} (hx : state S p (level C p+1) ys = some X) :
    ∃ a ∈ seeds, let w := candidate S.schedule S.bits p.length a
                 let c := S.encode p.length w
                 choose (fill S (later++seeds::p)) (level C p) X =
                    some (c, mixed S.bank (level C p) X c) ∧ ‖target p ys w‖ < 1/2 := by
  rw [bank_choose_eq S later seeds p hp X]
  exact choose_contracts S target (good_suffix S target later _ good) hp hlen hx

/-- This event quantifies over all reached inputs to the selection loop in
the *same* filled bank, without mentioning the statistical proof predicate. -/
def Works (S : Setup C) (target : Exact C) (tape : Pipeline.SeedPrefix) : Prop :=
  ∀ (later : Pipeline.SeedPrefix) (seeds : List Nat) (p : Pipeline.SeedPrefix),
    tape = later++seeds::p → p.length < C.J →
    ∀ ys : List (Phase C), ys.length=p.length →
    ∀ X : ArrayAt C (level C p+1), state S p (level C p+1) ys = some X →
    ∃ a ∈ seeds, let w := candidate S.schedule S.bits p.length a
                 let c := S.encode p.length w
                 choose (fill S tape) (level C p) X = some (c, mixed S.bank (level C p) X c) ∧
                   ‖target p ys w‖ < 1/2

theorem works_of_good (S : Setup C) (target : Exact C) {tape : Pipeline.SeedPrefix}
    (h : Certified.Good (data S target) tape) : Works S target tape := by
  intro later seeds p eq hp ys len X hx
  subst tape
  exact selected_in_filled_bank S target later h hp len hx

private theorem paths_mono (seeds : List Nat) (R : ℕ) {f g : Pipeline.SeedPrefix → ℕ}
    (h : ∀ t, f t ≤ g t) (j : ℕ) (p : Pipeline.SeedPrefix) :
    Pipeline.paths seeds R f j p ≤ Pipeline.paths seeds R g j p := by
  induction j generalizing p with
  | zero => exact h p
  | succ j ih => exact History.draws_mono _ _ (fun w => ih (w::p))

/-- Fraction of bad tapes for the concrete bank selection at any reached
stage on any supplied phase history. Conditions are the design, target, and
coarse-accuracy conditions of SelectedOracle; the on-path array and selection
implementations have been fixed. This does not count the physical gate list. -/
theorem selected_failure (S : Setup C) (target : Exact C)
    {H : ℕ} (I : SelectedOracle.Inputs (data S target) H) (e r : ℕ) (hj : C.J ≤ 2^e) :
    let seeds := List.range (2^S.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (¬ Works S target p) (Classical.propDecidable _)
    2^r * Pipeline.paths seeds R (fun p => History.bit (bad p)) C.J [] ≤ (seeds.length^R)^C.J := by
  classical
  dsimp only
  apply Nat.le_trans (Nat.mul_le_mul_left _ (paths_mono _ _ (g := fun p =>
    History.bit (@decide (¬ Certified.Good (data S target) p) (Classical.propDecidable _))) ?_ _ _))
  · exact good_tape_fraction S target I e r hj
  · intro tape
    by_cases h : Certified.Good (data S target) tape
    · simp [h, works_of_good S target h, History.bit]
    · have h1 : @decide (¬ Certified.Good (data S target) tape) (Classical.propDecidable _) = true :=
        @decide_eq_true _ (Classical.propDecidable _) h
      rw [h1]
      cases @decide (¬ Works S target tape) (Classical.propDecidable _) <;> decide

end LinearQuerySynthesis.RandomSubcubic.SampledCodeBank
