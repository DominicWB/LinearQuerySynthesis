import LinearQuerySynthesis.RandomSubcubic.OracleRecords
import LinearQuerySynthesis.RandomSubcubic.PublicSelection

/-! The first-passing oracle bank on a sampled tape. The coarse arrays in the
probability argument are defined by the oracle's own sparse mixing and rounding,
on recursively calculated earlier Horner outputs. Hence identifying the
statistical test with the implemented comparator is a conclusion, not a
hypothesis about two unrelated test procedures. -/
namespace LinearQuerySynthesis.RandomSubcubic.SampledRecords
open History Pipeline OracleRecords PublicSelection
open scoped Matrix Matrix.Norms.L2Operator

abbrev Phase (C : Config) := Grid (2^C.K) C.L

/-- Public random-word schedule and its code for the undo-lookup payload. -/
structure Setup (C : Config) where
  bank : Bank C
  schedule : Schedule Nat
  bits : Nat
  encode : Nat → List Nat → Code C
  root : ArrayAt C C.J

variable {C : Config}

/-- At prefix p, the next step has parent dimension dim C (level+1). -/
def level (C : Config) (p : SeedPrefix) : Nat := C.J-(p.length+1)

def codeAt (S : Setup C) (p : SeedPrefix) (seed : Nat) :=
  S.encode p.length (candidate S.schedule S.bits p.length seed)

/-- Replay only the requested phases; missing codes, exceeded caps and
malformed lengths fail. The loop uses neither a list of histories nor a
list of all possible walk words. -/
def state (S : Setup C) : SeedPrefix → (i : Nat) → List (Phase C) → Option (ArrayAt C i)
  | [], i, [] => if h : C.J = i then some (h ▸ S.root) else none
  | seeds::p, i, z::zs => do
    let X ← state S p (i+1) zs
    if fits X then
      let (_, A) ← chooseList S.bank i X (seeds.map (codeAt S p))
      return child S.bank i A z
    else none
  | _, _, _ => none

/-- On a reachable, cap-passing input this is the exact next numerical
matrix produced by the selected oracle, including the final Horner rounding. -/
theorem state_step (S : Setup C) {p : SeedPrefix} {i : Nat} {seeds : List Nat}
    {ys : List (Phase C)} (z : Phase C) {X A : ArrayAt C (i+1)} {w : Code C}
    (hx : state S p (i+1) ys = some X) (hf : fits X = true)
    (hp : chooseList S.bank i X (seeds.map (codeAt S p)) = some (w,A)) :
    state S (seeds::p) i (z::ys) = some (child S.bank i A z) := by
  simp [state, hx, hf, hp]

noncomputable def phases (C : Config) : List (Phase C) :=
  List.ofFn (Fintype.equivFin (Phase C)).symm

theorem mem_phases (C : Config) (z : Phase C) : z ∈ phases C := by
  apply List.mem_ofFn.mpr
  exact ⟨(Fintype.equivFin _ z), Equiv.symm_apply_apply _ _⟩

theorem mem_hist (C : Config) (ys : List (Phase C)) :
    ys ∈ Walk.wordSeeds (phases C) ys.length := by
  induction ys with
  | nil => simp [Walk.wordSeeds]
  | cons z zs ih =>
    exact List.mem_flatMap.mpr ⟨z, mem_phases C z, List.mem_map.mpr ⟨zs, ih, rfl⟩⟩

abbrev Exact (C : Config) := (p : SeedPrefix) → List (Phase C) → List Nat →
  Matrix (Fin (C.drop (level C p+1))) (Fin (C.drop (level C p+1))) ℂ

/-- Normalising the coarse comparator does not require the exact comparison
target to be computable. The latter is only a field in the proof predicate. -/
noncomputable def data (S : Setup C) (target : Exact C) :
    Certified.Data (List Nat) (List (Phase C)) where
  bits := S.bits
  hist p := if p.length < C.J then Walk.wordSeeds (phases C) p.length else []
  ws p := Walk.wordSeeds (S.schedule.letters p.length) (S.schedule.steps p.length)
  dflt := []
  s p := C.drop (level C p + 1)
  k p := Nat.clog 2 (C.drop (level C p + 1)+1)
  exactBlock := target
  coarseBlock p ys w :=
    match state S p (level C p+1) ys with
    | none => Exec.QArr.ofMat 0
    | some X => coarse S.bank (level C p)
        (mixed S.bank (level C p) X (S.encode p.length w))

/-- A bound valid for all prefixes (not just the chosen J-depth run).
Inactive levels have empty history lists solely in this proof predicate. -/
theorem history_bits (S : Setup C) (target : Exact C) (p : SeedPrefix) :
    ((data S target).hist p).length ≤ 2^((C.K*(C.L+1))*C.J) := by
  have hcard : (phases C).length = 2^(C.K*(C.L+1)) := by
    simp only [phases, List.length_ofFn, Phase, Grid, Fintype.card_prod, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, Nat.mul_succ, Nat.pow_add, Nat.pow_mul]
    exact Nat.mul_comm .. 
  change (if p.length < C.J then Walk.wordSeeds (phases C) p.length else []).length ≤ _
  split
  next h =>
    rw [Walk.wordSeeds_size, hcard]
    calc
      _ ≤ (2^(C.K*(C.L+1)))^C.J := Nat.pow_le_pow_right (Nat.two_pow_pos _) h.le
      _ = _ := (Nat.pow_mul ..).symm
  next => exact Nat.zero_le _

theorem actual_word (S : Setup C) (target : Exact C) (p : SeedPrefix) (a : Nat) :
    Certified.actual (data S target) p a = candidate S.schedule S.bits p.length a :=
  actual_candidate (data S target) S.schedule (fun _ => rfl) _ _

/-- For the actual selected candidate the computed word code and the returned
*full* array agree with the numerical selector. The exact norm claim is for that
very word, not for a separately selected ideal one. Inputs are actual reachable
states, not arbitrary test matrices. -/
theorem choose_contracts (S : Setup C) (target : Exact C) {p : SeedPrefix}
    {seeds : List Nat} (good : Certified.Good (data S target) (seeds::p))
    (active : p.length < C.J) {ys : List (Phase C)} (len : ys.length=p.length)
    {X : ArrayAt C (level C p+1)} (hx : state S p (level C p+1) ys = some X) :
    ∃ a ∈ seeds, let w := candidate S.schedule S.bits p.length a
                 let c := S.encode p.length w
                 chooseList S.bank (level C p) X (seeds.map (codeAt S p)) =
                   some (c, mixed S.bank (level C p) X c) ∧ ‖target p ys w‖ < 1/2 := by
  have hy : ys ∈ (data S target).hist p := by
    change ys ∈ (if p.length < C.J then Walk.wordSeeds (phases C) p.length else [])
    rw [ite_eq_left active, ← len]
    exact mem_hist _ _
  obtain ⟨a,ha,hpick,hcontr⟩ := good.2 ys hy
  refine ⟨a,ha, ?_, ?_⟩
  · rw [chooseList_eq, firstPass_map]
    have rej : (fun i => ! (passed S.bank (level C p)
      (mixed S.bank (level C p) X (codeAt S p i)))) =
      Certified.rejectSeed (data S target) p ys := by
      funext i
      simp only [Certified.rejectSeed, Certified.rejectWord, actual_word]
      simp [codeAt, passed, power, data, hx]
    rw [rej, hpick]
    rfl
  · change ‖target p ys (Certified.actual (data S target) p a)‖ < 1/2 at hcontr
    rwa [actual_word] at hcontr

/-- Good-prefix statement specialised to the record evaluator. A successful
step produces a contracting word, except on tapes of the already-proved
bounded failure fraction. -/
theorem good_tape_fraction (S : Setup C) (target : Exact C)
    {H : Nat} (I : SelectedOracle.Inputs (data S target) H)
    (e r : Nat) (hj : C.J ≤ 2^e) :
    let D := data S target
    let seeds := List.range (2^S.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (¬ Certified.Good D p) (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) C.J [] ≤ (seeds.length^R)^C.J :=
  Certified.all_selected_contract _ (SelectedOracle.certifiedHyp _ I) e r C.J hj

end LinearQuerySynthesis.RandomSubcubic.SampledRecords
