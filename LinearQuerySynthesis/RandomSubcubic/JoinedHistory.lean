import LinearQuerySynthesis.RandomSubcubic.FiniteHorizon
import LinearQuerySynthesis.RandomSubcubic.PrecisionSchedule

/-! A single tape gives terminal accuracy for every physical phase history.
The reference state in the probability proof and the forward traversal in
the numerical invariant are synchronised, rather than assuming a separate
successful-hit condition at each depth. -/
namespace LinearQuerySynthesis.RandomSubcubic.JoinedHistory
open OracleRecords RecordHistory SampledRecords SampledCodeBank
open scoped Matrix Matrix.Norms.L2Operator
variable {C : Config}

/-- On a complete tape (`tape.length = C.J`), `AllPaths` fails iff some phase history `ps` of
depth `C.J` either fails forward traversal (`follow (fill S tape) C.J S.root ps = none`) or
admits no reachable unitary comparator `V ∈ unitaryGroup _ ℂ` with
`Reach (fill S tape) F S.root U 0 A V` satisfying `‖Exec.cm A.get - V‖ ≤ B 0`. -/
def AllPaths (S : Setup C) (F : Rot C) (U : Mat C C.J) (B : ℕ → ℝ)
    (tape : Pipeline.SeedPrefix) : Prop :=
  tape.length = C.J → ∀ ps : PhasePath C C.J, ∃ A V,
    follow (fill S tape) C.J S.root ps = some A ∧ Reach (fill S tape) F S.root U 0 A V ∧
    V ∈ Matrix.unitaryGroup _ ℂ ∧ ‖Exec.cm A.get-V‖ ≤ B 0

theorem all_paths (S : Setup C) (target : Exact C) (F : Rot C) (U : Mat C C.J)
    (B : ℕ → ℝ) (tape : Pipeline.SeedPrefix)
    (acc : Accuracy (fill S tape) F S.root U B) (works : Works S target tape) :
    AllPaths S F U B tape := by
  intro size path
  let b := fill S tape
  have go (i : ℕ) : ∀ (todo p : Pipeline.SeedPrefix) (ys : List (Phase C)),
      todo.length = i → tape = todo.reverse ++ p → ys.length = p.length →
      ∀ (X : ArrayAt C i) (V : Mat C i), state S p i ys = some X →
      Reach b F S.root U i X V → ∀ ps : PhasePath C i, ∃ A V',
      follow b i X ps = some A ∧ Reach b F S.root U 0 A V' ∧
      V' ∈ Matrix.unitaryGroup _ ℂ ∧ ‖Exec.cm A.get-V'‖ ≤ B 0 := by
    induction i with
    | zero =>
      intro todo p ys _ _ _ X V _ reach _
      obtain ⟨hu,he,hf⟩ := invariant acc reach
      exact ⟨X,V,by simp [follow,hf],reach,hu,he⟩
    | succ i ih =>
      intro todo p ys len eq nys X V stateX reach ps
      cases todo with
      | nil => simp at len
      | cons seeds tail =>
        have len' : tail.length=i := by simpa using len
        have eq' : tape=tail.reverse++seeds::p := by simpa using eq
        have sizes := congrArg List.length eq'
        simp only [List.length_append,List.length_reverse,List.length_cons] at sizes
        have lim : p.length < C.J := by omega
        have idx : level C p = i := by unfold level; omega
        obtain ⟨w,A,picked,raw⟩ : ∃ (w : Code C) (A : ArrayAt C (i+1)),
            choose b i X = some (w,A) ∧
            chooseList S.bank i X (seeds.map (codeAt S p)) = some (w,A) := by
          cases idx
          obtain ⟨a,_,hp,_⟩ := works _ _ _ eq' lim _ nys _ stateX
          refine ⟨_,_,hp,?_⟩
          have hb := bank_choose_eq S tail.reverse seeds p lim X
          rw [← eq'] at hb
          exact hb.symm.trans hp
        have hf := (invariant acc reach).2.2
        have nxt := state_step S ps.1 stateX hf raw
        have r := reach.descend picked ps.1
        obtain ⟨A',V',h0,h1,h2,h3⟩ := ih tail (seeds::p) (ps.1::ys) len' eq'
          (by simpa using nys) _ _ nxt r ps.2
        have ce : child S.bank i A ps.1 = child b i A ps.1 := rfl
        rw [ce] at h0
        exact ⟨A',V',by simpa [follow,hf,picked] using h0,h1,h2,h3⟩
  exact go C.J tape.reverse [] [] (by simpa using size) (by simp) rfl S.root U
    (by simp [state]) .root path

/-- The conditional local-design estimate now bounds failure of the *full
phase-by-phase numerical traversal*, not merely failure of one comparator.
The local-design inputs and the numerical schedule are explicit premises. -/
theorem terminal_failure (S : Setup C) (target : Exact C) (F : Rot C)
    (U : Mat C C.J) (B : ℕ → ℝ)
    (acc : ∀ tape, Accuracy (fill S tape) F S.root U B)
    (H e r : ℕ) (hj : C.J ≤ 2^e)
    (step : ∀ p, Certified.Good (data S target) p → p.length < C.J →
        FiniteHorizon.Step (data S target) H p) :
    let seeds := List.range (2^S.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (¬AllPaths S F U B p) (Classical.propDecidable _)
    2^r * Pipeline.paths seeds R (fun p => History.bit (bad p)) C.J [] ≤ (seeds.length^R)^C.J := by
  classical
  dsimp only
  let bad (p : Pipeline.SeedPrefix) := History.bit (@decide (¬AllPaths S F U B p) (Classical.propDecidable _))
  let bad' (p : Pipeline.SeedPrefix) := History.bit (@decide (¬Works S target p) (Classical.propDecidable _))
  have hm (p : Pipeline.SeedPrefix) : bad p ≤ bad' p := by
    by_cases h : Works S target p
    · simp [bad,bad',h,all_paths S target F U B p (acc p) h]
    · simp [bad',h,History.bit]
      unfold bad History.bit
      split <;> decide
  have lift (seeds : List ℕ) (R j : ℕ) (p : Pipeline.SeedPrefix) :
      Pipeline.paths seeds R bad j p ≤ Pipeline.paths seeds R bad' j p := by
    induction j generalizing p with
    | zero => exact hm p
    | succ j ih => exact History.draws_mono _ _ (fun w => ih (w::p))
  let seeds := List.range (2^S.bits)
  let R := H+e+r+2
  have h := FiniteHorizon.selected_failure S target H e r hj step
  change 2^r * Pipeline.paths seeds R bad' C.J [] ≤ (seeds.length^R)^C.J at h
  exact (Nat.mul_le_mul_left (2^r) (lift seeds R C.J [])).trans h

end LinearQuerySynthesis.RandomSubcubic.JoinedHistory
