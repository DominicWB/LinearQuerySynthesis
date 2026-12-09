import LinearQuerySynthesis.RandomSubcubic.Certified

/-! Reading one addressed history on a fixed tape. Prefixes, requested labels,
and the returned word transcript are listed most-recent first. The extraction
does not enumerate the set of coherent histories. It rejects malformed lengths
or missing candidates. Coverage is a property of the one tape for *all* legal
queries. No generation cost bound for the record emitter is assumed in this semantic module. -/
namespace LinearQuerySynthesis.RandomSubcubic.Addressed
open History Pipeline Certified
open scoped Matrix Matrix.Norms.L2Operator
universe u v
variable {W : Type u} {Y : Type v} (D : Certified.Data W Y)

/-- The semantic list of histories appears only in 'Legal', not in 'read'. -/
def Legal : SeedPrefix → List Y → Prop
  | [], [] => True
  | _::p, y::ys => y ∈ D.hist p ∧ Legal p ys
  | _, _ => False

def read : SeedPrefix → List Y → Option (List W)
  | [], [] => some []
  | w::p, y::ys => match read p ys, firstPass (rejectSeed D p y) w with
    | some prev, some i => some (actual D p i :: prev)
    | _, _ => none
  | _, _ => none

/-- At each public level this is the exact block of the returned word, not a
separate comparator picked by exact arithmetic. Tracks missing outputs too. -/
def Contracts : SeedPrefix → List Y → List W → Prop
  | [], [], [] => True
  | _::p, y::ys, x::xs => ‖D.exactBlock p y x‖ < 1/2 ∧ Contracts p ys xs
  | _, _, _ => False

theorem reads_good (p : SeedPrefix) (hp : Good D p) (ys : List Y) (hl : Legal D p ys) :
    ∃ out, read D p ys = some out ∧ out.length = ys.length ∧ Contracts D p ys out := by
  induction p generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨[],rfl,rfl,True.intro⟩
    | cons => contradiction
  | cons w p ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨hy,hs⟩ := hl
      obtain ⟨out,ho,hlen,good⟩ := ih hp.1 ys hs
      obtain ⟨i,_,hi,hq⟩ := hp.2 y hy
      exact ⟨actual D p i :: out,by simp [read, ho, hi],by simp [hlen],hq,good⟩

/-- All addresses simultaneously. The random choice is made once, and the
query itself is deterministic. -/
theorem oracle_transcripts {H : Nat} (hyp : Hyp D H) (e r J : Nat) (hj : J ≤ 2^e) :
    let seeds := List.range (2^D.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (∃ ys, Legal D p ys ∧
      ¬ ∃ xs, read D p ys = some xs ∧ Contracts D p ys xs) (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) J [] ≤ (seeds.length^R)^J := by
  classical
  dsimp only
  have mono (j : Nat) (p : SeedPrefix) :
      paths (List.range (2^D.bits)) (H+e+r+2)
        (fun p => bit (decide (∃ ys, Legal D p ys ∧
           ¬ ∃ xs, read D p ys = some xs ∧ Contracts D p ys xs))) j p ≤
      paths (List.range (2^D.bits)) (H+e+r+2) (fun p => bit (@decide (¬Good D p) (Classical.propDecidable _))) j p := by
    induction j generalizing p with
    | zero =>
      by_cases h : Good D p
      · have hn : ¬ ∃ ys, Legal D p ys ∧
              ¬ ∃ xs, read D p ys = some xs ∧ Contracts D p ys xs := by
          rintro ⟨ys, hl, fail⟩
          obtain ⟨xs, hr, _, hc⟩ := reads_good D p h ys hl
          exact fail ⟨xs,hr,hc⟩
        simp only [paths, decide_eq_false hn, h, not_true_eq_false, decide_false, bit, Bool.false_eq_true, ite_false, le_refl]
      · simp only [paths, h, not_false_eq_true, decide_true, bit, ite_true]
        split <;> decide
    | succ j ih => exact draws_mono _ _ (fun w => ih (w::p))
  exact (Nat.mul_le_mul_left _ (mono J [])).trans (all_selected_contract D hyp e r J hj)

end LinearQuerySynthesis.RandomSubcubic.Addressed
