import LinearQuerySynthesis.FbCirc.ColSpec
import LinearQuerySynthesis.RandomSubcubic.WiredTerminal
/-! Flatten an arbitrary finite enumeration to numbered labels before computing
prefix floors. This preserves all record lengths and left endpoints, including
overfull columns on bad tapes. -/
namespace LinearQuerySynthesis.RandomSubcubic.FlattenRecord
open Exec TermS
variable {α : Type} [Enum α] [Fintype α] [DecidableEq α]
abbrev N (α : Type) [Enum α] := Enum.card α
abbrev Source (α : Type) := α ⊕ Unit
abbrev Target (α : Type) [Enum α] := Fin (N α) ⊕ Unit
def E : Source α ≃ Target α := Equiv.sumCongr Enum.equiv (Equiv.refl Unit)
def flat {β : Type} (m : α→β) (i : Fin (N α)) := m (Enum.equiv.symm i)

omit [Fintype α] [DecidableEq α] in
theorem enumE (x : Source α) : (Enum.equiv (E x) : Fin (Enum.card (Target α))) =
      (Enum.equiv x : Fin (Enum.card (Source α))) := by
  cases x <;> apply Fin.ext <;> rfl

omit [Fintype α] [DecidableEq α] in
theorem inverseE (i : Fin (Enum.card (Source α))) :
    E (Enum.equiv.symm i : Source α) = (Enum.equiv.symm i : Target α) := by
  apply Enum.equiv.injective
  rw [enumE,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

omit [Fintype α] [DecidableEq α] in
theorem order : (Enum.labels (Source α)).map E = Enum.labels (Target α) := by
  simp only [Enum.labels,List.map_map]
  exact List.map_congr_left (fun i _ => inverseE i)

private theorem transfer {A B : Type} [DecidableEq A] [DecidableEq B] (e : A ≃ B)
    (m : A→ℚ) (f : B→ℚ) (h : ∀ x,f (e x)=m x) (Q : ℕ) (xs : List A) (z : ℚ) (x : A) :
    lensAux Q f (xs.map e) z (e x) = lensAux Q m xs z x := by
  induction xs generalizing z with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons,lensAux,e.injective.eq_iff,h,ih]

def src (Q : ℕ) (m : α→ℚ) (p : α→ℕ) := ampRecs Q (Enum.labels (Source α)) m p
def tgt (Q : ℕ) (m : α→ℚ) (p : α→ℕ) := ampRecs Q (Enum.labels (Target α)) (flat m) (flat p)

theorem lengths (Q : ℕ) (m : α→ℚ) (p : α→ℕ) (x : Source α) :
    (tgt Q m p).len (E x)=(src Q m p).len x := by
  have sum : ∑ i,flat m i = ∑ i,m i := (Enum.equiv (α:=α)).symm.sum_comp m
  unfold src tgt ampRecs lensQ
  rw [←order (α:=α)]
  apply transfer
  rintro (a|v)
  · change m (Enum.equiv.symm (Enum.equiv a)) = m a
    rw [Equiv.symm_apply_apply]
  · exact congrArg (fun s : ℚ => 1-s) sum

theorem phase (Q : ℕ) (m : α→ℚ) (p : α→ℕ) (x : Source α) :
    (tgt Q m p).ph (E x)=(src Q m p).ph x := by
  rcases x with a|v
  · exact congrArg p (Equiv.symm_apply_apply _ a)
  · rfl

theorem total (Q : ℕ) (m : α→ℚ) (p : α→ℕ) :
    ∑ x, (src Q m p).len x = ∑ x, (tgt Q m p).len x := by
  simp_rw [←lengths]
  exact (E (α:=α)).sum_comp _

theorem left (Q : ℕ) (m : α→ℚ) (p : α→ℕ) (x : Source α) :
    ivLeft Enum.equiv (tgt Q m p).len (Enum.equiv (E x)) =
      ivLeft Enum.equiv (src Q m p).len (Enum.equiv x) := by
  rw [enumE]
  unfold ivLeft
  apply Finset.sum_congr rfl
  intro j _
  rw [←inverseE (α:=α)]
  exact lengths Q m p _

theorem rec {Q B : ℕ} [NeZero B] (m : α→ℚ) (p : α→ℕ) (x : Source α) :
    recOfR Q B (tgt Q m p) (E x) = recOfR Q B (src Q m p) x := by
  rw [recOfR,recOfR,left,lengths,phase]

end LinearQuerySynthesis.RandomSubcubic.FlattenRecord
