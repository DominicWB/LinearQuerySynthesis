import LinearQuerySynthesis.Exec.GlueCost
import LinearQuerySynthesis.Consistency.GenA2Core
set_option autoImplicit false

/-!
* `labels_sum`, `labels_fin`, `labels_unit`, `labels_prod`: the enumeration order of `⊕`, `Fin`, `Unit`, `×`.
* `tab_num`: `(labels A).map (c + num ·)` is the run `[c, c + |A|)`; `tab_fin`: the same over `Fin m`.
* `runsN`: a list of runs `(start, length)`, flattened.
-/

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace TW11

open Elem Elem.GenQ

universe u v

section Lab

variable {A : Type u} {B : Type v} [Enum A] [Enum B]

theorem labels_length (A : Type u) [Enum A] : (Enum.labels A).length = Enum.card A := by
  simp [Enum.labels]

theorem labels_getElem (k : ℕ) (hk : k < (Enum.labels A).length) :
    (Enum.labels A)[k] = Enum.equiv.symm ⟨k, by simpa [labels_length] using hk⟩ := by
  simp [Enum.labels]

theorem num_symm (k : ℕ) (hk : k < Enum.card A) : num (Enum.equiv.symm ⟨k, hk⟩ : A) = k := by
  simp [num]

/-- **The enumeration of a sum**: the left summand first. -/
theorem labels_sum :
    Enum.labels (A ⊕ B) = (Enum.labels A).map Sum.inl ++ (Enum.labels B).map Sum.inr := by
  apply List.ext_getElem
  · simp [labels_length, Enum.card_sum]
  · intro k h1 h2
    rw [labels_getElem]
    by_cases hk : k < Enum.card A
    · rw [List.getElem_append_left (by simpa [labels_length] using hk)]
      simp only [List.getElem_map, labels_getElem]
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      show k = num (Sum.inl (Enum.equiv.symm ⟨k, _⟩ : A) : A ⊕ B)
      rw [num_inl, num_symm]
    · rw [List.getElem_append_right (by simpa [labels_length] using hk)]
      simp only [List.getElem_map, labels_getElem, List.length_map, labels_length]
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      show k = num (Sum.inr (Enum.equiv.symm ⟨k - Enum.card A, _⟩ : B) : A ⊕ B)
      rw [num_inr, num_symm]
      omega

theorem labels_fin (m : ℕ) : Enum.labels (Fin m) = List.finRange m := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Exec.labels_fin, *]


/-- **A run**: a shifted numbering of a whole type is a run of consecutive numbers. -/
theorem tab_num (c : ℕ) : (Enum.labels A).map (fun a => c + num a) = List.range' c (Enum.card A) := by
  apply List.ext_getElem
  · simp [labels_length]
  · intro k h1 h2
    simp only [List.getElem_map, labels_getElem, num_symm, List.getElem_range']
    omega

/-- **A run over `Fin m`.** -/
theorem tab_fin (m c : ℕ) : (List.finRange m).map (fun j : Fin m => c + (j : ℕ)) = List.range' c m := by
  apply List.ext_getElem
  · simp
  · intro k h1 h2
    simp [List.getElem_range']

/-- A table whose entries are `c + j` pointwise is a run. -/
theorem tab_fin_of {m : ℕ} (f : Fin m → ℕ) (c : ℕ) (hf : ∀ j : Fin m, f j = c + (j : ℕ)) :
    (List.finRange m).map f = List.range' c m := by
  rw [← tab_fin m c]
  exact List.map_congr_left (fun j _ => hf j)

/-- A table on a whole type whose entries are `c + num a` pointwise is a run. -/
theorem tab_num_of (f : A → ℕ) (c : ℕ) (hf : ∀ a : A, f a = c + num a) :
    (Enum.labels A).map f = List.range' c (Enum.card A) := by
  rw [← tab_num c]
  exact List.map_congr_left (fun a _ => hf a)

/-- `List.ofFn` as a table over `Fin m`. -/
theorem ofFn_run {m : ℕ} (f : Fin m → ℕ) (c : ℕ) (hf : ∀ j : Fin m, f j = c + (j : ℕ)) :
    List.ofFn f = List.range' c m := by
  rw [List.ofFn_eq_map]
  exact tab_fin_of f c hf

end Lab

/-! ### Runs -/

/-- **Runs** `(start, length)`, flattened. -/
def runsN (rs : List (ℕ × ℕ)) : List ℕ := rs.flatMap fun r => List.range' r.1 r.2

theorem runsN_nil : runsN [] = [] := rfl

theorem runsN_cons (a l : ℕ) (rs : List (ℕ × ℕ)) :
    runsN ((a, l) :: rs) = List.range' a l ++ runsN rs := rfl


theorem length_runsN (rs : List (ℕ × ℕ)) : (runsN rs).length = (rs.map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨a, l⟩ := r
    rw [runsN_cons, List.length_append, List.length_range', ih]
    simp


end TW11

end GenA2

end RS

end Refined

end LinearQuerySynthesis
