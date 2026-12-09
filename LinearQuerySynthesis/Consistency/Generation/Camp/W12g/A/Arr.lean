import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.A.Frame
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
--

set_option autoImplicit false

/-!
# Lists and lists of lists held in arrays

* `ArrHoldsF s A b f l`: cells `b, …, b + |l| - 1` of array `A` hold `f` of the entries of `l`;
  `ArrHolds` (natural numbers) and `ArrHoldsZ` (integers) are its two instances.
* `ArrRows s A b W ls`: the rows of `ls`, each of length `W`, one after the other from cell `b` (row `i` at
  `b + i W`): the table of wires of a word program.
* `ArrLists s A O L b ls`: lists of any lengths; row `i` starts at the cell held in `O[b + i]`, its length is
  `L[b + i]`.
* Rules: `cons`, `append`, `drop`, `take`, `push` (writing the next cell), `set`, updates elsewhere
  (`setReg`, `setArr_ne`, `setArr_out`), the frame of a program (`frame`), the input (`init_ofLists`).
-/

namespace LinearQuerySynthesis

namespace IBC

open Exec Gen

/-! ### Lists -/

/-- **A list held in an array**: cell `b + j` of array `A` holds `f l[j]`. -/
def ArrHoldsF {β : Type} (s : St) (A b : ℕ) (f : β → ℤ) (l : List β) : Prop :=
  ∀ j (h : j < l.length), s.arr A (b + j) = f l[j]

/-- A list of natural numbers held in an array. -/
abbrev ArrHolds (s : St) (A b : ℕ) (l : List ℕ) : Prop := ArrHoldsF s A b (fun x : ℕ => (x : ℤ)) l

/-- A list of integers held in an array. -/
abbrev ArrHoldsZ (s : St) (A b : ℕ) (l : List ℤ) : Prop := ArrHoldsF s A b id l

section Lists

variable {β : Type} {s t : St} {A b : ℕ} {f : β → ℤ}

theorem ArrHoldsF.nil : ArrHoldsF s A b f [] := fun j h => absurd h (by simp)

theorem ArrHoldsF.cons_iff {x : β} {l : List β} :
    ArrHoldsF s A b f (x :: l) ↔ s.arr A b = f x ∧ ArrHoldsF s A (b + 1) f l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun j hj => ?_⟩
    have := h (j + 1) (by simp; omega)
    rw [show b + (j + 1) = b + 1 + j by omega] at this
    simpa using this
  · rintro ⟨h0, h1⟩ j hj
    cases j with
    | zero => simpa using h0
    | succ j =>
      have := h1 j (by simpa using hj)
      rw [show b + 1 + j = b + (j + 1) by omega] at this
      simpa using this

theorem ArrHoldsF.append_iff {l₁ l₂ : List β} :
    ArrHoldsF s A b f (l₁ ++ l₂) ↔ ArrHoldsF s A b f l₁ ∧ ArrHoldsF s A (b + l₁.length) f l₂ := by
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h j (by simp; omega)
      rwa [List.getElem_append_left hj] at this
    · have := h (l₁.length + j) (by simp; omega)
      rw [List.getElem_append_right (by omega)] at this
      rw [show b + l₁.length + j = b + (l₁.length + j) by omega, this]
      simp
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj1 : j < l₁.length
    · rw [List.getElem_append_left hj1]; exact h1 j hj1
    · have := h2 (j - l₁.length) (by simp at hj; omega)
      rw [show b + l₁.length + (j - l₁.length) = b + j by omega] at this
      rw [List.getElem_append_right (by omega), this]

theorem ArrHoldsF.get {l : List β} (h : ArrHoldsF s A b f l) {j : ℕ} (hj : j < l.length) :
    s.arr A (b + j) = f l[j] := h j hj

theorem ArrHoldsF.drop {l : List β} (h : ArrHoldsF s A b f l) (m : ℕ) : ArrHoldsF s A (b + m) f (l.drop m) := by
  intro j hj
  simp only [List.length_drop] at hj
  rw [List.getElem_drop, show b + m + j = b + (m + j) by omega]
  exact h _ (by omega)

theorem ArrHoldsF.take {l : List β} (h : ArrHoldsF s A b f l) (m : ℕ) : ArrHoldsF s A b f (l.take m) := by
  intro j hj
  simp only [List.length_take] at hj
  rw [List.getElem_take]
  exact h _ (by omega)

theorem ArrHoldsF.of_arr_eq {l : List β} (hA : s.arr A = t.arr A) :
    ArrHoldsF s A b f l ↔ ArrHoldsF t A b f l := by
  unfold ArrHoldsF; rw [hA]

@[simp] theorem ArrHoldsF.setReg {l : List β} (r : ℕ) (x : ℤ) :
    ArrHoldsF (s.setReg r x) A b f l ↔ ArrHoldsF s A b f l := Iff.rfl

theorem ArrHoldsF.setArr_ne {l : List β} {A' i : ℕ} (x : ℤ) (hA : A' ≠ A) :
    ArrHoldsF (s.setArr A' i x) A b f l ↔ ArrHoldsF s A b f l :=
  ArrHoldsF.of_arr_eq (by simp [St.setArr, Function.update_of_ne hA.symm])

theorem ArrHoldsF.setArr_out {l : List β} {i : ℕ} (x : ℤ) (hi : i < b ∨ b + l.length ≤ i) :
    ArrHoldsF (s.setArr A i x) A b f l ↔ ArrHoldsF s A b f l := by
  unfold ArrHoldsF
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  have : b + j ≠ i := by omega
  simp [St.setArr, Function.update_of_ne this]

/-- **Writing the next cell extends the list.** -/
theorem ArrHoldsF.push {l : List β} (h : ArrHoldsF s A b f l) (x : β) :
    ArrHoldsF (s.setArr A (b + l.length) (f x)) A b f (l ++ [x]) := by
  rw [ArrHoldsF.append_iff]
  refine ⟨(ArrHoldsF.setArr_out _ (Or.inr le_rfl)).2 h, ?_⟩
  intro j hj
  simp only [List.length_singleton] at hj
  have : j = 0 := by omega
  subst this
  simp [St.setArr]

/-- **Writing a cell inside the list sets the entry.** -/
theorem ArrHoldsF.set {l : List β} (h : ArrHoldsF s A b f l) {j : ℕ} (x : β) :
    ArrHoldsF (s.setArr A (b + j) (f x)) A b f (l.set j x) := by
  intro i hi
  simp only [List.length_set] at hi
  rw [List.getElem_set]
  by_cases e : j = i
  · subst e; simp [St.setArr]
  · have : b + i ≠ b + j := by omega
    simp [St.setArr, Function.update_of_ne this, e, h i hi]

/-- **Frame**: a program that does not write the array keeps the list. -/
theorem ArrHoldsF.frame {l : List β} (P : Prog) (hA : A ∉ P.warrs) :
    ArrHoldsF (P.run s).val A b f l ↔ ArrHoldsF s A b f l :=
  ArrHoldsF.of_arr_eq (Prog.arr_frame P s A hA)

/-- The input arrays hold their lists. -/
theorem ArrHoldsZ.init_ofLists (regs : List ℤ) (arrs : List (List ℤ)) (A : ℕ) :
    ArrHoldsZ (St.init (Input.ofLists regs arrs)) A 0 (arrs.getD A []) := by
  intro j hj
  show (arrs.getD A []).getD (0 + j) 0 = id ((arrs.getD A [])[j])
  rw [Nat.zero_add, List.getD_eq_getElem _ _ hj]
  rfl

@[simp] theorem init_ofLists_reg (regs : List ℤ) (arrs : List (List ℤ)) (j : ℕ) :
    (St.init (Input.ofLists regs arrs)).reg j = regs.getD j 0 := rfl

@[simp] theorem init_ofLists_out (regs : List ℤ) (arrs : List (List ℤ)) :
    (St.init (Input.ofLists regs arrs)).out = [] := rfl

end Lists

/-! ### Lists of lists -/

/-- **Rows of width `W`**: row `i` of `ls` from cell `b + i W` of array `A`. -/
def ArrRows (s : St) (A b W : ℕ) (ls : List (List ℕ)) : Prop :=
  ∀ i (h : i < ls.length), ls[i].length = W ∧ ArrHolds s A (b + i * W) ls[i]

/-- **Lists of any lengths**: row `i` of `ls` starts at the cell held in `O[b + i]`, its length is `L[b + i]`. -/
def ArrLists (s : St) (A O L b : ℕ) (ls : List (List ℕ)) : Prop :=
  ∀ i (h : i < ls.length), s.arr L (b + i) = (ls[i].length : ℤ) ∧
    ∃ o : ℕ, s.arr O (b + i) = (o : ℤ) ∧ ArrHolds s A o ls[i]

section Rows

variable {s t : St} {A b W : ℕ}

theorem ArrRows.nil : ArrRows s A b W [] := fun i h => absurd h (by simp)

theorem ArrRows.cell {ls : List (List ℕ)} (h : ArrRows s A b W ls) {i j : ℕ} (hi : i < ls.length)
    (hj : j < W) : s.arr A (b + i * W + j) = (ls[i][j]'(by rw [(h i hi).1]; exact hj) : ℤ) :=
  (h i hi).2 j _

/-- **Appending a row.** -/
theorem ArrRows.push {ls : List (List ℕ)} {l : List ℕ} (h : ArrRows s A b W ls) (hl : l.length = W)
    (hl' : ArrHolds s A (b + ls.length * W) l) : ArrRows s A b W (ls ++ [l]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases e : i < ls.length
  · rw [List.getElem_append_left e]; exact h i e
  · have : i = ls.length := by omega
    subst this
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact ⟨hl, hl'⟩

theorem ArrRows.of_arr_eq {ls : List (List ℕ)} (hA : s.arr A = t.arr A) :
    ArrRows s A b W ls ↔ ArrRows t A b W ls := by
  unfold ArrRows ArrHolds ArrHoldsF; rw [hA]

theorem ArrRows.setArr_out {ls : List (List ℕ)} {i : ℕ} (x : ℤ) (hi : i < b ∨ b + ls.length * W ≤ i) :
    ArrRows (s.setArr A i x) A b W ls ↔ ArrRows s A b W ls := by
  unfold ArrRows
  refine forall_congr' fun k => forall_congr' fun hk => and_congr_right fun hl => ?_
  refine ArrHoldsF.setArr_out x ?_
  rcases hi with hi | hi
  · left; omega
  · right
    have : (k + 1) * W ≤ ls.length * W := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem ArrRows.frame {ls : List (List ℕ)} (P : Prog) (hA : A ∉ P.warrs) :
    ArrRows (P.run s).val A b W ls ↔ ArrRows s A b W ls :=
  ArrRows.of_arr_eq (Prog.arr_frame P s A hA)

theorem ArrLists.of_arr_eq {ls : List (List ℕ)} {O L : ℕ} (hA : s.arr A = t.arr A) (hO : s.arr O = t.arr O)
    (hL : s.arr L = t.arr L) : ArrLists s A O L b ls ↔ ArrLists t A O L b ls := by
  unfold ArrLists ArrHolds ArrHoldsF; rw [hA, hO, hL]

theorem ArrLists.frame {ls : List (List ℕ)} {O L : ℕ} (P : Prog) (hA : A ∉ P.warrs) (hO : O ∉ P.warrs)
    (hL : L ∉ P.warrs) : ArrLists (P.run s).val A O L b ls ↔ ArrLists s A O L b ls :=
  ArrLists.of_arr_eq (Prog.arr_frame P s A hA) (Prog.arr_frame P s O hO) (Prog.arr_frame P s L hL)

end Rows

end IBC

end LinearQuerySynthesis

