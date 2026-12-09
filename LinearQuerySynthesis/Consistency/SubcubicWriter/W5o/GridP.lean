import LinearQuerySynthesis.Consistency.SubcubicWriter.W5o.BitsP

set_option autoImplicit false

/-!
The grid runs `σ` stages of `N` steps as one loop over `t < σ N`; step `t` (stage `t / N`, digit
`t % N`) writes the pair (output, next state). Its input digit is the output written `N` steps before
(the initial digits `A` written first as pairs `(a, 0)`), its state the last state written (or `s₀` at
the first digit of a stage). `cellG` is the pair of step `t`, `lst` the list of all pairs written.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace KernelTwin

/-- Pairs, flattened. -/
def pf (l : List (ℤ × ℤ)) : List ℤ := l.flatMap fun x => [x.1, x.2]

theorem pf_length (l : List (ℤ × ℤ)) : (pf l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [pf] at ih ⊢; rw [ih]; ring

theorem pf_append (l₁ l₂ : List (ℤ × ℤ)) : pf (l₁ ++ l₂) = pf l₁ ++ pf l₂ := by
  simp [pf]

theorem pf_getD (l : List (ℤ × ℤ)) : ∀ i, i < l.length →
    (pf l).getD (2 * i) 0 = (l.getD i (0, 0)).1 ∧ (pf l).getD (2 * i + 1) 0 = (l.getD i (0, 0)).2 := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons x l ih =>
    intro i hi
    cases i with
    | zero => simp [pf]
    | succ i =>
      have := ih i (by simp at hi; omega)
      refine ⟨?_, ?_⟩
      · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring]
        have h := this.1
        simp only [pf] at h ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
        exact h
      · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by ring]
        have h := this.2
        simp only [pf] at h ⊢
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getD_cons_succ]
        exact h

theorem stage_getD (f : ℤ → ℤ → ℤ × ℤ) : ∀ (s : ℤ) (A : List ℤ) (p : ℕ), p < A.length →
    (stage f s A).getD p (0, 0) =
      f (if p = 0 then s else ((stage f s A).getD (p - 1) (0, 0)).2) (A.getD p 0)
  | _, [], p, hp => by simp at hp
  | s, a :: A, 0, _ => by simp [stage]
  | s, a :: A, p + 1, hp => by
    simp only [stage, List.getD_cons_succ, List.getD_cons_succ]
    rw [stage_getD f _ A p (by simp at hp; omega)]
    cases p with
    | zero => simp
    | succ p => simp

section Grid

variable (f : ℤ → ℤ → ℤ × ℤ) (s₀ : ℤ) (A : List ℤ)

/-- Stage `i`'s digits. -/
def Rg (i : ℕ) : List ℤ := iterStage f s₀ i A

/-- The pair of step `t`. -/
def cellG (t : ℕ) : ℤ × ℤ := (stage f s₀ (Rg f s₀ A (t / A.length))).getD (t % A.length) (0, 0)

/-- All pairs written after `t` steps: the initial digits, then the steps. -/
def lst (t : ℕ) : List (ℤ × ℤ) := A.map (fun a => (a, 0)) ++ (List.range t).map (cellG f s₀ A)

theorem length_Rg (i : ℕ) : (Rg f s₀ A i).length = A.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [Rg, iterStage, length_stage] at ih ⊢; exact ih

theorem length_lst (t : ℕ) : (lst f s₀ A t).length = A.length + t := by simp [lst]

theorem Rg_succ (i : ℕ) : Rg f s₀ A (i + 1) = (stage f s₀ (Rg f s₀ A i)).map Prod.fst := rfl

/-- The output of a pair of the list. -/
theorem lst_fst (t u : ℕ) (hA : 0 < A.length) (hu : u < A.length + t) :
    ((lst f s₀ A t).getD u (0, 0)).1 = (Rg f s₀ A (u / A.length)).getD (u % A.length) 0 := by
  unfold lst
  by_cases h : u < A.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
    rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    simp [Rg, iterStage, List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some, cellG]
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < A.length ∧ u = (q + 1) * A.length + r :=
      ⟨u / A.length - 1, u % A.length, Nat.mod_lt _ hA, by
        have := Nat.div_add_mod u A.length
        have : 1 ≤ u / A.length := (Nat.le_div_iff_mul_le hA).2 (by omega)
        rw [Nat.sub_add_cancel this]; linarith⟩
    have e1 : ((q + 1) * A.length + r - A.length) = q * A.length + r := by ring_nf; omega
    rw [e1, Nat.add_comm (q * A.length) r, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hr,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr,
      Nat.add_comm ((q + 1) * A.length) r, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hr,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Rg_succ]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    have : r < (stage f s₀ (Rg f s₀ A q)).length := by rw [length_stage, length_Rg]; exact hr
    rw [List.getElem?_eq_getElem this]
    simp

/-- The state of the pair before step `t` in the same stage. -/
theorem lst_snd (t : ℕ) (hA : 0 < A.length) (ht : t % A.length ≠ 0) :
    ((lst f s₀ A t).getD (A.length + t - 1) (0, 0)).2 =
      ((stage f s₀ (Rg f s₀ A (t / A.length))).getD (t % A.length - 1) (0, 0)).2 := by
  have ht1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · subst h; simp at ht
    · exact h
  unfold lst
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_map]
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  simp only [Option.map_some, Option.getD_some, cellG]
  rw [show A.length + t - 1 - A.length = t - 1 by omega]
  obtain ⟨q, r, hr, hr0, rfl⟩ : ∃ q r, r < A.length ∧ r ≠ 0 ∧ t = q * A.length + r :=
    ⟨t / A.length, t % A.length, Nat.mod_lt _ hA, ht, by have := Nat.div_add_mod t A.length; linarith⟩
  have e : q * A.length + r - 1 = q * A.length + (r - 1) := by omega
  rw [e, Nat.add_comm (q * A.length) (r - 1), Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt (by omega),
    Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
    Nat.add_comm (q * A.length) r, Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- **One step of the grid**, from the list written before it. -/
theorem cellG_step (t : ℕ) (hA : 0 < A.length) :
    cellG f s₀ A t = f (if t % A.length = 0 then s₀ else ((lst f s₀ A t).getD (A.length + t - 1) (0, 0)).2)
      (((lst f s₀ A t).getD t (0, 0)).1) := by
  rw [lst_fst f s₀ A t t hA (by omega)]
  unfold cellG
  rw [stage_getD f _ _ _ (by rw [length_Rg]; exact Nat.mod_lt _ hA)]
  split_ifs with h
  · rfl
  · rw [lst_snd f s₀ A t hA h]

end Grid

end KernelTwin

end RandomSubcubic

end LinearQuerySynthesis
