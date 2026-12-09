import LinearQuerySynthesis.Consistency.Generation.Camp.W12g.F.Macro2
--

set_option autoImplicit false

/-!
`Step.ex` (name the state a block ends in), the `ags` simp set for register and cell reads, list lemmas, the
bound `U (Z + 2) v ≤ 30 (v + cB Z)`, and `twin_of` (a twin from an exact step of `P` with cost at most `X`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace B1b

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- Register and cell reads through `setReg`, `setArr` (names and indices compared by `omega`). -/
syntax "ags" : tactic
macro_rules
  | `(tactic| ags) =>
    `(tactic| simp (config := { failIfUnchanged := false }) (disch := omega) only [reg_set_ne, reg_set_self,
      reg_setArr, arr_set, out_set, out_setArr, arr_setArr_self, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_ne, _root_.LinearQuerySynthesis.IBC.B1a.arr_setArr_other])

theorem Step.ex {P : Prog} {s s' : St} {T : ℕ} (h : Step P s s' T) : ∃ t, Step P s t T ∧ t = s' := ⟨s', h, rfl⟩

theorem getD_lt {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x < M) (hM : 0 < M) (i : ℕ) : l.getD i 0 < M := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ hi]; exact hM

theorem range'_zero_step (x : ℕ) : ∀ n : ℕ, List.range' x n 0 = List.replicate n x
  | 0 => rfl
  | n + 1 => by rw [List.range'_succ, List.replicate_succ, Nat.add_zero, range'_zero_step x n]

theorem range'_one_concat (x n : ℕ) : List.range' x (n + 1) = List.range' x n ++ [x + n] := by
  rw [List.range'_concat, Nat.one_mul]

theorem mem_range'_lt {x n y : ℕ} (h : y ∈ List.range' x n) : y < x + n := by
  rw [List.mem_range'_1] at h; omega

theorem take_succ_rev {l : List ℕ} {i : ℕ} (h : i < l.length) :
    (l.take (i + 1)).reverse = l.getD i 0 :: (l.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]; simp

theorem pos_pow (Y : ℕ) : 0 < 2 ^ Y := Nat.pow_pos (by norm_num)

/-- **One step at width `Z + 2`** costs at most `30 (v + cB Z)`. -/
theorem U_le (Z v : ℕ) : U (Z + 1 + 1) v ≤ 30 * (v + cB Z) := by
  simp only [U, cB]
  nlinarith [Nat.zero_le Z]

/-- Under `8 ≤ b`, `2 ≤ a`, `b + a < 2^Z`: `16 ≤ 2^Z`. -/
theorem pow_ge16 {Z b a : ℕ} (hb : 8 ≤ b) (ha : 2 ≤ a) (hba : b + a < 2 ^ Z) : 16 ≤ 2 ^ Z := by
  rcases Nat.lt_or_ge Z 4 with h | h
  · interval_cases Z <;> simp at hba <;> omega
  · calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) h

/-- The names at width `Z + 1`: registers `b + 40`, arrays `a + 4` below `2^(Z + 2)`. -/
theorem names_ok {Z b a : ℕ} (hb : 8 ≤ b) (ha : 2 ≤ a) (hba : b + a < 2 ^ Z) :
    b + 40 < 2 ^ (Z + 1 + 1) ∧ a + 4 < 2 ^ (Z + 1 + 1) ∧ 3 ≤ Z + 1 := by
  have h16 := pow_ge16 hb ha hba
  have e : 2 ^ (Z + 1 + 1) = 4 * 2 ^ Z := by ring
  rw [e]
  refine ⟨by omega, by omega, ?_⟩
  rcases Nat.lt_or_ge Z 2 with h | h
  · interval_cases Z <;> simp at h16
  · omega

/-- **A twin from an exact run**: if from every start state in either mode `P` runs at cost at most `X` and
leaves the post-condition, it is a twin of `c`. -/
theorem twin_of {α : Type} {Z b a v o X : ℕ} {pre : St → Prop} {P : Prog} {c : Cnt α} {gs : α → List Gt}
    {ws : α → List ℕ}
    (h : ∀ (e : Bool) (kr B : ℕ) (tab : ℕ → ℕ) (s : St), ECtx Z s v kr B tab e → pre s →
      ∃ s', Step P s s' X ∧ s'.out = s.out ++ tapeOf e v kr B tab (gs c.val) ∧ Word s' o (ws c.val) ∧
        s'.reg b = s.reg b + (gs c.val).length ∧ Keeps b a o (ws c.val).length s s') :
    Twin Z b a v pre P c gs o ws X := by
  intro e kr B tab s hs
  obtain ⟨s', ⟨h1, h2⟩, p1, p2, p3, p4⟩ := h e kr B tab s hs.1 hs.2
  rw [h1]
  exact ⟨⟨p1, p2, p3, p4⟩, by show _ ≤ _ + X; omega⟩

end B1b

end IBC

end LinearQuerySynthesis
