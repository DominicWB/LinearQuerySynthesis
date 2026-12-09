import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cProg

set_option autoImplicit false

/-! Supporting definitions and lemmas (`getD_def`, `eq_map_range`, `resize_getD`, `topW_sarW`, `sarW_getD`, `topW_pad`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP SLC

theorem getD_def (l : List ℕ) (j d : ℕ) : l.getD j d = if j < l.length then l.getD j 0 else d := by
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ j)]

theorem eq_map_range {L : List ℕ} {V : ℕ} (f : ℕ → ℕ) (hl : L.length = V)
    (h : ∀ j < V, L.getD j 0 = f j) : L = (List.range V).map f := by
  apply List.ext_getElem (by simp [hl])
  intro j h1 h2
  have := h j (by omega)
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simp [this]

theorem resize_getD (pins : List ℕ) (V j : ℕ) (hj : j < V) :
    (WiredScreen.resize pins V).getD j 0 = pins.getD j (topW pins) := by
  unfold WiredScreen.resize
  split_ifs with h
  · rw [getD_def pins j, ite_eq_left (by omega)]
    simp [List.getD_eq_getElem?_getD, hj]
  · rw [getD_def pins j, getD_def (pins ++ _) j]
    simp only [List.length_append, List.length_replicate]
    by_cases hj' : j < pins.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hj', hj', ite_true]
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_left (by omega), ite_eq_right hj']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pins.length ≤ j),
        List.getElem?_replicate]
      rw [ite_eq_left (by omega)]
      rfl

theorem topW_sarW (ws : List ℕ) (c : ℕ) : topW (sarW ws c) = topW ws := by
  unfold topW sarW
  simp only [List.length_drop, List.length_append, List.length_replicate, List.getD_eq_getElem?_getD,
    List.getElem?_drop]
  rcases Nat.eq_zero_or_pos ws.length with h0 | hpos
  · have : ws = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    simp
  · by_cases hc : c = 0
    · subst hc; simp
    · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, ite_eq_left (by omega)]
      rfl

theorem sarW_getD (ws : List ℕ) (c j : ℕ) :
    (sarW ws c).getD j (topW (sarW ws c)) = ws.getD (j + c) (topW ws) := by
  rw [topW_sarW]
  unfold sarW
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  by_cases h : c + j < ws.length
  · rw [List.getElem?_append_left h, Nat.add_comm]
  · rw [List.getElem?_append_right (by omega), List.getElem?_replicate, Nat.add_comm j c,
      List.getElem?_eq_none (by omega : ws.length ≤ c + j)]
    split_ifs <;> rfl

theorem topW_pad (ws : List ℕ) (c z : ℕ) (hc : 0 < c) :
    topW (List.replicate c z ++ ws) = if ws.length = 0 then z else topW ws := by
  unfold topW
  simp only [List.length_append, List.length_replicate, List.getD_eq_getElem?_getD]
  split_ifs with h0
  · have : ws = [] := List.eq_nil_of_length_eq_zero h0
    subst this
    simp [hc]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate]
    congr 2
    omega

theorem pad_getD (ws : List ℕ) (c z j : ℕ) (hc : 0 < c) :
    (List.replicate c z ++ ws).getD j (topW (List.replicate c z ++ ws)) =
      if j < c then z else ws.getD (j - c) (if ws.length = 0 then z else topW ws) := by
  rw [topW_pad ws c z hc]
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : j < c
  · rw [ite_eq_left h1, List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left h1]
    rfl
  · rw [ite_eq_right h1, List.getElem?_append_right (by simp; omega), List.length_replicate]

/-- The output wire `j` of the grid reset. -/
def grF (E b z : ℕ) (ws : List ℕ) (j : ℕ) : ℕ :=
  if b ≤ E then ws.getD (j + (E - b)) (topW ws)
  else if j < b - E then z else ws.getD (j - (b - E)) (if ws.length = 0 then z else topW ws)

theorem output_eq (E b V z : ℕ) (ws : List ℕ) :
    WiredGridRound.output E b V z ws = (List.range V).map (grF E b z ws) := by
  rw [WiredGridRound.output]
  apply eq_map_range _ (WiredScreen.resize_length _ _)
  intro j hj
  rw [resize_getD _ _ _ hj, WiredGridRound.rawWord, grF]
  by_cases h : b ≤ E
  · simp only [h, ↓reduceIte]
    exact sarW_getD ws (E - b) j
  · simp only [h, ↓reduceIte]
    exact pad_getD ws (b - E) z j (by omega)

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
