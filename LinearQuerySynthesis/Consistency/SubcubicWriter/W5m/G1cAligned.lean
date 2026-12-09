import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cAlignedProg

set_option autoImplicit false

/-! Supporting definitions and lemmas (`ofFamily`, `readWord`, `readWord_eq`, `GPre`, `grid_twin_u`, `flatMap_range_mul`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 ComplexFeedbackInput

/-! ## A twin from a family of twins, and the uniform grid reset -/

theorem ofFamily {ι : Type} {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} {preF : ι → List ℤ → Mem → Prop} {outF : ι → List ℤ → Mem → List ℤ}
    {WF BF : ι → List ℤ → ℕ} (h : ∀ p, IsTwin T k (preF p) (outF p) (WF p) (BF p)) (p0 : ι)
    (hsel : ∀ xs m, xs.length = k → pre xs m →
      ∃ p, preF p xs m ∧ outF p xs m = out xs m ∧ WF p xs ≤ W xs ∧ BF p xs ≤ B xs) :
    IsTwin T k pre out W B where
  ws := (h p0).ws
  run xs m hk hp := by
    obtain ⟨p, h1, h2, -, -⟩ := hsel xs m hk hp
    rw [← h2]; exact (h p).run xs m hk h1
  work xs m hk hp := by
    obtain ⟨p, h1, -, h3, -⟩ := hsel xs m hk hp
    exact ((h p).work xs m hk h1).trans h3
  fits Z xs m hk hp hB hE hM h1 h2 := by
    obtain ⟨p, a1, -, a3, a4⟩ := hsel xs m hk hp
    exact (h p).fits Z xs m hk a1 (a4.trans hB) hE hM (by omega) (by omega)

/-- The word of length `n` at heap address `a`. -/
def readWord (m : Mem) (a n : ℕ) : List ℕ := (List.range n).map fun t => (m.heap.getD (a + t) 0).toNat

theorem readWord_eq {m : Mem} {a : ℕ} {ws : List ℕ} (h : HeapAt m a (encL ws)) : readWord m a ws.length = ws := by
  apply List.ext_getElem (by simp [readWord])
  intro t h1 h2
  simp only [readWord, List.getElem_map, List.getElem_range]
  rw [h.2 t (by simp [encL]; simpa [readWord] using h1), encL_getD]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The precondition of the grid reset, for every word. -/
def GPre (xs : List ℤ) (m : Mem) : Prop :=
  ∃ (E b V z a : ℕ) (ws : List ℕ),
    xs = [(E : ℤ), (b : ℤ), (V : ℤ), (z : ℤ), (a : ℤ), (ws.length : ℤ)] ∧ HeapAt m a (encL ws)

/-- **The grid reset, uniform in the word.** -/
theorem grid_twin_u : IsTwin gridP 6 GPre
    (fun xs m => encL (WiredGridRound.output (px xs 0) (px xs 1) (px xs 2) (px xs 3)
      (readWord m (px xs 4) (px xs 5))))
    (fun xs => 8 + px xs 2 * 12) (fun xs => (px xs 0 + px xs 1 + px xs 2).size + 3) := by
  refine ofFamily (ι := ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ)
    (fun p => gridRound_twin_explicit p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) (0, 0, 0, 0, [], 0) ?_
  intro xs m _ hp
  obtain ⟨E, b, V, z, a, ws, rfl, hA⟩ := hp
  refine ⟨(E, b, V, z, ws, a), ⟨rfl, hA⟩, ?_, ?_, ?_⟩
  · simp [px, readWord_eq hA]
  · simp [px]
  · simp [px]

/-! ## The words in one order -/

theorem flatMap_range_mul {α : Type} (n m : ℕ) (g : ℕ → List α) :
    (List.range (n * m)).flatMap g =
      (List.range n).flatMap (fun i => (List.range m).flatMap (fun j => g (i * m + j))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append,
      List.flatMap_singleton, List.flatMap_map]

variable {d : ℕ}

/-- An array of words on natural indices (empty outside). -/
def ext3 (P : ArrayPins d) (i j k : ℕ) : List ℕ :=
  if h : i < d ∧ j < d ∧ k < 2 then P ⟨i, h.1⟩ ⟨j, h.2.1⟩ ⟨k, h.2.2⟩ else []

/-- Word `q = (i d + j) 2 + k`. -/
def extQ (P : ArrayPins d) (q : ℕ) : List ℕ := ext3 P (q / 2 / d) (q / 2 % d) (q % 2)

theorem decode (i j k : ℕ) (hj : j < d) (hk : k < 2) :
    ((i * d + j) * 2 + k) / 2 / d = i ∧ ((i * d + j) * 2 + k) / 2 % d = j ∧ ((i * d + j) * 2 + k) % 2 = k := by
  have e2 : ((i * d + j) * 2 + k) / 2 = j + i * d := by omega
  have hd : 0 < d := by omega
  refine ⟨?_, ?_, by omega⟩
  · rw [e2, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [e2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem flatMap_words {α : Type} (G : ℕ → ℕ → ℕ → List α) :
    (List.range (d * d + d * d)).flatMap (fun q => G (q / 2 / d) (q / 2 % d) (q % 2)) =
      (List.range d).flatMap fun i => (List.range d).flatMap fun j => (List.range 2).flatMap fun k => G i j k := by
  rw [show d * d + d * d = d * d * 2 by ring, flatMap_range_mul, flatMap_range_mul]
  apply List.flatMap_congr; intro i _
  apply List.flatMap_congr; intro j hj
  apply List.flatMap_congr; intro k hk
  obtain ⟨h1, h2, h3⟩ := decode i j k (List.mem_range.1 hj) (List.mem_range.1 hk)
  rw [h1, h2, h3]

theorem encAP_eq (Q : ArrayPins d) :
    encAP Q = (List.range (d * d + d * d)).flatMap fun q => encL (extQ Q q) := by
  rw [show ((List.range (d * d + d * d)).flatMap fun q => encL (extQ Q q)) =
    (List.range d).flatMap (fun i => (List.range d).flatMap fun j => (List.range 2).flatMap fun k =>
      encL (ext3 Q i j k)) from flatMap_words (fun i j k => encL (ext3 Q i j k))]
  unfold encAP
  apply flatMap_finRange_eq; intro x
  apply flatMap_finRange_eq; intro y
  apply flatMap_finRange_eq; intro k
  simp [ext3, show (k : ℕ) ≤ 1 by omega]

theorem encAP_aligned (e f V z : ℕ) (P : ArrayPins d) :
    encAP (aligned e f V z P) =
      (List.range (d * d + d * d)).flatMap fun q => encL (WiredGridRound.output e f V z (extQ P q)) := by
  rw [show ((List.range (d * d + d * d)).flatMap fun q => encL (WiredGridRound.output e f V z (extQ P q))) =
    (List.range d).flatMap (fun i => (List.range d).flatMap fun j => (List.range 2).flatMap fun k =>
      encL (WiredGridRound.output e f V z (ext3 P i j k))) from
    flatMap_words (fun i j k => encL (WiredGridRound.output e f V z (ext3 P i j k)))]
  unfold encAP aligned
  apply flatMap_finRange_eq; intro x
  apply flatMap_finRange_eq; intro y
  apply flatMap_finRange_eq; intro k
  simp [ext3, show (k : ℕ) ≤ 1 by omega]

theorem extQ_length (P : ArrayPins d) (w : ℕ) (hw : ∀ i j k, (P i j k).length = w) (q : ℕ)
    (hq : q < d * d + d * d) : (extQ P q).length = w := by
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp at hq
    · exact h
  have h1 : q / 2 / d < d := by
    rw [Nat.div_lt_iff_lt_mul hd]
    omega
  have h2 : q / 2 % d < d := Nat.mod_lt _ hd
  have h3 : q % 2 < 2 := Nat.mod_lt _ (by norm_num)
  simp only [extQ, ext3, h1, h2, h3, and_self, dite_true]
  exact hw _ _ _

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
