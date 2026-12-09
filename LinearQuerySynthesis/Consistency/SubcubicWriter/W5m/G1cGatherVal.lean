import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGatherProg
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cOut

set_option autoImplicit false

/-! Supporting definitions and lemmas (`flag_ix`, `rrN`, `rrN_eq`, `rowN`, `colN`, `rowN_lt`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP SLC ComplexWireChain ComplexFeedbackRoute ComplexFeedbackInput

theorem flag_ix {n : ℕ} (I : Fin (n + n)) :
    flag I = decide (n ≤ (I : ℕ)) ∧ ((ix I : Fin n) : ℕ) = (I : ℕ) - (if n ≤ (I : ℕ) then n else 0) := by
  obtain ⟨r, x, rfl⟩ := split_index I
  obtain ⟨h1, h2⟩ := of_part r x
  rw [h1, h2, part_val]
  have := x.isLt
  cases r
  · have hx : ¬ n ≤ (x : ℕ) := by omega
    simp [hx]
  · simp

section Gather

variable {d a b : ℕ} (rr : Fin a → Fin d) (cc : Fin b → Fin d)

/-- The row table on natural indices. -/
def rrN (k : ℕ) : ℕ := (List.ofFn fun i => (rr i : ℕ)).getD k 0

theorem rrN_eq (k : ℕ) (hk : k < a) : rrN rr k = (rr ⟨k, hk⟩ : ℕ) := by
  simp [rrN, List.getD_eq_getElem?_getD, hk]

/-- Row `I` of the sub-block in the source port. -/
def rowN (I : ℕ) : ℕ := (if a ≤ I then d else 0) + rrN rr (I - (if a ≤ I then a else 0))

/-- Column `J` of the sub-block in the source port. -/
def colN (J : ℕ) : ℕ := (if b ≤ J then d else 0) + rrN cc (J - (if b ≤ J then b else 0))

theorem rowN_lt (I : ℕ) (hI : I < a + a) : rowN rr I < d + d := by
  have hk : I - (if a ≤ I then a else 0) < a := by split_ifs <;> omega
  have := (rr ⟨_, hk⟩).isLt
  unfold rowN
  rw [rrN_eq rr _ hk]
  split_ifs <;> omega

theorem colN_lt (J : ℕ) (hJ : J < b + b) : colN cc J < d + d := by
  have hk : J - (if b ≤ J then b else 0) < b := by split_ifs <;> omega
  have := (cc ⟨_, hk⟩).isLt
  unfold colN
  rw [rrN_eq cc _ hk]
  split_ifs <;> omega

theorem part_flag_val {n e : ℕ} (f : Fin n → Fin e) (I : Fin (n + n)) :
    ((part (flag I) (f (ix I)) : Fin (e + e)) : ℕ) =
      (if n ≤ (I : ℕ) then e else 0) + rrN f ((I : ℕ) - (if n ≤ (I : ℕ) then n else 0)) := by
  obtain ⟨h1, h2⟩ := flag_ix I
  rw [part_val, h1]
  have hk : (I : ℕ) - (if n ≤ (I : ℕ) then n else 0) < n := by have := I.isLt; split_ifs <;> omega
  rw [rrN_eq f _ hk]
  have : ix I = ⟨_, hk⟩ := Fin.ext h2
  rw [this]
  simp

theorem gather_val (P : Port (d + d) (d + d)) (I J t : ℕ) (hI : I < a + a) (hJ : J < b + b) :
    extPort (gather P rr cc) I J t = extPort P (rowN rr I) (colN cc J) t := by
  unfold extPort
  rw [dite_eq_left ⟨hI, hJ⟩, dite_eq_left ⟨rowN_lt rr I hI, colN_lt cc J hJ⟩]
  unfold gather
  congr 2
  · apply Fin.ext; rw [part_flag_val]; rfl
  · apply Fin.ext; rw [part_flag_val]; rfl

theorem encPort_gather (W : ℕ) (P : Port (d + d) (d + d)) :
    encPort W (gather P rr cc) = (List.range (a + a)).flatMap fun I => (List.range (b + b)).flatMap fun J =>
      encL ((List.range W).map (extPort P (rowN rr I) (colN cc J))) := by
  rw [encPort_eq]
  apply List.flatMap_congr; intro I hI
  apply List.flatMap_congr; intro J hJ
  congr 1
  apply List.map_congr_left
  intro t _
  exact gather_val rr cc P I J t (List.mem_range.1 hI) (List.mem_range.1 hJ)

end Gather

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
