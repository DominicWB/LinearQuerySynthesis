import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cList
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGates

set_option autoImplicit false

/-! Supporting definitions and lemmas (`extPort`, `encPort_eq`, `encPort_length`, `port_read`, `part_val`, `coord_inl_val`, ...). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5 SLC ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
  ComplexFeedbackFull

/-- A port on natural indices (`0` outside). -/
def extPort {a b : ℕ} (P : Port a b) (I J t : ℕ) : ℕ := if h : I < a ∧ J < b then P ⟨I, h.1⟩ ⟨J, h.2⟩ t else 0

theorem encPort_eq {a b : ℕ} (W : ℕ) (P : Port a b) :
    encPort W P = (List.range a).flatMap fun I => (List.range b).flatMap fun J =>
      encL ((List.range W).map (extPort P I J)) := by
  unfold encPort encL
  rw [List.map_flatMap]
  apply flatMap_finRange_eq; intro x
  rw [List.map_flatMap]
  apply flatMap_finRange_eq; intro y
  simp [extPort]

theorem encPort_length {a b : ℕ} (W : ℕ) (P : Port a b) : (encPort W P).length = a * (b * W) := by
  rw [encPort_eq]
  exact length_range_flatMap _ _ _ (fun I _ => length_range_flatMap _ _ _ (fun J _ => by simp [encL]))

/-- **Reading a port on the heap**: wire `t` of entry `(I, J)` sits at `aK + (I b + J) W + t`. -/
theorem port_read {m : Mem} {a b aK W : ℕ} (P : Port a b) (h : HeapAt m aK (encPort W P)) (I J t : ℕ)
    (hI : I < a) (hJ : J < b) (ht : t < W) :
    m.heap.getD (aK + (I * b + J) * W + t) 0 = ((extPort P I J t : ℕ) : ℤ) := by
  rw [encPort_eq] at h
  have h1 := heapAt_range a _ (b * W) (fun I _ => length_range_flatMap _ _ _ (fun J _ => by simp [encL]))
    aK I hI h
  have h2 := heapAt_range b _ W (fun J _ => by simp [encL]) _ J hJ h1
  have h3 := h2.2 t (by simp [encL]; exact ht)
  rw [show aK + (I * b + J) * W + t = aK + I * (b * W) + J * W + t by ring, h3, encL_getD]
  simp [ht]

theorem part_val {n : ℕ} (r : Bool) (x : Fin n) : ((part r x : Fin (n + n)) : ℕ) = (if r then n else 0) + x := by
  cases r <;> simp [part, Nat.add_comm]

theorem coord_inl_val {d s : ℕ} (i : Fin d) : ((coord d s (.inl (.inl i)) : Fin (side d s)) : ℕ) = i := by
  show ((finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i))) : Fin (d + s + d)) : ℕ) = i
  simp

theorem coord_inr_val {d s : ℕ} (j : Fin d) : ((coord d s (.inr j) : Fin (side d s)) : ℕ) = d + s + j := by
  show ((finSumFinEquiv (Sum.inr j) : Fin (d + s + d)) : ℕ) = d + s + j
  simp

/-- **One child word**, explicitly: the grid reset of the `W` wires `top + min (kOut I J t) P`. -/
theorem outWord_eq (K : Kernel) {d s : ℕ} (base z o e m grid target : ℕ) (R : Ports d s)
    (H : side d s + side d s ≤ K.k ^ K.h) (imag : Bool) (i j : Fin d) :
    outWord K base z o e m grid target R H imag i j =
      WiredGridRound.output (E e m) grid target z ((List.range K.W).map fun t =>
        base + (m + 1) * K.cost + min (extPort (kOut K) ((if imag then side d s else 0) + i) (d + s + j) t)
          (K.p + K.gs.length)) := by
  unfold outWord
  simp only
  rw [(plan_split' K base z o e m R H).2]
  congr 1
  unfold WiredScreen.wordPins
  rw [← List.range_eq_range']
  apply List.map_congr_left
  intro t _
  have hI : (if imag then side d s else 0) + (i : ℕ) < K.k ^ K.h := by
    have := i.isLt
    split_ifs <;> simp only [side] at H ⊢ <;> omega
  have hJ : d + s + (j : ℕ) < K.k ^ K.h := by
    have := j.isLt
    simp only [side] at H; omega
  simp only [portOf, WiredProduct.port, extPort, hI, hJ, and_self, dite_true, kOut]
  congr 4
  all_goals (apply Fin.ext; simp [part_val, coord_inl_val])

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
