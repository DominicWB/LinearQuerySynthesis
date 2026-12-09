import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lets
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Mid0
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.Leaf1
set_option autoImplicit false

/-! Supporting definitions and lemmas (`length_flatMap_range`, `heapAt_word`, `heapAt_words_end`, `fit_addr'`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC TW5 TermTwin

/-! ## Words of a heap array -/

theorem length_flatMap_range {f : ℕ → List ℕ} {w : ℕ} : ∀ i : ℕ, (∀ j < i, (f j).length = w) →
    ((List.range i).flatMap f).length = i * w := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.RandomSubcubic.GateTwin.length_flatMap_range, *]

theorem heapAt_word {m : Mem} {a n w : ℕ} {f : ℕ → List ℕ} (hA : HeapAt m a (encWords n f))
    (hf : ∀ j < n, (f j).length = w) {i : ℕ} (hi : i < n) : HeapAt m (a + i * w) (encL (f i)) := by
  have e : (List.range n).flatMap f =
      (List.range i).flatMap f ++ (f i ++ ((List.range (n - (i + 1))).map ((i + 1) + ·)).flatMap f) := by
    rw [show n = (i + 1) + (n - (i + 1)) by omega, List.range_add, List.flatMap_append, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.append_assoc, show i + 1 + (n - (i + 1)) - (i + 1) =
      n - (i + 1) by omega]
  unfold encWords at hA
  rw [e, encL_append, encL_append] at hA
  have h1 := TW5.heapAt_drop hA
  have h2 := TW5.heapAt_take h1
  simpa [encL, length_flatMap_range i (fun j hj => hf j (by omega))] using h2

theorem heapAt_words_end {m : Mem} {a n w : ℕ} {f : ℕ → List ℕ} (hA : HeapAt m a (encWords n f))
    (hf : ∀ j < n, (f j).length = w) : a + n * w ≤ m.heap.length := by
  have := hA.1
  simp only [encWords, encL, List.length_map, length_flatMap_range n hf] at this
  exact this

/-- An address at most the heap length fits. -/
theorem fit_addr' {E : List ℤ} {H : Mem → Prop} {x : ℕ} (h : ∀ m : Mem, H m → x ≤ m.heap.length) :
    ∀ Z (m : Mem), H m → 0 ≤ Z → EnvB Z E → MemB Z m → ((x : ℕ) : ℤ).natAbs < 2 ^ Z :=
  fun _ m hm _ _ hM => by rw [Int.natAbs_natCast]; exact lt_of_le_of_lt (h m hm) hM.2.2.2

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis
