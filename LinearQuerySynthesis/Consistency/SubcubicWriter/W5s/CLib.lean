import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib

set_option autoImplicit false

/-!
Inside one fixed instance every output, work bound and width bound of a sub-twin is a constant, so
the glue below is stated for constant data. Preconditions are monotone in the heap (`Mono`); a
heap-held let (`letL`, through the proved `IsTwin.mat`) and a scalar bind (`bindS`, `hgetS`) extend
them by `ExtL` / `ExtS`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

/-! ## Monotone preconditions -/







theorem Mono.extL {pre : List ℤ → Mem → Prop} (h : Mono pre) (k : ℕ) (v : List ℤ) : Mono (ExtL pre k v) := by
  rintro ys m m' ht ⟨xs, a, rfl, hl, hp, hH⟩
  exact ⟨xs, a, rfl, hl, h xs m m' ht hp, heapAt_mono ht hH⟩

theorem mono_eq_heap (v : List ℤ) (hs : List (ℕ × List ℤ)) :
    Mono (fun xs m => xs = v ∧ ∀ p ∈ hs, HeapAt m p.1 p.2) := by
  rintro xs m m' ht ⟨rfl, hH⟩
  exact ⟨rfl, fun p hp => heapAt_mono ht (hH p hp)⟩



section Glue

variable {k : ℕ} {pre : List ℤ → Mem → Prop}








end Glue


/-!  ## Loops with memory-free steps (as `loopF`) -/



theorem Mono.loopPre {pre : List ℤ → Mem → Prop} (h : Mono pre) (k n : ℕ) : Mono (LoopPre pre k n) := by
  rintro ys m m' ht ⟨xs, i, rfl, hl, hi, hp⟩
  exact ⟨xs, i, rfl, hl, hi, h xs m m' ht hp⟩


/-! ## List facts -/




theorem flatMap_range_getD {α β : Type*} (f : α → List β) (d : α) : ∀ l : List α,
    (List.range l.length).flatMap (fun i => f (l.getD i d)) = l.flatMap f
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [flatMap_range_getD f d l]

theorem heapAt_get {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = l.getD j 0 :=
  ⟨by have := h.1; omega, h.2 j hj⟩

theorem heapAt_encL' {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = ((l.getD j 0 : ℕ) : ℤ) :=
  ⟨TW5.heapAt_encL_lt h hj, TW5.heapAt_encL h hj⟩

end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

