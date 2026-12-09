import LinearQuerySynthesis.Consistency.SubcubicWriter.W5m.G1cGrid

set_option autoImplicit false

/-! Supporting definitions and lemmas (`length_flatMap_uniform`, `heapAt_flatMap_uniform`, `heapAt_range`, `length_range_flatMap`, `flatMap_finRange_eq`). -/

namespace LinearQuerySynthesis.RandomSubcubic.HornerTwin

open IBC IBC.LP IBC.LP.TW5

theorem length_flatMap_uniform {α : Type} (l : List α) (f : α → List ℤ) (L : ℕ)
    (hL : ∀ x ∈ l, (f x).length = L) : (l.flatMap f).length = l.length * L := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons, List.length_append, hL x (by simp), ih (fun y hy => hL y (by simp [hy]))]
    simp only [List.length_cons]
    ring

theorem heapAt_flatMap_uniform {α : Type} {m : Mem} (l : List α) (f : α → List ℤ) (L : ℕ)
    (hL : ∀ x ∈ l, (f x).length = L) :
    ∀ (a i : ℕ) (hi : i < l.length), HeapAt m a (l.flatMap f) → HeapAt m (a + i * L) (f l[i]) := by
  induction l with
  | nil => intro a i hi; simp at hi
  | cons x t ih =>
    intro a i hi h
    rw [List.flatMap_cons] at h
    cases i with
    | zero => simpa using heapAt_take h
    | succ i =>
      have h2 := heapAt_drop h
      rw [hL x (by simp)] at h2
      have := ih (fun y hy => hL y (by simp [hy])) (a + L) i (by simpa using hi) h2
      simp only [List.getElem_cons_succ]
      rw [show a + (i + 1) * L = a + L + i * L by ring]
      exact this

theorem heapAt_range {m : Mem} (n : ℕ) (f : ℕ → List ℤ) (L : ℕ) (hL : ∀ x < n, (f x).length = L)
    (a i : ℕ) (hi : i < n) (h : HeapAt m a ((List.range n).flatMap f)) : HeapAt m (a + i * L) (f i) := by
  have := heapAt_flatMap_uniform (List.range n) f L (fun x hx => hL x (List.mem_range.1 hx)) a i
    (by simpa using hi) h
  simpa using this

theorem length_range_flatMap (n : ℕ) (f : ℕ → List ℤ) (L : ℕ) (hL : ∀ x < n, (f x).length = L) :
    ((List.range n).flatMap f).length = n * L := by
  rw [length_flatMap_uniform _ f L (fun x hx => hL x (List.mem_range.1 hx)), List.length_range]

theorem flatMap_finRange_eq {α : Type} (n : ℕ) (g : Fin n → List α) (f : ℕ → List α)
    (h : ∀ x : Fin n, g x = f x) : (List.finRange n).flatMap g = (List.range n).flatMap f := by
  have hm : (List.finRange n).map (fun i : Fin n => (i : ℕ)) = List.range n := by
    apply List.ext_getElem <;> simp
  rw [← hm, List.flatMap_map]
  exact List.flatMap_congr (fun x _ => h x)

end LinearQuerySynthesis.RandomSubcubic.HornerTwin
