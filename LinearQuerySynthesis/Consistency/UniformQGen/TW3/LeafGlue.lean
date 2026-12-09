import LinearQuerySynthesis.Consistency.UniformQGen.TW3.Glue0
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibA

set_option autoImplicit false

/-!
Twins with fixed parameters `xs₀` and a memory precondition `Q` that survives heap growth
(`StableH`), writing a fixed list at a fixed work and width:

* **`mat_K`**: a twin's output copied to the heap (the proved `IsTwin.mat`, `TwinLibA`), the body
 run for every address `h` of the copy; work `8 W + W_body + 10`;
* **`bind_K`**, **`hget_K`**: one bound value, known in advance;
* `tw3_heapAt_get`: reading a cell of a list on the heap.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

theorem tw3_heapAt_get {m : Mem} {h : ℕ} {v : List ℤ} (hH : HeapAt m h v) {j : ℕ} (hj : j < v.length) :
    h + j < m.heap.length ∧ m.heap.getD (h + j) 0 = v.getD j 0 :=
  ⟨by have := hH.1; omega, hH.2 j hj⟩

theorem memB_heap_lt {Z : ℕ} {m : Mem} (hM : MemB Z m) {a : ℕ} (ha : a < m.heap.length) : a < 2 ^ Z := by
  have := hM.2.2.2; omega

/-- **Copy a twin's output to the heap, then continue** (fixed parameters). -/
theorem mat_K {TR body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop}
    (hQ : StableH Q) {v u : List ℤ} {WR Wb B : ℕ}
    (hR : IsTwin TR k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => v) (fun _ => WR) (fun _ => B))
    (hb : ∀ h : ℕ, IsTwin body (k + 3)
      (fun ys m => ys = xs₀ ++ [(v.length : ℤ), ((h + v.length : ℕ) : ℤ), (h : ℤ)] ∧ Q m ∧ HeapAt m h v)
      (fun _ _ => u) (fun _ => Wb) (fun _ => B)) :
    IsTwin (matP k (shiftP TR k 1) body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u)
      (fun _ => 8 * WR + Wb + 10) (fun _ => B) := by
  have hb' := IsTwin.exI (α := ℕ) hb
  refine (IsTwin.mat hR hb' ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => le_refl _)
    (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    refine ⟨(TR.run xs m).heap.length, rfl, ?_, heapAt_append_self _ _ _⟩
    obtain ⟨t, ht⟩ := run_hprefix TR xs m
    exact hQ m _ hq ⟨t ++ v, by simp [matMem, ht]⟩
  · intro xs m hl hp
    have e := hR.run xs m hl hp
    have w := hR.work xs m hl hp
    have l1 := run_len_work TR xs m
    rw [e, List.length_append] at l1
    have : v.length ≤ WR := by omega
    omega
  · intro _ _ _ _
    exact ⟨le_refl _, le_refl _⟩

/-- **One bound value**, known in advance (fixed parameters). -/
theorem bind_K {body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} (o : Op) {a b : Atom} (ha : a.WS k) (hb : b.WS k) {x : ℤ}
    (hx : o.app (a.ev xs₀) (b.ev xs₀) = x)
    (hxB : ∀ Z m, B ≤ Z → Q m → MemB Z m → x.natAbs < 2 ^ Z)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.bind o a b body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 1 + Wb)
      (fun _ => B) := by
  refine (hbody.bind o ha hb ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hx], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ hM _ _
    rw [hx]
    exact ⟨hxB Z m hBZ hq hM, hBZ⟩

/-- **One heap cell**, known in advance (fixed parameters). -/
theorem hget_K {body : LProg} {k : ℕ} {xs₀ : List ℤ} (hk : xs₀.length = k) {Q : Mem → Prop} {u : List ℤ}
    {Wb B : ℕ} {a : Atom} (ha : a.WS k) {A : ℕ} (hA : (a.ev xs₀).toNat = A) {x : ℤ}
    (hQx : ∀ m, Q m → A < m.heap.length ∧ m.heap.getD A 0 = x)
    (hbody : IsTwin body (k + 1) (fun ys m => ys = xs₀ ++ [x] ∧ Q m) (fun _ _ => u) (fun _ => Wb)
      (fun _ => B)) :
    IsTwin (.hget a body) k (fun xs m => xs = xs₀ ∧ Q m) (fun _ _ => u) (fun _ => 2 + Wb)
      (fun _ => B) := by
  refine (hbody.hget ha ?_ _ _ ?_ ?_).mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ => le_refl _) (fun _ => le_refl _)
  · rintro xs m _ ⟨rfl, hq⟩
    exact ⟨by rw [hA, (hQx m hq).2], hq⟩
  · intro _ _ _ _; exact le_refl _
  · rintro Z xs m _ ⟨rfl, hq⟩ hBZ _ _ _ _
    rw [hA]
    exact ⟨(hQx m hq).1, hBZ⟩

/-- **Weaken** work and width (fixed parameters). -/
theorem mono_K {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {u : List ℤ} {W W' B B' : ℕ}
    (h : IsTwin T k pre (fun _ _ => u) (fun _ => W) (fun _ => B)) (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin T k pre (fun _ _ => u) (fun _ => W') (fun _ => B') :=
  h.mono (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ => hW) (fun _ => hB)

end LP

end IBC

end LinearQuerySynthesis
