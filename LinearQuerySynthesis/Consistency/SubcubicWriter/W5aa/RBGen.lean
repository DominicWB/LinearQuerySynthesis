import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aa.RBDefs

set_option autoImplicit false

/-!
* `tabLoop_*`: a loop whose body pushes exactly one cell `F j` (reading only cells that stay put).
* `scan_*`: `iterP` (state in the last heap cell) whose body pushes exactly `G i x`.
* `top_*`: a loop whose body keeps the output and leaves a heap ending in the encoding of the next
 state (`enc (F i x)`), the state being read from the top of the heap.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen W5q

/-! ### Small facts -/

theorem nabB {v : ℤ} {Z : ℕ} (h0 : -(2 ^ Z) < v) (h1 : v < 2 ^ Z) : v.natAbs < 2 ^ Z := nab' h0 h1

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun h => HeapAt ⟨[], h⟩ a l) := by
  intro h t hh
  refine ⟨by simp only [List.length_append]; have := hh.1; simp at this; omega, fun j hj => ?_⟩
  have e := hh.2 j hj
  simp only at e ⊢
  rw [getD_append_lt (by have := hh.1; simp at this; omega)]
  exact e

theorem hmono_and {Q₁ Q₂ : List ℤ → Prop} (h₁ : HMono Q₁) (h₂ : HMono Q₂) : HMono (fun h => Q₁ h ∧ Q₂ h) :=
  fun h t hh => ⟨h₁ h t hh.1, h₂ h t hh.2⟩

theorem hmono_true : HMono (fun _ => True) := fun _ _ _ => trivial

theorem heapAt_mk {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) : HeapAt ⟨[], m.heap⟩ a l := h

theorem heapAt_of_mk {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt ⟨[], m.heap⟩ a l) : HeapAt m a l := h

theorem heapAt_app (b H l : List ℤ) : HeapAt ⟨b, H ++ l⟩ H.length l := by
  refine ⟨by simp, fun j hj => ?_⟩
  simp only
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
  simp

theorem heapAt_ext {b b' H t l : List ℤ} {a : ℕ} (h : HeapAt ⟨b, H⟩ a l) : HeapAt ⟨b', H ++ t⟩ a l := by
  refine ⟨by simp only [List.length_append]; have := h.1; simp at this; omega, fun j hj => ?_⟩
  simp only
  rw [getD_append_lt (by have := h.1; simp at this; omega)]
  exact h.2 j hj

/-! ### Tables: one cell per step -/

section TabLoop

variable {env : List ℤ} {body : LProg} {K w : ℕ} {Q : List ℤ → Prop} {F : ℕ → ℤ}

theorem tabLoop_aux (hQ : HMono Q)
    (hb : ∀ j < K, ∀ m : Mem, Q m.heap →
      body.run (env ++ [(j : ℤ)]) m = ⟨m.buf, m.heap ++ [F j]⟩ ∧ body.work (env ++ [(j : ℤ)]) m ≤ w) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → Q m.heap →
      iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m = ⟨m.buf, m.heap ++ (List.range' i r).map F⟩ ∧
      iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m') i r m ≤
        r * (w + 2)
  | 0, i, m, _, _ => by simp [iterM, iterW]
  | r + 1, i, m, hir, hq => by
    obtain ⟨b1, b2⟩ := hb i (by omega) m hq
    obtain ⟨c1, c2⟩ := tabLoop_aux hQ hb r (i + 1) ⟨m.buf, m.heap ++ [F i]⟩ (by omega) (hQ _ _ hq)
    refine ⟨?_, ?_⟩
    · simp only [iterM, b1, c1, List.range'_succ, List.map_cons, List.append_assoc, List.singleton_append]
    · simp only [iterW, b1]
      rw [Nat.succ_mul]; omega

theorem tabLoop_run {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : ∀ j < K, ∀ m : Mem, Q m.heap →
      body.run (env ++ [(j : ℤ)]) m = ⟨m.buf, m.heap ++ [F j]⟩ ∧ body.work (env ++ [(j : ℤ)]) m ≤ w)
    {m : Mem} (hq : Q m.heap) :
    (LProg.loop c body).run env m = ⟨m.buf, m.heap ++ (List.range K).map F⟩ ∧
      (LProg.loop c body).work env m ≤ 2 + K * (w + 2) := by
  obtain ⟨c1, c2⟩ := tabLoop_aux hQ hb K 0 m (by omega) hq
  simp only [LProg.run, LProg.work, hc]
  rw [List.range_eq_range']
  exact ⟨c1, by omega⟩

theorem tabLoop_fits_aux {Z : ℕ} (hQ : HMono Q)
    (hb : ∀ j < K, ∀ m : Mem, Q m.heap →
      body.run (env ++ [(j : ℤ)]) m = ⟨m.buf, m.heap ++ [F j]⟩ ∧ body.work (env ++ [(j : ℤ)]) m ≤ w)
    (hf : ∀ j < K, ∀ m : Mem, Q m.heap → m.heap.length + w < 2 ^ Z → body.Fits Z (env ++ [(j : ℤ)]) m) :
    ∀ (r i : ℕ) (m : Mem), i + r = K → Q m.heap → m.heap.length + r * (w + 2) < 2 ^ Z →
      iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m') i r m
  | 0, _, _, _, _, _ => trivial
  | r + 1, i, m, hir, hq, hZ => by
    obtain ⟨b1, -⟩ := hb i (by omega) m hq
    rw [Nat.succ_mul] at hZ
    simp only [iterF]
    refine ⟨hf i (by omega) m hq (by omega), ?_⟩
    rw [b1]
    have hl : (m.heap ++ [F i]).length = m.heap.length + 1 := by simp
    exact tabLoop_fits_aux hQ hb hf r (i + 1) _ (by omega) (hQ _ _ hq) (by simp only [hl]; omega)

theorem tabLoop_fits {Z : ℕ} {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : ∀ j < K, ∀ m : Mem, Q m.heap →
      body.run (env ++ [(j : ℤ)]) m = ⟨m.buf, m.heap ++ [F j]⟩ ∧ body.work (env ++ [(j : ℤ)]) m ≤ w)
    (hf : ∀ j < K, ∀ m : Mem, Q m.heap → m.heap.length + w < 2 ^ Z → body.Fits Z (env ++ [(j : ℤ)]) m)
    {m : Mem} (hq : Q m.heap) (hZ : m.heap.length + K * (w + 2) < 2 ^ Z) :
    (LProg.loop c body).Fits Z env m := by
  simp only [LProg.Fits, hc]
  exact tabLoop_fits_aux hQ hb hf K 0 m (by omega) hq hZ

end TabLoop

/-! ### Scans: the state in the last heap cell -/

section Scan

variable {env : List ℤ} {body : LProg} {K w : ℕ} {Q : List ℤ → Prop} {G : ℕ → ℤ → ℤ}

theorem itS_zero (i : ℕ) (x : ℤ) : itS G i 0 x = x := rfl

theorem itS_one_add (i k : ℕ) (x : ℤ) : itS G i (k + 1) x = itS G (i + 1) k (G i x) := rfl

theorem scan_aux (hQ : HMono Q)
    (hb : ∀ i < K, ∀ (x a1 a2 : ℤ) (m : Mem), Q m.heap →
      body.run (env ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [G i x]⟩ ∧
      body.work (env ++ [(i : ℤ), a1, a2, x]) m ≤ w) :
    ∀ (r i : ℕ) (m : Mem) (h : List ℤ) (x : ℤ), i + r = K → m.heap = h ++ [x] → Q m.heap →
      iterM (stepF env body) i r m = ⟨m.buf, m.heap ++ (List.range r).map (fun j => itS G i (j + 1) x)⟩ ∧
      iterW (stepF env body) (fun i m' => (withLast (env.length + 1) body).work (env ++ [(i : ℤ)]) m')
        i r m ≤ r * (w + 6)
  | 0, i, m, _, _, _, _, _ => by simp [iterM, iterW]
  | r + 1, i, m, h, x, hir, hm, hq => by
    obtain ⟨b1, b2⟩ := hb i (by omega) x ((h.length : ℤ) + 1) (h.length : ℤ) m hq
    have e : stepF env body i m = ⟨m.buf, m.heap ++ [G i x]⟩ := by rw [step_eq hm, b1]
    obtain ⟨c1, c2⟩ := scan_aux hQ hb r (i + 1) ⟨m.buf, m.heap ++ [G i x]⟩ m.heap (G i x) (by omega) rfl
      (hQ _ _ hq)
    refine ⟨?_, ?_⟩
    · show iterM (stepF env body) (i + 1) r (stepF env body i m) = _
      rw [e, c1]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc, List.singleton_append,
        Function.comp_def, itS_one_add, itS_zero]
    · show (withLast (env.length + 1) body).work (env ++ [(i : ℤ)]) m + 2 +
        iterW _ _ (i + 1) r (stepF env body i m) ≤ _
      rw [step_work hm, e, Nat.succ_mul]
      omega

theorem scan_fits_aux {Z : ℕ} (I : ℤ → Prop) (hQ : HMono Q)
    (hb : ∀ i < K, ∀ (x a1 a2 : ℤ) (m : Mem), Q m.heap →
      body.run (env ++ [(i : ℤ), a1, a2, x]) m = ⟨m.buf, m.heap ++ [G i x]⟩ ∧
      body.work (env ++ [(i : ℤ), a1, a2, x]) m ≤ w)
    (hI : ∀ i < K, ∀ x, I x → I (G i x))
    (hf : ∀ i < K, ∀ (x : ℤ) (m : Mem) (h : List ℤ), m.heap = h ++ [x] → Q m.heap → I x →
      m.heap.length + w < 2 ^ Z → body.Fits Z (env ++ [(i : ℤ), (h.length : ℤ) + 1, (h.length : ℤ), x]) m) :
    ∀ (r i : ℕ) (m : Mem) (h : List ℤ) (x : ℤ), i + r = K → m.heap = h ++ [x] → Q m.heap → I x →
      m.heap.length + r * (w + 6) < 2 ^ Z →
      iterF (stepF env body) (fun i m' => (withLast (env.length + 1) body).Fits Z (env ++ [(i : ℤ)]) m') i r m
  | 0, _, _, _, _, _, _, _, _, _ => trivial
  | r + 1, i, m, h, x, hir, hm, hq, hx, hZ => by
    obtain ⟨b1, -⟩ := hb i (by omega) x ((h.length : ℤ) + 1) (h.length : ℤ) m hq
    have e : stepF env body i m = ⟨m.buf, m.heap ++ [G i x]⟩ := by rw [step_eq hm, b1]
    have hlen : m.heap.length = h.length + 1 := by rw [hm]; simp
    rw [Nat.succ_mul] at hZ
    refine ⟨step_fits hm (by omega) (hf i (by omega) x m h hm hq hx (by omega)), ?_⟩
    rw [e]
    exact scan_fits_aux I hQ hb hI hf r (i + 1) _ m.heap (G i x) (by omega) rfl (hQ _ _ hq) (hI i (by omega) x hx)
      (by simp only [List.length_append, List.length_singleton]; omega)

end Scan

/-! ### Loops with the state at the top of the heap -/

/-- `k` steps of `F` from the counter `i`. -/
def itF {σ : Type} (F : ℕ → σ → σ) : ℕ → ℕ → σ → σ
  | _, 0, x => x
  | i, k + 1, x => itF F (i + 1) k (F i x)

theorem itF_succ {σ : Type} (F : ℕ → σ → σ) : ∀ (k i : ℕ) (x : σ), itF F i (k + 1) x = F (i + k) (itF F i k x)
  | 0, i, x => by simp [itF]
  | k + 1, i, x => by
    show itF F (i + 1) (k + 1) (F i x) = _
    rw [itF_succ F k (i + 1) (F i x), show i + 1 + k = i + (k + 1) by omega]
    rfl

section Top

variable {env : List ℤ} {body : LProg} {K w : ℕ} {Q : List ℤ → Prop} {σ : Type} {enc : σ → List ℤ}
  {F : ℕ → σ → σ} {P : ℕ → σ → Prop}

theorem top_aux (hQ : HMono Q)
    (hb : ∀ i < K, ∀ (x : σ) (m : Mem) (G : List ℤ), m.heap = G ++ enc x → Q m.heap → P i x →
      (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ∧
      (∃ G', (body.run (env ++ [(i : ℤ)]) m).heap = G' ++ enc (F i x)) ∧
      body.work (env ++ [(i : ℤ)]) m ≤ w ∧ P (i + 1) (F i x)) :
    ∀ (r i : ℕ) (m : Mem) (G : List ℤ) (x : σ), i + r = K → m.heap = G ++ enc x → Q m.heap → P i x →
      (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m).buf = m.buf ∧
      (∃ G', (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m).heap = G' ++ enc (itF F i r x)) ∧
      Q (iterM (fun i m' => body.run (env ++ [(i : ℤ)]) m') i r m).heap ∧
      iterW (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.work (env ++ [(i : ℤ)]) m') i r m ≤
        r * (w + 2) ∧ P (i + r) (itF F i r x)
  | 0, i, m, G, x, _, hm, hq, hx => ⟨rfl, ⟨G, hm⟩, hq, by simp [iterW], hx⟩
  | r + 1, i, m, G, x, hir, hm, hq, hx => by
    obtain ⟨b1, ⟨G', b2⟩, b3, b4⟩ := hb i (by omega) x m G hm hq hx
    have hq' : Q (body.run (env ++ [(i : ℤ)]) m).heap := by
      obtain ⟨t, ht⟩ := run_hprefix body (env ++ [(i : ℤ)]) m
      rw [ht]; exact hQ _ _ hq
    obtain ⟨c1, c2, c3, c4, c5⟩ := top_aux hQ hb r (i + 1) _ G' (F i x) (by omega) b2 hq' b4
    refine ⟨?_, c2, c3, ?_, ?_⟩
    · show (iterM _ (i + 1) r (body.run (env ++ [(i : ℤ)]) m)).buf = m.buf
      rw [c1, b1]
    · show body.work (env ++ [(i : ℤ)]) m + 2 + iterW _ _ (i + 1) r (body.run (env ++ [(i : ℤ)]) m) ≤ _
      rw [Nat.succ_mul]; omega
    · rw [show i + (r + 1) = i + 1 + r by omega]; exact c5

theorem top_fits_aux {Z : ℕ} (hQ : HMono Q)
    (hb : ∀ i < K, ∀ (x : σ) (m : Mem) (G : List ℤ), m.heap = G ++ enc x → Q m.heap → P i x →
      (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ∧
      (∃ G', (body.run (env ++ [(i : ℤ)]) m).heap = G' ++ enc (F i x)) ∧
      body.work (env ++ [(i : ℤ)]) m ≤ w ∧ P (i + 1) (F i x))
    (hf : ∀ i < K, ∀ (x : σ) (m : Mem) (G : List ℤ), m.heap = G ++ enc x → Q m.heap → P i x →
      m.heap.length + w < 2 ^ Z → m.buf.length + w < 2 ^ Z → body.Fits Z (env ++ [(i : ℤ)]) m) :
    ∀ (r i : ℕ) (m : Mem) (G : List ℤ) (x : σ), i + r = K → m.heap = G ++ enc x → Q m.heap → P i x →
      m.heap.length + r * (w + 2) < 2 ^ Z → m.buf.length + r * (w + 2) < 2 ^ Z →
      iterF (fun i m' => body.run (env ++ [(i : ℤ)]) m') (fun i m' => body.Fits Z (env ++ [(i : ℤ)]) m') i r m
  | 0, _, _, _, _, _, _, _, _, _, _ => trivial
  | r + 1, i, m, G, x, hir, hm, hq, hx, h1, h2 => by
    obtain ⟨b1, ⟨G', b2⟩, b3, b4⟩ := hb i (by omega) x m G hm hq hx
    have hq' : Q (body.run (env ++ [(i : ℤ)]) m).heap := by
      obtain ⟨t, ht⟩ := run_hprefix body (env ++ [(i : ℤ)]) m
      rw [ht]; exact hQ _ _ hq
    rw [Nat.succ_mul] at h1 h2
    have l2 := run_hlen_work body (env ++ [(i : ℤ)]) m
    simp only [iterF]
    refine ⟨hf i (by omega) x m G hm hq hx (by omega) (by omega), ?_⟩
    exact top_fits_aux hQ hb hf r (i + 1) _ G' (F i x) (by omega) b2 hq' b4 (by omega) (by rw [b1]; omega)

theorem top_loop {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : ∀ i < K, ∀ (x : σ) (m : Mem) (G : List ℤ), m.heap = G ++ enc x → Q m.heap → P i x →
      (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ∧
      (∃ G', (body.run (env ++ [(i : ℤ)]) m).heap = G' ++ enc (F i x)) ∧
      body.work (env ++ [(i : ℤ)]) m ≤ w ∧ P (i + 1) (F i x))
    {m : Mem} {G : List ℤ} {x : σ} (hm : m.heap = G ++ enc x) (hq : Q m.heap) (hx : P 0 x) :
    ((LProg.loop c body).run env m).buf = m.buf ∧
      (∃ G', ((LProg.loop c body).run env m).heap = G' ++ enc (itF F 0 K x)) ∧
      Q ((LProg.loop c body).run env m).heap ∧
      (LProg.loop c body).work env m ≤ 2 + K * (w + 2) ∧ P K (itF F 0 K x) := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := top_aux hQ hb K 0 m G x (by omega) hm hq hx
  simp only [LProg.run, LProg.work, hc]
  exact ⟨c1, c2, c3, by omega, by simpa using c5⟩

theorem top_loop_fits {Z : ℕ} {c : Atom} (hc : (c.ev env).toNat = K) (hQ : HMono Q)
    (hb : ∀ i < K, ∀ (x : σ) (m : Mem) (G : List ℤ), m.heap = G ++ enc x → Q m.heap → P i x →
      (body.run (env ++ [(i : ℤ)]) m).buf = m.buf ∧
      (∃ G', (body.run (env ++ [(i : ℤ)]) m).heap = G' ++ enc (F i x)) ∧
      body.work (env ++ [(i : ℤ)]) m ≤ w ∧ P (i + 1) (F i x))
    (hf : ∀ i < K, ∀ (x : σ) (m : Mem) (G : List ℤ), m.heap = G ++ enc x → Q m.heap → P i x →
      m.heap.length + w < 2 ^ Z → m.buf.length + w < 2 ^ Z → body.Fits Z (env ++ [(i : ℤ)]) m)
    {m : Mem} {G : List ℤ} {x : σ} (hm : m.heap = G ++ enc x) (hq : Q m.heap) (hx : P 0 x)
    (h1 : m.heap.length + K * (w + 2) < 2 ^ Z) (h2 : m.buf.length + K * (w + 2) < 2 ^ Z) :
    (LProg.loop c body).Fits Z env m := by
  simp only [LProg.Fits, hc]
  exact top_fits_aux hQ hb hf K 0 m G x (by omega) hm hq hx h1 h2

end Top

end W5aa

end LP

end IBC

end LinearQuerySynthesis
