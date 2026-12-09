import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.Kit

set_option autoImplicit false

/-!
Provides `portB`, `portB_pt`, `portLoop_pt`, and `portLoop_pt'` for mapping heap-stored output
wires through `WiredProduct.port base n` (`base + min x n`), consumed by `quotRefs_twin_pf` and
`remPins_twin_pf` in `SubcubicWriter/W5u/CompRefs2.lean`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC HornerTwin OracleRecords RecordRoot

/-! ## The length of a twin's output -/

theorem twin_out_len {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hk : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  have h2 := h.work xs m hk hp
  rw [h.run xs m hk hp, List.length_append] at h1
  omega

theorem encGtL_len (gs : List Gt) : (encGtL gs).length = 3 * gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [encGtL, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih]; cases g <;> simp [encGt] <;> ring

theorem heapAt_encL_get {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ}
    (hj : j < l.length) : m.heap.getD (a + j) 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  rw [h.2 j (by simpa [encL] using hj)]
  simp [encL, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem heapAt_encL_lt' {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ}
    (hj : j < l.length) : a + j < m.heap.length := by
  have := h.1; simp [encL] at this; omega

/-! ## Writing `base + min x n` for the first `c` wires of a heap list -/

/-- The loop body at the environment `E ++ [t]` (`E` of length `k`): read wire `t` of the list at the
address in variable `iA`, write `base + min x n` (`base`, `n` in variables `iB`, `iN`). -/
def portB (k iA iN iB : ℕ) : LProg :=
  .bind .add (.var iA) (.var k) (.hget (.var (k + 1)) (.bind .monus (.var (k + 2)) (.var iN)
    (.bind .monus (.var (k + 2)) (.var (k + 3)) (.bind .add (.var iB) (.var (k + 4)) (outs [.var (k + 5)])))))

theorem getD_app_len (E l : List ℤ) (j : ℕ) : (E ++ l).getD (E.length + j) 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

theorem getD_app_zero (E l : List ℤ) : (E ++ l).getD E.length 0 = l.getD 0 0 := by
  simpa using getD_app_len E l 0

theorem getD_mem' {l : List ℤ} {j : ℕ} (h : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem heap_val_lt {Z : ℕ} {m : Mem} (hM : MemB Z m) {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l))
    {j : ℕ} (hj : j < l.length) : l.getD j 0 < 2 ^ Z := by
  have h3 := hM.2.1 _ (getD_mem' (heapAt_encL_lt' h hj))
  rw [heapAt_encL_get h hj] at h3; simpa using h3

theorem portB_pt (E : List ℤ) (iA iN iB : ℕ) (hA : iA < E.length) (hN : iN < E.length)
    (hB : iB < E.length) (a n base : ℕ) (ea : E.getD iA 0 = a) (en : E.getD iN 0 = n)
    (eb : E.getD iB 0 = base) (l : List ℕ) (Q : Mem → Prop) (hQ : ∀ m, Q m → HeapAt m a (encL l))
    (t : ℕ) (ht : t < l.length) (Bb : ℕ) (hBb : ∀ Z, Bb ≤ Z → base + n < 2 ^ Z) :
    PT (portB E.length iA iN iB) (E ++ [(t : ℤ)]) Q [((base + min (l.getD t 0) n : ℕ) : ℤ)] 12 Bb := by
  have ga : ∀ l' : List ℤ, (E ++ l').getD iA 0 = a := fun l' => by rw [getD_append_lt hA, ea]
  have gn : ∀ l' : List ℤ, (E ++ l').getD iN 0 = n := fun l' => by rw [getD_append_lt hN, en]
  have gb : ∀ l' : List ℤ, (E ++ l').getD iB 0 = base := fun l' => by rw [getD_append_lt hB, eb]
  have gi : ∀ (l' : List ℤ) (j : ℕ), (E ++ l').getD (E.length + j) 0 = l'.getD j 0 :=
    fun l' j => getD_app_len E l' j
  have g0 : ∀ l' : List ℤ, (E ++ l').getD E.length 0 = l'.getD 0 0 := fun l' => getD_app_zero E l'
  set x := l.getD t 0 with hx
  refine pt_mono (W := 1 + (2 + (1 + (1 + (1 + 2))))) ?_ (by norm_num) le_rfl
  refine pt_bind .add (.var iA) (.var E.length) (by simp only [Atom.WS, List.length_append, List.length_singleton]; omega) (by simp [Atom.WS])
    (x := ((a + t : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, ga, g0, List.getD_cons_zero]; push_cast; ring)
    ?_ (fun Z m _ _ _ hq h2 => ?_)
  rotate_left
  · have := heapAt_encL_lt' (hQ m hq) ht; simp; omega
  refine pt_hget (.var (E.length + 1)) (by simp [Atom.WS]) (x := ((x : ℕ) : ℤ))
    (fun m hq => ?_) (fun m hq => ?_) ?_
  · simp only [Atom.ev, List.append_assoc, List.singleton_append, gi, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL_get (hQ m hq) ht
  · simp only [Atom.ev, List.append_assoc, List.singleton_append, gi, List.getD_cons_succ,
      List.getD_cons_zero, Int.toNat_natCast]
    exact heapAt_encL_lt' (hQ m hq) ht
  refine pt_bind .monus (.var (E.length + 2)) (.var iN) (by simp [Atom.WS]) (by simp only [Atom.WS, List.length_append, List.length_cons, List.length_nil]; omega)
    (x := ((x - n : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.append_assoc, List.nil_append,
      List.cons_append, List.nil_append, gi, gn, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
    (fun Z m _ _ hM hq _ => ?_)
  rotate_left
  · have := heap_val_lt hM (hQ m hq) ht; simp; omega
  refine pt_bind .monus (.var (E.length + 2)) (.var (E.length + 3)) (by simp [Atom.WS]) (by simp [Atom.WS])
    (x := ((min x n : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.append_assoc, List.nil_append,
      List.cons_append, List.nil_append, gi, List.getD_cons_succ, List.getD_cons_zero]; omega) ?_
    (fun Z m _ _ hM hq _ => ?_)
  rotate_left
  · have := heap_val_lt hM (hQ m hq) ht; simp; omega
  refine pt_bind .add (.var iB) (.var (E.length + 4)) (by simp only [Atom.WS, List.length_append, List.length_cons, List.length_nil]; omega) (by simp [Atom.WS])
    (x := ((base + min x n : ℕ) : ℤ)) (by simp only [Atom.ev, Op.app, List.append_assoc,
      List.cons_append, List.nil_append, gi, gb, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring) ?_
    (fun Z m hZ _ _ _ _ => ?_)
  rotate_left
  · have := hBb Z hZ; simp; omega
  exact pt_mono (pt_eq (pt_outs [.var (E.length + 5)] (by simp [Atom.WS]))
    (by simp only [List.map_cons, List.map_nil, Atom.ev, List.append_assoc, List.nil_append,
      List.cons_append, List.nil_append, gi, List.getD_cons_succ, List.getD_cons_zero])) (by simp) (by simp [argsLmax, Atom.lmax])

theorem flatMap_range_single (c : ℕ) (f : ℕ → ℤ) :
    (List.range c).flatMap (fun t => [f t]) = (List.range c).map f := by
  induction c with
  | zero => rfl
  | succ c ih => simp [List.range_succ, List.flatMap_append, ih]

theorem take_map_eq (l : List ℕ) (p : ℕ → ℕ) (c : ℕ) (hc : c ≤ l.length) :
    encL ((l.map p).take c) = (List.range c).map fun t => ((p (l.getD t 0) : ℕ) : ℤ) := by
  apply List.ext_getElem (by simp [encL]; omega)
  intro t h1 h2
  simp only [encL, List.getElem_map, List.getElem_take, List.getElem_range]
  rw [List.getD_eq_getElem _ _ (by simp at h2; omega)]

theorem portLoop_pt (E : List ℤ) (iA iN iB iC : ℕ) (hA : iA < E.length) (hN : iN < E.length)
    (hB : iB < E.length) (hC : iC < E.length) (a n base c : ℕ) (ea : E.getD iA 0 = a)
    (en : E.getD iN 0 = n) (eb : E.getD iB 0 = base) (ec : E.getD iC 0 = c) (l : List ℕ)
    (Q : Mem → Prop) (hS : StableM Q) (hQ : ∀ m, Q m → HeapAt m a (encL l)) (hc : c ≤ l.length)
    (Bb : ℕ) (hBb : ∀ Z, Bb ≤ Z → base + n < 2 ^ Z) :
    PT (.loop (.var iC) (portB E.length iA iN iB)) E Q
      (encL ((l.map (WiredProduct.port base n)).take c)) (2 + 14 * c) Bb := by
  have h := pt_loop (.var iC) (by simp [Atom.WS]; omega) rfl (C := c) (by simp only [Atom.ev, ec, Int.toNat_natCast]) hS
    (by simp [portB, outs, LProg.WS, Atom.WS]; omega)
    (fun t => [((base + min (l.getD t 0) n : ℕ) : ℤ)]) (fun _ => 12) Bb
    (fun t ht => portB_pt E iA iN iB hA hN hB a n base ea en eb l Q hQ t (by omega) Bb hBb)
  refine pt_mono (pt_eq h ?_) ?_ le_rfl
  · rw [flatMap_range_single, take_map_eq l _ c hc]
    rfl
  · simp [Finset.sum_const, Finset.card_range]; omega

/-- `portLoop_pt` with the environment length as a numeral. -/
theorem portLoop_pt' (E : List ℤ) (k iA iN iB iC : ℕ) (hk : E.length = k) (hA : iA < E.length)
    (hN : iN < E.length) (hB : iB < E.length) (hC : iC < E.length) (a n base c : ℕ)
    (ea : E.getD iA 0 = a) (en : E.getD iN 0 = n) (eb : E.getD iB 0 = base) (ec : E.getD iC 0 = c)
    (l : List ℕ) (Q : Mem → Prop) (hS : StableM Q) (hQ : ∀ m, Q m → HeapAt m a (encL l))
    (hc : c ≤ l.length) (Bb : ℕ) (hBb : ∀ Z, Bb ≤ Z → base + n < 2 ^ Z) :
    PT (.loop (.var iC) (portB k iA iN iB)) E Q
      (encL ((l.map (WiredProduct.port base n)).take c)) (2 + 14 * c) Bb := by
  subst hk; exact portLoop_pt E iA iN iB iC hA hN hB hC a n base c ea en eb ec l Q hS hQ hc Bb hBb

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
