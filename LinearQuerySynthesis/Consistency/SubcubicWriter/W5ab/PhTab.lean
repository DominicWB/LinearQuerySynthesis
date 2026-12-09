import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhKit
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhNum

set_option autoImplicit false

/-!
* `pt_bindN`, `pt_bindH`, `pt_hgetH`: binds and heap reads with their fit bounds;
* `pt_tab`: a program `hlen; push x₀; loop (body pushes cell i); out` (a recurrence on the heap);
* `tabP` (`min (2^u) M`, `u ≤ U`), `cntP` (`n.size` from that table), `preP` (`e`, `W` of a phase
  layout: `phaseBits s K t` and `(L+2).size + 2K + 3e + 10`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

/-! ## Binds and heap reads -/

section Helpers

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_bindN (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x N : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x) (hN : N.size ≤ Bb) (hxN : x ≤ N)
    (hT : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m hB _ _ _ _ => by
    have : x < 2 ^ Z := lt_of_le_of_lt hxN
      (lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) (hN.trans hB)))
    simpa using this)

theorem pt_bindH (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x) (hxH : ∀ m, Q m → x ≤ m.heap.length)
    (hT : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m _ _ hM hQ _ => by
    have : x < 2 ^ Z := lt_of_le_of_lt (hxH m hQ) hM.2.2.2
    simpa using this)

theorem pt_bindE (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x y : ℕ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x) (hxy : x ≤ y) (hy : (y : ℤ) ∈ L)
    (hT : PT body (L ++ [(x : ℤ)]) Q ob Wb Bb) : PT (.bind o a b body) L Q ob (1 + Wb) Bb :=
  pt_bind o a b ha hb hx hT (fun Z m _ hE _ _ _ => by
    have : x < 2 ^ Z := lt_of_le_of_lt hxy (envB_mem hE hy)
    simpa using this)

theorem pt_hgetH (aA : Atom) (haA : aA.WS L.length) {body : LProg} {a j : ℕ} {l : List ℤ} {ob : List ℤ}
    {Wb Bb : ℕ} (hQ : ∀ m, Q m → HeapAt m a l) (hidx : (aA.ev L).toNat = a + j) (hj : j < l.length)
    (hT : PT body (L ++ [l.getD j 0]) Q ob Wb Bb) : PT (.hget aA body) L Q ob (2 + Wb) Bb :=
  pt_hget aA haA (fun m hm => by rw [hidx]; exact (hQ m hm).2 j hj)
    (fun m hm => by rw [hidx]; have := (hQ m hm).1; omega) hT

theorem he_hgetH (aA : Atom) {body : LProg} {a j : ℕ} {l : List ℤ} {hs : List ℤ}
    (hQ : ∀ m, Q m → HeapAt m a l) (hidx : (aA.ev L).toNat = a + j) (hj : j < l.length)
    (e : HE body (L ++ [l.getD j 0]) Q hs) : HE (.hget aA body) L Q hs :=
  he_hget aA (fun m hm => by rw [hidx]; exact (hQ m hm).2 j hj) e

theorem heapAt_of_eq {m : Mem} {H l : List ℤ} (h : m.heap = H ++ l) : HeapAt m H.length l := by
  refine ⟨by rw [h]; simp, fun j hj => ?_⟩
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    ← List.getD_eq_getElem?_getD]

theorem flatMap_single_eq {α : Type} (f : ℕ → α) (n : ℕ) :
    (List.range n).flatMap (fun i => [f i]) = (List.range n).map f := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih]

theorem getD_range_map (f : ℕ → ℤ) {n j : ℕ} (hj : j < n) : ((List.range n).map f).getD j 0 = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

end Helpers

/-! ## A recurrence on the heap -/

section Tab

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_tab (hQ : HMono Q) (a0 : Atom) (ha0 : a0.WS (L.length + 1)) (cA : Atom)
    (hc : cA.WS (L.length + 1)) (hcB : cA.lmax = 0) {C : ℕ} (hC : ∀ h0 : ℕ, (cA.ev (L ++ [(h0 : ℤ)])).toNat = C)
    {body out : LProg} (hws : body.WS (L.length + 2)) (x0 : ℤ) (hx0 : ∀ h0 : ℕ, a0.ev (L ++ [(h0 : ℤ)]) = x0)
    (cell g : ℕ → List ℤ) (Wi : ℕ → ℕ) (Bb : ℕ) {o : List ℤ} {Wo Bo : ℕ}
    (hT : ∀ (H0 : List ℤ), ∀ i < C, PT body (L ++ [(H0.length : ℤ)] ++ [(i : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [x0] ++ (List.range i).flatMap cell) (g i) (Wi i) Bb)
    (hE : ∀ (H0 : List ℤ), ∀ i < C, HE body (L ++ [(H0.length : ℤ)] ++ [(i : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [x0] ++ (List.range i).flatMap cell) (cell i))
    (hO : ∀ h0 : ℕ, PT out (L ++ [(h0 : ℤ)]) (fun m => Q m ∧ HeapAt m h0 (x0 :: (List.range C).flatMap cell))
      o Wo Bo) :
    PT (.hlen (.seq (.push a0) (.seq (.loop cA body) out))) L Q ((List.range C).flatMap g ++ o)
      (1 + (2 + ((2 + ∑ i ∈ Finset.range C, (Wi i + 2)) + Wo))) (max a0.lmax (max Bb Bo)) := by
  refine pt_exists (R := fun H0 m => m.heap = H0) [] (fun H0 => ?_) (fun m _ => ⟨m.heap, rfl⟩)
  refine pt_hlen (x := (H0.length : ℤ)) (fun m hm => by rw [hm.2]) ?_
  have hS : StableM Q := hQ.stableM
  set L' := L ++ [(H0.length : ℤ)]
  have hL' : L'.length = L.length + 1 := by simp [L']
  have hpush : PT (.push a0) L' (fun m => Q m ∧ m.heap = H0) [] 2 a0.lmax :=
    pt_push a0 (by rw [hL']; exact ha0)
  have hloop := pt_rec (L := L') (Q := Q) hS cA (by rw [hL']; exact hc) hcB (hC H0.length)
    (by rw [hL']; exact hws) (H0 ++ [x0]) cell g Wi Bb (fun i hi => hT H0 i hi) (fun i hi => hE H0 i hi)
  have hpost := rec_post (L := L') hS cA (hC H0.length) (H0 ++ [x0]) cell (fun i hi => hE H0 i hi)
  have hout := hO H0.length
  refine pt_eq (pt_seqH hpush (pt_seqH hloop hout ?_) ?_) (by simp)
  · intro m hm
    obtain ⟨h1, h2⟩ := hpost m hm
    refine ⟨h1, ?_⟩
    have := heapAt_of_eq (m := (LProg.loop cA body).run L' m) (H := H0) (l := x0 :: (List.range C).flatMap cell)
      (by rw [h2]; simp)
    exact this
  · intro m hm
    refine ⟨hS m _ _ hm.1, ?_⟩
    show (m.heap ++ [a0.ev L']) = H0 ++ [x0]
    rw [hm.2, hx0]

end Tab

/-! ## Capped powers of two -/

/-- The table entry `min (2^u) M`. -/
def tabv (M u : ℕ) : ℕ := min (2 ^ u) M

def tabBody : LProg :=
  .bind .add (.var 2) (.var 3) (.hget (.var 4) (.bind .mul (.lit 2) (.var 5)
    (.bind .monus (.var 6) (.var 0) (.bind .monus (.var 6) (.var 7) (.push (.var 8))))))

def tabOut : LProg := .bind .add (.var 1) (.lit 1) (outHP.call 2 4 [.var 2, .var 3])

/-- **The capped powers** `min (2^u) M`, `u ≤ U` (parameters `[M, U]`). -/
def tabP : LProg := .hlen (.seq (.push (.lit 1)) (.seq (.loop (.var 1) tabBody) tabOut))

theorem tab_cells (M n : ℕ) (hM : 1 ≤ M) :
    (1 : ℤ) :: (List.range n).flatMap (fun i => [((tabv M (i + 1) : ℕ) : ℤ)]) =
      (List.range (n + 1)).map fun u => ((tabv M u : ℕ) : ℤ) := by
  rw [flatMap_single_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [tabv, Nat.min_eq_left hM, Function.comp_def]

theorem tab_val (M u : ℕ) : 2 * tabv M u - (2 * tabv M u - M) = tabv M (u + 1) := by
  unfold tabv; rw [← tab_succ]; omega

theorem tabBody_pt {Q : Mem → Prop} (M U : ℕ) (hM : 1 ≤ M) (H0 : List ℤ) (u : ℕ) :
    PT tabBody ([(M : ℤ), (U : ℤ)] ++ [(H0.length : ℤ)] ++ [(u : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [1] ++ (List.range u).flatMap (fun i => [((tabv M (i + 1) : ℕ) : ℤ)]))
      [] 12 (2 * M).size ∧
    HE tabBody ([(M : ℤ), (U : ℤ)] ++ [(H0.length : ℤ)] ++ [(u : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [1] ++ (List.range u).flatMap (fun i => [((tabv M (i + 1) : ℕ) : ℤ)]))
      [((tabv M (u + 1) : ℕ) : ℤ)] := by
  have hAt : ∀ m : Mem, (Q m ∧ m.heap = H0 ++ [1] ++ (List.range u).flatMap (fun i => [((tabv M (i + 1) : ℕ) : ℤ)])) →
      HeapAt m H0.length ((List.range (u + 1)).map fun v => ((tabv M v : ℕ) : ℤ)) := by
    intro m hm
    have := heapAt_of_eq (m := m) (H := H0) (l := (1 : ℤ) :: (List.range u).flatMap (fun i => [((tabv M (i + 1) : ℕ) : ℤ)]))
      (by rw [hm.2]; simp)
    rwa [tab_cells M u hM] at this
  have hlen : ∀ m : Mem, (Q m ∧ m.heap = H0 ++ [1] ++ (List.range u).flatMap (fun i => [((tabv M (i + 1) : ℕ) : ℤ)])) →
      H0.length + u + 1 = m.heap.length := by
    intro m hm; rw [hm.2]; simp [flatMap_single_eq]; omega
  have hread : ((List.range (u + 1)).map fun v => ((tabv M v : ℕ) : ℤ)).getD u 0 = ((tabv M u : ℕ) : ℤ) :=
    getD_range_map _ (by omega)
  have htv : tabv M u ≤ M := min_le_right _ _
  have htv1 : tabv M (u + 1) ≤ M := min_le_right _ _
  have hv := tab_val M u
  have hsz : (2 * M).size ≤ (2 * M).size := le_refl _
  unfold tabBody
  constructor
  · refine pt_mono (W := 1 + (2 + (1 + (1 + (1 + 2))))) ?_ (by norm_num) le_rfl
    refine pt_bindH .add (.var 2) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := H0.length + u)
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := hlen m hm; omega) ?_
    refine pt_hgetH (.var 4) (by simp [Atom.WS]) (a := H0.length) (j := u) hAt (by simp [Atom.ev]) (by simp) ?_
    rw [hread]
    refine pt_bindN .mul (.lit 2) (.var 5) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 2 * tabv M u) (N := 2 * M)
      (by simp [Atom.ev, Op.app]) hsz (by omega) ?_
    refine pt_bindN .monus (.var 6) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := 2 * tabv M u - M)
      (N := 2 * M) (by simp [Atom.ev, Op.app]; omega) hsz (by omega) ?_
    refine pt_bindN .monus (.var 6) (.var 7) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := tabv M (u + 1)) (N := 2 * M) (by simp [Atom.ev, Op.app]; omega) hsz (by omega) ?_
    exact pt_mono (pt_push (.var 8) (by simp [Atom.WS])) (by norm_num) (by simp [Atom.lmax])
  · refine he_bind .add (.var 2) (.var 3) (x := ((H0.length + u : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hgetH (.var 4) (a := H0.length) (j := u) hAt (by simp [Atom.ev]) (by simp) ?_
    rw [hread]
    refine he_bind .mul (.lit 2) (.var 5) (x := ((2 * tabv M u : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .monus (.var 6) (.var 0) (x := ((2 * tabv M u - M : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; omega) ?_
    refine he_bind .monus (.var 6) (.var 7) (x := ((tabv M (u + 1) : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; omega) ?_
    exact fun m _ => rfl

theorem tab_pt (M U : ℕ) (hM : 1 ≤ M) {Q : Mem → Prop} (hQ : HMono Q) :
    PT tabP [(M : ℤ), (U : ℤ)] Q (encL ((List.range (U + 1)).map (tabv M))) (21 * U + 20) (2 * M).size := by
  have hl := tab_cells M U hM
  have h := pt_tab (L := [(M : ℤ), (U : ℤ)]) hQ (.lit 1) (by simp [Atom.WS]) (.var 1) (by simp [Atom.WS]) rfl
    (C := U) (fun h0 => by simp [Atom.ev]) (body := tabBody) (out := tabOut)
    (by simp [tabBody, LProg.WS, Atom.WS]) 1 (fun _ => rfl)
    (fun i => [((tabv M (i + 1) : ℕ) : ℤ)]) (fun _ => []) (fun _ => 12) (2 * M).size
    (fun H0 i _ => (tabBody_pt (Q := Q) M U hM H0 i).1) (fun H0 i _ => (tabBody_pt (Q := Q) M U hM H0 i).2)
    (o := encL ((List.range (U + 1)).map (tabv M))) (Wo := 1 + (7 * (U + 1) + 2)) (Bo := 0) (fun h0 => ?_)
  · have h1 : 1 ≤ (2 * M).size := Nat.size_pos.2 (by omega)
    refine pt_mono (pt_eq h (by simp)) (by simp; omega) (by simp [Atom.lmax]; omega)
  · refine pt_bindH .add (.var 1) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := U + 1)
      (by simp [Atom.ev, Op.app]) (fun m hm => ?_) ?_
    · have := hm.2.1; simp [flatMap_single_eq] at this; omega
    · have := pt_call (L := [(M : ℤ), (U : ℤ), (h0 : ℤ), ((U + 1 : ℕ) : ℤ)])
        (Q := fun m => Q m ∧ HeapAt m h0 (1 :: (List.range U).flatMap fun i => [((tabv M (i + 1) : ℕ) : ℤ)]))
        (outH_twin ((List.range (U + 1)).map fun u => ((tabv M u : ℕ) : ℤ)) h0) [.var 2, .var 3] rfl
        (by simp [Atom.WS]) (fun m hm => ⟨by simp [argVals, Atom.ev], by rw [← hl]; exact hm.2⟩) (fun _ _ => rfl)
      exact pt_mono (pt_eq this (by simp [encL])) (by simp) (by simp [argsLmax, Atom.lmax])

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
