import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcEntry

set_option autoImplicit false

/-!
`ptr i`: the address of entry `i` (the end of the entries past the last one). `bodyP_pt`,
`bodyP_he`: one step at the invariant `Inv h₀ i` (the pointer to entry `i` on the heap top);
**`ecCore_pt`**: `ecCore` writes `nos.flatMap entOut` with work at most
`4 + 11 Lin + Σ wEnt` (`wEnt` at most `24 + wLook`), from any memory holding the entries at `a`, the
table index at `aI` and the rows.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-! ### Lists indexed by a range, again -/

theorem flatMap_range_opt {α β : Type} (f : α → List β) :
    ∀ (l : List α) (N : ℕ), l.length ≤ N → (List.range N).flatMap (fun i => (l[i]?).elim [] f) = l.flatMap f
  | [], N, _ => by simp
  | x :: l, N, h => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getElem?_cons_zero, Option.elim_some, List.getElem?_cons_succ]
    rw [flatMap_range_opt f l N' (by simp at h; omega)]

theorem sum_range_opt {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (N : ℕ), l.length ≤ N → ∑ i ∈ Finset.range N, (l[i]?).elim 0 f = (l.map f).sum
  | [], N, _ => by simp
  | x :: l, N, h => by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at h; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some, List.map_cons,
      List.sum_cons]
    rw [sum_range_opt f l N' (by simp at h; omega)]; omega

/-! ### The entries on the heap -/

section Heap

variable {T : Type} (tg : T → ℤ)

theorem length_encNU_ge (o : NOp T) : 3 ≤ (encNU tg o).length := by
  rw [length_encNU]; omega

theorem length_encNLU_ge : ∀ l : List (NOp T), 3 * l.length ≤ (encNLU tg l).length
  | [] => by simp [encNLU]
  | o :: l => by
    have := length_encNU_ge tg o
    have := length_encNLU_ge l
    simp only [encNLU, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    omega

theorem encNLU_append (l₁ l₂ : List (NOp T)) : encNLU tg (l₁ ++ l₂) = encNLU tg l₁ ++ encNLU tg l₂ :=
  List.flatMap_append

theorem encNLU_take_succ (l : List (NOp T)) {i : ℕ} (hi : i < l.length) :
    encNLU tg (l.take (i + 1)) = encNLU tg (l.take i) ++ encNU tg l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, encNLU_append]
  simp [encNLU]

theorem encNLU_take_of_le (l : List (NOp T)) {i : ℕ} (hi : l.length ≤ i) : l.take i = l :=
  List.take_of_length_le hi

theorem heapAt_entry {m : Mem} {a : ℕ} {l : List (NOp T)} (h : HeapAt m a (encNLU tg l)) {i : ℕ}
    (hi : i < l.length) : HeapAt m (a + (encNLU tg (l.take i)).length) (encNU tg l[i]) := by
  rw [← List.take_append_drop (i + 1) l, encNLU_append, encNLU_take_succ tg l hi] at h
  exact heapAt_drop (heapAt_take h)

theorem ptr_lt_iff (l : List (NOp T)) (i : ℕ) :
    (encNLU tg (l.take i)).length < (encNLU tg l).length ↔ i < l.length := by
  constructor
  · intro h
    by_contra h'
    rw [encNLU_take_of_le l (by omega)] at h
    exact lt_irrefl _ h
  · intro h
    have e : encNLU tg l = encNLU tg (l.take i) ++ encNLU tg (l.drop i) := by
      rw [← encNLU_append, List.take_append_drop]
    have := length_encNLU_ge tg (l.drop i)
    rw [e, List.length_append]
    simp only [List.length_drop] at this
    omega

end Heap

/-! ### The data of the loop -/

section Data

variable {T : Type}

/-- The tag numbers as integers. -/
def encT (tg : T → ℕ) : T → ℤ := fun t => (tg t : ℤ)

/-- **The output of one entry.** -/
def entOut (tg : T → ℕ) (K cW resp : ℕ) (rows : ℕ → List (ℕ × ℕ)) : NOp T → List ℤ
  | .g e => encG e ++ [0]
  | .look t tgt => lookV K cW (cW + K) resp (rows (tg t)) tgt

/-- **The work of one entry.** -/
def wEnt (tg : T → ℕ) (K : ℕ) (rows : ℕ → List (ℕ × ℕ)) : NOp T → ℕ
  | .g _ => 24
  | .look t _ => 24 + wLook K (rows (tg t)).length

/-- The address of entry `i`. -/
def ptr (tg : T → ℕ) (a : ℕ) (nos : List (NOp T)) (i : ℕ) : ℕ := a + (encNLU (encT tg) (nos.take i)).length

/-- **The stable facts of the memory**: the entries at `a`, the table index at `aI`, the rows; each
lookup has `K` targets, a tag code below `nT` and a row on wires below `resp`. -/
structure EcOK (tg : T → ℕ) (nos : List (NOp T)) (a K cW resp aI nT : ℕ) (st : ℕ → ℕ)
    (rows : ℕ → List (ℕ × ℕ)) (Q : Mem → Prop) : Prop where
  hS : StableM Q
  hIn : ∀ m, Q m → HeapAt m a (encNLU (encT tg) nos)
  hI : ∀ m, Q m → HeapAt m aI (encIdx nT st rows)
  hR : ∀ m, Q m → ∀ c < nT, HeapAt m (st c) (encRow (rows c))
  hLk : ∀ t tgt, NOp.look t tgt ∈ nos → tgt.length = K ∧ tg t < nT ∧ ∀ q ∈ rows (tg t), cW + K + q.1 < resp
  hKr : cW + K ≤ resp

/-- **The invariant of step `i`**: the stable facts, `h₀ + 1 + i` heap cells, the pointer to entry `i`
on the heap top. -/
def Inv (tg : T → ℕ) (nos : List (NOp T)) (a h₀ : ℕ) (Q : Mem → Prop) (i : ℕ) (m : Mem) : Prop :=
  Q m ∧ m.heap.length = h₀ + 1 + i ∧ m.heap.getD (h₀ + i) 0 = (ptr tg a nos i : ℤ)

end Data

/-! ### One step -/

section Step

variable {T : Type} {tg : T → ℕ} {nos : List (NOp T)} {a K cW resp aI nT : ℕ} {st : ℕ → ℕ}
  {rows : ℕ → List (ℕ × ℕ)} {Q : Mem → Prop}

theorem ecArgs_length (a Lin K cW resp aI : ℕ) : (ecArgs a Lin K cW resp aI).length = 7 := rfl

theorem ptr_succ {i : ℕ} (hi : i < nos.length) :
    ptr tg a nos (i + 1) = ptr tg a nos i + (encNU (encT tg) nos[i]).length := by
  unfold ptr; rw [encNLU_take_succ _ _ hi, List.length_append]; omega

theorem ptr_end {i : ℕ} (hi : nos.length ≤ i) : ptr tg a nos i = a + (encNLU (encT tg) nos).length := by
  unfold ptr; rw [encNLU_take_of_le _ hi]

theorem bodyP_pt (W : EcOK tg nos a K cW resp aI nT st rows Q) (h₀ i : ℕ) :
    PT bodyP (ecArgs a (encNLU (encT tg) nos).length K cW resp aI ++ [(i : ℤ)]) (Inv tg nos a h₀ Q i)
      ((nos[i]?).elim [] (entOut tg K cW resp rows)) (7 + (nos[i]?).elim 2 (wEnt tg K rows)) 4 := by
  set Lin := (encNLU (encT tg) nos).length with hLin
  set P := ecArgs a Lin K cW resp aI ++ [(i : ℤ)] with hP
  have lP : P.length = 8 := rfl
  have hIn := W.hIn
  unfold bodyP
  refine pt_mono (W := 1 + (1 + (2 + (1 + (1 + (1 + (nos[i]?).elim 2 (wEnt tg K rows))))))) (B := 4) ?_
    (by omega) le_rfl
  refine pt_hlen (x := ((h₀ + 1 + i : ℕ) : ℤ)) (fun m hm => by rw [hm.2.1]) ?_
  refine pt_bind .sub (v 8) (c 1) (by show _ < _; simp [lP]) trivial (x := ((h₀ + i : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, g0 lP]; push_cast; ring) ?_ ?hv9
  case hv9 =>
    intro Z m _ _ hM hq _
    exact natLt hM (by rw [hq.2.1]; omega)
  refine pt_hget (v 9) (by show _ < _; simp [lP]) (x := (ptr tg a nos i : ℤ)) (fun m hm => ?_)
    (fun m hm => ?_) ?_
  · simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)]).length = 9), Int.toNat_natCast]
    exact hm.2.2
  · simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)]).length = 9), Int.toNat_natCast]
    rw [hm.2.1]; omega
  refine pt_bind .add (v 0) (v 1) (by show _ < _; simp [lP]) (by show _ < _; simp [lP])
    (x := ((a + Lin : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, hP, ecArgs]
        push_cast; rfl) ?_ ?hv11
  case hv11 =>
    intro Z m _ _ hM hq _
    exact natLe hM (hIn m hq.1).1
  by_cases hi : i < nos.length
  · -- an entry
    have hlt : ptr tg a nos i < a + Lin := by
      unfold ptr; have := (ptr_lt_iff (encT tg) nos i).2 hi; omega
    refine pt_bind .lt (v 10) (v 11) (by show _ < _; simp [lP]) (by show _ < _; simp [lP]) (x := 1)
      (by simp only [Op.app, Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
          simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
          rw [ite_eq_left_iff.2 (fun h => absurd (by exact_mod_cast hlt) h)]) ?_
      (fun _ _ hB _ _ _ _ => one_natAbs_lt hB)
    rw [List.getElem?_eq_getElem hi, Option.elim_some, Option.elim_some]
    refine pt_iteT (v 12) (by show _ < _; simp [lP])
      (by simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++
            [(ptr tg a nos i : ℤ)] ++ [((a + Lin : ℕ) : ℤ)]).length = 12)]; decide) ?_
      (by show _ < _; simp [lP])
    have lQ : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++ [(ptr tg a nos i : ℤ)] ++
        [((a + Lin : ℕ) : ℤ)] ++ [1]).length = 13 := by simp [lP]
    have rP : ∀ j < 7, (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++ [(ptr tg a nos i : ℤ)] ++
        [((a + Lin : ℕ) : ℤ)] ++ [1]).getD j 0 = (ecArgs a Lin K cW resp aI).getD j 0 := fun j hj => by
      simp only [List.append_assoc, hP]
      exact getD_append_lt (by simp [ecArgs]; omega)
    have r10 : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++ [(ptr tg a nos i : ℤ)] ++
        [((a + Lin : ℕ) : ℤ)] ++ [1]).getD 10 0 = (ptr tg a nos i : ℤ) := by
      simp only [getD_snoc, lP, List.length_append, List.length_singleton]
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
    obtain ⟨o, hO⟩ : ∃ o, nos[i] = o := ⟨_, rfl⟩
    have hE : ∀ m, Q m → HeapAt m (ptr tg a nos i) (encNU (encT tg) o) := fun m hm => by
      have := heapAt_entry (encT tg) (hIn m hm) hi; rw [hO] at this; exact this
    have hmem : o ∈ nos := hO ▸ List.getElem_mem hi
    rw [hO]
    cases o with
    | g e =>
      exact pt_weak (recP_gate_pt lQ r10 hE W.hS) (fun m hm => hm.1)
    | look t tgt =>
      obtain ⟨htl, hc, hrow⟩ := W.hLk t tgt hmem
      exact pt_weak (recP_look_pt lQ (rP 2 (by norm_num)) (rP 3 (by norm_num)) (rP 4 (by norm_num))
        (rP 5 (by norm_num)) (rP 6 (by norm_num)) r10 hE htl hc W.hKr hrow W.hS W.hI
        (fun m hm => W.hR m hm _ hc)) (fun m hm => hm.1)
  · -- past the end
    have heq : ptr tg a nos i = a + Lin := ptr_end (by omega)
    refine pt_bind .lt (v 10) (v 11) (by show _ < _; simp [lP]) (by show _ < _; simp [lP]) (x := 0)
      (by simp only [Op.app, Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
          simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, heq, lt_self_iff_false]) ?_
      (fun Z _ _ _ _ _ _ => zero_natAbs_lt Z)
    rw [List.getElem?_eq_none (by omega), Option.elim_none, Option.elim_none]
    refine pt_iteF (v 12) (by show _ < _; simp [lP])
      (by simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++
            [(ptr tg a nos i : ℤ)] ++ [((a + Lin : ℕ) : ℤ)]).length = 12)]) ?_
      (by simp [recP, gateP, lookP, lookB, swB, cvB, hlB, revIdx, outs, swT, xT, LProg.WS, Atom.WS, lP])
    exact pt_mono (pt_push (v 10) (by show _ < _; simp [lP])) le_rfl (by simp [Atom.lmax])

theorem bodyP_he (W : EcOK tg nos a K cW resp aI nT st rows Q) (h₀ i : ℕ) :
    HE bodyP (ecArgs a (encNLU (encT tg) nos).length K cW resp aI ++ [(i : ℤ)]) (Inv tg nos a h₀ Q i)
      [(ptr tg a nos (i + 1) : ℤ)] := by
  set Lin := (encNLU (encT tg) nos).length with hLin
  set P := ecArgs a Lin K cW resp aI ++ [(i : ℤ)] with hP
  have lP : P.length = 8 := rfl
  have hIn := W.hIn
  unfold bodyP
  refine he_hlen (x := ((h₀ + 1 + i : ℕ) : ℤ)) (fun m hm => by rw [hm.2.1]) ?_
  refine he_bind .sub (v 8) (c 1) (x := ((h₀ + i : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, g0 lP]; push_cast; ring) ?_
  refine he_hget (v 9) (x := (ptr tg a nos i : ℤ)) (fun m hm => ?_) ?_
  · simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)]).length = 9), Int.toNat_natCast]
    exact hm.2.2
  refine he_bind .add (v 0) (v 1) (x := ((a + Lin : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
        simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, hP, ecArgs]
        push_cast; rfl) ?_
  by_cases hi : i < nos.length
  · have hlt : ptr tg a nos i < a + Lin := by
      unfold ptr; have := (ptr_lt_iff (encT tg) nos i).2 hi; omega
    refine he_bind .lt (v 10) (v 11) (x := 1)
      (by simp only [Op.app, Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
          simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
          rw [ite_eq_left_iff.2 (fun h => absurd (by exact_mod_cast hlt) h)]) ?_
    refine he_iteT (v 12)
      (by simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++
            [(ptr tg a nos i : ℤ)] ++ [((a + Lin : ℕ) : ℤ)]).length = 12)]; decide) ?_
    have lQ : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++ [(ptr tg a nos i : ℤ)] ++
        [((a + Lin : ℕ) : ℤ)] ++ [1]).length = 13 := by simp [lP]
    have r10 : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++ [(ptr tg a nos i : ℤ)] ++
        [((a + Lin : ℕ) : ℤ)] ++ [1]).getD 10 0 = (ptr tg a nos i : ℤ) := by
      simp only [getD_snoc, lP, List.length_append, List.length_singleton]
      simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte]
    rw [ptr_succ hi]
    obtain ⟨o, hO⟩ : ∃ o, nos[i] = o := ⟨_, rfl⟩
    have hE : ∀ m, Q m → HeapAt m (ptr tg a nos i) (encNU (encT tg) o) := fun m hm => by
      have := heapAt_entry (encT tg) (hIn m hm) hi; rw [hO] at this; exact this
    rw [hO]
    cases o with
    | g e =>
      refine he_eq (he_weak (recP_gate_he lQ r10 hE W.hS) (fun m hm => hm.1)) ?_
      rw [show (encNU (encT tg) (NOp.g e : NOp T)).length = 3 by
        show (encG e).length = 3; rw [encG_eq]; rfl]
    | look t tgt =>
      refine he_eq (he_weak (recP_look_he lQ r10 hE W.hS) (fun m hm => hm.1)) ?_
      rw [length_encNU]; push_cast; ring_nf
  · have heq : ptr tg a nos i = a + Lin := ptr_end (by omega)
    have heq' : ptr tg a nos (i + 1) = a + Lin := ptr_end (by omega)
    refine he_bind .lt (v 10) (v 11) (x := 0)
      (by simp only [Op.app, Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
          simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, heq, lt_self_iff_false]) ?_
    refine he_iteF (v 12)
      (by simp only [Atom.ev, g0 (by simp [lP] : (P ++ [((h₀ + 1 + i : ℕ) : ℤ)] ++ [((h₀ + i : ℕ) : ℤ)] ++
            [(ptr tg a nos i : ℤ)] ++ [((a + Lin : ℕ) : ℤ)]).length = 12)]) ?_
    refine he_eq (he_push (v 10)) ?_
    simp only [Atom.ev, getD_snoc, lP, List.length_append, List.length_singleton]
    simp only [Nat.reduceAdd, Nat.reduceEqDiff, reduceIte, heq, heq']

/-- **The twin of `ecCore`.** -/
theorem ecCore_pt (W : EcOK tg nos a K cW resp aI nT st rows Q) :
    PT ecCore (ecArgs a (encNLU (encT tg) nos).length K cW resp aI) Q
      (nos.flatMap (entOut tg K cW resp rows))
      (4 + 11 * (encNLU (encT tg) nos).length + (nos.map (wEnt tg K rows)).sum) 4 := by
  set Lin := (encNLU (encT tg) nos).length with hLin
  have hnL : nos.length ≤ Lin := by have := length_encNLU_ge (encT tg) nos; omega
  have lP : (ecArgs a Lin K cW resp aI).length = 7 := rfl
  refine pt_exists (R := fun h₀ m => m.heap.length = h₀) 0 (fun h₀ => ?_) (fun m _ => ⟨_, rfl⟩)
  have hloop := pt_loopS (L := ecArgs a Lin K cW resp aI) (v 1) (by show _ < _; simp [lP]) rfl
    (C := Lin) (by simp [Atom.ev, ecArgs]) (body := bodyP)
    (by simpa using (bodyP_pt W h₀ 0).ws) (Inv tg nos a h₀ Q)
    (fun i : ℕ => (nos[i]?).elim [] (entOut tg K cW resp rows))
    (fun i : ℕ => 7 + (nos[i]?).elim 2 (wEnt tg K rows)) 4
    (fun i _ => bodyP_pt W h₀ i) (fun i _ m hm => ?_)
  · refine pt_mono (pt_eq (pt_seqP (pt_push (v 0) (by show _ < _; simp [lP])) (fun m hm => ?_) hloop) ?_) ?_
      (by simp [Atom.lmax])
    · refine ⟨W.hS m _ _ hm.1, ?_, ?_⟩
      · show (m.heap ++ [_]).length = _; simp [hm.2]
      · show (m.heap ++ [_]).getD (h₀ + 0) 0 = _
        rw [Nat.add_zero, ← hm.2, getD_snoc_eq]
        simp [ptr, Atom.ev, ecArgs, encNLU]
    · rw [List.nil_append, flatMap_range_opt _ nos Lin hnL]
    · have hs : ∀ i : ℕ, (nos[i]?).elim 2 (wEnt tg K rows) ≤ 2 + (nos[i]?).elim 0 (wEnt tg K rows) := fun i => by
        cases nos[i]? <;> simp
      have key : ∑ i ∈ Finset.range Lin, (7 + (nos[i]?).elim 2 (wEnt tg K rows) + 2) ≤
          ∑ i ∈ Finset.range Lin, (11 + (nos[i]?).elim 0 (wEnt tg K rows)) :=
        Finset.sum_le_sum (fun i _ => by have := hs i; omega)
      have e2 : ∑ i ∈ Finset.range Lin, (11 + (nos[i]?).elim 0 (wEnt tg K rows)) =
          11 * Lin + (nos.map (wEnt tg K rows)).sum := by
        rw [Finset.sum_add_distrib, sum_range_opt _ nos Lin hnL]; simp [Nat.mul_comm]
      omega
  · have e := bodyP_he W h₀ i m hm
    refine ⟨W.hS m _ _ hm.1, by rw [e, List.length_append, hm.2.1]; simp; omega, ?_⟩
    rw [e, show h₀ + (i + 1) = m.heap.length by rw [hm.2.1]; omega, getD_snoc_eq]

end Step

end TW5

end LP

end IBC

end LinearQuerySynthesis

