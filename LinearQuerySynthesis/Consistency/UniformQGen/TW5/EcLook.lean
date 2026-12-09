import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcProg

set_option autoImplicit false

/-!
`swB_pt`, `hlB_pt`, `cvB_pt`, and `revIdx_pt` (helper twins for the lookup stages; the full lookup
theorem `lookB_pt` is proved downstream in `TW5/EcLookB.lean`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen Refined.RS.GenA2 Elem NumL

/-! ### Reading the levels and the heap -/

theorem g1 {L : List ℤ} {x : ℤ} {d j : ℕ} (hL : L.length = d) (h : j < d) :
    (L ++ [x]).getD j 0 = L.getD j 0 := getD_append_lt (by omega)

theorem g0 {L : List ℤ} {x : ℤ} {d : ℕ} (hL : L.length = d) : (L ++ [x]).getD d 0 = x := by
  subst hL; exact getD_snoc_eq L x

theorem natLt {Z n : ℕ} {m : Mem} (hM : MemB Z m) (h : n < m.heap.length) : ((n : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; exact lt_trans h hM.2.2.2

theorem natLe {Z n : ℕ} {m : Mem} (hM : MemB Z m) (h : n ≤ m.heap.length) : ((n : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; exact lt_of_le_of_lt h hM.2.2.2

theorem envLt {Z : ℕ} {L : List ℤ} (hE : EnvB Z L) {j n : ℕ} (h : L.getD j 0 = n) : n < 2 ^ Z := by
  have := getD_lt_of hE j
  rw [h, Int.natAbs_natCast] at this
  exact this

theorem envPre {Z : ℕ} {L R : List ℤ} (h : EnvB Z (L ++ R)) : EnvB Z L :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem heapLt {Z : ℕ} {m : Mem} (hM : MemB Z m) (j : ℕ) {n : ℕ} (h : m.heap.getD j 0 = n) : n < 2 ^ Z := by
  have := getD_lt_of hM.2.1 j
  rw [h, Int.natAbs_natCast] at this
  exact this

theorem length_encRow (row : List (ℕ × ℕ)) : (encRow row).length = 2 * row.length := by
  induction row with
  | nil => rfl
  | cons q row ih => simp [encRow, List.flatMap_cons] at ih ⊢; omega

theorem encRow_getD (row : List (ℕ × ℕ)) :
    ∀ j < row.length, (encRow row).getD (2 * j) 0 = ((row.getD j (0, 0)).1 : ℤ) ∧
      (encRow row).getD (2 * j + 1) 0 = ((row.getD j (0, 0)).2 : ℤ) := by
  induction row with
  | nil => intro j h; simp at h
  | cons q row ih =>
    intro j hj
    rcases j with _ | j
    · simp [encRow]
    · have := ih j (by simpa using hj)
      have hA : ∀ (x y : ℤ) (R : List ℤ) (i : ℕ), ([x, y] ++ R).getD (i + 2) 0 = R.getD i 0 := by
        intro x y R i; simp
      simp only [encRow, List.flatMap_cons] at this ⊢
      rw [show 2 * (j + 1) = 2 * j + 2 by ring, hA, show 2 * j + 2 + 1 = (2 * j + 1) + 2 by ring, hA]
      simpa using this

theorem heapAt_row {m : Mem} {st : ℕ} {row : List (ℕ × ℕ)} (h : HeapAt m st (encRow row)) {j : ℕ}
    (hj : j < row.length) :
    m.heap.getD (st + 2 * j) 0 = ((row.getD j (0, 0)).1 : ℤ) ∧
      m.heap.getD (st + 2 * j + 1) 0 = ((row.getD j (0, 0)).2 : ℤ) ∧ st + 2 * j + 1 < m.heap.length := by
  have hl := length_encRow row
  obtain ⟨e1, e2⟩ := encRow_getD row j hj
  refine ⟨?_, ?_, ?_⟩
  · rw [h.2 (2 * j) (by omega), e1]
  · rw [Nat.add_assoc, h.2 (2 * j + 1) (by omega), e2]
  · have := h.1; omega

/-! ### The leaves -/

section Leaves

variable {Q : Mem → Prop}

theorem swB_pt {L : List ℤ} {d ki : ℕ} (hL : L.length = d) (hd : 29 ≤ d) (hki : ki < d)
    {tb cW k resp : ℕ} {tgt : List ℕ} (h28 : L.getD 28 0 = tb) (h3 : L.getD 3 0 = cW)
    (hk : L.getD ki 0 = k) (h5 : L.getD 5 0 = resp) (hkl : k < tgt.length) (hres : cW + k < resp)
    (hQ : ∀ m, Q m → HeapAt m tb (encL tgt)) :
    PT (swB ki d) L Q (swE ((cW + k : ℕ) : ℤ) ((tgt.getD k 0 : ℕ) : ℤ)) 28 4 := by
  unfold swB
  have e1 : Op.app .add (Atom.ev L (v 28)) (Atom.ev L (v ki)) = ((tb + k : ℕ) : ℤ) := by
    simp only [Op.app, Atom.ev, h28, hk]; push_cast; rfl
  refine pt_mono (W := 1 + (2 + (1 + 24))) (B := 4) ?_ (by norm_num) le_rfl
  refine pt_bind .add (v 28) (v ki) (by show 28 < L.length; omega) (by show ki < L.length; omega) e1 ?_ ?_
  · have l1 : (L ++ [((tb + k : ℕ) : ℤ)]).length = d + 1 := by simp [hL]
    have r1 : (Atom.ev (L ++ [((tb + k : ℕ) : ℤ)]) (v d)).toNat = tb + k := by
      simp only [Atom.ev, g0 hL, Int.toNat_natCast]
    refine pt_hget (v d) (by show d < _; omega) (x := ((tgt.getD k 0 : ℕ) : ℤ)) (fun m hm => ?_)
      (fun m hm => ?_) ?_
    · rw [r1]; exact heapAt_encL (hQ m hm) hkl
    · rw [r1]; exact heapAt_encL_lt (hQ m hm) hkl
    · have e2 : Op.app .add (Atom.ev (L ++ [((tb + k : ℕ) : ℤ)] ++ [((tgt.getD k 0 : ℕ) : ℤ)]) (v 3))
          (Atom.ev (L ++ [((tb + k : ℕ) : ℤ)] ++ [((tgt.getD k 0 : ℕ) : ℤ)]) (v ki)) = ((cW + k : ℕ) : ℤ) := by
        simp only [Op.app, Atom.ev, g1 l1 (by omega : 3 < d + 1), g1 hL (by omega : 3 < d),
          g1 l1 (by omega : ki < d + 1), g1 hL hki, h3, hk]
        push_cast; rfl
      have l2 : (L ++ [((tb + k : ℕ) : ℤ)] ++ [((tgt.getD k 0 : ℕ) : ℤ)]).length = d + 2 := by simp [hL]
      refine pt_bind .add (v 3) (v ki) (by show 3 < _; omega) (by show ki < _; omega) e2 ?_ ?_
      · refine pt_mono (pt_eq (pt_outs _ ?_) ?_) (by simp [swT]) (by simp [swT, argsLmax, Atom.lmax])
        · intro a ha
          simp only [swT, List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
            first | trivial | (show _ < _; simp [hL])
        · simp only [swT, swE, List.map_cons, List.map_nil, Atom.ev,
            g0 l2, g1 l2 (by omega : d + 1 < d + 2), g0 l1]
      · intro Z m _ hE _ _ _
        have := envLt (envPre (envPre hE)) h5
        rw [Int.natAbs_natCast]; omega
  · intro Z m _ _ hM hq _
    exact natLt hM (heapAt_encL_lt (hQ m hq) hkl)

theorem ws_v {L : List ℤ} {d i : ℕ} (hL : L.length = d) (h : i < d) : (v i).WS L.length := by
  show i < L.length; omega

theorem hlB_pt {L : List ℤ} (hL : L.length = 30) {cW k resp : ℕ} (h3 : L.getD 3 0 = cW)
    (h29 : L.getD 29 0 = k) (h5 : L.getD 5 0 = resp) (hres : cW + k < resp) :
    PT hlB L Q [0, ((cW + k : ℕ) : ℤ), 0, 0] 9 4 := by
  unfold hlB
  refine pt_mono (W := 1 + 8) (B := 4) ?_ (by norm_num) le_rfl
  refine pt_bind .add (v 3) (v 29) (ws_v hL (by norm_num)) (ws_v hL (by norm_num)) (x := ((cW + k : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, h3, h29]; push_cast; rfl) ?_ ?hv
  case hv =>
    intro Z m _ hE _ _ _
    have := envLt hE h5
    rw [Int.natAbs_natCast]; omega
  refine pt_mono (pt_eq (pt_outs _ ?_) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h <;> subst h <;> first | trivial | (show _ < _; simp [hL])
  · simp only [List.map_cons, List.map_nil, Atom.ev, g0 hL]

theorem cvB_pt {L : List ℤ} {d ji : ℕ} (hd : (d = 30 ∧ ji = 29) ∨ (d = 32 ∧ ji = 31)) (hL : L.length = d)
    {j st cWK resp : ℕ} {row : List (ℕ × ℕ)} (hj' : L.getD ji 0 = j) (h25 : L.getD 25 0 = st)
    (h4 : L.getD 4 0 = cWK) (h5 : L.getD 5 0 = resp) (hj : j < row.length)
    (hres : cWK + (row.getD j (0, 0)).1 < resp)
    (hQ : ∀ m, Q m → HeapAt m st (encRow row)) :
    PT (cvB ji d) L Q (cvE (cWK + (row.getD j (0, 0)).1) (row.getD j (0, 0)).2) 59 4 := by
  have R := fun m (hm : Q m) => heapAt_row (hQ m hm) hj
  generalize (row.getD j (0, 0)).1 = a0 at R hres ⊢
  generalize (row.getD j (0, 0)).2 = s at R ⊢
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · unfold cvB
    refine pt_mono (W := 1 + (1 + (2 + (1 + (2 + (1 + (1 + (1 + (1 + 48))))))))) (B := 4) ?_ (by norm_num)
      le_rfl
    refine pt_bind .mul (v _) (c 2) (by show _ < _; simp [hL]) trivial (x := ((2 * j : ℕ) : ℤ))
      (by simp only [Op.app, Atom.ev, hj']; push_cast; ring) ?_ ?hv1
    case hv1 =>
      intro Z m _ _ hM hq _
      exact natLt hM (by have := (R m hq).2.2; omega)
    refine pt_bind .add (v 25) (v _) (by show _ < _; simp [hL]) (by show _ < _; simp [hL])
      (x := ((st + 2 * j : ℕ) : ℤ))
      (by simp only [Op.app, Atom.ev, getD_snoc, hL, h25]
          push_cast; ring) ?_ ?hv2
    case hv2 =>
      intro Z m _ _ hM hq _
      exact natLt hM (by have := (R m hq).2.2; omega)
    refine pt_hget (v _) (by show _ < _; simp [hL]) (x := (a0 : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
    · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
      simp only [reduceIte, Int.toNat_natCast]
      exact (R m hm).1
    · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
      simp only [reduceIte, Int.toNat_natCast]
      have := (R m hm).2.2; omega
    refine pt_bind .add (v _) (c 1) (by show _ < _; simp [hL]) trivial (x := ((st + 2 * j + 1 : ℕ) : ℤ))
      (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
          simp only [reduceIte]; push_cast; ring) ?_ ?hv4
    case hv4 =>
      intro Z m _ _ hM hq _
      exact natLt hM (R m hq).2.2
    refine pt_hget (v _) (by show _ < _; simp [hL]) (x := (s : ℤ)) (fun m hm => ?_) (fun m hm => ?_) ?_
    · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
      simp only [reduceIte, Int.toNat_natCast]
      exact (R m hm).2.1
    · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
      simp only [reduceIte, Int.toNat_natCast]
      exact (R m hm).2.2
    refine pt_bind .add (v 4) (v _) (by show _ < _; simp [hL]) (by show _ < _; simp [hL])
      (x := ((cWK + a0 : ℕ) : ℤ))
      (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
          simp only [reduceIte, h4]; push_cast; ring) ?_ ?hv6
    case hv6 =>
      intro Z m _ hE _ _ _
      have := envLt (envPre (envPre (envPre (envPre (envPre hE))))) h5
      rw [Int.natAbs_natCast]; omega
    by_cases h0 : s = 0
    · refine pt_iteF (v _) (by show _ < _; simp [hL])
        (by simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
            simp only [reduceIte]; omega) ?_
        (by simp [LProg.WS, outs, xT, Atom.WS, hL])
      exact pt_mono (pt_eq pt_skip (by simp [cvE, h0])) (by norm_num) (by norm_num)
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 h0
    refine pt_iteT (v _) (by show _ < _; simp [hL])
      (by simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
          simp only [reduceIte]; omega) ?_ trivial
    refine pt_bind .sub (v _) (c 1) (by show _ < _; simp [hL]) trivial (x := ((s - 1 : ℕ) : ℤ))
      (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
          simp only [reduceIte]; omega) ?_ ?hv7
    case hv7 =>
      intro Z m _ _ hM hq _
      have := heapLt hM _ (R m hq).2.1
      rw [Int.natAbs_natCast]; omega
    by_cases h1 : s = 1
    · refine pt_iteF (v _) (by show _ < _; simp [hL])
        (by simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
            simp only [reduceIte]; omega) ?_
        (by simp [LProg.WS, outs, Atom.WS, hL])
      refine pt_mono (pt_eq (pt_outs _ ?_) ?_) (by simp [xT]) (by simp [xT, argsLmax, Atom.lmax])
      · intro a ha
        simp only [xT, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
          h | h <;> subst h <;> first | trivial | (show _ < _; simp [hL])
      · simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton, xT, List.map_cons,
          List.map_nil]
        simp only [reduceIte, cvE, h1, xE]
        rfl
    · refine pt_iteT (v _) (by show _ < _; simp [hL])
        (by simp only [Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
            simp only [reduceIte]; omega) ?_
        (by simp [LProg.WS, outs, xT, Atom.WS, hL])
      refine pt_mono (W := 1 + 47) (B := 4) ?_ (by norm_num) le_rfl
      refine pt_bind .sub (v _) (c 1) (by show _ < _; simp [hL]) trivial (x := ((s - 2 : ℕ) : ℤ))
        (by simp only [Op.app, Atom.ev, getD_snoc, hL, List.length_append, List.length_singleton]
            simp only [reduceIte]; omega) ?_ ?hv8
      case hv8 =>
        intro Z m _ _ hM hq _
        have := heapLt hM _ (R m hq).2.1
        rw [Int.natAbs_natCast]; omega
      refine pt_mono (pt_eq (pt_outs _ ?_) ?_) (by simp) (by simp [argsLmax, Atom.lmax])
      · intro a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with h | h | h | h <;> subst h <;> first | trivial | (show _ < _; simp [hL])
      · simp only [List.map_cons, List.map_nil, Atom.ev, getD_snoc, hL, List.length_append,
          List.length_singleton]
        simp [cvE, h1]
        omega

theorem revIdx_pt {L : List ℤ} (hL : L.length = 30) {ni n j : ℕ} (hni : ni < 29)
    (h29 : L.getD 29 0 = j) (hn : L.getD ni 0 = n) (hj : j < n) {body : LProg} {o : List ℤ} {Wb : ℕ}
    (hT : PT body (L ++ [((n - j : ℕ) : ℤ)] ++ [((n - 1 - j : ℕ) : ℤ)]) Q o Wb 4) :
    PT (revIdx ni body) L Q o (1 + (1 + Wb)) 4 := by
  unfold revIdx
  refine pt_bind .sub (v ni) (v 29) (ws_v hL (by omega)) (ws_v hL (by norm_num)) (x := ((n - j : ℕ) : ℤ))
    (by simp only [Op.app, Atom.ev, hn, h29]; omega) ?_ ?hv
  case hv =>
    intro Z m _ hE _ _ _
    have := envLt hE hn
    rw [Int.natAbs_natCast]; omega
  refine pt_bind .sub (v 30) (c 1) (ws_v (by simp [hL] : (L ++ [((n - j : ℕ) : ℤ)]).length = 31)
    (by norm_num)) trivial (x := ((n - 1 - j : ℕ) : ℤ)) (by simp only [Op.app, Atom.ev, g0 hL]; omega) hT ?_
  intro Z m _ hE _ _ _
  have := envLt (envPre hE) hn
  rw [Int.natAbs_natCast]; omega

end Leaves

end TW5

end LP

end IBC

end LinearQuerySynthesis

