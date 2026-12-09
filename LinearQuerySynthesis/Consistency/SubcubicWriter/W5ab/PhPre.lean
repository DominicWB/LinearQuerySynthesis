import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhTab

set_option autoImplicit false

/-!
* `cntP` (parameters `[n, aT, U]`): `n.size`, counted from the table of `min (2^u) M` at `aT`;
* `preP` (parameters `[K, L, s, P, t]`): `[e, W]` with `e = phaseBits s K t` and
  `W = (L+2).size + 2K + 3e + 10` (`WiredPhase.Layout.e`, `WiredPhase.Layout.W`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

/-! ## Counting the table entries below `n` -/

def cntBody : LProg :=
  .bind .add (.var 3) (.var 4) (.hget (.var 5) (.bind .add (.var 1) (.var 4) (.hget (.var 7)
    (.bind .le (.var 8) (.var 0) (.bind .add (.var 6) (.var 9) (.push (.var 10)))))))

def cntOut : LProg := .bind .add (.var 3) (.var 2) (.hget (.var 4) (.out (.var 5)))

/-- **`n.size` from the capped powers** (parameters `[n, aT, U]`). -/
def cntP : LProg := .hlen (.seq (.push (.lit 0)) (.seq (.loop (.var 2) cntBody) cntOut))

/-- The table of capped powers. -/
def tabL (M U : ℕ) : List ℤ := encL ((List.range (U + 1)).map (tabv M))

theorem tabL_length (M U : ℕ) : (tabL M U).length = U + 1 := by simp [tabL, encL]

theorem tabL_getD (M U u : ℕ) (hu : u < U + 1) : (tabL M U).getD u 0 = ((tabv M u : ℕ) : ℤ) := by
  simp [tabL, encL, List.getD_eq_getElem?_getD, hu]

theorem cnt_cells (n k : ℕ) :
    (0 : ℤ) :: (List.range k).flatMap (fun u => [((min (u + 1) n.size : ℕ) : ℤ)]) =
      (List.range (k + 1)).map fun u => ((min u n.size : ℕ) : ℤ) := by
  rw [flatMap_single_eq, List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def]

theorem cntBody_pt {Q : Mem → Prop} {M n aT U : ℕ} (hn : n < M) (hQT : ∀ m, Q m → HeapAt m aT (tabL M U))
    (H0 : List ℤ) (u : ℕ) (hu : u < U) :
    PT cntBody ([(n : ℤ), (aT : ℤ), (U : ℤ)] ++ [(H0.length : ℤ)] ++ [(u : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [0] ++ (List.range u).flatMap (fun i => [((min (i + 1) n.size : ℕ) : ℤ)]))
      [] 15 1 ∧
    HE cntBody ([(n : ℤ), (aT : ℤ), (U : ℤ)] ++ [(H0.length : ℤ)] ++ [(u : ℤ)])
      (fun m => Q m ∧ m.heap = H0 ++ [0] ++ (List.range u).flatMap (fun i => [((min (i + 1) n.size : ℕ) : ℤ)]))
      [((min (u + 1) n.size : ℕ) : ℤ)] := by
  have hAt : ∀ m : Mem, (Q m ∧ m.heap = H0 ++ [0] ++
      (List.range u).flatMap (fun i => [((min (i + 1) n.size : ℕ) : ℤ)])) →
      HeapAt m H0.length ((List.range (u + 1)).map fun v => ((min v n.size : ℕ) : ℤ)) := by
    intro m hm
    have := heapAt_of_eq (m := m) (H := H0)
      (l := (0 : ℤ) :: (List.range u).flatMap (fun i => [((min (i + 1) n.size : ℕ) : ℤ)])) (by rw [hm.2]; simp)
    rwa [cnt_cells n u] at this
  have hread : ((List.range (u + 1)).map fun v => ((min v n.size : ℕ) : ℤ)).getD u 0 = ((min u n.size : ℕ) : ℤ) :=
    getD_range_map _ (by omega)
  have hTl := tabL_length M U
  have hv' : (min u n.size + if tabv M u ≤ n then 1 else 0) = min (u + 1) n.size := cnt_succ hn u
  unfold cntBody
  constructor
  · refine pt_mono (W := 1 + (2 + (1 + (2 + (1 + (1 + 2)))))) ?_ (by norm_num) le_rfl
    refine pt_bindH .add (.var 3) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := H0.length + u)
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := (hAt m hm).1; simp at this; omega) ?_
    refine pt_hgetH (.var 5) (by simp [Atom.WS]) (a := H0.length) (j := u) hAt (by simp [Atom.ev]) (by simp) ?_
    rw [hread]
    refine pt_bindH .add (.var 1) (.var 4) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := aT + u)
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := (hQT m hm.1).1; omega) ?_
    refine pt_hgetH (.var 7) (by simp [Atom.WS]) (a := aT) (j := u) (fun m hm => hQT m hm.1)
      (by simp [Atom.ev]) (by omega) ?_
    rw [tabL_getD M U u (by omega)]
    refine pt_bindN .le (.var 8) (.var 0) (by simp [Atom.WS]) (by simp [Atom.WS])
      (x := if tabv M u ≤ n then 1 else 0) (N := 1) (by simp [Atom.ev, Op.app])
      (by simp) (by split_ifs <;> simp) ?_
    refine pt_bindE .add (.var 6) (.var 9) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := min (u + 1) n.size)
      (y := U) (by simp [Atom.ev, Op.app]; split_ifs at hv' ⊢ <;> omega) (by omega) (by simp) ?_
    exact pt_mono (pt_push (.var 10) (by simp [Atom.WS])) (by norm_num) (by simp [Atom.lmax])
  · refine he_bind .add (.var 3) (.var 4) (x := ((H0.length + u : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hgetH (.var 5) (a := H0.length) (j := u) hAt (by simp [Atom.ev]) (by simp) ?_
    rw [hread]
    refine he_bind .add (.var 1) (.var 4) (x := ((aT + u : ℕ) : ℤ)) (by simp [Atom.ev, Op.app]) ?_
    refine he_hgetH (.var 7) (a := aT) (j := u) (fun m hm => hQT m hm.1) (by simp [Atom.ev]) (by omega) ?_
    rw [tabL_getD M U u (by omega)]
    refine he_bind .le (.var 8) (.var 0) (x := ((if tabv M u ≤ n then 1 else 0 : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]) ?_
    refine he_bind .add (.var 6) (.var 9) (x := ((min (u + 1) n.size : ℕ) : ℤ))
      (by simp [Atom.ev, Op.app]; split_ifs at hv' ⊢ <;> omega) ?_
    exact fun m _ => rfl

theorem cnt_pt {Q : Mem → Prop} (hQ : HMono Q) {M n aT U : ℕ} (hn : n < M) (hsz : n.size ≤ U)
    (hQT : ∀ m, Q m → HeapAt m aT (tabL M U)) :
    PT cntP [(n : ℤ), (aT : ℤ), (U : ℤ)] Q [((n.size : ℕ) : ℤ)] (17 * U + 12) 1 := by
  have h := pt_tab (L := [(n : ℤ), (aT : ℤ), (U : ℤ)]) hQ (.lit 0) (by simp [Atom.WS]) (.var 2) (by simp [Atom.WS])
    rfl (C := U) (fun h0 => by simp [Atom.ev]) (body := cntBody) (out := cntOut)
    (by simp [cntBody, LProg.WS, Atom.WS]) 0 (fun _ => rfl)
    (fun i => [((min (i + 1) n.size : ℕ) : ℤ)]) (fun _ => []) (fun _ => 15) 1
    (fun H0 i hi => (cntBody_pt hn hQT H0 i hi).1) (fun H0 i hi => (cntBody_pt hn hQT H0 i hi).2)
    (o := [((n.size : ℕ) : ℤ)]) (Wo := 1 + (2 + 2)) (Bo := 0) (fun h0 => ?_)
  · refine pt_mono (pt_eq h (by simp)) (by simp; omega) (by simp [Atom.lmax])
  · have hc := cnt_cells n U
    unfold cntOut
    refine pt_bindH .add (.var 3) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := h0 + U)
      (by simp [Atom.ev, Op.app]) (fun m hm => by have := hm.2.1; simp [flatMap_single_eq] at this; omega) ?_
    refine pt_hgetH (.var 4) (by simp [Atom.WS]) (a := h0) (j := U)
      (l := (List.range (U + 1)).map fun v => ((min v n.size : ℕ) : ℤ)) (fun m hm => by rw [← hc]; exact hm.2)
      (by simp [Atom.ev]) (by simp) ?_
    rw [getD_range_map _ (by omega), Nat.min_eq_right hsz]
    exact pt_mono (pt_eq (pt_out (.var 5) (by simp [Atom.WS])) (by simp [Atom.ev])) le_rfl (by simp [Atom.lmax])

/-! ## The widths -/

/-- `W` of a phase layout with these numbers. -/
def wOf (K L e : ℕ) : ℕ := (L + 2).size + 2 * K + 3 * e + 10

/-- The bound on every number `preP` computes. -/
def nPre (K L s P t : ℕ) : ℕ := 8 * (K + L + s + P + t) + 64

def preTail : LProg :=
  .bind .mul (.lit 2) (.var 0) (.bind .add (.var 4) (.var 24) (.bind .add (.var 25) (.lit 11)
    (.bind .add (.var 26) (.var 23) (.bind .add (.var 18) (.var 24) (.bind .mul (.lit 3) (.var 27)
      (.bind .add (.var 28) (.var 29) (.bind .add (.var 30) (.lit 10) (outs [.var 27, .var 31]))))))))

def preCnt2 : LProg :=
  .bind .monus (.var 2) (.lit 1)
    (matP 20 (shiftP (cntP.call 3 20 [.var 19, .var 13, .var 10]) 20 1) (.hget (.var 22) preTail))

def preCnt1 : LProg :=
  .bind .add (.var 1) (.lit 2)
    (matP 15 (shiftP (cntP.call 3 15 [.var 14, .var 13, .var 10]) 15 1) (.hget (.var 17) preCnt2))

/-- **The widths** `[e, W]` (parameters `[K, L, s, P, t]`). -/
def preP : LProg :=
  .bind .add (.var 1) (.var 2) (.bind .add (.var 5) (.var 3) (.bind .add (.var 6) (.lit 3)
    (.bind .add (.var 0) (.var 1) (.bind .add (.var 8) (.var 2) (.bind .add (.var 9) (.lit 3)
      (matP 11 (shiftP (tabP.call 2 11 [.var 7, .var 10]) 11 1) preCnt1))))))

theorem e_eq (K s t : ℕ) : t + 2 * K + 11 + (s - 1).size = Exec.phaseBits s K t := by
  rw [Exec.phaseBits, clog_eq_size]

/-- The arguments of `preP` after its binds and copies (levels `0, …, 23`). -/
def preL (K L s P t aT aC1 aC2 : ℕ) : List ℤ :=
  [(K : ℤ), (L : ℤ), (s : ℤ), (P : ℤ), (t : ℤ), ((L + s : ℕ) : ℤ), ((L + s + P : ℕ) : ℤ),
    ((L + s + P + 3 : ℕ) : ℤ), ((K + L : ℕ) : ℤ), ((K + L + s : ℕ) : ℤ), ((K + L + s + 3 : ℕ) : ℤ),
    (((tabL (L + s + P + 3) (K + L + s + 3)).length : ℕ) : ℤ),
    ((aT + (tabL (L + s + P + 3) (K + L + s + 3)).length : ℕ) : ℤ), (aT : ℤ),
    ((L + 2 : ℕ) : ℤ), (([((L + 2).size : ℤ)]).length : ℤ), ((aC1 + ([((L + 2).size : ℤ)]).length : ℕ) : ℤ),
    (aC1 : ℤ), (((L + 2).size : ℕ) : ℤ), ((s - 1 : ℕ) : ℤ), (([(((s - 1).size : ℕ) : ℤ)]).length : ℤ),
    ((aC2 + ([(((s - 1).size : ℕ) : ℤ)]).length : ℕ) : ℤ), (aC2 : ℤ), (((s - 1).size : ℕ) : ℤ)]

theorem preTail_pt {Q : Mem → Prop} (K L s P t aT aC1 aC2 : ℕ) :
    PT preTail (preL K L s P t aT aC1 aC2) Q
      [((Exec.phaseBits s K t : ℕ) : ℤ), ((wOf K L (Exec.phaseBits s K t) : ℕ) : ℤ)]
      12 (nPre K L s P t).size := by
  set N := nPre K L s P t
  have hN : N.size ≤ N.size := le_rfl
  have hLs : (L + 2).size ≤ L + 2 := size_le_self _
  have hss : (s - 1).size ≤ s - 1 := size_le_self _
  have he := e_eq K s t
  unfold preTail
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 2 * 2)))))))) ?_ (by norm_num) le_rfl
  refine pt_bindN .mul (.lit 2) (.var 0) (by simp [Atom.WS]) (by simp [preL, Atom.WS]) (x := 2 * K)
    (N := N) (by simp [preL, Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .add (.var 4) (.var 24) (by simp [preL, Atom.WS]) (by simp [preL, Atom.WS]) (x := t + 2 * K)
    (N := N) (by simp [preL, Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .add (.var 25) (.lit 11) (by simp [preL, Atom.WS]) (by simp [Atom.WS])
    (x := t + 2 * K + 11) (N := N) (by simp [preL, Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .add (.var 26) (.var 23) (by simp [preL, Atom.WS]) (by simp [preL, Atom.WS])
    (x := Exec.phaseBits s K t) (N := N) (by simp [preL, Atom.ev, Op.app]; rw [← he]; push_cast; ring) hN
    (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .add (.var 18) (.var 24) (by simp [preL, Atom.WS]) (by simp [preL, Atom.WS])
    (x := (L + 2).size + 2 * K) (N := N) (by simp [preL, Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .mul (.lit 3) (.var 27) (by simp [Atom.WS]) (by simp [preL, Atom.WS])
    (x := 3 * Exec.phaseBits s K t) (N := N) (by simp [preL, Atom.ev, Op.app]) hN
    (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .add (.var 28) (.var 29) (by simp [preL, Atom.WS]) (by simp [preL, Atom.WS])
    (x := (L + 2).size + 2 * K + 3 * Exec.phaseBits s K t) (N := N) (by simp [preL, Atom.ev, Op.app]) hN
    (by simp only [N, nPre]; omega) ?_
  refine pt_bindN .add (.var 30) (.lit 10) (by simp [preL, Atom.WS]) (by simp [Atom.WS])
    (x := wOf K L (Exec.phaseBits s K t)) (N := N) (by simp [preL, Atom.ev, Op.app, wOf]) hN
    (by simp only [N, nPre, wOf]; omega) ?_
  exact pt_mono (pt_eq (pt_outs [.var 27, .var 31] (by simp [preL, Atom.WS])) (by simp [preL, Atom.ev]))
    le_rfl (by simp [argsLmax, Atom.lmax])

/-- The work of `preCnt2`. -/
def wPre2 (U : ℕ) : ℕ := 1 + ((17 * U + 12) + 7 * 1 + (2 + 12) + 10)

/-- The work of `preCnt1`. -/
def wPre1 (U : ℕ) : ℕ := 1 + ((17 * U + 12) + 7 * 1 + (2 + wPre2 U) + 10)

theorem preCnt2_pt {Q : Mem → Prop} (hQ : HMono Q) (K L s P t aT aC1 : ℕ)
    (hQT : ∀ m, Q m → HeapAt m aT (tabL (L + s + P + 3) (K + L + s + 3))) :
    PT preCnt2 ((preL K L s P t aT aC1 0).take 19) Q
      [((Exec.phaseBits s K t : ℕ) : ℤ), ((wOf K L (Exec.phaseBits s K t) : ℕ) : ℤ)]
      (wPre2 (K + L + s + 3)) (nPre K L s P t).size := by
  set N := nPre K L s P t
  unfold preCnt2 wPre2
  refine pt_bindN .monus (.var 2) (.lit 1) (by simp [preL, Atom.WS]) (by simp [Atom.WS]) (x := s - 1)
    (N := N) (by simp [preL, Atom.ev, Op.app]; omega) le_rfl (by simp only [N, nPre]; omega) ?_
  have hc := cnt_pt hQ (M := L + s + P + 3) (n := s - 1) (aT := aT) (U := K + L + s + 3) (by omega)
    ((size_le_self _).trans (by omega)) hQT
  refine pt_mono (pt_mat (L := (preL K L s P t aT aC1 0).take 19 ++ [((s - 1 : ℕ) : ℤ)]) (WB := 2 + 12) (BB := N.size) hQ
    (pt_call (L := (preL K L s P t aT aC1 0).take 19 ++ [((s - 1 : ℕ) : ℤ)]) hc [.var 19, .var 13, .var 10] rfl
      (by simp [preL, Atom.WS]) (fun m hm => ⟨by simp [preL, argVals, Atom.ev], hm⟩) (fun _ _ => rfl)) (fun aC2 => ?_))
    (by simp) ?_
  · have h := preTail_pt (Q := fun m => Q m ∧ HeapAt m aC2 [(((s - 1).size : ℕ) : ℤ)]) K L s P t aT aC1 aC2
    refine pt_hgetH (.var 22) (by simp [preL, Atom.WS]) (a := aC2) (j := 0) (fun m hm => hm.2)
      (by simp [preL, Atom.ev]) (by simp) ?_
    convert h using 2
    simp [preL]
  · have : 1 ≤ N.size := Nat.size_pos.2 (by simp only [N, nPre]; omega)
    simp [argsLmax, Atom.lmax]; omega

theorem preCnt1_pt {Q : Mem → Prop} (hQ : HMono Q) (K L s P t aT : ℕ)
    (hQT : ∀ m, Q m → HeapAt m aT (tabL (L + s + P + 3) (K + L + s + 3))) :
    PT preCnt1 ((preL K L s P t aT 0 0).take 14) Q
      [((Exec.phaseBits s K t : ℕ) : ℤ), ((wOf K L (Exec.phaseBits s K t) : ℕ) : ℤ)]
      (wPre1 (K + L + s + 3)) (nPre K L s P t).size := by
  set N := nPre K L s P t
  unfold preCnt1 wPre1
  refine pt_bindN .add (.var 1) (.lit 2) (by simp [preL, Atom.WS]) (by simp [Atom.WS]) (x := L + 2)
    (N := N) (by simp [preL, Atom.ev, Op.app]) le_rfl (by simp only [N, nPre]; omega) ?_
  have hc := cnt_pt hQ (M := L + s + P + 3) (n := L + 2) (aT := aT) (U := K + L + s + 3) (by omega)
    ((size_le_self _).trans (by omega)) hQT
  refine pt_mono (pt_mat (L := (preL K L s P t aT 0 0).take 14 ++ [((L + 2 : ℕ) : ℤ)]) (WB := 2 + wPre2 (K + L + s + 3))
    (BB := N.size) hQ
    (pt_call (L := (preL K L s P t aT 0 0).take 14 ++ [((L + 2 : ℕ) : ℤ)]) hc [.var 14, .var 13, .var 10] rfl
      (by simp [preL, Atom.WS]) (fun m hm => ⟨by simp [preL, argVals, Atom.ev], hm⟩) (fun _ _ => rfl)) (fun aC1 => ?_))
    (by simp) ?_
  · have h := preCnt2_pt (Q := fun m => Q m ∧ HeapAt m aC1 [(((L + 2).size : ℕ) : ℤ)])
      (hmono_and hQ (hmono_heapAt _ _)) K L s P t aT aC1 (fun m hm => hQT m hm.1)
    refine pt_hgetH (.var 17) (by simp [preL, Atom.WS]) (a := aC1) (j := 0) (fun m hm => hm.2)
      (by simp [preL, Atom.ev]) (by simp) ?_
    convert h using 2
    simp [preL]
  · have : 1 ≤ N.size := Nat.size_pos.2 (by simp only [N, nPre]; omega)
    simp [argsLmax, Atom.lmax]; omega

theorem pre_pt {Q : Mem → Prop} (hQ : HMono Q) (K L s P t : ℕ) :
    PT preP [(K : ℤ), (L : ℤ), (s : ℤ), (P : ℤ), (t : ℤ)] Q
      [((Exec.phaseBits s K t : ℕ) : ℤ), ((wOf K L (Exec.phaseBits s K t) : ℕ) : ℤ)]
      (100 * (K + L + s + 4)) (nPre K L s P t).size := by
  set N := nPre K L s P t
  have hN : N.size ≤ N.size := le_rfl
  set M := L + s + P + 3
  set U := K + L + s + 3
  have hM : 1 ≤ M := by omega
  have h2M : (2 * M).size ≤ N.size := Nat.size_le_size (by simp only [N, nPre, M]; omega)
  unfold preP
  refine pt_mono (W := 1 + (1 + (1 + (1 + (1 + (1 + ((21 * U + 20) + 7 * (tabL M U).length + wPre1 U + 10)))))))
    ?_ ?_ le_rfl
  · refine pt_bindN .add (.var 1) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := L + s) (N := N)
      (by simp [Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
    refine pt_bindN .add (.var 5) (.var 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := L + s + P) (N := N)
      (by simp [Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
    refine pt_bindN .add (.var 6) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := M) (N := N)
      (by simp [Atom.ev, Op.app, M]) hN (by simp only [N, nPre, M]; omega) ?_
    refine pt_bindN .add (.var 0) (.var 1) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := K + L) (N := N)
      (by simp [Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
    refine pt_bindN .add (.var 8) (.var 2) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := K + L + s) (N := N)
      (by simp [Atom.ev, Op.app]) hN (by simp only [N, nPre]; omega) ?_
    refine pt_bindN .add (.var 9) (.lit 3) (by simp [Atom.WS]) (by simp [Atom.WS]) (x := U) (N := N)
      (by simp [Atom.ev, Op.app, U]) hN (by simp only [N, nPre, U]; omega) ?_
    refine pt_mono (pt_mat (L := [(K : ℤ), (L : ℤ), (s : ℤ), (P : ℤ), (t : ℤ)] ++ [((L + s : ℕ) : ℤ)] ++
        [((L + s + P : ℕ) : ℤ)] ++ [(M : ℤ)] ++ [((K + L : ℕ) : ℤ)] ++ [((K + L + s : ℕ) : ℤ)] ++ [(U : ℤ)])
      (WB := wPre1 U) (BB := N.size) hQ
      (pt_call (L := [(K : ℤ), (L : ℤ), (s : ℤ), (P : ℤ), (t : ℤ)] ++ [((L + s : ℕ) : ℤ)] ++
        [((L + s + P : ℕ) : ℤ)] ++ [(M : ℤ)] ++ [((K + L : ℕ) : ℤ)] ++ [((K + L + s : ℕ) : ℤ)] ++ [(U : ℤ)])
        (tab_pt M U hM hQ) [.var 7, .var 10] rfl (by simp [Atom.WS])
        (fun m hm => ⟨by simp [argVals, Atom.ev, M, U], hm⟩) (fun _ _ => rfl)) (fun aT => ?_)) le_rfl ?_
    · have h := preCnt1_pt (Q := fun m => Q m ∧ HeapAt m aT (tabL M U)) (hmono_and hQ (hmono_heapAt _ _)) K L s P t aT
        (fun m hm => hm.2)
      convert h using 2
      all_goals rfl
    · simp [argsLmax, Atom.lmax]; omega
  · simp only [tabL_length, wPre1, wPre2, U]; omega

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
