import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmVal
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.PmLoops
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcTwin

set_option autoImplicit false

/-!
From level `47` on: the table of the local wires (two copies out of `gNT`), the let-program template,
the output pairs, the first lookup, the call of the canonical permutation circuit, the second lookup.
`tail_pt`: over any level list with the needed values, the tail writes
`[4, 8 i₁ + 6, KE] ++ tgt ++ out ++ ([4, 8 i₁ + 7, KE] ++ tgt)`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- The let-program template over the atoms `K`, `D`. -/
def tmplA (K D : Atom) : List Atom :=
  [c 1, c 0, c 0, c 0, c 1, D, c 0, c 0, c 3, c 1, c (-1), c 0, c 5, c (-1), K, c 0, c 3, c (-4), c (-1), c 0,
    c 6, c (-1), c 0, c 0, c 7, c 2, c 1, c 0, c 7, c 2, c 0, c 1]

/-- Its value. -/
def tmplV (K D : ℕ) : List ℤ := [1, 0, 0, 0, 1, (D : ℤ), 0, 0, 3, 1, -1, 0, 5, -1, (K : ℤ), 0, 3, -4, -1, 0,
    6, -1, 0, 0, 7, 2, 1, 0, 7, 2, 0, 1]

/-- The output pairs. -/
def prsV (K : ℕ) : List ℤ :=
  (List.range K).flatMap (fun q : ℕ => [(3 : ℤ), (q : ℤ)]) ++ (List.range K).flatMap (fun q : ℕ => [(4 : ℤ), (q : ℤ)])

/-- **The tail** (depth `47`). -/
def tailP (TL : LProg) : LProg :=
  .hlen (.seq (copyP 28 32 48) (.seq (copyP 46 37 48) (.hlen (.seq (pushes (tmplA (v 10) (v 30))) (.hlen
  (.seq (pairsP 3 10 50) (.seq (pairsP 4 10 50) (.seq (outs [c 4, v 44, v 14]) (.seq (outHP' 25 23 50)
  (.seq (TL.call 13 50 [v 38, v 10, c 2, v 40, v 42, c 0, v 47, v 48, c 32, v 48, c 32, v 49, v 49])
  (.seq (outs [c 4, v 45, v 14]) (outHP' 25 23 50))))))))))))

/-- The work of the tail. -/
def wTail (K nLP T WL : ℕ) : ℕ := 120 + 14 * K + 7 * nLP + 12 * K + 14 * T + WL

theorem heapAt_app {m m' : Mem} {a : ℕ} {A B : List ℤ} (hA : HeapAt m a A) (hlen : m.heap.length = a + A.length)
    (h : m'.heap = m.heap ++ B) : HeapAt m' a (A ++ B) := by
  refine ⟨by rw [h]; simp [hlen]; omega, fun j hj => ?_⟩
  rw [h]
  rcases Nat.lt_or_ge j A.length with hj' | hj'
  · rw [getD_append_lt (by omega), getD_append_lt hj']; exact hA.2 j hj'
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_append_right hj', hlen]
    congr 2; omega

theorem pt_callB {T : LProg} {k d : ℕ} {args : List Atom} {L L' : List ℤ} {Q : Mem → Prop} {o : List ℤ}
    {W B : ℕ} (hd : L.length = d) (hk : args.length = k) (hargs : ∀ a ∈ args, a.WS d)
    (hv : argVals L args = L') (h : PT T L' Q o W B) :
    PT (T.call k d args) L Q o W (max B (argsLmax args)) := by
  subst hd
  have hk' : L'.length = k := by rw [← hv]; simp [argVals, hk]
  unfold PT at h
  rw [hk'] at h
  have := call h args hk hargs (fun xs m => xs = L ∧ Q m) (fun xs m _ hp => ⟨by rw [hp.1, hv], hp.2⟩)
  exact weaken this (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)

theorem g47 {L : List ℤ} (hL : L.length = 47) (a b d : ℤ) : (L ++ [a] ++ [b] ++ [d]).getD 47 0 = a := by
  rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL]
  rfl

theorem g48 {L : List ℤ} (hL : L.length = 47) (a b d : ℤ) : (L ++ [a] ++ [b] ++ [d]).getD 48 0 = b := by
  rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL]
  rfl

theorem g49 {L : List ℤ} (hL : L.length = 47) (a b d : ℤ) : (L ++ [a] ++ [b] ++ [d]).getD 49 0 = d := by
  rw [List.append_assoc, List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hL]
  rfl

set_option maxHeartbeats 1000000 in
theorem tail_pt {TL : LProg} {L : List ℤ} (hL : L.length = 47) {Q : Mem → Prop} (hQ : StH Q)
    {K KE D cPW nLP hT hG i1 : ℕ} {tgt gN out : List ℤ} {WL BL : ℕ}
    (h10 : L.getD 10 0 = (K : ℤ)) (h14 : L.getD 14 0 = (KE : ℤ)) (h23 : L.getD 23 0 = (tgt.length : ℤ))
    (h25 : L.getD 25 0 = (hT : ℤ)) (h28 : L.getD 28 0 = (hG : ℤ)) (h30 : L.getD 30 0 = (D : ℤ))
    (h32 : L.getD 32 0 = ((2 * K : ℕ) : ℤ)) (h37 : L.getD 37 0 = (nLP : ℤ))
    (h38 : L.getD 38 0 = ((K + 2 : ℕ) : ℤ)) (h40 : L.getD 40 0 = ((20 * (K + 2) + 2 : ℕ) : ℤ))
    (h42 : L.getD 42 0 = ((4 * K + 4 : ℕ) : ℤ)) (h44 : L.getD 44 0 = ((8 * i1 + 6 : ℕ) : ℤ))
    (h45 : L.getD 45 0 = ((8 * i1 + 7 : ℕ) : ℤ)) (h46 : L.getD 46 0 = ((hG + cPW : ℕ) : ℤ))
    (hgl : gN.length = cPW + nLP) (h2K : 2 * K ≤ cPW)
    (hheap : ∀ m, Q m → HeapAt m hT tgt ∧ HeapAt m hG gN)
    (hTL : ∀ aν aF ao : ℕ, PT TL [((K + 2 : ℕ) : ℤ), (K : ℤ), 2, ((20 * (K + 2) + 2 : ℕ) : ℤ),
        ((4 * K + 4 : ℕ) : ℤ), 0, (aν : ℤ), (aF : ℤ), 32, (aF : ℤ), 32, (ao : ℤ), (ao : ℤ)]
      (fun m => HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
        HeapAt m ao (prsV K)) out WL BL) :
    PT (tailP TL) L Q
      ([4, ((8 * i1 + 6 : ℕ) : ℤ), (KE : ℤ)] ++ tgt ++ out ++ ([4, ((8 * i1 + 7 : ℕ) : ℤ), (KE : ℤ)] ++ tgt))
      (wTail K nLP tgt.length WL) (max BL 32) := by
  have hS := hQ.stableM
  have gA : ∀ (R : List ℤ) {j : ℕ}, j < 47 → (L ++ R).getD j 0 = L.getD j 0 :=
    fun R j hj => getD_append_lt (by omega)
  have gB : ∀ (a b : ℤ) (R : List ℤ) {j : ℕ}, j < 47 → (L ++ [a] ++ [b] ++ R).getD j 0 = L.getD j 0 :=
    fun a b R j hj => by rw [List.append_assoc, List.append_assoc]; exact gA _ hj
  have gC : ∀ (a : ℤ) {j : ℕ}, j < 47 → (L ++ [a]).getD j 0 = L.getD j 0 := fun a j hj => gA _ hj
  refine pt_exists (R := fun a m => m.heap.length = a) 0 (fun aν => ?_) (fun m _ => ⟨_, rfl⟩)
  unfold tailP
  refine pt_mono (W := 1 + ((2 + 2 * K * (5 + 2)) + ((2 + nLP * (5 + 2)) + (1 + (2 * (tmplA (v 10) (v 30)).length + (1 + ((2 + K * (4 + 2)) + ((2 + K * (4 + 2)) + (2 * [c 4, v 44, v 14].length + ((2 + tgt.length * (5 + 2)) + (WL + (2 * [c 4, v 45, v 14].length + ((2 + tgt.length * (5 + 2)))))))))))))))
    (B := max 0 (max 0 (max (argsLmax (tmplA (v 10) (v 30))) (max (3 : ℤ).natAbs (max (4 : ℤ).natAbs (max (argsLmax [c 4, v 44, v 14]) (max 0 (max (max BL (argsLmax [v 38, v 10, c 2, v 40, v 42, c 0, v 47, v 48, c 32, v 48, c 32, v 49, v 49])) (max (argsLmax [c 4, v 45, v 14]) (0)))))))))) ?_ ?hW ?hB
  case hW => simp only [wTail, tmplA, List.length_cons, List.length_nil]; omega
  case hB => simp [argsLmax, Atom.lmax, tmplA]
  refine pt_eq (o := [] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([4, ((8 * i1 + 6 : ℕ) : ℤ), (KE : ℤ)] ++ (tgt ++
    (out ++ ([4, ((8 * i1 + 7 : ℕ) : ℤ), (KE : ℤ)] ++ tgt))))))))) ?_ (by simp)
  -- the copies
  have c1 := ph_copy (L := L ++ [(aν : ℤ)]) (Q := Q) hS (ib := 28) (ic := 32) (base := hG) (cnt := 2 * K)
    (src := gN) (by simp [hL]) (by simp [hL]) (by rw [gC _ (by norm_num), h28])
    (by rw [gC _ (by norm_num), h32]) (fun m hm => (hheap m hm).2) (by omega)
  have hdrop : ∀ m, Q m → HeapAt m (hG + cPW) (gN.drop cPW) := fun m hm => by
    have h := heapAt_drop (l₁ := gN.take cPW) (l₂ := gN.drop cPW) (by rw [List.take_append_drop]; exact (hheap m hm).2)
    rwa [List.length_take, Nat.min_eq_left (by omega)] at h
  have c2 := ph_copy (L := L ++ [(aν : ℤ)]) (Q := Q) hS (ib := 46) (ic := 37) (base := hG + cPW) (cnt := nLP)
    (src := gN.drop cPW) (by simp [hL]) (by simp [hL]) (by rw [gC _ (by norm_num), h46])
    (by rw [gC _ (by norm_num), h37]) hdrop (by simp; omega)
  have l48 : (L ++ [(aν : ℤ)]).length = 48 := by simp [hL]
  rw [l48] at c1 c2
  have htk : (gN.drop cPW).take nLP = gN.drop cPW := List.take_of_length_le (by simp; omega)
  rw [htk] at c2
  have ltk : (gN.take (2 * K)).length = 2 * K := by rw [List.length_take]; omega
  refine pt_hlen (x := (aν : ℤ)) ?_ ?_
  · intro m hm; rw [hm.2]
  refine pt_seqP (pt_weak c1.1 (fun m hm => hm.1))
    (Q' := fun m => Q m ∧ m.heap.length = aν + 2 * K ∧ HeapAt m aν (gN.take (2 * K))) (fun m hm => ?_) ?_
  · have e := c1.2 m hm.1
    exact ⟨hQ m _ hm.1 ⟨_, e⟩, by rw [e, List.length_append, hm.2, ltk], heapAt_of_eq e hm.2⟩
  refine pt_seqP (pt_weak c2.1 (fun m hm => hm.1))
    (Q' := fun m => Q m ∧ m.heap.length = aν + 2 * K + nLP ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW))
    (fun m hm => ?_) ?_
  · have e := c2.2 m hm.1
    refine ⟨hQ m _ hm.1 ⟨_, e⟩, by rw [e, List.length_append, hm.2.1, List.length_drop]; omega, ?_⟩
    exact heapAt_app hm.2.2 (by rw [hm.2.1, ltk]) e
  refine pt_hlen (x := ((aν + 2 * K + nLP : ℕ) : ℤ)) ?_ ?_
  · intro m hm; rw [hm.2.1]
  -- the template
  set aF := aν + 2 * K + nLP with haF
  have hws : ∀ a ∈ tmplA (v 10) (v 30), a.WS (L ++ [(aν : ℤ)] ++ [(aF : ℤ)]).length := fun a ha => by
    have := allWS_spec (d := 49) (as := tmplA (v 10) (v 30)) (by decide) a ha
    simpa [hL] using this
  have p1 := ph_pushes (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)]) (Q := Q) hS (tmplA (v 10) (v 30)) hws
  have hv1 : (tmplA (v 10) (v 30)).map (Atom.ev (L ++ [(aν : ℤ)] ++ [(aF : ℤ)])) = tmplV K D := by
    have e10 : (L ++ [(aν : ℤ)] ++ [(aF : ℤ)]).getD 10 0 = (K : ℤ) := by
      rw [List.append_assoc]; rw [gA _ (by norm_num), h10]
    have e30 : (L ++ [(aν : ℤ)] ++ [(aF : ℤ)]).getD 30 0 = (D : ℤ) := by
      rw [List.append_assoc]; rw [gA _ (by norm_num), h30]
    simp only [tmplA, tmplV, List.map_cons, List.map_nil, Atom.ev, e10, e30]
  rw [hv1] at p1
  refine pt_seqP (pt_weak p1.1 (fun m hm => hm.1))
    (Q' := fun m => Q m ∧ m.heap.length = aF + 32 ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧
      HeapAt m aF (tmplV K D)) (fun m hm => ?_) ?_
  · have e := p1.2 m hm.1
    refine ⟨hQ m _ hm.1 ⟨_, e⟩, by rw [e, List.length_append, hm.2.1]; rfl, heapAt_ext e hm.2.2,
      heapAt_of_eq e hm.2.1⟩
  refine pt_hlen (x := ((aF + 32 : ℕ) : ℤ)) ?_ ?_
  · intro m hm; rw [hm.2.1]
  set ao := aF + 32 with hao
  -- the pairs
  have hS2 : StableM fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) :=
    (stH_and hQ (stH_and (stH_heapAt _ _) (stH_heapAt _ _))).stableM
  have l50 : (L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)]).length = 50 := by simp [hL]
  have e10 : (L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)]).getD 10 0 = (K : ℤ) := by rw [gB _ _ _ (by norm_num), h10]
  have q1 := ph_pairs (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)]) hS2 3 (ic := 10) (cnt := K)
    (by rw [l50]; norm_num) e10
  have q2 := ph_pairs (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)]) hS2 4 (ic := 10) (cnt := K)
    (by rw [l50]; norm_num) e10
  rw [l50] at q1 q2
  have lA : ((List.range K).flatMap (fun q : ℕ => [(3 : ℤ), (q : ℤ)])).length = 2 * K := by
    simp [List.length_flatMap]; ring
  refine pt_seqP (pt_weak q1.1 (fun m hm => ⟨hm.1, hm.2.2.1, hm.2.2.2⟩))
    (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      m.heap.length = ao + 2 * K ∧ HeapAt m ao ((List.range K).flatMap (fun q : ℕ => [(3 : ℤ), (q : ℤ)])))
    (fun m hm => ?_) ?_
  · have e := q1.2 m ⟨hm.1, hm.2.2.1, hm.2.2.2⟩
    exact ⟨hQ m _ hm.1 ⟨_, e⟩, heapAt_ext e hm.2.2.1, heapAt_ext e hm.2.2.2,
      by rw [e, List.length_append, hm.2.1, lA], heapAt_of_eq e hm.2.1⟩
  refine pt_seqP (pt_weak q2.1 (fun m hm => ⟨hm.1, hm.2.1, hm.2.2.1⟩))
    (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      HeapAt m ao (prsV K)) (fun m hm => ?_) ?_
  · have e := q2.2 m ⟨hm.1, hm.2.1, hm.2.2.1⟩
    exact ⟨hQ m _ hm.1 ⟨_, e⟩, heapAt_ext e hm.2.1, heapAt_ext e hm.2.2.1,
      heapAt_app hm.2.2.2.2 (by rw [hm.2.2.2.1, lA]) e⟩
  have hS3 : StableM fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      HeapAt m ao (prsV K) :=
    (stH_and hQ (stH_and (stH_heapAt _ _) (stH_and (stH_heapAt _ _) (stH_heapAt _ _)))).stableM
  -- the outputs and the call
  have o1 := pt_outs (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)])
    (Q := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      HeapAt m ao (prsV K)) [c 4, v 44, v 14] (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> simp [Atom.WS, hL])
  have o2 := pt_outs (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)])
    (Q := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      HeapAt m ao (prsV K)) [c 4, v 45, v 14] (by intro a ha; simp at ha; rcases ha with rfl | rfl | rfl <;> simp [Atom.WS, hL])
  have hm1 : [c 4, v 44, v 14].map (Atom.ev (L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)])) =
      [4, ((8 * i1 + 6 : ℕ) : ℤ), (KE : ℤ)] := by
    simp only [List.map_cons, List.map_nil, Atom.ev]; rw [gB _ _ _ (by norm_num), gB _ _ _ (by norm_num), h44, h14]
  have hm2 : [c 4, v 45, v 14].map (Atom.ev (L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)])) =
      [4, ((8 * i1 + 7 : ℕ) : ℤ), (KE : ℤ)] := by
    simp only [List.map_cons, List.map_nil, Atom.ev]; rw [gB _ _ _ (by norm_num), gB _ _ _ (by norm_num), h45, h14]
  rw [hm1] at o1; rw [hm2] at o2
  have t1 := pt_outH (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)])
    (Q := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      HeapAt m ao (prsV K)) hS3 (ib := 25) (ic := 23) (base := hT) (cnt := tgt.length) (src := tgt)
    (by rw [l50]; norm_num) (by rw [l50]; norm_num) (by rw [gB _ _ _ (by norm_num), h25])
    (by rw [gB _ _ _ (by norm_num), h23]) (fun m hm => (hheap m hm.1).1) le_rfl
  rw [l50, List.take_length] at t1
  have hargs : argVals (L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)])
      [v 38, v 10, c 2, v 40, v 42, c 0, v 47, v 48, c 32, v 48, c 32, v 49, v 49] =
      [((K + 2 : ℕ) : ℤ), (K : ℤ), 2, ((20 * (K + 2) + 2 : ℕ) : ℤ), ((4 * K + 4 : ℕ) : ℤ), 0, (aν : ℤ), (aF : ℤ),
        32, (aF : ℤ), 32, (ao : ℤ), (ao : ℤ)] := by
    simp only [argVals, List.map_cons, List.map_nil, Atom.ev]
    rw [gB _ _ _ (by norm_num), gB _ _ _ (by norm_num), gB _ _ _ (by norm_num), gB _ _ _ (by norm_num),
      h38, h10, h40, h42, g47 hL, g48 hL, g49 hL]
  have k1 := pt_callB (L := L ++ [(aν : ℤ)] ++ [(aF : ℤ)] ++ [(ao : ℤ)]) l50 rfl (allWS_spec (by decide))
    hargs (pt_weak (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧
      HeapAt m ao (prsV K)) (hTL aν aF ao) (fun m hm => hm.2))
  refine pt_seqP o1 (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧ HeapAt m ao (prsV K))
    (fun m hm => hS3 m _ _ hm) ?_
  refine pt_seqP t1 (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧ HeapAt m ao (prsV K))
    (fun m hm => hS3 m _ _ hm) ?_
  refine pt_seqP k1 (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧ HeapAt m ao (prsV K))
    (fun m hm => hS3 m _ _ hm) ?_
  refine pt_seqP o2 (Q' := fun m => Q m ∧ HeapAt m aν (gN.take (2 * K) ++ gN.drop cPW) ∧ HeapAt m aF (tmplV K D) ∧ HeapAt m ao (prsV K))
    (fun m hm => hS3 m _ _ hm) ?_
  exact t1

end TW5

end LP

end IBC

end LinearQuerySynthesis
