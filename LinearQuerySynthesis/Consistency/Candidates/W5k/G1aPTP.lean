import LinearQuerySynthesis.Consistency.Candidates.W5k.G1aDecP
set_option autoImplicit false

/-!
`PTP P L Q o W B Q'`: `P` at `L` is a twin from `Q` (`TW5.PT`), and every run from `Q` ends in `Q'`. This
lets a heap-state fold (pushes) be sequenced: `ptp_seq`, `ptp_loop`. `HS a l h0 X`: the heap holds `l` at
`a` and, from `h0` on, exactly the stream `X`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowsTwin

open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin

/-- A twin with a post-state. -/
def PTP (P : LProg) (L : List ℤ) (Q : Mem → Prop) (o : List ℤ) (W B : ℕ) (Q' : Mem → Prop) : Prop :=
  PT P L Q o W B ∧ ∀ m, Q m → Q' (P.run L m)

/-- A property of the heap only. -/
def HeapOnly (Q : Mem → Prop) : Prop := ∀ m m' : Mem, m.heap = m'.heap → Q m → Q m'

theorem iterM_inv (f : ℕ → Mem → Mem) (Inv : ℕ → Mem → Prop) (C : ℕ)
    (h : ∀ i < C, ∀ m, Inv i m → Inv (i + 1) (f i m)) :
    ∀ k j m, j + k ≤ C → Inv j m → Inv (j + k) (iterM f j k m)
  | 0, _, _, _, hm => hm
  | k + 1, j, m, hk, hm => by
    rw [iterM]
    have := iterM_inv f Inv C h k (j + 1) (f j m) (by omega) (h j (by omega) m hm)
    rwa [show j + 1 + k = j + (k + 1) by omega] at this

section PTP

variable {L : List ℤ} {Q : Mem → Prop}

theorem pt_seqS {P P' : LProg} {Q' : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (h₁ : PT P L Q o₁ W₁ B₁) (h₂ : PT P' L Q' o₂ W₂ B₂) (hpost : ∀ m, Q m → Q' (P.run L m)) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  IBC.LP.TW5.seq h₁ h₂ (fun xs m _ hp => by obtain ⟨rfl, hq⟩ := hp; exact ⟨⟨rfl, hq⟩, rfl, hpost m hq⟩)
    (fun _ _ _ _ => rfl)

theorem ptp_seq {P P' : LProg} {Q₁ Q₂ : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (h₁ : PTP P L Q o₁ W₁ B₁ Q₁) (h₂ : PTP P' L Q₁ o₂ W₂ B₂ Q₂) :
    PTP (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) Q₂ :=
  ⟨pt_seqS h₁.1 h₂.1 h₁.2, fun m hm => h₂.2 _ (h₁.2 m hm)⟩

theorem ptp_bind (o : Op) (a b : Atom) (ha : a.WS L.length) (hb : b.WS L.length) {body : LProg}
    {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} {Q' : Mem → Prop} (hx : o.app (a.ev L) (b.ev L) = x)
    (hT : PTP body (L ++ [x]) Q ob Wb Bb Q')
    (hv : ∀ Z m, Bb ≤ Z → EnvB Z L → MemB Z m → Q m → m.heap.length + (1 + Wb) < 2 ^ Z →
      x.natAbs < 2 ^ Z) :
    PTP (.bind o a b body) L Q ob (1 + Wb) Bb Q' :=
  ⟨pt_bind o a b ha hb hx hT.1 hv, fun m hm => by
    show Q' (body.run (L ++ [o.app (a.ev L) (b.ev L)]) m)
    rw [hx]; exact hT.2 m hm⟩

theorem ptp_hget (a : Atom) (ha : a.WS L.length) {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ}
    {Q' : Mem → Prop} (hx : ∀ m, Q m → m.heap.getD (a.ev L).toNat 0 = x)
    (hadr : ∀ m, Q m → (a.ev L).toNat < m.heap.length) (hT : PTP body (L ++ [x]) Q ob Wb Bb Q') :
    PTP (.hget a body) L Q ob (2 + Wb) Bb Q' :=
  ⟨pt_hget a ha hx hadr hT.1, fun m hm => by
    show Q' (body.run (L ++ [m.heap.getD (a.ev L).toNat 0]) m)
    rw [hx m hm]; exact hT.2 m hm⟩

theorem ptp_hlen {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} {Q' : Mem → Prop}
    (hx : ∀ m, Q m → (m.heap.length : ℤ) = x) (hT : PTP body (L ++ [x]) Q ob Wb Bb Q') :
    PTP (.hlen body) L Q ob (1 + Wb) Bb Q' :=
  ⟨pt_hlen hx hT.1, fun m hm => by
    show Q' (body.run (L ++ [(m.heap.length : ℤ)]) m)
    rw [hx m hm]; exact hT.2 m hm⟩

theorem ptp_iteT (cA : Atom) (hc : cA.WS L.length) {p q : LProg} {o : List ℤ} {W B : ℕ} {Q' : Mem → Prop}
    (h0 : cA.ev L ≠ 0) (hp : PTP p L Q o W B Q') (hq : q.WS L.length) : PTP (.ite cA p q) L Q o (1 + W) B Q' :=
  ⟨pt_iteT cA hc h0 hp.1 hq, fun m hm => by
    show Q' (if cA.ev L ≠ 0 then p.run L m else q.run L m)
    simp only [ne_eq, h0, not_false_eq_true, ↓reduceIte]
    exact hp.2 m hm⟩

theorem ptp_iteF (cA : Atom) (hc : cA.WS L.length) {p q : LProg} {o : List ℤ} {W B : ℕ} {Q' : Mem → Prop}
    (h0 : cA.ev L = 0) (hq : PTP q L Q o W B Q') (hp : p.WS L.length) : PTP (.ite cA p q) L Q o (1 + W) B Q' :=
  ⟨pt_iteF cA hc h0 hq.1 hp, fun m hm => by
    show Q' (if cA.ev L ≠ 0 then p.run L m else q.run L m)
    simp only [ne_eq, h0, not_true_eq_false, ↓reduceIte]
    exact hq.2 m hm⟩

theorem ptp_push (a : Atom) (ha : a.WS L.length) {Q' : Mem → Prop}
    (hpost : ∀ m : Mem, Q m → Q' ⟨m.buf, m.heap ++ [a.ev L]⟩) : PTP (.push a) L Q [] 2 a.lmax Q' :=
  ⟨pt_push a ha, hpost⟩

theorem ptp_of {P : LProg} {o : List ℤ} {W B : ℕ} (h : PT P L Q o W B) (hn : noPush P = true)
    (hQ : HeapOnly Q) : PTP P L Q o W B Q :=
  ⟨h, fun m hm => hQ m _ (heap_run_of_noPush P hn L m).symm hm⟩

theorem ptp_mono {P : LProg} {o : List ℤ} {W B W' B' : ℕ} {Q' : Mem → Prop} (h : PTP P L Q o W B Q')
    (hW : W ≤ W') (hB : B ≤ B') : PTP P L Q o W' B' Q' :=
  ⟨pt_mono h.1 hW hB, h.2⟩

theorem ptp_eq {P : LProg} {o o' : List ℤ} {W B : ℕ} {Q' : Mem → Prop} (h : PTP P L Q o W B Q')
    (ho : o = o') : PTP P L Q o' W B Q' := ho ▸ h

theorem ptp_post {P : LProg} {o : List ℤ} {W B : ℕ} {Q' Q'' : Mem → Prop} (h : PTP P L Q o W B Q')
    (hq : ∀ m, Q' m → Q'' m) : PTP P L Q o W B Q'' :=
  ⟨h.1, fun m hm => hq _ (h.2 m hm)⟩

theorem ptp_pre {P : LProg} {o : List ℤ} {W B : ℕ} {Q₀ Q' : Mem → Prop} (h : PTP P L Q o W B Q')
    (hq : ∀ m, Q₀ m → Q m) : PTP P L Q₀ o W B Q' :=
  ⟨pt_weak h.1 hq, fun m hm => h.2 m (hq m hm)⟩

theorem ptp_loop (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0) {C : ℕ}
    (hC : (cA.ev L).toNat = C) {body : LProg} (hws : body.WS (L.length + 1))
    (Inv : ℕ → Mem → Prop) (g : ℕ → List ℤ) (Wi : ℕ → ℕ) (Bb : ℕ)
    (hT : ∀ i < C, PTP body (L ++ [(i : ℤ)]) (Inv i) (g i) (Wi i) Bb (Inv (i + 1))) :
    PTP (.loop cA body) L (Inv 0) ((List.range C).flatMap g) (2 + ∑ i ∈ Finset.range C, (Wi i + 2)) Bb
      (Inv C) :=
  ⟨pt_loopS cA hc hcB hC hws Inv g Wi Bb (fun i hi => (hT i hi).1) (fun i hi m hm => (hT i hi).2 m hm),
   fun m hm => by
    show Inv C (iterM (fun i m' => body.run (L ++ [(i : ℤ)]) m') 0 (cA.ev L).toNat m)
    rw [hC]
    simpa using iterM_inv _ Inv C (fun i hi m hm => (hT i hi).2 m hm) C 0 m (by omega) hm⟩

end PTP

/-! ## A heap holding a stream -/

/-- The heap holds `l` at `a` and, from `h0` on, exactly `X`. -/
def HS (a : ℕ) (l : List ℤ) (h0 : ℕ) (X : List ℤ) (m : Mem) : Prop :=
  HeapAt m a l ∧ HeapAt m h0 X ∧ m.heap.length = h0 + X.length

theorem hs_heapOnly (a : ℕ) (l : List ℤ) (h0 : ℕ) (X : List ℤ) : HeapOnly (HS a l h0 X) := by
  intro m m' e h
  unfold HS HeapAt at *
  rw [← e]; exact h

theorem heapAt_snoc {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (v : ℤ) :
    HeapAt ⟨m.buf, m.heap ++ [v]⟩ a l := by
  refine ⟨by simp only [List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  show (m.heap ++ [v]).getD (a + j) 0 = _
  rw [List.getD_append _ _ _ _ (by have := h.1; omega)]
  exact h.2 j hj

theorem hs_push {a : ℕ} {l : List ℤ} {h0 : ℕ} {X : List ℤ} {m : Mem} (h : HS a l h0 X m) (v : ℤ) :
    HS a l h0 (X ++ [v]) ⟨m.buf, m.heap ++ [v]⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨heapAt_snoc h1 v, ⟨by simp only [List.length_append]; omega, fun j hj => ?_⟩, by simp [h3]; omega⟩
  show (m.heap ++ [v]).getD (h0 + j) 0 = _
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j X.length with hjX | hjX
  · rw [List.getD_append _ _ _ _ (by omega), List.getD_append _ _ _ _ hjX]
    exact h2.2 j hjX
  · have hj' : j = X.length := by omega
    subst hj'
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ le_rfl]
    simp [h3]

theorem hs_get {a : ℕ} {l : List ℤ} {h0 : ℕ} {X : List ℤ} {m : Mem} (h : HS a l h0 X m) (j : ℕ)
    (hj : j < X.length) : m.heap.getD (h0 + j) 0 = X.getD j 0 := h.2.1.2 j hj

end RowsTwin

end RandomSubcubic

end LinearQuerySynthesis
