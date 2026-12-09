import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhPure
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2

set_option autoImplicit false

/-! Supporting definitions and lemmas (`pt_seqH`, `pt_push`, `pt_out`, `he_seqH`, `he_out`, `he_iteT`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PhT

open IBC IBC.LP IBC.LP.TW5

section Kit

variable {L : List ℤ}

theorem pt_seqH {P P' : LProg} {Q Q' : Mem → Prop} {o₁ o₂ : List ℤ} {W₁ W₂ B₁ B₂ : ℕ}
    (h₁ : PT P L Q o₁ W₁ B₁) (h₂ : PT P' L Q' o₂ W₂ B₂) (hQ : ∀ m, Q m → Q' (P.run L m)) :
    PT (.seq P P') L Q (o₁ ++ o₂) (W₁ + W₂) (max B₁ B₂) :=
  seq h₁ h₂ (fun xs m _ hp => ⟨hp, hp.1, by rw [hp.1]; exact hQ m hp.2⟩) (fun _ _ _ _ => rfl)

theorem pt_push {Q : Mem → Prop} (a : Atom) (ha : a.WS L.length) : PT (.push a) L Q [] 2 a.lmax :=
  TW5.push a ha _

theorem pt_out {Q : Mem → Prop} (a : Atom) (ha : a.WS L.length) : PT (.out a) L Q [a.ev L] 2 a.lmax :=
  weaken (TW5.out a ha (fun xs m => xs = L ∧ Q m)) (fun _ _ _ hp => hp)
    (fun xs _ _ hp => by rw [hp.1]) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)

theorem he_seqH {P P' : LProg} {Q Q' : Mem → Prop} {h₁ h₂ : List ℤ} (e₁ : HE P L Q h₁) (e₂ : HE P' L Q' h₂)
    (hQ : ∀ m, Q m → Q' (P.run L m)) : HE (.seq P P') L Q (h₁ ++ h₂) := fun m hm => by
  show (P'.run L (P.run L m)).heap = _
  rw [e₂ _ (hQ m hm), e₁ m hm, List.append_assoc]

theorem he_out {Q : Mem → Prop} (a : Atom) : HE (.out a) L Q [] := fun m _ => by
  simp [LProg.run]

theorem he_iteT {Q : Mem → Prop} (cA : Atom) {p q : LProg} {hs : List ℤ} (h0 : cA.ev L ≠ 0)
    (e : HE p L Q hs) : HE (.ite cA p q) L Q hs := fun m hm => by
  show (if cA.ev L ≠ 0 then p.run L m else q.run L m).heap = _
  rw [ite_eq_left_of_eq_true _ _ (eq_true h0)]; exact e m hm

theorem he_iteF {Q : Mem → Prop} (cA : Atom) {p q : LProg} {hs : List ℤ} (h0 : cA.ev L = 0)
    (e : HE q L Q hs) : HE (.ite cA p q) L Q hs := fun m hm => by
  show (if cA.ev L ≠ 0 then p.run L m else q.run L m).heap = _
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_not.2 h0))]; exact e m hm

/-- The buffer does not matter to a heap fact. -/
def HeapOnly (Q : Mem → Prop) : Prop := ∀ m m' : Mem, m.heap = m'.heap → Q m → Q m'

theorem heapOnly_and {Q R : Mem → Prop} (h1 : HeapOnly Q) (h2 : HeapOnly R) : HeapOnly (fun m => Q m ∧ R m) :=
  fun m m' e h => ⟨h1 m m' e h.1, h2 m m' e h.2⟩

theorem heapOnly_heapAt (a : ℕ) (l : List ℤ) : HeapOnly (fun m => HeapAt m a l) := by
  intro m m' e h
  unfold HeapAt at h ⊢
  rw [← e]; exact h

theorem heapOnly_eq (H : List ℤ) : HeapOnly (fun m => m.heap = H) := fun m m' e h => by
  show m'.heap = H
  rw [← e]; exact h

theorem heapOnly_true : HeapOnly (fun _ => True) := fun _ _ _ _ => trivial

/-- A heap fact is kept by a run with a known heap effect. -/
theorem post_of_he {P : LProg} {Q Q' : Mem → Prop} {hs : List ℤ} (e : HE P L Q hs) (hQ' : HeapOnly Q')
    (h : ∀ m, Q m → Q' ⟨m.buf, m.heap ++ hs⟩) : ∀ m, Q m → Q' (P.run L m) := fun m hm =>
  hQ' _ _ (by rw [e m hm]) (h m hm)

/-! ### Recurrences on the heap -/

theorem rec_inv {Q : Mem → Prop} (hS : StableM Q) {body : LProg} {C : ℕ} (H0 : List ℤ) (cell : ℕ → List ℤ)
    (hE : ∀ i < C, HE body (L ++ [(i : ℤ)]) (fun m => Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell) (cell i)) :
    ∀ i < C, ∀ m, (Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell) →
      (Q (body.run (L ++ [(i : ℤ)]) m) ∧
        (body.run (L ++ [(i : ℤ)]) m).heap = H0 ++ (List.range (i + 1)).flatMap cell) := by
  intro i hi m hm
  refine ⟨hS m body _ hm.1, ?_⟩
  rw [hE i hi m hm, hm.2, List.range_succ, List.flatMap_append, List.append_assoc]
  simp

theorem pt_rec {Q : Mem → Prop} (hS : StableM Q) (cA : Atom) (hc : cA.WS L.length) (hcB : cA.lmax = 0)
    {C : ℕ} (hC : (cA.ev L).toNat = C) {body : LProg} (hws : body.WS (L.length + 1))
    (H0 : List ℤ) (cell g : ℕ → List ℤ) (Wi : ℕ → ℕ) (Bb : ℕ)
    (hT : ∀ i < C, PT body (L ++ [(i : ℤ)]) (fun m => Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell)
      (g i) (Wi i) Bb)
    (hE : ∀ i < C, HE body (L ++ [(i : ℤ)]) (fun m => Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell)
      (cell i)) :
    PT (.loop cA body) L (fun m => Q m ∧ m.heap = H0) ((List.range C).flatMap g)
      (2 + ∑ i ∈ Finset.range C, (Wi i + 2)) Bb := by
  have h := pt_loopS cA hc hcB hC hws (fun i m => Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell) g Wi Bb hT
    (rec_inv hS H0 cell hE)
  exact pt_weak h (fun m hm => ⟨hm.1, by simp [hm.2]⟩)

theorem rec_post {Q : Mem → Prop} (hS : StableM Q) (cA : Atom) {C : ℕ} (hC : (cA.ev L).toNat = C)
    {body : LProg} (H0 : List ℤ) (cell : ℕ → List ℤ)
    (hE : ∀ i < C, HE body (L ++ [(i : ℤ)]) (fun m => Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell)
      (cell i)) :
    ∀ m, (Q m ∧ m.heap = H0) →
      (Q ((LProg.loop cA body).run L m) ∧
        ((LProg.loop cA body).run L m).heap = H0 ++ (List.range C).flatMap cell) := by
  intro m hm
  show Q (iterM _ 0 (cA.ev L).toNat m) ∧ (iterM _ 0 (cA.ev L).toNat m).heap = _
  rw [hC]
  exact iterM_inv (Inv := fun i m => Q m ∧ m.heap = H0 ++ (List.range i).flatMap cell)
    (fun i m' hi hI => rec_inv hS H0 cell hE i hi m' hI) C 0 m (by omega) ⟨hm.1, by simp [hm.2]⟩

/-! ### Copy to the heap, calls -/

/-- **A memory fact kept when the heap grows.** -/
def HMono (Q : Mem → Prop) : Prop := ∀ m m' : Mem, Q m → m.heap <+: m'.heap → Q m'

theorem hmono_heapAt (a : ℕ) (l : List ℤ) : HMono (fun m => HeapAt m a l) := by
  intro m m' h ⟨t, ht⟩
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← ht, List.length_append]; have := h.1; omega
  · rw [← ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hmono_and {Q R : Mem → Prop} (h1 : HMono Q) (h2 : HMono R) : HMono (fun m => Q m ∧ R m) :=
  fun m m' h hp => ⟨h1 m m' h.1 hp, h2 m m' h.2 hp⟩

theorem hmono_true : HMono (fun _ => True) := fun _ _ _ _ => trivial

theorem HMono.stableM {Q : Mem → Prop} (h : HMono Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact h m _ hq ⟨t, ht.symm⟩

theorem HMono.heapOnly {Q : Mem → Prop} (h : HMono Q) : HeapOnly Q := fun m m' e hq =>
  h m m' hq ⟨[], by rw [e, List.append_nil]⟩

theorem pt_mat {Q : Mem → Prop} {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HMono Q)
    (hT : PT T L Q v WT BT)
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) o WB BB) :
    PT (matP L.length (shiftP T L.length 1) body) L Q o (WT + 7 * v.length + WB + 10) (max BT BB) := by
  have hb' : IsTwin body (L.length + 3)
      (fun xs m => ∃ a : ℕ, xs = L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)] ∧ Q m ∧
        HeapAt m a v)
      (fun _ _ => o) (fun _ => WB) (fun _ => BB) :=
    { ws := by have := (hb 0).ws; simpa using this
      run := fun xs m _ ⟨a, hx, hq, hh⟩ => (hb a).run xs m (by rw [hx]) ⟨hx, hq, hh⟩
      work := fun xs m _ ⟨a, hx, hq, hh⟩ => (hb a).work xs m (by rw [hx]) ⟨hx, hq, hh⟩
      fits := fun Z xs m _ ⟨a, hx, hq, hh⟩ => (hb a).fits Z xs m (by rw [hx]) ⟨hx, hq, hh⟩ }
  refine IsTwin.mat (pre := fun xs m => xs = L ∧ Q m) hT hb' (fun xs m _ hp => ?_) _ _
    (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, ?_, hQ m _ hp.2 ⟨t ++ v, ?_⟩, ?_⟩
  · rw [hp.1]; simp [matEnv]
  · show m.heap ++ (t ++ v) = (T.run xs m).heap ++ v
    rw [ht, List.append_assoc]
  · refine ⟨by simp [matMem], fun j hj => ?_⟩
    show ((T.run xs m).heap ++ v).getD ((T.run xs m).heap.length + j) 0 = v.getD j 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      ← List.getD_eq_getElem?_getD]

theorem pt_call {Q : Mem → Prop} {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS L.length)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' L.length args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  have := call (k := L.length) h args hk hargs (fun xs m => xs = L ∧ Q m)
    (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)
  exact weaken this (fun _ _ _ hp => hp) (fun xs m _ hp => by rw [hp.1]; exact hout m hp.2)
    (fun xs m _ hp => by rw [hp.1]) (fun xs m _ hp => by rw [hp.1])

/-- A `PT` twin as a target-form twin. -/
theorem of_pt {Q : Mem → Prop} {P : LProg} {o o' : List ℤ} {W W' B B' : ℕ}
    (h : PT P L Q o W B) (ho : o = o') (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs m => xs = L ∧ Q m) (fun _ _ => o') (fun _ => W') (fun _ => B') :=
  pt_mono (pt_eq h ho) hW hB

end Kit

theorem envB_mem {Z : ℕ} {L : List ℤ} (h : EnvB Z L) {x : ℕ} (hx : (x : ℤ) ∈ L) : x < 2 ^ Z := by
  have := h _ hx; simpa using this

theorem lt_of_size_le {x Z C : ℕ} (h : x.size + C ≤ Z) : x < 2 ^ Z :=
  lt_of_lt_of_le (Nat.lt_size_self x) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem natAbs_lt {x : ℕ} {Z : ℕ} (h : x < 2 ^ Z) : ((x : ℤ)).natAbs < 2 ^ Z := by simpa using h

end PhT

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
