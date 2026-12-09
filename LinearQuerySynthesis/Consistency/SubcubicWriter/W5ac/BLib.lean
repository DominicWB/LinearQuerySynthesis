import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
`PT P L Q o W B` (the twin of `P` at the argument list `L`, with the memory fact `Q`) extended
by the constructs the candidate builder uses: a call of a target twin (`pt_call`), a copy to the heap
(`pt_mat`, over `IsTwin.mat`), a counted output (`pt_count`, over `IsTwin.count`), and a twin over an
existential precondition (`isTwin_ex`). `HM Q`: `Q` is a fact about the heap only, kept when the heap
grows (every fact used here is a conjunction of `HeapAt`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace BuildB

open Exec Gen TW5

/-! ## Heap facts -/

/-- **A fact about the heap only**, kept when the heap grows (any output). -/
def HM (Q : Mem → Prop) : Prop := ∀ (m : Mem) (b t : List ℤ), Q m → Q ⟨b, m.heap ++ t⟩

theorem HM.stable {Q : Mem → Prop} (h : HM Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  have e : P.run env m = ⟨(P.run env m).buf, m.heap ++ t⟩ := by rw [← ht]
  rw [e]; exact h m _ t hq

theorem HM.and {Q R : Mem → Prop} (h1 : HM Q) (h2 : HM R) : HM (fun m => Q m ∧ R m) :=
  fun m b t h => ⟨h1 m b t h.1, h2 m b t h.2⟩

theorem hm_heapAt (a : ℕ) (l : List ℤ) : HM (fun m => HeapAt m a l) := by
  intro m b t h
  refine ⟨?_, fun j hj => ?_⟩
  · show a + l.length ≤ (m.heap ++ t).length
    rw [List.length_append]; have := h.1; omega
  · show (m.heap ++ t).getD (a + j) 0 = _
    rw [getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hm_true : HM (fun _ => True) := fun _ _ _ _ => trivial

/-! ## Existential preconditions -/

/-- **A twin over an existential precondition** from twins at every witness. -/
theorem isTwin_ex {ι : Type} [Nonempty ι] {T : LProg} {k : ℕ} {pre : ι → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B where
  ws := (h (Classical.arbitrary ι)).ws
  run xs m hk hp := by obtain ⟨a, ha⟩ := hp; exact (h a).run xs m hk ha
  work xs m hk hp := by obtain ⟨a, ha⟩ := hp; exact (h a).work xs m hk ha
  fits Z xs m hk hp := by obtain ⟨a, ha⟩ := hp; exact (h a).fits Z xs m hk ha

/-- A twin at a list of length `k + e` as a twin of arity `L.length + e`. -/
theorem pt_arity {P : LProg} {L : List ℤ} (es : List ℤ) {Q : Mem → Prop} {o : List ℤ} {W B : ℕ}
    (h : PT P (L ++ es) Q o W B) :
    IsTwin P (L.length + es.length) (fun xs m => xs = L ++ es ∧ Q m) (fun _ _ => o) (fun _ => W)
      (fun _ => B) := by
  unfold PT at h; rw [List.length_append] at h; exact h

/-! ## Calls, copies, counts -/

section PT3

variable {L : List ℤ} {Q : Mem → Prop}

/-- **A call of a twin** at the argument list `L`: its arguments evaluate to `A`. -/
theorem pt_call {k' d : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} (h : IsTwin T k' preT outT WT BT) (hd : L.length = d) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS d) {A : List ℤ} (hA : argVals L args = A)
    (hpre : ∀ m, Q m → preT A m) {o : List ℤ} (ho : ∀ m, Q m → outT A m = o) {W B : ℕ}
    (hW : WT A ≤ W) (hB : max (BT A) (argsLmax args) ≤ B) :
    PT (T.call k' d args) L Q o W B := by
  subst hd
  exact weaken (call h args hk hargs (fun xs m => xs = L ∧ Q m)
      (fun xs m _ hp => by rw [hp.1, hA]; exact hpre m hp.2))
    (fun _ _ _ hp => hp) (fun xs m _ hp => by rw [hp.1, hA]; exact ho m hp.2)
    (fun xs m _ hp => by rw [hp.1, hA]; exact hW) (fun xs m _ hp => by rw [hp.1, hA]; exact hB)

/-- **Copy an output to the heap and continue** (`matP`): the body runs at every address of the
copy. -/
theorem pt_mat {T body : LProg} {d : ℕ} (hd : L.length = d) {v : List ℤ} {WT BT : ℕ}
    (hT : PT T L Q v WT BT) (hQ : HM Q) {ob : List ℤ} {Wb Bb : ℕ}
    (hb : ∀ a : ℕ, PT body (L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)])
      (fun m => Q m ∧ HeapAt m a v) ob Wb Bb) :
    PT (matP d (shiftP T d 1) body) L Q ob (WT + 7 * v.length + Wb + 10) (max BT Bb) := by
  subst hd
  have hb' : IsTwin body (L.length + 3)
      (fun ys m => ∃ a : ℕ, ys = L ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)] ∧
        (Q m ∧ HeapAt m a v)) (fun _ _ => ob) (fun _ => Wb) (fun _ => Bb) :=
    isTwin_ex (fun a => pt_arity _ (hb a))
  refine IsTwin.mat hT hb' (fun xs m _ hp => ?_) _ _ (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨(T.run xs m).heap.length, by simp [matEnv, hp.1], ?_, ?_⟩
  · show Q ⟨m.buf, (T.run xs m).heap ++ v⟩
    rw [ht, List.append_assoc]; exact hQ m _ _ hp.2
  · exact (topAt_append m.buf (T.run xs m).heap v).1

/-- **Count an output, then continue** (`count`): the counted program runs at every value of the
output length bound before it. -/
theorem pt_count {p body : LProg} {o : List ℤ} {Wp Bp : ℕ}
    (hp : ∀ t : ℕ, PT p (L ++ [(t : ℤ)]) Q o Wp Bp) (hQ : HM Q) {ob : List ℤ} {Wb Bb : ℕ}
    (hb : PT body (L ++ [(o.length : ℤ)]) Q ob Wb Bb) :
    PT (.count p body) L Q ob (4 + Wp + Wb) (max Bp Bb) := by
  have hp' : IsTwin p (L.length + 1) (fun ys m => ∃ t : ℕ, ys = L ++ [(t : ℤ)] ∧ Q m)
      (fun _ _ => o) (fun _ => Wp) (fun _ => Bp) :=
    isTwin_ex (fun t => pt_arity _ (hp t))
  have hb' := pt_arity _ hb
  refine IsTwin.count hp' hb' (fun xs m _ hpr => ⟨m.buf.length, by rw [hpr.1], hpr.2⟩)
    (fun xs m _ hpr => ⟨by rw [hpr.1], ?_⟩) _ _ (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨t, ht⟩ := run_hprefix p (xs ++ [(m.buf.length : ℤ)]) m
  show Q ⟨m.buf, (p.run (xs ++ [(m.buf.length : ℤ)]) m).heap⟩
  rw [ht]; exact hQ m _ _ hpr.2

/-- `pt_bind` with the body's arity named. -/
theorem pt_bind' (o : Op) (a b : Atom) {d : ℕ} (hd : L.length = d) (ha : a.WS d) (hb : b.WS d)
    {body : LProg} {x : ℤ} {ob : List ℤ} {Wb Bb : ℕ} (hx : o.app (a.ev L) (b.ev L) = x)
    (hT : PT body (L ++ [x]) Q ob Wb Bb)
    (hv : ∀ Z m, Bb ≤ Z → EnvB Z L → MemB Z m → Q m → m.heap.length + (1 + Wb) < 2 ^ Z →
      x.natAbs < 2 ^ Z) :
    PT (.bind o a b body) L Q ob (1 + Wb) Bb := by
  subst hd; exact pt_bind o a b ha hb hx hT hv

end PT3

/-! ## Numbers below the fit width -/

theorem lt_pow_of_le_size {x N Z : ℕ} (hx : x ≤ N) (hN : N.size ≤ Z) : x < 2 ^ Z :=
  lt_of_le_of_lt hx (lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) hN))

theorem natAbs_lt_of_le_size {x N Z : ℕ} (hx : x ≤ N) (hN : N.size ≤ Z) : ((x : ℤ)).natAbs < 2 ^ Z := by
  rw [Int.natAbs_natCast]; exact lt_pow_of_le_size hx hN

theorem size_le_size {a b : ℕ} (h : a ≤ b) : a.size ≤ b.size := Nat.size_le_size h

end BuildB

end LP

end IBC

end LinearQuerySynthesis
