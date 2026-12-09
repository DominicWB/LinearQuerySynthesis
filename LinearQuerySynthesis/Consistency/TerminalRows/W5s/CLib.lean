import LinearQuerySynthesis.Consistency.TerminalPrep.TW12.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Mux
import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
set_option autoImplicit false

/-!
Inside one fixed instance every output, work bound and width bound of a sub-twin is a constant, so
the glue below is stated for constant data. Preconditions are monotone in the heap (`Mono`); a
heap-held let (`letL`, through the proved `IsTwin.mat`) and a scalar bind (`bindS`, `hgetS`) extend
them by `ExtL` / `ExtS`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ConnTwin

open IBC IBC.LP SLC TwinRC

/-! ## Monotone preconditions -/

/-- A precondition kept when the heap grows (whatever the output). -/
def Mono (pre : List ℤ → Mem → Prop) : Prop :=
  ∀ (xs : List ℤ) (m m' : Mem), (∃ t, m'.heap = m.heap ++ t) → pre xs m → pre xs m'

theorem heapAt_mono {m m' : Mem} (h : ∃ t, m'.heap = m.heap ++ t) {a : ℕ} {l : List ℤ}
    (hl : HeapAt m a l) : HeapAt m' a l := by
  obtain ⟨t, ht⟩ := h
  refine ⟨?_, fun j hj => ?_⟩
  · rw [ht, List.length_append]; have := hl.1; omega
  · rw [ht, getD_append_lt (by have := hl.1; omega)]; exact hl.2 j hj

theorem Mono.stable {pre : List ℤ → Mem → Prop} (h : Mono pre) : TW5.Stable pre :=
  fun xs m P env hp => h xs m _ (run_hprefix P env m) hp

/-- A scalar bound after the parameters. -/
def ExtS (pre : List ℤ → Mem → Prop) (k : ℕ) (s : ℤ) : List ℤ → Mem → Prop :=
  fun ys m => ∃ xs, ys = xs ++ [s] ∧ xs.length = k ∧ pre xs m

/-- A list copied to the heap: its length, the heap end and its address bound after the parameters. -/
def ExtL (pre : List ℤ → Mem → Prop) (k : ℕ) (v : List ℤ) : List ℤ → Mem → Prop :=
  fun ys m => ∃ (xs : List ℤ) (a : ℕ), ys = xs ++ [(v.length : ℤ), ((a + v.length : ℕ) : ℤ), (a : ℤ)] ∧
    xs.length = k ∧ pre xs m ∧ HeapAt m a v

theorem Mono.extS {pre : List ℤ → Mem → Prop} (h : Mono pre) (k : ℕ) (s : ℤ) : Mono (ExtS pre k s) := by
  rintro ys m m' ht ⟨xs, rfl, hl, hp⟩
  exact ⟨xs, rfl, hl, h xs m m' ht hp⟩


theorem mono_eq (v : List ℤ) : Mono (fun xs (_ : Mem) => xs = v) := by
  rintro xs m m' - rfl; rfl

/-! ## Glue for constant data -/

section Glue

variable {k : ℕ} {pre : List ℤ → Mem → Prop}

/-- **A heap let**: run `T`, copy its output to the heap, continue with `body`. -/
theorem letL {T body : LProg} (hM : Mono pre) {v o : List ℤ} {wT bT wB bB : ℕ}
    (hT : IsTwin T k pre (fun _ _ => v) (fun _ => wT) (fun _ => bT))
    (hb : IsTwin body (k + 3) (ExtL pre k v) (fun _ _ => o) (fun _ => wB) (fun _ => bB)) :
    IsTwin (matP k (shiftP T k 1) body) k pre (fun _ _ => o) (fun _ => wT + 7 * v.length + wB + 10)
      (fun _ => max bT bB) := by
  refine IsTwin.mat hT hb (fun xs m hl hp => ?_) _ _ (fun _ _ _ _ => le_refl _)
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  refine ⟨xs, (T.run xs m).heap.length, rfl, hl, hM xs m _ ⟨t ++ v, ?_⟩ hp, ?_, fun j hj => ?_⟩
  · show (T.run xs m).heap ++ v = _; rw [ht, List.append_assoc]
  · show _ ≤ ((T.run xs m).heap ++ v).length; rw [List.length_append]
  · show ((T.run xs m).heap ++ v).getD _ 0 = _
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega

/-- **A scalar bind** of a known value. -/
theorem bindS (o : Op) (a b : Atom) (ha : a.WS k) (hb' : b.WS k) {s : ℤ}
    (hval : ∀ xs m, xs.length = k → pre xs m → o.app (a.ev xs) (b.ev xs) = s) {body : LProg} {out : List ℤ}
    {wB bB : ℕ} (hb : IsTwin body (k + 1) (ExtS pre k s) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.bind o a b body) k pre (fun _ _ => out) (fun _ => wB + 1) (fun _ => max bB s.natAbs.size) := by
  refine TW5.bind o a b ha hb' hb (fun xs m hl hp => ⟨xs, by rw [hval xs m hl hp], hl, hp⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_max_left _ _) ?_
  intro Z xs m hl hp hB _ _ _ _
  rw [hval xs m hl hp]
  exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (le_of_max_le_right hB))

/-- **A heap read** of a known value. -/
theorem hgetS (a : Atom) (ha : a.WS k) {s : ℤ}
    (hval : ∀ xs m, xs.length = k → pre xs m → (a.ev xs).toNat < m.heap.length ∧
      m.heap.getD (a.ev xs).toNat 0 = s) {body : LProg} {out : List ℤ} {wB bB : ℕ}
    (hb : IsTwin body (k + 1) (ExtS pre k s) (fun _ _ => out) (fun _ => wB) (fun _ => bB)) :
    IsTwin (.hget a body) k pre (fun _ _ => out) (fun _ => wB + 2) (fun _ => bB) :=
  TW5.hget a ha hb (fun xs m hl hp => ⟨xs, by rw [(hval xs m hl hp).2], hl, hp⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => by omega) (fun _ _ _ _ => le_refl _)
    (fun xs m hl hp => (hval xs m hl hp).1)

/-- **Two twins in a row.** -/
theorem seqC {P Q : LProg} (hM : Mono pre) {u v : List ℤ} {wP bP wQ bQ : ℕ}
    (hP : IsTwin P k pre (fun _ _ => u) (fun _ => wP) (fun _ => bP))
    (hQ : IsTwin Q k pre (fun _ _ => v) (fun _ => wQ) (fun _ => bQ)) :
    IsTwin (.seq P Q) k pre (fun _ _ => u ++ v) (fun _ => wP + wQ) (fun _ => max bP bQ) :=
  TW5.seqS hM.stable hP hQ

/-- **A call** with constant data. -/
theorem callC {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {v : List ℤ} {wT bT : ℕ}
    (h : IsTwin T k' preT (fun _ _ => v) (fun _ => wT) (fun _ => bT)) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preT (argVals xs args) m) :
    IsTwin (T.call k' k args) k pre (fun _ _ => v) (fun _ => wT) (fun _ => max bT (TW5.argsLmax args)) :=
  TW5.callS (fT := fun _ => v) h args hk hargs hpre

/-- **Weaker constant bounds.** -/
theorem weakC {T : LProg} {pre' : List ℤ → Mem → Prop} {v v' : List ℤ} {w b w' b' : ℕ}
    (h : IsTwin T k pre (fun _ _ => v) (fun _ => w) (fun _ => b))
    (hp : ∀ xs m, xs.length = k → pre' xs m → pre xs m) (hv : v = v') (hw : w ≤ w') (hb : b ≤ b') :
    IsTwin T k pre' (fun _ _ => v') (fun _ => w') (fun _ => b') :=
  TW5.weaken h hp (fun _ _ _ _ => hv) (fun _ _ _ _ => hw) (fun _ _ _ _ => hb)

/-- **Constant writes.** -/
theorem outsC (as : List Atom) (has : ∀ a ∈ as, a.WS k) {v : List ℤ}
    (hv : ∀ xs m, xs.length = k → pre xs m → as.map (Atom.ev xs) = v) :
    IsTwin (TW5.outs as) k pre (fun _ _ => v) (fun _ => 2 * as.length) (fun _ => TW5.argsLmax as) :=
  TW5.ofFits (TW5.outs_ws as has) (fun xs m hl hp => by rw [TW5.outs_run, hv xs m hl hp])
    (fun xs m _ _ => by rw [TW5.outs_work]) (fun Z xs m _ _ _ _ _ h1 _ => TW5.outs_fits xs as m (by omega))
    (fun _ => by rw [TW5.outs_lmax])

end Glue

/-- **An address-free precondition**: a twin for every address is a twin for some address. -/
theorem exPre {α : Type} [Inhabited α] {T : LProg} {k : ℕ} {pre : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ a, IsTwin T k (pre a) out W B) :
    IsTwin T k (fun xs m => ∃ a, pre a xs m) out W B where
  ws := (h default).ws
  run xs m hl hp := by obtain ⟨a, ha⟩ := hp; exact (h a).run xs m hl ha
  work xs m hl hp := by obtain ⟨a, ha⟩ := hp; exact (h a).work xs m hl ha
  fits Z xs m hl hp := by obtain ⟨a, ha⟩ := hp; exact (h a).fits Z xs m hl ha

/-!  ## Loops with memory-free steps (as `loopF`) -/

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (getD_snoc_k)

/-- The precondition of a loop step: the parameters, then the index `i < n`. -/
def LoopPre (pre : List ℤ → Mem → Prop) (k n : ℕ) : List ℤ → Mem → Prop :=
  fun ys m => ∃ (xs : List ℤ) (i : ℕ), ys = xs ++ [(i : ℤ)] ∧ xs.length = k ∧ i < n ∧ pre xs m


/-- **A loop of `n` steps**: step `i` writes `f i`, costs at most `wb` and fits at `bB`. -/
theorem loopC {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : Mono pre) {body : LProg} (n : ℕ) (c : Atom)
    (hc : c.WS k) (hc0 : c.lmax = 0) (hn : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = n)
    (f : ℕ → List ℤ) (wb bB : ℕ)
    (hb : IsTwin body (k + 1) (LoopPre pre k n) (fun ys _ => f (ys.getD k 0).toNat) (fun _ => wb)
      (fun _ => bB)) :
    IsTwin (.loop c body) k pre (fun _ _ => (List.range n).flatMap f) (fun _ => 2 + n * (wb + 2))
      (fun _ => bB) := by
  have h := TW5.loopS (B := fun _ => bB) c hc hc0 hS.stable hb
    (fun xs m i hk hp hi => ⟨xs, i, rfl, hk, by rw [hn xs m hk hp] at hi; exact hi, hp⟩)
    (fun _ _ _ _ _ _ => le_refl _)
  refine TW5.weaken h (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun xs m hk hp => ?_)
    (fun _ _ _ _ => le_refl _)
  · simp only [hn xs m hk hp, getD_snoc_k hk, Int.toNat_natCast]
  · simp [hn xs m hk hp]

/-! ## List facts -/

export _root_.LinearQuerySynthesis.IBC.LP.W5aeK (encGtL_append)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (encGtL_flatMap)

theorem encL_append (a b : List ℕ) : encL (a ++ b) = encL a ++ encL b := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TW12K.encL_append, *]


end ConnTwin

end RandomSubcubic

end LinearQuerySynthesis

