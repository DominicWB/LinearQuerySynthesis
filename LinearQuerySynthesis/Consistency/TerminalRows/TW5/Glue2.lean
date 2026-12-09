import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue
set_option autoImplicit false

/-!
* `outs as`: write the values of the atoms `as` (a constant template); `outs_run`, `outs_work`,
  `outs_fits`, `outs_ws`, `outs_lmax`.
* `ofFits`: a twin from its run, work and `Fits` (the memory bound by `memB_run`).
* Stable preconditions (`Stable`: kept by every run, e.g. parameters and heap facts): `seqS`, `loopS`
  (the work is the sum over the iterations), `callS`.
* Heap reads of encoded lists: `heapAt_encL`, `encL_getD`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Exec Gen

/-- A variable atom. -/
abbrev av (i : ℕ) : Atom := .var i

/-- A literal atom. -/
abbrev al (c : ℤ) : Atom := .lit c


@[simp] theorem toNat_cast_add (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

@[simp] theorem toNat_cast_mul (a b : ℕ) : ((a : ℤ) * (b : ℤ)).toNat = a * b := by
  rw [← Nat.cast_mul, Int.toNat_natCast]

theorem encL_getD (l : List ℕ) (j : ℕ) : (encL l).getD j 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  simp only [encL, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp

theorem heapAt_encL {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ} (hj : j < l.length) :
    m.heap.getD (a + j) 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  rw [h.2 j (by simpa [encL] using hj), encL_getD]

theorem heapAt_encL_lt {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ}
    (hj : j < l.length) : a + j < m.heap.length := by
  have := h.1; simp only [encL, List.length_map] at this; omega

/-! ### Constant templates -/

/-- **Write the values of the atoms `as`.** -/
def outs : List Atom → LProg
  | [] => .skip
  | a :: as => .seq (.out a) (outs as)

theorem outs_run (env : List ℤ) : ∀ (as : List Atom) (m : Mem),
    (outs as).run env m = ⟨m.buf ++ as.map (Atom.ev env), m.heap⟩
  | [], m => by simp [outs, LProg.run]
  | a :: as, m => by
    simp only [outs, LProg.run, outs_run env as, List.map_cons, List.append_assoc, List.singleton_append]

theorem outs_work (env : List ℤ) : ∀ (as : List Atom) (m : Mem), (outs as).work env m = 2 * as.length
  | [], _ => rfl
  | a :: as, m => by
    simp only [outs, LProg.work, outs_work env as, List.length_cons]
    ring

theorem outs_fits {Z : ℕ} (env : List ℤ) : ∀ (as : List Atom) (m : Mem),
    m.buf.length + as.length < 2 ^ Z → (outs as).Fits Z env m
  | [], _, _ => trivial
  | a :: as, m, h => by
    simp only [List.length_cons] at h
    refine ⟨?_, ?_⟩
    · show m.buf.length + 1 < 2 ^ Z
      omega
    · apply outs_fits env as
      simp only [LProg.run, List.length_append, List.length_singleton]
      omega

theorem outs_ws {d : ℕ} : ∀ (as : List Atom), (∀ a ∈ as, a.WS d) → (outs as).WS d
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), outs_ws as fun b hb => h b (by simp [hb])⟩

theorem outs_lmax : ∀ (as : List Atom), (outs as).lmax = argsLmax as
  | [] => rfl
  | a :: as => by
    simp only [outs, LProg.lmax, outs_lmax as, argsLmax, List.map_cons, List.foldr_cons]

/-! ### A twin from its parts -/

theorem ofFits {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (ws : T.WS k)
    (run : ∀ xs m, xs.length = k → pre xs m → (T.run xs m).buf = m.buf ++ out xs m)
    (work : ∀ xs m, xs.length = k → pre xs m → T.work xs m ≤ W xs)
    (fits : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → T.Fits Z xs m)
    (hlit : ∀ xs, T.lmax ≤ B xs) : IsTwin T k pre out W B where
  ws := ws
  run := run
  work := work
  fits Z xs m hk hp hB hE hM h1 h2 := by
    have hF := fits Z xs m hk hp hB hE hM h1 h2
    exact ⟨hF, memB_run T xs m (lit_of_lmax T (lt_of_le_of_lt ((hlit xs).trans hB) Nat.lt_two_pow_self))
      hE hM hF⟩

/-! ### Stable preconditions -/

/-- **A precondition kept by every run** (parameters and facts about the heap, which only grows). -/
def Stable (pre : List ℤ → Mem → Prop) : Prop := ∀ xs m (P : LProg) (env : List ℤ), pre xs m → pre xs (P.run env m)

section St

variable {k : ℕ} {pre : List ℤ → Mem → Prop}

theorem seqS {P Q : LProg} {fP fQ : List ℤ → List ℤ} {WP WQ BP BQ : List ℤ → ℕ}
    (hS : Stable pre) (hP : IsTwin P k pre (fun xs _ => fP xs) WP BP)
    (hQ : IsTwin Q k pre (fun xs _ => fQ xs) WQ BQ) :
    IsTwin (.seq P Q) k pre (fun xs _ => fP xs ++ fQ xs) (fun xs => WP xs + WQ xs)
      (fun xs => max (BP xs) (BQ xs)) :=
  seq hP hQ (fun xs m _ hp => ⟨hp, hS xs m P xs hp⟩) (fun _ _ _ _ => rfl)

theorem loopS (c : Atom) (hc : c.WS k) (hcB : c.lmax = 0) {body : LProg} {preB : List ℤ → Mem → Prop}
    {fB : List ℤ → List ℤ} {WB BB B : List ℤ → ℕ}
    (hS : Stable pre) (hT : IsTwin body (k + 1) preB (fun ys _ => fB ys) WB BB)
    (hpre : ∀ xs m i, xs.length = k → pre xs m → i < (c.ev xs).toNat → preB (xs ++ [(i : ℤ)]) m)
    (hB : ∀ xs m i, xs.length = k → pre xs m → i < (c.ev xs).toNat → BB (xs ++ [(i : ℤ)]) ≤ B xs) :
    IsTwin (.loop c body) k pre
      (fun xs _ => (List.range (c.ev xs).toNat).flatMap fun i : ℕ => fB (xs ++ [(i : ℤ)]))
      (fun xs => 2 + ∑ j ∈ Finset.range (c.ev xs).toNat, (WB (xs ++ [(j : ℤ)]) + 2)) B :=
  loop c hc hT (fun xs _ _ m' => pre xs m') (fun xs (i : ℕ) => fB (xs ++ [(i : ℤ)]))
    (fun _ _ _ hp => hp)
    (fun xs _ i m' hk _ hi hI => ⟨hpre xs m' i hk hI hi, rfl, hS xs m' body _ hI⟩)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) hB hcB

theorem callS {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {fT : List ℤ → List ℤ}
    {WT BT : List ℤ → ℕ} (h : IsTwin T k' preT (fun ys _ => fT ys) WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS k)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preT (argVals xs args) m) :
    IsTwin (T.call k' k args) k pre (fun xs _ => fT (argVals xs args))
      (fun xs => WT (argVals xs args)) (fun xs => max (BT (argVals xs args)) (argsLmax args)) :=
  call h args hk hargs pre hpre

end St

end TW5

end LP

end IBC

end LinearQuerySynthesis
