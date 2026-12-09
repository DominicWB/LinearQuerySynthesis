import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Iface
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.UniformQGen.TW5.Glue

set_option autoImplicit false

/-!
* `IsTwin.extN`: a twin under a prefix of bindings (several values `f xs m` appended to the parameters,
  at a cost `c`), from the run, work and fits equations of the prefix.
* `IsTwin.exP`: a family of twins merged over an existential parameter.
* `heapAt_old`, `heapAt_new`: heap facts across `matP`.
* `rangeP`, `range_tw`: over `[c, len]`, the run `c, c + 1, …, c + len - 1` (`5 len + 2`).
* Local twin-emitter utilities (`isTwin_of`, `emit`, `V`, `L`, `HeapAt.mono`, `HeapAt.run`,
  `length_flatMap_w`) used alongside `UniformQGen/TwinRC/Iface.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW15

open Exec Gen TwinRC

/-! ### Auxiliary twin-composition lemmas -/

/-- **A twin from its facts**: the bit bound of the final memory from `memB_run`. -/
theorem isTwin_of {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k)
    (hrun : ∀ xs m, xs.length = k → pre xs m → (T.run xs m).buf = m.buf ++ out xs m)
    (hwork : ∀ xs m, xs.length = k → pre xs m → T.work xs m ≤ W xs)
    (hfits : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z → T.Fits Z xs m)
    (hlit : ∀ xs, T.lmax ≤ B xs) : IsTwin T k pre out W B where
  ws := hws
  run := hrun
  work := hwork
  fits Z xs m hl hp hB hE hM h1 h2 := by
    have F := hfits Z xs m hl hp hB hE hM h1 h2
    have hL : T.Lit Z := lit_of_lmax T (lt_of_le_of_lt ((hlit xs).trans hB) Nat.lt_two_pow_self)
    exact ⟨F, memB_run T xs m hL hE hM F⟩

/-- The output cells `as`, in order. -/
def emit : List Atom → LProg
  | [] => .skip
  | a :: as => .seq (.out a) (emit as)

@[simp] theorem run_emit : ∀ (as : List Atom) (env : List ℤ) (m : Mem),
    (emit as).run env m = ⟨m.buf ++ as.map (Atom.ev env), m.heap⟩
  | [], _, m => by simp [emit, LProg.run]
  | a :: as, env, m => by
    simp only [emit, LProg.run, run_emit as, List.map_cons, List.append_assoc, List.singleton_append]

@[simp] theorem work_emit : ∀ (as : List Atom) (env : List ℤ) (m : Mem), (emit as).work env m = 2 * as.length
  | [], _, _ => rfl
  | a :: as, env, m => by
    simp only [emit, LProg.work, work_emit as, List.length_cons]
    omega

theorem fits_emit_iff {Z : ℕ} (as : List Atom) (env : List ℤ) (m : Mem) :
    (emit as).Fits Z env m ↔ as.length = 0 ∨ m.buf.length + as.length < 2 ^ Z := by
  induction as generalizing m with
  | nil => simp [emit, LProg.Fits]
  | cons a as ih =>
    simp only [emit, LProg.Fits, LProg.run, ih, List.length_cons, List.length_append, List.length_nil]
    omega

theorem ws_emit {d : ℕ} : ∀ (as : List Atom), (∀ a ∈ as, a.WS d) → (emit as).WS d
  | [], _ => trivial
  | a :: as, h => ⟨h a (by simp), ws_emit as fun b hb => h b (by simp [hb])⟩

/-- The largest literal of a list of atoms. -/
def lmaxL : List Atom → ℕ
  | [] => 0
  | a :: as => max a.lmax (lmaxL as)

theorem lmax_emit : ∀ (as : List Atom), (emit as).lmax = lmaxL as
  | [] => rfl
  | a :: as => by simp only [emit, LProg.lmax, lmaxL, lmax_emit as]

theorem length_flatMap_w {α : Type*} (f : α → List ℤ) (w : ℕ) (hf : ∀ x, (f x).length = w) :
    ∀ (l : List α), (l.flatMap f).length = w * l.length
  | [] => by simp
  | x :: l => by
    rw [List.flatMap_cons, List.length_append, hf, length_flatMap_w f w hf l, List.length_cons]
    ring

/-- **Heap facts survive a run** (the heap only grows). -/
theorem HeapAt.mono {m m' : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (h' : ∃ t, m'.heap = m.heap ++ t) :
    HeapAt m' a l := by
  obtain ⟨t, ht⟩ := h'
  refine ⟨by rw [ht, List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [ht, List.getD_eq_getElem?_getD, List.getElem?_append_left (by have := h.1; omega),
    ← List.getD_eq_getElem?_getD]
  exact h.2 j hj

theorem HeapAt.run {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) (P : LProg) (env : List ℤ) :
    HeapAt (P.run env m) a l := HeapAt.mono h (run_hprefix P env m)

/-- The atoms `i`, `z`. -/
abbrev V (i : ℕ) : Atom := .var i
abbrev L (z : ℤ) : Atom := .lit z

@[simp] theorem ev_L (env : List ℤ) (z : ℤ) : (L z).ev env = z := rfl

@[simp] theorem ev_V (env : List ℤ) (i : ℕ) : (V i).ev env = env.getD i 0 := rfl

theorem length_encPr (l : List (ℕ × ℕ)) : (encPr l).length = 2 * l.length :=
  length_flatMap_w _ 2 (fun _ => rfl) l

/-! ### Prefixes, existentials, `matP` -/

theorem envB_app {Z : ℕ} {xs l : List ℤ} (hE : EnvB Z xs) (hl : ∀ v ∈ l, v.natAbs < 2 ^ Z) :
    EnvB Z (xs ++ l) := by
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact hE x hx
  · exact hl x hx

/-- **A twin under a prefix of bindings.** -/
theorem IsTwin.extN {P body : LProg} {k j : ℕ} {pre preB : List ℤ → Mem → Prop}
    {outB : List ℤ → Mem → List ℤ} {WB BB : List ℤ → ℕ}
    (h : IsTwin body (k + j) preB outB WB BB) (f : List ℤ → Mem → List ℤ)
    (hf : ∀ xs m, (f xs m).length = j) (c : ℕ) (cond : ℕ → List ℤ → Mem → Prop) (hws : P.WS k)
    (hrun : ∀ xs m, xs.length = k → P.run xs m = body.run (xs ++ f xs m) m)
    (hwork : ∀ xs m, xs.length = k → P.work xs m = c + body.work (xs ++ f xs m) m)
    (hfits : ∀ Z xs m, xs.length = k → cond Z xs m → body.Fits Z (xs ++ f xs m) m → P.Fits Z xs m)
    (hpre : ∀ xs m, xs.length = k → pre xs m → preB (xs ++ f xs m) m)
    (W B : List ℤ → ℕ) (hW : ∀ xs m, xs.length = k → pre xs m → c + WB (xs ++ f xs m) ≤ W xs)
    (hB : ∀ Z xs m, xs.length = k → pre xs m → B xs ≤ Z → EnvB Z xs → MemB Z m →
      m.buf.length + W xs < 2 ^ Z → m.heap.length + W xs < 2 ^ Z →
      cond Z xs m ∧ (∀ v ∈ f xs m, v.natAbs < 2 ^ Z) ∧ BB (xs ++ f xs m) ≤ Z) :
    IsTwin P k pre (fun xs m => outB (xs ++ f xs m) m) W B where
  ws := hws
  run xs m hl hp := by rw [hrun xs m hl]; exact h.run _ m (by simp [hl, hf]) (hpre xs m hl hp)
  work xs m hl hp := by
    rw [hwork xs m hl]
    have := h.work _ m (by simp [hl, hf]) (hpre xs m hl hp)
    have := hW xs m hl hp
    omega
  fits Z xs m hl hp hBZ hE hM h1 h2 := by
    obtain ⟨hc, hv, hb⟩ := hB Z xs m hl hp hBZ hE hM h1 h2
    have := hW xs m hl hp
    obtain ⟨F, M⟩ := h.fits Z _ m (by simp [hl, hf]) (hpre xs m hl hp) hb (envB_app hE hv) hM (by omega)
      (by omega)
    exact ⟨hfits Z xs m hl hc F, by rw [hrun xs m hl]; exact M⟩

/-- **A family of twins with one output is a twin** for the existential precondition. -/
theorem IsTwin.exP {ι : Type*} {T : LProg} {k : ℕ} {pre : ι → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (hws : T.WS k) (h : ∀ q, IsTwin T k (pre q) out W B) :
    IsTwin T k (fun xs m => ∃ q, pre q xs m) out W B where
  ws := hws
  run xs m hl := fun ⟨q, hq⟩ => (h q).run xs m hl hq
  work xs m hl := fun ⟨q, hq⟩ => (h q).work xs m hl hq
  fits Z xs m hl := fun ⟨q, hq⟩ => (h q).fits Z xs m hl hq

theorem heapAt_old {T : LProg} {xs : List ℤ} {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l)
    (v : List ℤ) : HeapAt (matMem m (T.run xs m) v) a l := by
  obtain ⟨t, ht⟩ := run_hprefix T xs m
  exact HeapAt.mono h ⟨t ++ v, by simp [matMem, ht]⟩

theorem heapAt_new (m m₁ : Mem) (v : List ℤ) : HeapAt (matMem m m₁ v) m₁.heap.length v := by
  refine ⟨by simp [matMem], fun j hj => ?_⟩
  simp only [matMem]
  rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-! ### Runs -/

/-- Over `[c, len]`: `c, c + 1, …, c + len - 1`. -/
def rangeP : LProg := .loop (.var 1) (.bind .add (.var 0) (.var 2) (.out (.var 3)))

theorem range_tw (c len M : ℕ) (hM : c + len ≤ M) :
    IsTwin rangeP 2 (fun xs _ => xs = [(c : ℤ), (len : ℤ)]) (fun _ _ => encL (List.range' c len))
      (fun _ => 5 * len + 2) (fun _ => M) := by
  have hbody : IsTwin (.bind .add (.var 0) (.var 2) (.out (.var 3))) 3
      (fun ys _ => ∃ i : ℕ, ys = [(c : ℤ), (len : ℤ), (i : ℤ)] ∧ i < len)
      (fun ys _ => [ys.getD 0 0 + ys.getD 2 0]) (fun _ => 3) (fun _ => M) := by
    refine isTwin_of ⟨show 0 < 3 by omega, show 2 < 3 by omega, show 3 < 4 by omega⟩ ?_ ?_ ?_
      (fun _ => by simp [LProg.lmax, Atom.lmax])
    · rintro ys m - ⟨i, rfl, -⟩
      simp [LProg.run, Atom.ev, Op.app]
    · rintro ys m - ⟨i, rfl, -⟩
      simp [LProg.work]
    · rintro Z ys m - ⟨i, rfl, hi⟩ hB - - h1 -
      simp only [LProg.Fits, Atom.ev, Op.app, List.getD_cons_zero, List.getD_cons_succ]
      have h3 : c + i < 2 ^ Z := lt_of_lt_of_le (by omega) (Nat.lt_two_pow_self (n := Z)).le
      refine ⟨by omega, by omega⟩
  have hL := IsTwin.loop (pre := fun xs _ => xs = [(c : ℤ), (len : ℤ)]) (outB := fun ys => [ys.getD 0 0 + ys.getD 2 0])
    hbody (.var 1) (show 1 < 2 by omega) (fun _ => len) (fun _ => 3)
    (fun xs m _ hp => by rw [hp]; simp [Atom.ev])
    (fun xs m i _ hp hi => ⟨i, by rw [hp]; rfl, hi⟩)
    (fun xs m i _ hp _ => hp) (fun _ _ _ _ _ _ => le_refl _) (fun _ => M) (fun _ _ _ _ _ _ => le_refl _)
  refine hL.mono (fun _ _ _ h => h) (fun xs m _ hp => ?_) (fun _ => by omega) (fun _ => le_refl _)
  rw [hp, List.range'_eq_map_range, encL, List.map_map, List.map_eq_flatMap]
  apply List.flatMap_congr
  intro i _
  simp

end TW15

end LP

end IBC

end LinearQuerySynthesis
