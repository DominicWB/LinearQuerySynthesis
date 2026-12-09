import LinearQuerySynthesis.Consistency.TerminalRows.W5q.AngGen
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0TabPure
set_option autoImplicit false

/-!
`accP`: write `init`, then `n` steps, each reading the last written value (`blen`, `bget`) and writing the
next. `accR`: the same, copied to the heap (`matP`), and its last value read for a continuation.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace GateTwin

open IBC IBC.LP SLC TwinRC

/-- A precondition kept when the heap grows (the output is free). -/
def HMono (pre : List ℤ → Mem → Prop) : Prop :=
  ∀ xs (m m' : Mem), (∃ t, m'.heap = m.heap ++ t) → pre xs m → pre xs m'

theorem HMono.stable {pre : List ℤ → Mem → Prop} (h : HMono pre) : TW5.Stable pre :=
  fun xs m P env hp => h xs m _ (run_hprefix P env m) hp

theorem heapAt_mono {m m' : Mem} {a : ℕ} {l : List ℤ} (ht : ∃ t, m'.heap = m.heap ++ t) (h : HeapAt m a l) :
    HeapAt m' a l := by
  obtain ⟨t, ht⟩ := ht
  refine ⟨by rw [ht, List.length_append]; have := h.1; omega, fun j hj => ?_⟩
  rw [ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem getD_app (xs l : List ℤ) (j : ℕ) : (xs ++ l).getD (xs.length + j) 0 = l.getD j 0 := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.W5q.getD_append_len, *]

theorem take_app (xs l : List ℤ) : (xs ++ l).take xs.length = xs := List.take_left

/-- **Accumulation through the output** (level `k`; the step at level `k + 4`: `xs, i, ℓ, ℓ - 1, v`). -/
def accP (k : ℕ) (init n : Atom) (stepB : LProg) : LProg :=
  .seq (.out init) (.loop n (.blen (.bind .sub (.var (k + 1)) (.lit 1) (.bget (.var (k + 2)) stepB))))

theorem acc_twin {k : ℕ} {pre : List ℤ → Mem → Prop} (hS : TW5.Stable pre) (init n : Atom) (hinit : init.WS k)
    (hn : n.WS k) (hn0 : n.lmax = 0) (N : ℕ) (vals : List ℤ → ℕ → ℤ)
    (hN : ∀ xs m, xs.length = k → pre xs m → (n.ev xs).toNat = N)
    (h0 : ∀ xs m, xs.length = k → pre xs m → init.ev xs = vals xs 0)
    {stepB : LProg} (WS BS : ℕ)
    (hT : IsTwin stepB (k + 4) (fun ys m => ∃ (xs : List ℤ) (i ℓ : ℕ),
        ys = xs ++ [(i : ℤ), (ℓ : ℤ), (ℓ : ℤ) - 1, vals xs i] ∧ xs.length = k ∧ i < N ∧ pre xs m)
      (fun ys _ => [vals (ys.take k) ((ys.getD k 0).toNat + 1)]) (fun _ => WS) (fun _ => BS))
    (hlit : init.lmax ≤ BS) :
    IsTwin (accP k init n stepB) k pre (fun xs _ => (List.range (N + 1)).map (vals xs))
      (fun _ => 2 + (2 + N * (WS + 6))) (fun _ => BS) := by
  have hG := IsTwin.bget hT (k := k + 3) (a := .var (k + 2)) (by simp [Atom.WS])
    (pre := fun ys m => ∃ (xs : List ℤ) (i : ℕ) (bs : List ℤ), ys = xs ++ [(i : ℤ), ((bs.length + 1 : ℕ) : ℤ),
        ((bs.length + 1 : ℕ) : ℤ) - 1] ∧ xs.length = k ∧ i < N ∧ pre xs m ∧ m.buf = bs ++ [vals xs i])
    (by
      rintro ys m - ⟨xs, i, bs, rfl, rfl, hi, hp, hbuf⟩
      refine ⟨xs, i, bs.length + 1, ?_, rfl, hi, hp⟩
      have e : (((bs.length + 1 : ℕ) : ℤ) - 1).toNat = bs.length := by omega
      simp only [Atom.ev, getD_app, List.getD_cons_succ, List.getD_cons_zero, e, hbuf]
      simp [List.getD_eq_getElem?_getD])
    (fun _ => 2 + WS) (fun _ => BS) (fun _ _ _ _ => le_rfl)
    (by
      rintro Z ys m - ⟨xs, i, bs, rfl, rfl, hi, hp, hbuf⟩ hB - - - -
      refine ⟨?_, hB⟩
      have e : (((bs.length + 1 : ℕ) : ℤ) - 1).toNat = bs.length := by omega
      simp only [Atom.ev, getD_app, List.getD_cons_succ, List.getD_cons_zero, e, hbuf, List.length_append,
        List.length_singleton]
      omega)
  have hD := IsTwin.bind hG (k := k + 2) .sub (a := .var (k + 1)) (b := .lit 1) (by simp [Atom.WS])
    (by simp [Atom.WS])
    (pre := fun ys m => ∃ (xs : List ℤ) (i : ℕ) (bs : List ℤ), ys = xs ++ [(i : ℤ), ((bs.length + 1 : ℕ) : ℤ)] ∧
        xs.length = k ∧ i < N ∧ pre xs m ∧ m.buf = bs ++ [vals xs i])
    (by
      rintro ys m - ⟨xs, i, bs, rfl, rfl, hi, hp, hbuf⟩
      exact ⟨xs, i, bs, by simp [Atom.ev, Op.app], rfl, hi, hp, hbuf⟩)
    (fun _ => 3 + WS) (fun _ => BS) (fun _ _ _ _ => by omega)
    (by
      rintro Z ys m - ⟨xs, i, bs, rfl, rfl, hi, hp, hbuf⟩ hB - hM - -
      refine ⟨?_, hB⟩
      have := hM.2.2.1
      rw [hbuf] at this
      simp only [Atom.ev, Op.app, getD_app, List.getD_cons_succ, List.getD_cons_zero, List.length_append,
        List.length_singleton] at this ⊢
      omega)
  have hBd := IsTwin.blen hD (k := k + 1)
    (pre := fun ys m => ∃ (xs : List ℤ) (i : ℕ) (bs : List ℤ), ys = xs ++ [(i : ℤ)] ∧
        xs.length = k ∧ i < N ∧ pre xs m ∧ m.buf = bs ++ [vals xs i])
    (by
      rintro ys m - ⟨xs, i, bs, rfl, rfl, hi, hp, hbuf⟩
      exact ⟨xs, i, bs, by simp [hbuf], rfl, hi, hp, hbuf⟩)
    (fun _ => 4 + WS) (fun _ => BS) (fun _ _ _ _ => by omega) (fun _ _ _ _ _ hB _ _ _ _ => hB)
  -- the loop
  have hL := TW5.loop n hn hBd (pre := fun xs m => pre xs m ∧ ∃ bs, m.buf = bs ++ [vals xs 0])
    (out := fun xs _ => (List.range N).map fun i => vals xs (i + 1))
    (W := fun _ => 2 + N * (WS + 6)) (B := fun _ => BS)
    (fun xs m i m' => pre xs m' ∧ m'.buf = m.buf ++ (List.range i).map fun j => vals xs (j + 1))
    (fun xs i => [vals xs (i + 1)])
    (fun xs m _ hp => ⟨hp.1, by simp⟩)
    (by
      rintro xs m i m' rfl ⟨hp0, bs, hbs⟩ hi ⟨hp', hbuf⟩
      rw [hN xs m rfl hp0] at hi
      have hpre : ∃ bs', m'.buf = bs' ++ [vals xs i] := by
        rcases i with _ | j
        · exact ⟨bs, by simp [hbuf, hbs]⟩
        · exact ⟨m.buf ++ (List.range j).map fun j => vals xs (j + 1), by
            rw [hbuf, List.range_succ, List.map_append, List.append_assoc]; rfl⟩
      obtain ⟨bs', hbs'⟩ := hpre
      have hB0 : (fun ys m => ∃ (xs' : List ℤ) (i' : ℕ) (bs : List ℤ), ys = xs' ++ [(i' : ℤ)] ∧
          xs'.length = xs.length ∧ i' < N ∧ pre xs' m ∧ m.buf = bs ++ [vals xs' i']) (xs ++ [(i : ℤ)]) m' :=
        ⟨xs, i, bs', rfl, rfl, hi, hp', hbs'⟩
      have hO : ∀ v1 v2 v3 : ℤ, ((xs ++ [(i : ℤ)]) ++ [v1] ++ [v2] ++ [v3]).take xs.length = xs ∧
          (((xs ++ [(i : ℤ)]) ++ [v1] ++ [v2] ++ [v3]).getD xs.length 0).toNat = i := by
        intro v1 v2 v3
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        exact ⟨take_app _ _, by rw [show xs.length = xs.length + 0 from rfl, getD_app]; simp⟩
      refine ⟨hB0, ?_, hS xs m' _ _ hp', ?_⟩
      · simp only [hO]
      · rw [hBd.run _ m' (by simp) hB0, hbuf, List.append_assoc, List.range_succ, List.map_append]
        simp only [hO, List.map_cons, List.map_nil])
    (fun xs m _ hp => by
      rw [hN xs m (by assumption) hp.1, flatMap_single])
    (fun xs m hk hp => by
      rw [hN xs m hk hp.1]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      rw [show 4 + WS + 2 = WS + 6 by omega])
    (fun _ _ _ _ _ _ => le_rfl) hn0
  have hO1 : IsTwin (.out init) k pre (fun xs _ => [init.ev xs]) (fun _ => 2) (fun _ => BS) :=
    isTwin_out hinit (fun _ _ h => TW5.lit_lt_of_le (hlit.trans h))
  refine TW5.weaken (TW5.seq hO1 hL (fun xs m _ hp => ⟨hp, hS xs m _ _ hp, m.buf, by
      simp [LProg.run, h0 xs m (by assumption) hp]⟩) (out := fun xs _ => (List.range (N + 1)).map (vals xs))
      (fun xs m hk hp => by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map, h0 xs m hk hp]; rfl))
    (fun _ _ _ hp => hp) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => by simp)

/-- **An accumulation, copied to the heap, its last value read**; the continuation at level `k + 5` sees
`xs, N + 1, A + N + 1, A, A + N, v`. -/
def accR (k : ℕ) (init n : Atom) (stepB body : LProg) : LProg :=
  matP k (shiftP (accP k init n stepB) k 1) (.bind .sub (.var (k + 1)) (.lit 1) (.hget (.var (k + 3)) body))

theorem accR_twin {k : ℕ} {pre : List ℤ → Mem → Prop} (hMo : HMono pre) {init n : Atom} {stepB : LProg}
    {N : ℕ} {vals : List ℤ → ℕ → ℤ} {WA BA : ℕ}
    (hA : IsTwin (accP k init n stepB) k pre (fun xs _ => (List.range (N + 1)).map (vals xs)) (fun _ => WA)
      (fun _ => BA))
    {body : LProg} {F : List ℤ → List ℤ} {G : List ℤ → ℕ} {BB : ℕ}
    (hb : IsTwin body (k + 5) (fun ys m => ∃ (xs : List ℤ) (A : ℕ),
        ys = xs ++ [((N + 1 : ℕ) : ℤ), ((A + (N + 1) : ℕ) : ℤ), (A : ℤ), ((A + N : ℕ) : ℤ), vals xs N] ∧
        xs.length = k ∧ pre xs m ∧ HeapAt m A ((List.range (N + 1)).map (vals xs)))
      (fun ys _ => F ys) (fun ys => G ys) (fun _ => BB))
    (hF : ∀ xs l, xs.length = k → F (xs ++ l) = F xs) (hG : ∀ xs l, xs.length = k → G (xs ++ l) = G xs) :
    IsTwin (accR k init n stepB body) k pre (fun xs _ => F xs)
      (fun xs => WA + 7 * (N + 1) + (3 + G xs) + 10) (fun _ => max BA BB) := by
  have hH : IsTwin (.hget (.var (k + 3)) body) (k + 4)
      (fun ys m => ∃ (xs : List ℤ) (A : ℕ), ys = xs ++ [((N + 1 : ℕ) : ℤ), ((A + (N + 1) : ℕ) : ℤ), (A : ℤ),
        ((A + N : ℕ) : ℤ)] ∧ xs.length = k ∧ pre xs m ∧ HeapAt m A ((List.range (N + 1)).map (vals xs)))
      (fun ys _ => F ys) (fun ys => 2 + G ys) (fun _ => BB) := by
    have key : ∀ (xs : List ℤ) (A : ℕ) (m : Mem), HeapAt m A ((List.range (N + 1)).map (vals xs)) →
        m.heap.getD ((Atom.var (xs.length + 3)).ev (xs ++ [((N + 1 : ℕ) : ℤ), ((A + (N + 1) : ℕ) : ℤ), (A : ℤ),
          ((A + N : ℕ) : ℤ)])).toNat 0 = vals xs N ∧
        ((Atom.var (xs.length + 3)).ev (xs ++ [((N + 1 : ℕ) : ℤ), ((A + (N + 1) : ℕ) : ℤ), (A : ℤ),
          ((A + N : ℕ) : ℤ)])).toNat < m.heap.length := by
      intro xs A m hA'
      simp only [Atom.ev, getD_app, List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast]
      refine ⟨?_, by have := hA'.1; simp at this; omega⟩
      rw [hA'.2 N (by simp)]
      simp [List.getD_eq_getElem?_getD]
    refine TW5.hget (.var (k + 3)) (by simp [Atom.WS]) hb ?_ ?_ ?_ (fun _ _ _ _ => le_rfl) ?_
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      rw [(key xs A m hA').1]
      exact ⟨xs, A, by simp, rfl, hp, hA'⟩
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      simp only [List.append_assoc, hF xs _ rfl]
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      simp only [List.append_assoc, hG xs _ rfl, le_refl]
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      exact (key xs A m hA').2
  have hSb : IsTwin (.bind .sub (.var (k + 1)) (.lit 1) (.hget (.var (k + 3)) body)) (k + 3)
      (fun ys m => ∃ (xs : List ℤ) (A : ℕ), ys = xs ++ [((N + 1 : ℕ) : ℤ), ((A + (N + 1) : ℕ) : ℤ), (A : ℤ)] ∧
        xs.length = k ∧ pre xs m ∧ HeapAt m A ((List.range (N + 1)).map (vals xs)))
      (fun ys _ => F ys) (fun ys => 3 + G ys) (fun _ => BB) := by
    refine TW5.bind .sub (.var (k + 1)) (.lit 1) (by simp [Atom.WS]) (by simp [Atom.WS]) hH ?_ ?_ ?_
      (fun _ _ _ _ => le_rfl) ?_
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      refine ⟨xs, A, ?_, rfl, hp, hA'⟩
      simp only [Atom.ev, Op.app, getD_app, List.getD_cons_succ, List.getD_cons_zero, List.append_assoc,
        List.cons_append, List.nil_append]
      push_cast; ring_nf
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      simp only [List.append_assoc, hF xs _ rfl]
    · rintro ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩
      simp only [List.append_assoc, hG xs _ rfl]; omega
    · rintro Z ys m - ⟨xs, A, rfl, rfl, hp, hA'⟩ - - hM - -
      have := hA'.1
      have := hM.2.2.2
      simp only [Atom.ev, Op.app, getD_app, List.getD_cons_succ, List.getD_cons_zero, List.length_map,
        List.length_range] at *
      omega
  have hMt := IsTwin.mat hA hSb
    (fun xs m hk hp => by
      obtain ⟨t, ht⟩ := run_hprefix (accP k init n stepB) xs m
      refine ⟨xs, ((accP k init n stepB).run xs m).heap.length, by simp [matEnv], hk,
        hMo xs m _ ⟨t ++ (List.range (N + 1)).map (vals xs), by simp [matMem, ht]⟩ hp, heapAt_matMem_new _ _ _⟩)
    (fun xs => WA + 7 * (N + 1) + (3 + G xs) + 10) (fun _ => max BA BB)
    (fun xs m hk hp => by
      simp only [List.length_map, List.length_range, hG xs _ hk, le_refl])
    (fun _ _ _ _ => ⟨le_max_left _ _, le_max_right _ _⟩)
  refine TW5.weaken hMt (fun _ _ _ hp => hp) (fun xs m hk hp => ?_) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ => le_rfl)
  simp only [hF xs _ hk]

end GateTwin

end RandomSubcubic

end LinearQuerySynthesis
