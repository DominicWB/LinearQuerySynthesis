import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PPure
import LinearQuerySynthesis.Consistency.Candidates.TW5.Point2
import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Point2
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-! Supporting definitions and lemmas (`HM`, `hm_heapAt`, `hm_and`, `hm_true`, `HM.stableM`, `out_len_le`, ...). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace PK

open IBC IBC.LP IBC.LP.TW5 Exec Gen

/-- **A memory fact kept when the heap grows.** -/
def HM (Q : Mem → Prop) : Prop := ∀ m m' : Mem, Q m → m.heap <+: m'.heap → Q m'

theorem hm_heapAt (a : ℕ) (l : List ℤ) : HM (fun m => HeapAt m a l) := by
  intro m m' h ⟨t, ht⟩
  refine ⟨?_, fun j hj => ?_⟩
  · rw [← ht, List.length_append]; have := h.1; omega
  · rw [← ht, getD_append_lt (by have := h.1; omega)]; exact h.2 j hj

theorem hm_and {Q R : Mem → Prop} (h1 : HM Q) (h2 : HM R) : HM (fun m => Q m ∧ R m) :=
  fun m m' h hp => ⟨h1 m m' h.1 hp, h2 m m' h.2 hp⟩

theorem hm_true : HM (fun _ => True) := fun _ _ _ _ => trivial

theorem HM.stableM {Q : Mem → Prop} (h : HM Q) : StableM Q := by
  intro m P env hq
  obtain ⟨t, ht⟩ := run_hprefix P env m
  exact h m _ hq ⟨t, ht.symm⟩

/-- The output of a twin is at most its work. -/
theorem out_len_le {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) {xs : List ℤ} {m : Mem} (hl : xs.length = k)
    (hp : pre xs m) : (out xs m).length ≤ W xs := by
  have h1 := run_len_work T xs m
  have h2 := h.work xs m hl hp
  rw [h.run xs m hl hp, List.length_append] at h1
  omega

/-- **A fit width paid by the work**: if `2 ^ B ≤ W'` and `W ≤ W'`, any fit width `B'` will do. -/
theorem absorb {T : LProg} {k : ℕ} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (h : IsTwin T k pre out W B) (W' B' : List ℤ → ℕ)
    (hW : ∀ xs m, xs.length = k → pre xs m → W xs ≤ W' xs)
    (hB : ∀ xs m, xs.length = k → pre xs m → 2 ^ B xs ≤ W' xs) : IsTwin T k pre out W' B' where
  ws := h.ws
  run := h.run
  work xs m hk hp := (h.work xs m hk hp).trans (hW xs m hk hp)
  fits Z xs m hk hp _ hE hM h1 h2 := by
    have a1 := hW xs m hk hp
    have a2 := hB xs m hk hp
    have hBZ : B xs ≤ Z := by
      by_contra hc
      have : 2 ^ Z < 2 ^ B xs := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    exact h.fits Z xs m hk hp hBZ hE hM (by omega) (by omega)

section PT

variable {L : List ℤ} {Q : Mem → Prop}

/-- **Copy to heap, then continue**, at one argument list. -/
theorem pmat {T body : LProg} {v o : List ℤ} {WT BT WB BB : ℕ} (hQ : HM Q)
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

/-- **A call** of a twin at the values of atoms of the argument list. -/
theorem pcall {k' : ℕ} {T : LProg} {preT : List ℤ → Mem → Prop} {outT : List ℤ → Mem → List ℤ}
    {WT BT : List ℤ → ℕ} {o : List ℤ} (h : IsTwin T k' preT outT WT BT) (args : List Atom)
    (hk : args.length = k') (hargs : ∀ a ∈ args, a.WS L.length)
    (hpre : ∀ m, Q m → preT (argVals L args) m) (hout : ∀ m, Q m → outT (argVals L args) m = o) :
    PT (T.call k' L.length args) L Q o (WT (argVals L args)) (max (BT (argVals L args)) (argsLmax args)) := by
  have := call (k := L.length) h args hk hargs (fun xs m => xs = L ∧ Q m)
    (fun xs m _ hp => by rw [hp.1]; exact hpre m hp.2)
  exact weaken this (fun _ _ _ hp => hp) (fun xs m _ hp => by rw [hp.1]; exact hout m hp.2)
    (fun xs m _ hp => by rw [hp.1]) (fun xs m _ hp => by rw [hp.1])

/--  A `PT` twin as a target-form twin (`of_pt`). -/
theorem ofPT {P : LProg} {o o' : List ℤ} {W W' B B' : ℕ}
    (h : PT P L Q o W B) (ho : o = o') (hW : W ≤ W') (hB : B ≤ B') :
    IsTwin P L.length (fun xs m => xs = L ∧ Q m) (fun _ _ => o') (fun _ => W') (fun _ => B') :=
  pt_mono (pt_eq h ho) hW hB

/-- `absorb` at one argument list. -/
theorem pabsorb {P : LProg} {o : List ℤ} {W B : ℕ} (h : PT P L Q o W B) (W' B' : ℕ) (hW : W ≤ W')
    (hB : 2 ^ B ≤ W') : PT P L Q o W' B' :=
  absorb h (fun _ => W') (fun _ => B') (fun _ _ _ _ => hW) (fun _ _ _ _ => hB)

theorem pt_push' (a : Atom) (ha : a.WS L.length) : PT (.push a) L Q [] 2 a.lmax := TW5.push a ha _

end PT

theorem envB_lt {Z : ℕ} {L : List ℤ} (h : EnvB Z L) {x : ℕ} (hx : (x : ℤ) ∈ L) : x < 2 ^ Z := by
  have := h _ hx; simpa using this

theorem stableM_heapAt (a : ℕ) (l : List ℤ) : StableM (fun m => HeapAt m a l) :=
  fun _ P env h => heapAt_run h P env

theorem stableM_and {Q R : Mem → Prop} (h1 : StableM Q) (h2 : StableM R) : StableM (fun m => Q m ∧ R m) :=
  fun m P env h => ⟨h1 m P env h.1, h2 m P env h.2⟩

theorem sum_const_range (C W : ℕ) : ∑ _i ∈ Finset.range C, W = C * W := by simp

/-- `2 ^ x.size ≤ 2 x + 1`. -/
theorem two_pow_size_le (x : ℕ) : 2 ^ x.size ≤ 2 * x + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := Nat.size_le.mp (le_refl x.size)
    have h2 : 2 ^ (x.size - 1) ≤ x := by
      have hs : 0 < x.size := Nat.size_pos.mpr hx
      have := Nat.lt_size.mp (show x.size - 1 < x.size by omega)
      exact this
    have hs : 0 < x.size := Nat.size_pos.mpr hx
    have : 2 ^ x.size = 2 * 2 ^ (x.size - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

end PK

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
