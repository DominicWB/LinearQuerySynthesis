import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLibD
import LinearQuerySynthesis.Consistency.RowLayout.W3i.TwinLibE

set_option autoImplicit false

/-!
Proof of `IsTwin.foldS` of `TwinIface.lean`, under the same name. `foldSP` copies the state `s xs 0`
to the heap (`IsTwin.mat`), pushes its address and length, and loops: `iterP` reads the address and the
length from the heap top (`readTop`), calls `step` on `xs, i, address, length`, copies the new state
to the heap and pushes its address and length; at the end the last state goes to the output (`outHP`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen Refined.RS.GenA2 Elem

/-! ### Heap slices and the heap top -/


theorem getD_len (l l' : List ℤ) : (l ++ l').getD l.length 0 = l'.getD 0 0 := getD_len_add l l' 0

/-- The top of the heap: `l` at `a`, nothing after it. -/
def TopAt (M : Mem) (a : ℕ) (l : List ℤ) : Prop := HeapAt M a l ∧ M.heap.length = a + l.length

/-- A state followed by its address and its length (the heap top `foldSP` keeps). -/
def stTop (l : List ℤ) (a : ℕ) : List ℤ := l ++ [(a : ℤ), (l.length : ℤ)]

theorem topAt_append (b H l : List ℤ) : TopAt ⟨b, H ++ l⟩ H.length l :=
  ⟨⟨by simp, fun j _ => getD_len_add H l j⟩, by simp⟩

theorem topAt_push {M : Mem} {a : ℕ} {l : List ℤ} (h : TopAt M a l) (x : ℤ) :
    TopAt ⟨M.buf, M.heap ++ [x]⟩ a (l ++ [x]) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨by simp; omega, fun j hj => ?_⟩, by simp; omega⟩
  show (M.heap ++ [x]).getD (a + j) 0 = (l ++ [x]).getD j 0
  simp only [List.length_append, List.length_singleton] at hj
  by_cases hjl : j < l.length
  · rw [getD_append_lt (show a + j < M.heap.length by omega), getD_append_lt hjl]
    exact h2 j hjl
  · have hj' : j = l.length := by omega
    subst hj'
    rw [getD_snoc_len (l := M.heap) (show a + l.length = M.heap.length by omega), getD_snoc_len rfl]

/-- What `readTop` reads from a heap top `stTop l a`. -/
theorem topAt_vals {M : Mem} {a : ℕ} {l : List ℤ} (h : TopAt M a (stTop l a)) :
    2 ≤ M.heap.length ∧ M.heap.getD ((M.heap.length : ℤ) - 2).toNat 0 = (a : ℤ) ∧
      M.heap.getD ((M.heap.length : ℤ) - 2 + 1).toNat 0 = (l.length : ℤ) ∧ HeapAt M a l := by
  obtain ⟨hH, hlen⟩ := h
  have hl : (stTop l a).length = l.length + 2 := by simp [stTop]
  rw [hl] at hlen
  refine ⟨by omega, ?_, ?_, TW5.heapAt_take (l₂ := [(a : ℤ), (l.length : ℤ)]) hH⟩
  · rw [show ((M.heap.length : ℤ) - 2).toNat = a + l.length by omega, hH.2 l.length (by rw [hl]; omega)]
    exact getD_len l _
  · rw [show ((M.heap.length : ℤ) - 2 + 1).toNat = a + (l.length + 1) by omega,
      hH.2 (l.length + 1) (by rw [hl]; omega)]
    exact getD_len_add l _ 1

theorem heapAt_slice {M : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt M a l) : (M.heap.drop a).take l.length = l := by
  have h1 := h.1
  apply List.ext_getElem
  · rw [List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    have e := h.2 j hj2
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show a + j < M.heap.length by omega), List.getElem?_eq_getElem hj2,
      Option.getD_some, Option.getD_some] at e
    simp only [List.getElem_take, List.getElem_drop]
    exact e

/-- The heap slice `outHP` writes, on its parameters `[a, len]`. -/
def sliceV (ys : List ℤ) (M : Mem) : List ℤ := (M.heap.drop (ys.getD 0 0).toNat).take (ys.getD 1 0).toNat

/-- `outH_twin` over all slices. -/
theorem outHU_twin : IsTwin outHP 2
    (fun ys M => ∃ (a : ℕ) (l : List ℤ), ys = [(a : ℤ), (l.length : ℤ)] ∧ HeapAt M a l) sliceV
    (fun ys => 7 * (ys.getD 1 0).toNat + 2) (fun _ => 0) where
  ws := (outH_twin [] 0).ws
  run ys M _ hp := by
    obtain ⟨a, l, rfl, hH⟩ := hp
    rw [(outH_twin l a).run _ M rfl ⟨rfl, hH⟩]
    simp only [sliceV, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, heapAt_slice hH]
  work ys M _ hp := by
    obtain ⟨a, l, rfl, hH⟩ := hp
    have := (outH_twin l a).work _ M rfl ⟨rfl, hH⟩
    simpa using this
  fits Z ys M _ hp hB hE hM h1 h2 := by
    obtain ⟨a, l, rfl, hH⟩ := hp
    exact (outH_twin l a).fits Z _ M rfl ⟨rfl, hH⟩ hB hE hM (by simpa using h1) (by simpa using h2)

/-! ### Reading the heap top -/

/-- The values `readTop` binds: the heap length `H`, `H - 2`, the cell there, `H - 1`, the cell there. -/
def topVals (M : Mem) : List ℤ :=
  [(M.heap.length : ℤ), (M.heap.length : ℤ) - 2, M.heap.getD ((M.heap.length : ℤ) - 2).toNat 0,
    (M.heap.length : ℤ) - 2 + 1, M.heap.getD ((M.heap.length : ℤ) - 2 + 1).toNat 0]

section ReadTop

variable {d : ℕ} {env : List ℤ}

theorem run_readTop (hd : env.length = d) (body : LProg) (M : Mem) :
    (readTop d body).run env M = body.run (env ++ topVals M) M := by
  subst hd
  simp only [readTop, LProg.run, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_len_add, getD_len, List.getD_cons_succ, List.getD_cons_zero, topVals]

theorem work_readTop (hd : env.length = d) (body : LProg) (M : Mem) :
    (readTop d body).work env M = 1 + (1 + (2 + (1 + (2 + body.work (env ++ topVals M) M)))) := by
  subst hd
  simp only [readTop, LProg.work, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_len_add, getD_len, List.getD_cons_succ, List.getD_cons_zero, topVals]

theorem fits_readTop (hd : env.length = d) (body : LProg) (Z : ℕ) (M : Mem) :
    (readTop d body).Fits Z env M ↔ ((M.heap.length : ℤ) - 2).natAbs < 2 ^ Z ∧
      ((M.heap.length : ℤ) - 2).toNat < M.heap.length ∧ ((M.heap.length : ℤ) - 2 + 1).natAbs < 2 ^ Z ∧
      ((M.heap.length : ℤ) - 2 + 1).toNat < M.heap.length ∧ body.Fits Z (env ++ topVals M) M := by
  subst hd
  simp only [readTop, LProg.Fits, Atom.ev, Op.app, List.append_assoc, List.cons_append, List.nil_append,
    getD_len_add, getD_len, List.getD_cons_succ, List.getD_cons_zero, topVals]

end ReadTop

/-- **Read the heap top, then continue** (`readTop`). -/
theorem IsTwin.readTop {d : ℕ} {body : LProg} {pre preB : List ℤ → Mem → Prop}
    {outB : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ}
    (hT : IsTwin body (d + 5) preB outB WB BB)
    (htop : ∀ ys M, ys.length = d → pre ys M → 2 ≤ M.heap.length)
    (hpre : ∀ ys M, ys.length = d → pre ys M → preB (ys ++ topVals M) M)
    (hW : ∀ ys M, ys.length = d → pre ys M → 7 + WB (ys ++ topVals M) ≤ W ys)
    (hB : ∀ ys M, ys.length = d → pre ys M → BB (ys ++ topVals M) ≤ B ys) :
    IsTwin (readTop d body) d pre (fun ys M => outB (ys ++ topVals M) M) W B where
  ws := ⟨show d < d + 1 by omega, trivial, show d + 1 < d + 2 by omega, show d + 1 < d + 3 by omega, trivial,
    show d + 3 < d + 4 by omega, hT.ws⟩
  run ys M hl hp := by
    rw [run_readTop hl]
    exact hT.run _ M (by simp [hl, topVals]) (hpre ys M hl hp)
  work ys M hl hp := by
    rw [work_readTop hl]
    have := hT.work _ M (by simp [hl, topVals]) (hpre ys M hl hp)
    have := hW ys M hl hp
    omega
  fits Z ys M hl hp hBZ hE hM h1 h2 := by
    have ht := htop ys M hl hp
    have hw := hW ys M hl hp
    have hlen := hM.2.2.2
    have EB : EnvB Z (ys ++ topVals M) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hE x hx
      · simp only [topVals, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact getD_lt_of hM.2.1 _
        · omega
        · exact getD_lt_of hM.2.1 _
    obtain ⟨F, MB⟩ := hT.fits Z _ M (by simp [hl, topVals]) (hpre ys M hl hp) ((hB ys M hl hp).trans hBZ) EB hM
      (by omega) (by omega)
    refine ⟨(fits_readTop hl body Z M).2 ⟨by omega, by omega, by omega, by omega, F⟩, ?_⟩
    rw [run_readTop hl]
    exact MB

/-! ### Loops with a literal bound, and invariants -/

/-- `TW5.loop` with a literal count below the bound `B` (in place of `c.lmax = 0`). -/
theorem IsTwin.loopL {k : ℕ} (c : Atom) (hc : c.WS k) {body : LProg} {preB pre : List ℤ → Mem → Prop}
    {outB out : List ℤ → Mem → List ℤ} {WB BB W B : List ℤ → ℕ}
    (hT : IsTwin body (k + 1) preB outB WB BB)
    (Inv : List ℤ → Mem → ℕ → Mem → Prop) (g : List ℤ → ℕ → List ℤ)
    (h0 : ∀ xs m, xs.length = k → pre xs m → Inv xs m 0 m)
    (hstep : ∀ xs m i m', xs.length = k → pre xs m → i < (c.ev xs).toNat → Inv xs m i m' →
      preB (xs ++ [(i : ℤ)]) m' ∧ outB (xs ++ [(i : ℤ)]) m' = g xs i ∧
      Inv xs m (i + 1) (body.run (xs ++ [(i : ℤ)]) m'))
    (hout : ∀ xs m, xs.length = k → pre xs m →
      out xs m = (List.range (c.ev xs).toNat).flatMap (g xs))
    (hW : ∀ xs m, xs.length = k → pre xs m →
      2 + ∑ j ∈ Finset.range (c.ev xs).toNat, (WB (xs ++ [(j : ℤ)]) + 2) ≤ W xs)
    (hB : ∀ xs m i, xs.length = k → pre xs m → i < (c.ev xs).toNat → BB (xs ++ [(i : ℤ)]) ≤ B xs)
    (hcB : ∀ xs m, xs.length = k → pre xs m → c.lmax ≤ B xs) :
    IsTwin (.loop c body) k pre out W B where
  ws := ⟨hc, hT.ws⟩
  run xs m hk hp := by
    show (iterM _ 0 (c.ev xs).toNat m).buf = _
    have := (TW5.loop_aux hT xs hk _ (Inv xs m) (g xs) (fun i m' hi hI => hstep xs m i m' hk hp hi hI)
      (c.ev xs).toNat 0 m (by omega) (h0 xs m hk hp)).1
    rw [this, hout xs m hk hp, List.range_eq_range']
  work xs m hk hp := by
    show 2 + iterW _ _ 0 (c.ev xs).toNat m ≤ _
    have := (TW5.loop_aux hT xs hk _ (Inv xs m) (g xs) (fun i m' hi hI => hstep xs m i m' hk hp hi hI)
      (c.ev xs).toNat 0 m (by omega) (h0 xs m hk hp)).2
    simp only [Nat.zero_add] at this
    have := hW xs m hk hp
    omega
  fits Z xs m hk hp hBZ hE hM hb hh := by
    have hW' := hW xs m hk hp
    have hcl : c.Lit Z := by
      have h := hcB xs m hk hp
      cases c with
      | lit v => exact TW5.lit_lt_of_le (h.trans hBZ)
      | var _ => trivial
    have hC := atom_ev_lt' hE hcl
    have hC' : (c.ev xs).toNat < 2 ^ Z := lt_of_le_of_lt (L0.toNat_le_natAbs _) hC
    exact TW5.loop_fits hT xs hk _ (Inv xs m) (g xs) (fun i m' hi hI => hstep xs m i m' hk hp hi hI) Z hE
      hC' (fun i hi => (hB xs m i hk hp hi).trans hBZ) (c.ev xs).toNat 0 m (by omega) (h0 xs m hk hp) hM
      (by simp only [Nat.zero_add]; omega) (by simp only [Nat.zero_add]; omega)

theorem iterM_inv {f : ℕ → Mem → Mem} {C : ℕ} {Inv : ℕ → Mem → Prop}
    (hstep : ∀ i m', i < C → Inv i m' → Inv (i + 1) (f i m')) :
    ∀ (r i : ℕ) (m' : Mem), i + r = C → Inv i m' → Inv C (iterM f i r m')
  | 0, i, m', h, hI => by
    have e : i = C := by omega
    subst e
    exact hI
  | r + 1, i, m', h, hI => by
    rw [iterM]
    exact iterM_inv hstep r (i + 1) _ (by omega) (hstep i m' (by omega) hI)

/-! ### Parameters -/

theorem ev_take {k : ℕ} {c : Atom} (hc : c.WS k) {ys : List ℤ} (hk : k ≤ ys.length) :
    c.ev ys = c.ev (ys.take k) := by
  conv_lhs => rw [← List.take_append_drop k ys]
  exact atom_ev_append (by simp; omega) hc _

theorem argVals_step {k : ℕ} {ys : List ℤ} (hk : k ≤ ys.length) :
    argVals ys (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)]) =
      ys.take k ++ [ys.getD (k + 3) 0, ys.getD (k + 6) 0, ys.getD (k + 8) 0] := by
  unfold argVals
  rw [List.map_append]
  have h := argVals_idArgs (k := k) (xs := ys.take k) (ys := ys.drop k) (by simp; omega)
  rw [List.take_append_drop] at h
  unfold argVals at h
  rw [h]
  rfl

theorem stepArgs_ws (k : ℕ) : ∀ a ∈ (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)] : List Atom),
    a.WS (k + 9) := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact idArgs_ws (e := 9) a ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> simp only [Atom.WS] <;> omega

theorem stepArgs_lit (k Z : ℕ) : ∀ a ∈ (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)] : List Atom),
    a.Lit Z := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · simp only [idArgs, List.mem_map] at ha
    obtain ⟨j, -, rfl⟩ := ha
    trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> trivial

theorem stepArgs_length (k : ℕ) :
    (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)] : List Atom).length = k + 3 := by
  simp [idArgs_length]

theorem argVals_top {k : ℕ} {ys : List ℤ} (hl : ys.length = k + 4) (M : Mem) :
    argVals (ys ++ topVals M) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)]) =
      ys.take k ++ [ys.getD (k + 3) 0, M.heap.getD ((M.heap.length : ℤ) - 2).toNat 0,
        M.heap.getD ((M.heap.length : ℤ) - 2 + 1).toNat 0] := by
  rw [argVals_step (by simp; omega), List.take_append_of_le_length (by omega),
    getD_append_lt (show k + 3 < ys.length by omega), show k + 6 = ys.length + 2 by omega,
    show k + 8 = ys.length + 4 by omega, getD_len_add, getD_len_add]
  rfl

/-- **One step of `foldSP`**: the heap gets the new state, its address and its length. -/
theorem run_iterP {k : ℕ} (step : LProg) {ys : List ℤ} (hl : ys.length = k + 4) (M : Mem) {v : List ℤ}
    (hv : (step.run (argVals (ys ++ topVals M) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) M).buf =
      M.buf ++ v) :
    (iterP k step).run ys M =
      ⟨M.buf, (step.run (argVals (ys ++ topVals M) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) M).heap ++
        v ++ [(((step.run (argVals (ys ++ topVals M)
          (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) M).heap.length : ℕ) : ℤ), (v.length : ℤ)]⟩ := by
  have hY : (ys ++ topVals M).length = k + 9 := by simp [hl, topVals]
  have hM1 : matM (shiftP (step.call (k + 3) (k + 9) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)]))
      (k + 9) 1) (ys ++ topVals M) M =
      step.run (argVals (ys ++ topVals M) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) M := by
    show (shiftP _ (k + 9) 1).run ((ys ++ topVals M) ++ [(M.buf.length : ℤ)]) M = _
    rw [run_shiftP _ hY (by simp) M, run_call hY (stepArgs_length k) (stepArgs_ws k) step M]
  rw [iterP, run_readTop hl, run_matP' hY (by rw [hM1]; exact hv), hM1]
  simp only [LProg.run, Atom.ev, matMem]
  rw [show k + 11 = (ys ++ topVals M).length + 2 by omega, show k + 9 = (ys ++ topVals M).length + 0 by omega,
    getD_len_add, getD_len_add]
  simp only [matEnv, List.getD_cons_succ, List.getD_cons_zero, List.append_assoc, List.cons_append,
    List.nil_append]

/-! ### Preconditions of the parts of `foldSP` -/

section FoldPre

variable (k : ℕ) (pre : List ℤ → Mem → Prop) (K : List ℤ → ℕ) (s : List ℤ → ℕ → List ℤ)

/-- The step call (level `k + 9`): index `i`, address `a`, length of `s xs i`, the state at `a`. -/
def fPreC : List ℤ → Mem → Prop := fun ys M => ∃ i a : ℕ, ys.getD (k + 3) 0 = i ∧ ys.getD (k + 6) 0 = a ∧
  ys.getD (k + 8) 0 = ((s (ys.take k) i).length : ℤ) ∧ i < K (ys.take k) ∧ pre (ys.take k) M ∧
  HeapAt M a (s (ys.take k) i)

/-- One iteration (level `k + 4`): the state `i` on the heap top. -/
def fPreIt : List ℤ → Mem → Prop := fun ys M => ∃ i a : ℕ, ys.getD (k + 3) 0 = i ∧ i < K (ys.take k) ∧
  pre (ys.take k) M ∧ TopAt M a (stTop (s (ys.take k) i) a)

/-- The output call (level `k + 8`). -/
def fPreO : List ℤ → Mem → Prop := fun Y M => ∃ a : ℕ, Y.getD (k + 5) 0 = a ∧
  Y.getD (k + 7) 0 = ((s (Y.take k) (K (Y.take k))).length : ℤ) ∧ HeapAt M a (s (Y.take k) (K (Y.take k)))

/-- The output (level `k + 3`): the last state on the heap top. -/
def fPreT : List ℤ → Mem → Prop := fun ys M => ∃ a : ℕ, TopAt M a (stTop (s (ys.take k) (K (ys.take k))) a)

/-- The loop (level `k + 3`): the state `0` on the heap top. -/
def fPreL : List ℤ → Mem → Prop := fun ys M => pre (ys.take k) M ∧ ∃ a : ℕ, TopAt M a (stTop (s (ys.take k) 0) a)

/-- After the first push. -/
def fPreP2 : List ℤ → Mem → Prop := fun ys M => ∃ h : ℕ, ys.getD k 0 = ((s (ys.take k) 0).length : ℤ) ∧
  pre (ys.take k) M ∧ TopAt M h (s (ys.take k) 0 ++ [(h : ℤ)])

/-- The body after the copy of the first state (level `k + 3`). -/
def fPreB : List ℤ → Mem → Prop := fun ys M => ∃ h : ℕ, ys.getD (k + 2) 0 = h ∧
  ys.getD k 0 = ((s (ys.take k) 0).length : ℤ) ∧ pre (ys.take k) M ∧ TopAt M h (s (ys.take k) 0)

end FoldPre

/-! ### The fold -/

/-- **A fold with the state on the heap**: `init` writes `s xs 0`; for `i < K xs`, `step` on
`xs ++ [i, a, |s xs i|]` (with `s xs i` on the heap at `a`) writes `s xs (i + 1)`; the result is the
last state. The precondition `pre` must survive heap growth (`hmono`). Every state is copied once to
the heap (7 per cell) and the last one once to the output (7 per cell): with `Ls` a bound on the state
lengths, the work is `WI + K (Wu + 7 Ls + 32) + 14 Ls + 32`. -/
theorem IsTwin.foldS {init step : LProg} {k : ℕ} {pre preI preS : List ℤ → Mem → Prop}
    {outI outS : List ℤ → Mem → List ℤ} {WI BI WS BS : List ℤ → ℕ}
    (hI : IsTwin init k preI outI WI BI) (hS : IsTwin step (k + 3) preS outS WS BS)
    {c : Atom} (hc : c.WS k) (K : List ℤ → ℕ) (s : List ℤ → ℕ → List ℤ) (Wu Ls B : List ℤ → ℕ)
    (hK : ∀ xs m, xs.length = k → pre xs m → (c.ev xs).toNat = K xs)
    (hLs : ∀ xs i, xs.length = k → i ≤ K xs → (s xs i).length ≤ Ls xs)
    (hmono : ∀ xs m t, xs.length = k → pre xs m → pre xs ⟨m.buf, m.heap ++ t⟩)
    (hinit : ∀ xs m, xs.length = k → pre xs m → preI xs m ∧ outI xs m = s xs 0)
    (hstep : ∀ xs m i a, xs.length = k → pre xs m → i < K xs → HeapAt m a (s xs i) →
      preS (xs ++ [(i : ℤ), (a : ℤ), ((s xs i).length : ℤ)]) m ∧
      outS (xs ++ [(i : ℤ), (a : ℤ), ((s xs i).length : ℤ)]) m = s xs (i + 1) ∧
      WS (xs ++ [(i : ℤ), (a : ℤ), ((s xs i).length : ℤ)]) ≤ Wu xs ∧
      BS (xs ++ [(i : ℤ), (a : ℤ), ((s xs i).length : ℤ)]) ≤ B xs)
    (hB : ∀ xs, 2 ≤ B xs ∧ BI xs ≤ B xs ∧ c.lmax ≤ B xs) :
    IsTwin (foldSP k c init step) k pre (fun xs _ => s xs (K xs))
      (fun xs => WI xs + K xs * (Wu xs + 7 * Ls xs + 32) + 14 * Ls xs + 32) B := by
  -- 1. the step call (level `k + 9`)
  have TC : IsTwin (step.call (k + 3) (k + 9) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) (k + 9)
      (fPreC k pre K s)
      (fun ys M => outS (argVals ys (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) M)
      (fun ys => Wu (ys.take k)) (fun ys => B (ys.take k)) := by
    refine IsTwin.callT hS (stepArgs_length k) (stepArgs_ws k) _ ?_ _ _ ?_ ?_
    · rintro ys M hl ⟨i, a, e1, e2, e3, hi, hp, hH⟩
      rw [argVals_step (ys := ys) (by omega), e1, e2, e3]
      exact (hstep (ys.take k) M i a (by simp; omega) hp hi hH).1
    · rintro ys M hl ⟨i, a, e1, e2, e3, hi, hp, hH⟩
      rw [argVals_step (ys := ys) (by omega), e1, e2, e3]
      exact (hstep (ys.take k) M i a (by simp; omega) hp hi hH).2.2.1
    · rintro Z ys M hl ⟨i, a, e1, e2, e3, hi, hp, hH⟩ hBZ
      rw [argVals_step (ys := ys) (by omega), e1, e2, e3]
      exact ⟨(hstep (ys.take k) M i a (by simp; omega) hp hi hH).2.2.2.trans hBZ, stepArgs_lit k Z⟩
  -- 2. the two pushes after the copy of the new state (level `k + 12`)
  have TP : IsTwin (.seq (.push (.var (k + 11))) (.push (.var (k + 9)))) (k + 12) (fun _ _ => True)
      (fun _ _ => []) (fun _ => 4) (fun _ => 0) :=
    TW5.weaken (TW5.seq (TW5.push (.var (k + 11)) (show k + 11 < k + 12 by omega) (fun _ _ => True))
      (TW5.push (.var (k + 9)) (show k + 9 < k + 12 by omega) (fun _ _ => True)) (pre := fun _ _ => True)
      (out := fun _ _ => []) (fun _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ => rfl))
      (fun _ _ _ h => h) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => by simp [Atom.lmax])
  -- 3. the call, the copy and the pushes (level `k + 9`)
  have TM : IsTwin (matP (k + 9) (shiftP (step.call (k + 3) (k + 9)
      (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) (k + 9) 1)
      (.seq (.push (.var (k + 11))) (.push (.var (k + 9))))) (k + 9) (fPreC k pre K s)
      (fun _ _ => []) (fun ys => Wu (ys.take k) + 7 * Ls (ys.take k) + 14) (fun ys => B (ys.take k)) := by
    refine IsTwin.mat TC TP (fun _ _ _ _ => trivial) _ _ ?_ ?_
    · rintro ys M hl ⟨i, a, e1, e2, e3, hi, hp, hH⟩
      have hs := hstep (ys.take k) M i a (by simp; omega) hp hi hH
      have hL := hLs (ys.take k) (i + 1) (by simp; omega) (by omega)
      rw [argVals_step (ys := ys) (by omega), e1, e2, e3, hs.2.1]
      omega
    · intro ys M _ _
      exact ⟨le_refl _, Nat.zero_le _⟩
  -- 4. one iteration (level `k + 4`)
  have TI : IsTwin (iterP k step) (k + 4) (fPreIt k pre K s) (fun _ _ => [])
      (fun ys => Wu (ys.take k) + 7 * Ls (ys.take k) + 21) (fun ys => B (ys.take k)) := by
    refine IsTwin.readTop TM ?_ ?_ ?_ ?_
    · rintro ys M hl ⟨i, a, -, -, -, hT⟩
      exact (topAt_vals hT).1
    · rintro ys M hl ⟨i, a, e1, hi, hp, hT⟩
      obtain ⟨-, v1, v2, hH⟩ := topAt_vals hT
      have htk : (ys ++ topVals M).take k = ys.take k := List.take_append_of_le_length (by omega)
      refine ⟨i, a, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [getD_append_lt (l := ys) (show k + 3 < ys.length by omega)]
        exact e1
      · rw [show k + 6 = ys.length + 2 by omega, getD_len_add]
        exact v1
      · rw [show k + 8 = ys.length + 4 by omega, getD_len_add, htk]
        exact v2
      · rw [htk]; exact hi
      · rw [htk]; exact hp
      · rw [htk]; exact hH
    · intro ys M hl _
      show 7 + (Wu ((ys ++ topVals M).take k) + 7 * Ls ((ys ++ topVals M).take k) + 14) ≤ _
      rw [List.take_append_of_le_length (l₁ := ys) (show k ≤ ys.length by omega)]
      omega
    · intro ys M hl _
      exact le_of_eq (by rw [List.take_append_of_le_length (l₁ := ys) (show k ≤ ys.length by omega)])
  -- 5. the invariant of the loop: the state `i` on the heap top
  have hInv : ∀ (ys : List ℤ) (M : Mem) (i : ℕ), ys.length = k + 3 → i < K (ys.take k) →
      (pre (ys.take k) M ∧ ∃ a : ℕ, TopAt M a (stTop (s (ys.take k) i) a)) →
      (pre (ys.take k) ((iterP k step).run (ys ++ [(i : ℤ)]) M) ∧
        ∃ a : ℕ, TopAt ((iterP k step).run (ys ++ [(i : ℤ)]) M) a (stTop (s (ys.take k) (i + 1)) a)) := by
    rintro ys M i hl hi ⟨hp, a, hT⟩
    have hkl : (ys.take k).length = k := by simp; omega
    have htk : (ys ++ [(i : ℤ)]).take k = ys.take k := List.take_append_of_le_length (by omega)
    obtain ⟨-, v1, v2, hH⟩ := topAt_vals hT
    obtain ⟨hpS, hoS, -, -⟩ := hstep (ys.take k) M i a hkl hp hi hH
    have hA : argVals (ys ++ [(i : ℤ)] ++ topVals M) (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)]) =
        ys.take k ++ [(i : ℤ), (a : ℤ), ((s (ys.take k) i).length : ℤ)] := by
      rw [argVals_top (by simp; omega) M, htk, getD_snoc_len (by omega), v1, v2]
    have hbuf : (step.run (argVals (ys ++ [(i : ℤ)] ++ topVals M)
        (idArgs k ++ [.var (k + 3), .var (k + 6), .var (k + 8)])) M).buf = M.buf ++ s (ys.take k) (i + 1) := by
      rw [hA, hS.run _ M (by simp; omega) hpS, hoS]
    rw [run_iterP step (by simp; omega) M hbuf, hA]
    obtain ⟨t, ht⟩ := run_hprefix step (ys.take k ++ [(i : ℤ), (a : ℤ), ((s (ys.take k) i).length : ℤ)]) M
    refine ⟨?_, (step.run (ys.take k ++ [(i : ℤ), (a : ℤ), ((s (ys.take k) i).length : ℤ)]) M).heap.length, ?_⟩
    · rw [ht]
      simpa [List.append_assoc] using hmono (ys.take k) M (t ++ s (ys.take k) (i + 1) ++
        [(((M.heap ++ t).length : ℕ) : ℤ), ((s (ys.take k) (i + 1)).length : ℤ)]) hkl hp
    · simpa [stTop, List.append_assoc] using topAt_append M.buf
        (step.run (ys.take k ++ [(i : ℤ), (a : ℤ), ((s (ys.take k) i).length : ℤ)]) M).heap
        (stTop (s (ys.take k) (i + 1))
          (step.run (ys.take k ++ [(i : ℤ), (a : ℤ), ((s (ys.take k) i).length : ℤ)]) M).heap.length)
  -- 6. the loop (level `k + 3`)
  have TL : IsTwin (.loop c (iterP k step)) (k + 3) (fPreL k pre s) (fun _ _ => [])
      (fun ys => 2 + (c.ev ys).toNat * (Wu (ys.take k) + 7 * Ls (ys.take k) + 23)) (fun ys => B (ys.take k)) := by
    refine IsTwin.loopL c (atom_ws_mono (by omega) hc) TI
      (fun ys _ i M => pre (ys.take k) M ∧ ∃ a : ℕ, TopAt M a (stTop (s (ys.take k) i) a)) (fun _ _ => [])
      (fun _ _ _ hp => hp) ?_ (fun _ _ _ _ => by simp) ?_ ?_ ?_
    · rintro ys M0 i M hl - hi ⟨hp, a, hT⟩
      have hkl : (ys.take k).length = k := by simp; omega
      have hKe : (c.ev ys).toNat = K (ys.take k) := by
        rw [ev_take hc (show k ≤ ys.length by omega)]
        exact hK _ M hkl hp
      have htk : (ys ++ [(i : ℤ)]).take k = ys.take k := List.take_append_of_le_length (by omega)
      refine ⟨⟨i, a, getD_snoc_len (by omega), by rw [htk]; omega, by rw [htk]; exact hp, by rw [htk]; exact hT⟩,
        rfl, hInv ys M i hl (by omega) ⟨hp, a, hT⟩⟩
    · intro ys M hl _
      have e : ∀ j : ℕ, (ys ++ [(j : ℤ)]).take k = ys.take k :=
        fun j => List.take_append_of_le_length (by omega)
      simp only [e, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact le_of_eq (by ring)
    · intro ys M i hl _ _
      exact le_of_eq (by rw [List.take_append_of_le_length (l₁ := ys) (show k ≤ ys.length by omega)])
    · intro ys _ _ _
      exact (hB (ys.take k)).2.2
  -- 7. the output of the last state (levels `k + 8` and `k + 3`)
  have TO : IsTwin (outHP.call 2 (k + 8) [.var (k + 5), .var (k + 7)]) (k + 8) (fPreO k K s)
      (fun Y M => sliceV (argVals Y [.var (k + 5), .var (k + 7)]) M) (fun Y => 7 * Ls (Y.take k) + 2)
      (fun _ => 0) := by
    refine IsTwin.callT outHU_twin rfl ?_ _ ?_ _ _ ?_ ?_
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp only [Atom.WS] <;> omega
    · rintro Y M hl ⟨a, e1, e2, hH⟩
      exact ⟨a, _, by show [Y.getD (k + 5) 0, Y.getD (k + 7) 0] = _; rw [e1, e2], hH⟩
    · rintro Y M hl ⟨a, e1, e2, hH⟩
      show 7 * ([Y.getD (k + 5) 0, Y.getD (k + 7) 0].getD 1 0).toNat + 2 ≤ _
      have := hLs (Y.take k) (K (Y.take k)) (by simp; omega) le_rfl
      simp only [List.getD_cons_succ, List.getD_cons_zero, e2, Int.toNat_natCast]
      omega
    · intro Z Y M _ _ _
      refine ⟨Nat.zero_le _, ?_⟩
      intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> trivial
  have TT : IsTwin (LP.readTop (k + 3) (outHP.call 2 (k + 8) [.var (k + 5), .var (k + 7)])) (k + 3) (fPreT k K s)
      (fun ys _ => s (ys.take k) (K (ys.take k))) (fun ys => 7 * Ls (ys.take k) + 9) (fun _ => 0) := by
    refine TW5.weaken (IsTwin.readTop (pre := fPreT k K s) (W := fun ys => 7 * Ls (ys.take k) + 9)
      (B := fun _ => 0) TO ?_ ?_ ?_ ?_) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _)
      (fun _ _ _ _ => le_refl _)
    · rintro ys M hl ⟨a, hT⟩
      exact (topAt_vals hT).1
    · rintro ys M hl ⟨a, hT⟩
      obtain ⟨-, v1, v2, hH⟩ := topAt_vals hT
      have htk : (ys ++ topVals M).take k = ys.take k := List.take_append_of_le_length (by omega)
      refine ⟨a, ?_, ?_, ?_⟩
      · rw [show k + 5 = ys.length + 2 by omega, getD_len_add]
        exact v1
      · rw [show k + 7 = ys.length + 4 by omega, getD_len_add, htk]
        exact v2
      · rw [htk]; exact hH
    · intro ys M hl _
      show 7 + (7 * Ls ((ys ++ topVals M).take k) + 2) ≤ _
      rw [List.take_append_of_le_length (l₁ := ys) (show k ≤ ys.length by omega)]
      omega
    · intro ys M _ _
      exact le_refl _
    · rintro ys M hl ⟨a, hT⟩
      obtain ⟨-, v1, v2, hH⟩ := topAt_vals hT
      have e2 : (topVals M).getD 2 0 = (a : ℤ) := v1
      have e4 : (topVals M).getD 4 0 = ((s (ys.take k) (K (ys.take k))).length : ℤ) := v2
      show sliceV [(ys ++ topVals M).getD (k + 5) 0, (ys ++ topVals M).getD (k + 7) 0] M = _
      rw [show k + 5 = ys.length + 2 by omega, show k + 7 = ys.length + 4 by omega, getD_len_add, getD_len_add,
        e2, e4]
      simp only [sliceV, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast]
      exact heapAt_slice hH
  -- 8. the body after the copy of the first state (level `k + 3`)
  have R2 : IsTwin (.seq (.loop c (iterP k step))
      (LP.readTop (k + 3) (outHP.call 2 (k + 8) [.var (k + 5), .var (k + 7)]))) (k + 3) (fPreL k pre s)
      (fun ys _ => s (ys.take k) (K (ys.take k)))
      (fun ys => 2 + (c.ev ys).toNat * (Wu (ys.take k) + 7 * Ls (ys.take k) + 23) + (7 * Ls (ys.take k) + 9))
      (fun ys => max (B (ys.take k)) 0) := by
    refine TW5.seq TL TT ?_ (fun _ _ _ _ => rfl)
    rintro ys M hl ⟨hp, a, hT⟩
    have hkl : (ys.take k).length = k := by simp; omega
    have hKe : (c.ev ys).toNat = K (ys.take k) := by
      rw [ev_take hc (show k ≤ ys.length by omega)]
      exact hK _ M hkl hp
    refine ⟨⟨hp, a, hT⟩, ?_⟩
    have hend := iterM_inv (f := fun i m' => (iterP k step).run (ys ++ [(i : ℤ)]) m') (C := (c.ev ys).toNat)
      (Inv := fun i M' => pre (ys.take k) M' ∧ ∃ a : ℕ, TopAt M' a (stTop (s (ys.take k) i) a))
      (fun i M' hi hI => hInv ys M' i hl (by omega) hI) (c.ev ys).toNat 0 M (by omega) ⟨hp, a, hT⟩
    obtain ⟨a', hT'⟩ := hend.2
    refine ⟨a', ?_⟩
    rw [← hKe]
    exact hT'
  have R1 : IsTwin (.seq (.push (.var k)) (.seq (.loop c (iterP k step))
      (LP.readTop (k + 3) (outHP.call 2 (k + 8) [.var (k + 5), .var (k + 7)])))) (k + 3) (fPreP2 k pre s)
      (fun ys _ => s (ys.take k) (K (ys.take k)))
      (fun ys => 2 + (2 + (c.ev ys).toNat * (Wu (ys.take k) + 7 * Ls (ys.take k) + 23) + (7 * Ls (ys.take k) + 9)))
      (fun ys => max (Atom.var k).lmax (max (B (ys.take k)) 0)) := by
    refine TW5.seq (TW5.push (.var k) (show k < k + 3 by omega) (fPreP2 k pre s)) R2 ?_ (fun _ _ _ _ => rfl)
    rintro ys M hl ⟨h, e0, hp, hT⟩
    refine ⟨⟨h, e0, hp, hT⟩, hmono _ M _ (by simp; omega) hp, h, ?_⟩
    have h1 := topAt_push hT (ys.getD k 0)
    rw [e0, List.append_assoc] at h1
    show TopAt ⟨M.buf, M.heap ++ [ys.getD k 0]⟩ h (stTop (s (ys.take k) 0) h)
    rw [e0]
    exact h1
  have TB : IsTwin (.seq (.push (.var (k + 2))) (.seq (.push (.var k)) (.seq (.loop c (iterP k step))
      (LP.readTop (k + 3) (outHP.call 2 (k + 8) [.var (k + 5), .var (k + 7)]))))) (k + 3) (fPreB k pre s)
      (fun ys _ => s (ys.take k) (K (ys.take k)))
      (fun ys => 2 + (2 + (2 + (c.ev ys).toNat * (Wu (ys.take k) + 7 * Ls (ys.take k) + 23) +
        (7 * Ls (ys.take k) + 9))))
      (fun ys => max (Atom.var (k + 2)).lmax (max (Atom.var k).lmax (max (B (ys.take k)) 0))) := by
    refine TW5.seq (TW5.push (.var (k + 2)) (show k + 2 < k + 3 by omega) (fPreB k pre s)) R1 ?_
      (fun _ _ _ _ => rfl)
    rintro ys M hl ⟨h, e2, e0, hp, hT⟩
    refine ⟨⟨h, e2, e0, hp, hT⟩, h, e0, hmono _ M _ (by simp; omega) hp, ?_⟩
    show TopAt ⟨M.buf, M.heap ++ [ys.getD (k + 2) 0]⟩ h (s (ys.take k) 0 ++ [(h : ℤ)])
    rw [e2]
    exact topAt_push hT _
  -- 9. the copy of the first state, then the body
  have hI' : IsTwin init k pre outI WI BI :=
    TW5.weaken hI (fun xs m hl hp => (hinit xs m hl hp).1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_refl _)
      (fun _ _ _ _ => le_refl _)
  refine TW5.weaken (IsTwin.mat hI' TB ?_ (fun xs => WI xs + K xs * (Wu xs + 7 * Ls xs + 32) + 14 * Ls xs + 32) B
    ?_ ?_) (fun _ _ _ h => h) ?_ (fun _ _ _ _ => le_refl _) (fun _ _ _ _ => le_refl _)
  · intro xs m hl hp
    obtain ⟨-, hv⟩ := hinit xs m hl hp
    obtain ⟨t, ht⟩ := run_hprefix init xs m
    have htk : (xs ++ matEnv (init.run xs m) (outI xs m)).take k = xs := List.take_left' hl
    refine ⟨(init.run xs m).heap.length, ?_, ?_, ?_, ?_⟩
    · rw [show k + 2 = xs.length + 2 by omega, getD_len_add]
      rfl
    · rw [htk, ← hv]
      have e : (xs ++ matEnv (init.run xs m) (outI xs m)).getD xs.length 0 = ((outI xs m).length : ℤ) :=
        getD_len _ _
      rwa [hl] at e
    · rw [htk]
      simpa [matMem, ht, List.append_assoc] using hmono xs m (t ++ outI xs m) hl hp
    · rw [htk, ← hv]
      exact topAt_append m.buf (init.run xs m).heap (outI xs m)
  · intro xs m hl hp
    obtain ⟨-, hv⟩ := hinit xs m hl hp
    have hL0 := hLs xs 0 hl (Nat.zero_le _)
    have hmul : K xs * (Wu xs + 7 * Ls xs + 23) ≤ K xs * (Wu xs + 7 * Ls xs + 32) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [List.take_left' hl, atom_ev_append hl hc, hK xs m hl hp, hv]
    omega
  · intro xs m hl _
    refine ⟨(hB xs).2.1, ?_⟩
    show max (Atom.var (k + 2)).lmax (max (Atom.var k).lmax
      (max (B ((xs ++ matEnv (init.run xs m) (outI xs m)).take k)) 0)) ≤ B xs
    rw [List.take_left' hl]
    simp [Atom.lmax]
  · intro xs m hl _
    show s ((xs ++ matEnv (init.run xs m) (outI xs m)).take k)
      (K ((xs ++ matEnv (init.run xs m) (outI xs m)).take k)) = s xs (K xs)
    rw [List.take_left' hl]

end LP

end IBC

end LinearQuerySynthesis

