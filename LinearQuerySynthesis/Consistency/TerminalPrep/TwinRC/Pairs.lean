import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Kit
set_option autoImplicit false

/-!
`pairP v` over `[aP, aO, aT, s, L]` writes, for the pairs `(o_j, t_j)` read at `aO + s j`, `aT + s j`
(`j < L`), the lowered `CNOT o_j t_j` (`v = cp`), `CNOT (pos o_j) t_j` (`v = cpPos`, `pos` a table at
`aP`) or the exchange `swapRC o_j t_j` (`v = sw`): `pairTw`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

/-- The three loops over pairs. -/
inductive PV where
  | cp
  | cpPos
  | sw
  deriving DecidableEq

/-- The tail of one iteration (depth 11). -/
def pairT : PV → LProg
  | .cp => emit (tCX (V 8) (V 10))
  | .cpPos => .bind .add (V 0) (V 8) (.hget (V 11) (emit (tCX (V 12) (V 10))))
  | .sw => emit (tCX (V 8) (V 10) ++ tCX (V 10) (V 8) ++ tCX (V 8) (V 10))

/-- One iteration (index at level 5). -/
def pairB (v : PV) : LProg :=
  .bind .mul (V 3) (V 5) (.bind .add (V 1) (V 6) (.hget (V 7) (.bind .add (V 2) (V 6) (.hget (V 9) (pairT v)))))

/-- **The loop over the pairs.** -/
def pairP (v : PV) : LProg := .loop (V 4) (pairB v)

/-- The value of one pair. -/
def pairV (v : PV) (pos : ℕ → ℕ) (q : ℕ × ℕ) : List (EG ℕ) :=
  match v with
  | .cp => [EG.CNOT q.1 q.2]
  | .cpPos => [EG.CNOT (pos q.1) q.2]
  | .sw => [EG.CNOT q.1 q.2, EG.CNOT q.2 q.1, EG.CNOT q.1 q.2]

theorem flatMap_range_getD {α β : Type*} (f : α → List β) (d : α) : ∀ l : List α,
    (List.range l.length).flatMap (fun i => f (l.getD i d)) = l.flatMap f
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.flatMap_cons]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [flatMap_range_getD f d l]

/-- **The pairs `l` at `aO + s j`, `aT + s j`.** -/
def PairsAt (m : Mem) (aO aT s : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  ∀ j < l.length, aO + s * j < m.heap.length ∧ m.heap.getD (aO + s * j) 0 = ((l.getD j (0, 0)).1 : ℤ) ∧
    aT + s * j < m.heap.length ∧ m.heap.getD (aT + s * j) 0 = ((l.getD j (0, 0)).2 : ℤ)

theorem PairsAt.mono {m m' : Mem} {aO aT s : ℕ} {l : List (ℕ × ℕ)} (h : PairsAt m aO aT s l)
    (h' : ∃ t, m'.heap = m.heap ++ t) : PairsAt m' aO aT s l := by
  obtain ⟨t, ht⟩ := h'
  intro j hj
  obtain ⟨h1, h2, h3, h4⟩ := h j hj
  have e : ∀ x, x < m.heap.length → m'.heap.getD x 0 = m.heap.getD x 0 := fun x hx => by
    rw [ht, List.getD_eq_getElem?_getD, List.getElem?_append_left hx, ← List.getD_eq_getElem?_getD]
  have hl : m.heap.length ≤ m'.heap.length := by rw [ht, List.length_append]; omega
  exact ⟨by omega, by rw [e _ h1, h2], by omega, by rw [e _ h3, h4]⟩

/-- The position facts `cpPos` needs. -/
def PosOK (v : PV) (m : Mem) (aP N : ℕ) (pos : ℕ → ℕ) (l : List (ℕ × ℕ)) : Prop :=
  v = .cpPos → HeapAt m aP (tbl N pos) ∧ ∀ q ∈ l, q.1 < N

theorem PosOK.mono {v : PV} {m m' : Mem} {aP N : ℕ} {pos : ℕ → ℕ} {l : List (ℕ × ℕ)} (h : PosOK v m aP N pos l)
    (h' : ∃ t, m'.heap = m.heap ++ t) : PosOK v m' aP N pos l := fun hv =>
  ⟨HeapAt.mono (h hv).1 h', (h hv).2⟩

attribute [local simp] fits_emit_iff tCX encC IBC.LP.encG pairV

theorem pairB_spec (v : PV) (pos : ℕ → ℕ) {aP aO aT s L j o t : ℕ} {m : Mem}
    (h1 : aO + s * j < m.heap.length) (h2 : m.heap.getD (aO + s * j) 0 = (o : ℤ))
    (h3 : aT + s * j < m.heap.length) (h4 : m.heap.getD (aT + s * j) 0 = (t : ℤ))
    (hp : v = .cpPos → aP + o < m.heap.length ∧ m.heap.getD (aP + o) 0 = (pos o : ℤ)) :
    (pairB v).run [(aP : ℤ), aO, aT, s, L, j] m = ⟨m.buf ++ encC (pairV v pos (o, t)), m.heap⟩ ∧
    (pairB v).work [(aP : ℤ), aO, aT, s, L, j] m ≤ 26 ∧
    ∀ Z : ℕ, 2 ≤ Z → m.heap.length < 2 ^ Z → m.buf.length + 26 < 2 ^ Z →
      (pairB v).Fits Z [(aP : ℤ), aO, aT, s, L, j] m := by
  have t7 : ((aO : ℤ) + (s : ℤ) * (j : ℤ)).toNat = aO + s * j := by omega
  have t9 : ((aT : ℤ) + (s : ℤ) * (j : ℤ)).toNat = aT + s * j := by omega
  cases v with
  | cp =>
    simp only [pairB, pairT, LProg.run, LProg.work, LProg.Fits, ev_V, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, t7, t9, h2, h4]
    refine ⟨by simp, by simp, fun Z hZ hH hb => ?_⟩
    simp
    omega
  | cpPos =>
    obtain ⟨h5, h6⟩ := hp rfl
    have t11 : ((aP : ℤ) + (o : ℤ)).toNat = aP + o := by omega
    simp only [pairB, pairT, LProg.run, LProg.work, LProg.Fits, ev_V, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, t7, t9, h2, h4, t11, h6]
    refine ⟨by simp, by simp, fun Z hZ hH hb => ?_⟩
    simp
    omega
  | sw =>
    simp only [pairB, pairT, LProg.run, LProg.work, LProg.Fits, ev_V, Op.app, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, t7, t9, h2, h4]
    refine ⟨by simp, by simp, fun Z hZ hH hb => ?_⟩
    simp
    omega

section Loop

variable (v : PV) (pos : ℕ → ℕ) (N : ℕ) (l : List (ℕ × ℕ)) (aP aO aT s : ℕ)

/-- The precondition of one iteration. -/
def preP (ys : List ℤ) (m : Mem) : Prop :=
  ∃ j, j < l.length ∧ ys = [(aP : ℤ), aO, aT, s, l.length, j] ∧ PairsAt m aO aT s l ∧ PosOK v m aP N pos l

theorem pairB_ws : (pairB v).WS 6 := by
  cases v <;> simp [pairB, pairT, LProg.WS, Atom.WS, emit, tCX]

theorem pairB_lmax : (pairB v).lmax ≤ 3 := by
  cases v <;> simp [pairB, pairT, LProg.lmax, Atom.lmax, emit, tCX]

theorem pairB_spec' {j : ℕ} {m : Mem} (hj : j < l.length) (hPr : PairsAt m aO aT s l)
    (hPos : PosOK v m aP N pos l) :
    (pairB v).run [(aP : ℤ), aO, aT, s, l.length, j] m =
      ⟨m.buf ++ encC (pairV v pos (l.getD j (0, 0))), m.heap⟩ ∧
    (pairB v).work [(aP : ℤ), aO, aT, s, l.length, j] m ≤ 26 ∧
    ∀ Z : ℕ, 2 ≤ Z → m.heap.length < 2 ^ Z → m.buf.length + 26 < 2 ^ Z →
      (pairB v).Fits Z [(aP : ℤ), aO, aT, s, l.length, j] m := by
  obtain ⟨h1, h2, h3, h4⟩ := hPr j hj
  have hp : v = .cpPos → aP + (l.getD j (0, 0)).1 < m.heap.length ∧
      m.heap.getD (aP + (l.getD j (0, 0)).1) 0 = (pos (l.getD j (0, 0)).1 : ℤ) := fun hv => by
    obtain ⟨hT, hN⟩ := hPos hv
    have hq : (l.getD j (0, 0)).1 < N := hN _ (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj)
    have := HeapAt.read hT (j := (l.getD j (0, 0)).1) (by rw [length_tbl]; exact hq)
    rw [getD_tbl N pos hq] at this
    exact this
  exact pairB_spec v pos h1 h2 h3 h4 hp

theorem pairBTw : IsTwin (pairB v) 6 (preP v pos N l aP aO aT s)
    (fun ys _ => encC (pairV v pos (l.getD (ys.getD 5 0).toNat (0, 0)))) (fun _ => 26) (fun _ => 3) := by
  refine isTwin_of (pairB_ws v) ?_ ?_ ?_ (fun _ => pairB_lmax v)
  · rintro _ m _ ⟨j, hj, rfl, hPr, hPos⟩
    exact by simp [((pairB_spec' v pos N l aP aO aT s hj hPr hPos).1)]
  · rintro _ m _ ⟨j, hj, rfl, hPr, hPos⟩
    exact (pairB_spec' v pos N l aP aO aT s hj hPr hPos).2.1
  · rintro Z _ m _ ⟨j, hj, rfl, hPr, hPos⟩ hB - hM hb -
    exact (pairB_spec' v pos N l aP aO aT s hj hPr hPos).2.2 Z (by omega) hM.2.2.2 hb

/-- **The loop over the pairs is a twin.** -/
theorem pairTw : IsTwin (pairP v) 5
    (fun xs m => xs = [(aP : ℤ), aO, aT, s, l.length] ∧ PairsAt m aO aT s l ∧ PosOK v m aP N pos l)
    (fun _ _ => l.flatMap fun q => encC (pairV v pos q)) (fun _ => 28 * (l.length + 1)) (fun _ => 3) := by
  refine (IsTwin.loop (pairBTw v pos N l aP aO aT s) (V 4) (show 4 < 5 by omega) (fun _ => l.length)
    (fun _ => 26) (fun xs m _ hp => by rw [hp.1]; simp)
    (fun xs m j _ hp hj => ⟨j, hj, by rw [hp.1]; simp, hp.2⟩)
    (fun xs m j _ hp _ => ⟨hp.1, PairsAt.mono hp.2.1 (run_hprefix _ _ _), PosOK.mono hp.2.2 (run_hprefix _ _ _)⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3) (fun _ _ _ _ _ _ => le_refl _)).mono
    (fun _ _ _ h => h) ?_ (fun _ => by omega) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, -⟩
  rw [← flatMap_range_getD (fun q => encC (pairV v pos q)) (0, 0) l]
  apply List.flatMap_congr
  intro i _
  simp

end Loop


theorem encC_copyPos (l : List (ℕ × ℕ)) (pos : ℕ → ℕ) :
    encC (RCirc.lower (copyRC (l.map fun o => (pos o.1, o.2)))) = l.flatMap fun q => encC (pairV .cpPos pos q) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [copyRC, List.map_cons, List.map_map, RCirc.lower, List.flatMap_cons, encC_append] at ih ⊢
    rw [← ih]
    rfl

theorem encC_swaps (l : List (ℕ × ℕ)) (pos : ℕ → ℕ) :
    encC (RCirc.lower (swapsRC l)) = l.flatMap fun q => encC (pairV .sw pos q) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [swapsRC, List.flatMap_cons, lower_append, encC_append] at ih ⊢
    rw [ih]
    rfl

end TwinRC

end LinearQuerySynthesis
