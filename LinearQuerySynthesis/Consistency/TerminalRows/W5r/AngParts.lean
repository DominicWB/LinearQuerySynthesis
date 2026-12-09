import LinearQuerySynthesis.Consistency.TerminalRows.W5r.AngForm
set_option autoImplicit false

/-!
Parameters `[W, prec, b]`, then (levels `3 … 7`) `W - 1`, `nS b = b - 1`, `b + 2`, `prec + b`,
`prec + b + 1`; the root table `angTab prec (b + 2)` (`AngC.rre`, `AngC.rim`, from (b)'s `angle_twin`)
copied to the heap (levels `8 … 10`), the powers `pows (prec + b + 1)` copied to the heap (levels
`11 … 13`). This file proves `bBody_PT` (assembled into `rest_PT` in `TerminalRows/W5r/AngRest.lean:216`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open IBC IBC.LP SLC

/-- The table of root numerators written by `angle_twin`. -/
def angTab (prec n : ℕ) : List ℤ := (List.range n).flatMap fun K => [AngC.rre prec K, AngC.rim prec K]

theorem angTab_length (prec n : ℕ) : (angTab prec n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [angTab, List.range_succ] at ih ⊢; omega

theorem angTab_getD (prec n K : ℕ) (hK : K < n) :
    (angTab prec n).getD (2 * K) 0 = AngC.rre prec K ∧ (angTab prec n).getD (2 * K + 1) 0 = AngC.rim prec K := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hl := angTab_length prec n
    rw [angTab, List.range_succ, List.flatMap_append] at *
    rcases Nat.lt_succ_iff_lt_or_eq.1 hK with h | rfl
    · rw [getD_append_lt (by omega), getD_append_lt (by omega)]; exact ih h
    · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by rw [hl]), List.getElem?_append_right (by rw [hl]; omega), hl]
      simp

theorem pows_length (n : ℕ) : (pows n).length = n := by simp [pows]

theorem pows_getD (n t : ℕ) (ht : t < n) : (pows n).getD t 0 = 2 ^ t := by
  simp [pows, List.getD_eq_getElem?_getD, ht]

/-! ## Checking atom lists by evaluation -/

/-- Every variable of the atoms is below `d` (a decidable check). -/
def atomsWS (d : ℕ) (as : List Atom) : Bool :=
  as.all fun a => match a with
    | .lit _ => true
    | .var i => decide (i < d)

theorem atomsWS_spec {d : ℕ} {as : List Atom} (h : atomsWS d as = true) : ∀ a ∈ as, a.WS d := by
  intro a ha
  have := List.all_eq_true.1 h a ha
  cases a with
  | lit _ => trivial
  | var i => simpa [Atom.WS] using this

theorem atoms_lmax {as : List Atom} {B c : ℕ} (h : TW5.argsLmax as = c) (hc : c ≤ B) :
    ∀ a ∈ as, a.lmax ≤ B := fun _ ha => (TW5.le_argsLmax ha).trans (h ▸ hc)

/-! ## The parameters after the two copies -/

/-- The environment after the copies. -/
def X14 (W prec b h a h' a' : ℕ) : List ℤ :=
  [(W : ℤ), (prec : ℤ), (b : ℤ), ((W - 1 : ℕ) : ℤ), ((b - 1 : ℕ) : ℤ), ((b + 2 : ℕ) : ℤ),
    ((prec + b : ℕ) : ℤ), ((prec + b + 1 : ℕ) : ℤ)] ++
    [((angTab prec (b + 2)).length : ℤ), (h : ℤ), (a : ℤ)] ++
    [((pows (prec + b + 1)).length : ℤ), (h' : ℤ), (a' : ℤ)]

/-- The memory facts after the copies. -/
def P14 (prec b a a' : ℕ) (m : Mem) : Prop :=
  ((True ∧ HeapAt m a (angTab prec (b + 2))) ∧ HeapAt m a' (pows (prec + b + 1)))

theorem hmp_P14 (prec b a a' : ℕ) : HMP (P14 prec b a a') :=
  hmp_and (hmp_and hmp_true (hmp_heapAt _ _)) (hmp_heapAt _ _)

/-- The fit width of the parts (`B ≥ 8`, `B ≥ 3 b + 9`, `B ≥ b + 3`; independent of `W`). -/
def angB0 (prec b : ℕ) : ℕ := prec + 3 * b + 64

theorem heap_read {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length)
    (x : ℤ) (hx : x = ((a + j : ℕ) : ℤ)) : m.heap.getD x.toNat 0 = l.getD j 0 := by
  rw [hx, Int.toNat_natCast]; exact h.2 j hj

theorem heap_lt {m : Mem} {a : ℕ} {l : List ℤ} (h : HeapAt m a l) {j : ℕ} (hj : j < l.length)
    (x : ℤ) (hx : x = ((a + j : ℕ) : ℤ)) : x.toNat < m.heap.length := by
  rw [hx, Int.toNat_natCast]; have := h.1; omega

/-! ## One bisection step -/

def bStepSS : List Stp :=
  [.bd .mul (.lit 3) (.var 14), .bd .add (.var 15) (.lit 6), .bd .add (.var 15) (.lit 7),
    .bd .add (.var 15) (.lit 8), .bd .mul (.lit 2) (.var 14), .bd .add (.var 10) (.var 19),
    .bd .add (.var 20) (.lit 6), .hg (.var 21), .bd .add (.var 21) (.lit 1), .hg (.var 23),
    .bd .add (.var 13) (.var 1), .hg (.var 25)]

def bBodyP : LProg :=
  chain bStepSS (outsP (tokB (.var 16) (.var 17) (.var 18) (.var 22) (.var 24) (.var 26) (.var 3)))

set_option maxRecDepth 10000 in
theorem bBody_PT (W prec b h a h' a' s : ℕ) (hs : s < AngC.nS b) :
    PT bBodyP 15 (X14 W prec b h a h' a' ++ [(s : ℤ)]) (P14 prec b a a')
      (angEnt W prec b (6 + 3 * s) ++ (angEnt W prec b (7 + 3 * s) ++ angEnt W prec b (8 + 3 * s)))
      (15 + 2 * 140) (angB0 prec b) := by
  have hs' : s < b - 1 := hs
  set X' : List ℤ := X14 W prec b h a h' a' ++ [(s : ℤ)] ++
    [3 * (s : ℤ), 3 * (s : ℤ) + 6, 3 * (s : ℤ) + 7, 3 * (s : ℤ) + 8, 2 * (s : ℤ), (a : ℤ) + 2 * (s : ℤ),
      (a : ℤ) + 2 * (s : ℤ) + 6, AngC.rre prec (s + 3), (a : ℤ) + 2 * (s : ℤ) + 6 + 1, AngC.rim prec (s + 3),
      (a' : ℤ) + (prec : ℤ), 2 ^ prec] with hX'
  have hA := angTab_getD prec (b + 2) (s + 3) (by omega)
  have hal := angTab_length prec (b + 2)
  have hpl := pows_length (prec + b + 1)
  have hout := PT.outs (k := 15 + 12) (X := X') (P := P14 prec b a a')
    (tokB (.var 16) (.var 17) (.var 18) (.var 22) (.var 24) (.var 26) (.var 3)) (atomsWS_spec (by decide))
    (angB0 prec b) (atoms_lmax (c := 7) (by decide) (by unfold angB0; omega)) _
    (partB_eq W prec b s hs X' _ _ _ _ _ _ _ (by simp [hX', X14, Atom.ev])
      (by simp [hX', X14, Atom.ev]) (by simp [hX', X14, Atom.ev])
      (by simp [hX', X14, Atom.ev]) (by simp [hX', X14, Atom.ev]) (by simp [hX', X14, Atom.ev])
      (by simp [hX', X14, Atom.ev]))
  refine PT.chain hout (by simp [bStepSS, cWS, Stp.WS, Atom.WS]) (fun m hm => ?_) (fun Z m hm hB hE hM => ?_)
  · obtain ⟨⟨-, hH⟩, hP⟩ := hm
    have r1 := heap_read hH (j := 2 * (s + 3)) (by omega) ((a : ℤ) + 2 * (s : ℤ) + 6) (by push_cast; ring)
    have r2 := heap_read hH (j := 2 * (s + 3) + 1) (by omega) ((a : ℤ) + 2 * (s : ℤ) + 6 + 1)
      (by push_cast; ring)
    have r3 := heap_read hP (j := prec) (by omega) ((a' : ℤ) + (prec : ℤ)) (by push_cast; ring)
    rw [hA.1] at r1; rw [hA.2] at r2; rw [pows_getD _ _ (by omega)] at r3
    simp only [bStepSS, cEnv, Stp.val, Atom.ev, Op.app, X14, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, hX', r1, r2, r3]
  · obtain ⟨⟨-, hH⟩, hP⟩ := hm
    have hb : angB0 prec b ≤ Z := hB
    have lt := fun (v : ℤ) (hv : v.natAbs ≤ angB0 prec b) => natAbs_lt_two_pow hv hb
    have hr := hM.2.2.2
    have r1 := heap_read hH (j := 2 * (s + 3)) (by omega) ((a : ℤ) + 2 * (s : ℤ) + 6) (by push_cast; ring)
    have r2 := heap_read hH (j := 2 * (s + 3) + 1) (by omega) ((a : ℤ) + 2 * (s : ℤ) + 6 + 1)
      (by push_cast; ring)
    have l1 := heap_lt hH (j := 2 * (s + 3)) (by omega) ((a : ℤ) + 2 * (s : ℤ) + 6) (by push_cast; ring)
    have l2 := heap_lt hH (j := 2 * (s + 3) + 1) (by omega) ((a : ℤ) + 2 * (s : ℤ) + 6 + 1)
      (by push_cast; ring)
    have l3 := heap_lt hP (j := prec) (by omega) ((a' : ℤ) + (prec : ℤ)) (by push_cast; ring)
    simp only [bStepSS, cOK, Stp.OK, Stp.val, Atom.ev, Op.app, X14, List.cons_append,
      List.nil_append, List.getD_cons_succ, List.getD_cons_zero, r1, r2]
    refine ⟨lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega),
      lt _ (by unfold angB0; omega), lt _ (by unfold angB0; omega), ?_, ?_, l1, ?_, l2, ?_, l3, trivial⟩
    · have := Int.toNat_le.mpr (le_refl ((a : ℤ) + 2 * (s : ℤ) + 6)); omega
    · omega
    · omega
    · omega

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
