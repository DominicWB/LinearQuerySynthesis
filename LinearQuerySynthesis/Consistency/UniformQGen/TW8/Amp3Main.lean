import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Lib
import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Spec

/-!
The main body `mainP` writes, from the main environment (`MF`: the levels the body reads) and the
heap (`PM`: the calls `encNL _ 1 osN` at `a`, the clean-test wires `Q` at level 14), the call, the
first phase oracle, the adjoint call, the second phase oracle and the call (`mainM`). Pieces:
`callM` (`outH_twin`), `adjM` (`adjNL_twin`), `gM` (gate templates), `triT` (one triple: six bindings
and a template, `tBind`, `tGet`, `tLeaf`), `fwdM` / `revM` (the ascending and descending loops),
`benM`, `phM`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

/-- **The levels the main body reads.** -/
structure MF (W : ℕ) (Q : List ℕ) (ln a : ℕ) (L : List ℕ) : Prop where
  len : L.length = 21
  e2 : L.getD 2 0 = a
  e3 : L.getD 3 0 = ln
  e8 : L.getD 8 0 = W
  e12 : L.getD 12 0 = Q.length
  e15 : L.getD 15 0 = W + 2
  e17 : L.getD 17 0 = W + 2 + Q.length * 2
  e18 : L.getD 18 0 = W + 2 + Q.length * 2 + 1
  e19 : L.getD 19 0 = W + 2 + Q.length * 2 + 2
  e20 : L.getD 20 0 = W + 1

theorem getD_L {L R : List ℕ} (hL : L.length = 21) (i : ℕ) :
    (L ++ R).getD i 0 = if i < 21 then L.getD i 0 else R.getD (i - 21) 0 := by
  split
  · exact getD_app_lt (by omega)
  · rw [getD_app_ge (by omega), hL]

theorem snoc_take {L tl : List ℕ} {j r : ℕ} (hr : r < tl.length) :
    (L ++ j :: tl.take r).map (Nat.cast : ℕ → ℤ) ++ [((tl.getD r 0 : ℕ) : ℤ)] =
      (L ++ j :: tl.take (r + 1)).map (Nat.cast : ℕ → ℤ) := by
  have h : tl.take (r + 1) = tl.take r ++ [tl.getD r 0] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hr, List.getD_eq_getElem _ _ hr]
    rfl
  rw [h]
  simp

section Main

variable (W : ℕ) (Q : List ℕ) (osN : List (NOp Unit)) (a Bc : ℕ)

/-- **The precondition of the main body.** -/
def PM (xs : List ℤ) (m : Mem) : Prop :=
  ∃ L : List ℕ, xs = L.map Nat.cast ∧ MF W Q osN.length a L ∧
    HeapAt m a (encNL (fun _ : Unit => (0 : ℤ)) 1 osN) ∧ HeapAt m (L.getD 14 0) (encL Q)

theorem PM_run {xs : List ℤ} {m : Mem} (h : PM W Q osN a xs m) (P : LProg) (env : List ℤ) :
    PM W Q osN a xs (P.run env m) := by
  obtain ⟨L, hx, hL, hE, hQ⟩ := h
  exact ⟨L, hx, hL, TW5.heapAt_run hE P env, TW5.heapAt_run hQ P env⟩

theorem PM_len {xs : List ℤ} {m : Mem} (h : PM W Q osN a xs m) : xs.length = 21 := by
  obtain ⟨L, rfl, hL, -⟩ := h
  rw [List.length_map, hL.len]

/-- A main-body twin with a constant output. -/
abbrev TM (P : LProg) (o : List ℤ) (w : ℕ) : Prop :=
  IsTwin P 21 (PM W Q osN a) (fun _ _ => o) (fun _ => w) (fun _ => Bc)

theorem TM.seq' {P P' : LProg} {o o' : List ℤ} {w w' : ℕ} (h : TM W Q osN a Bc P o w)
    (h' : TM W Q osN a Bc P' o' w') : TM W Q osN a Bc (.seq P P') (o ++ o') (w + w') :=
  h.seq h' (fun _ _ _ hp => PM_run W Q osN a hp _ _)

/-- **A gate template in the main body.** -/
theorem gM (gs : List (EG ℕ)) (c : ECirc ℕ) (hws : ∀ x ∈ gsA gs, x.WS 21) (hBc : 2 ≤ Bc)
    (hval : ∀ L, MF W Q osN.length a L → gs.map (EG.map (fun i => L.getD i 0)) = c) :
    TM W Q osN a Bc (gP gs) (encE c) (8 * gs.length) :=
  (gP_twin gs (PM W Q osN a) hws hBc).mono (fun _ _ _ h => h)
    (fun xs m _ hp => by obtain ⟨L, rfl, hL, -⟩ := hp; rw [gP_val, hval L hL])
    (fun _ => le_rfl) (fun _ => le_rfl)

/-- **The call**: the heap slice of the calls, then `H W`, `H (W + 1)`. -/
theorem callM (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc) :
    TM W Q osN a Bc callP (encNL (fun _ : Unit => (0 : ℤ)) 1 osN ++ encE [EG.H W, EG.H (W + 1)])
      (1 + (7 * (4 * osN.length) + 2) + 8 * 2) := by
  have hEl := length_encNL1 osN hK
  have h1 : IsTwin (outHP.call 2 22 [v 2, v 21]) 22
      (fun ys m => ∃ xs, ys = xs ++ [((4 * osN.length : ℕ) : ℤ)] ∧ PM W Q osN a xs m)
      (fun _ _ => encNL (fun _ : Unit => (0 : ℤ)) 1 osN) (fun _ => 7 * (4 * osN.length) + 2)
      (fun _ => Bc) := by
    refine (outH_twin (encNL (fun _ : Unit => (0 : ℤ)) 1 osN) a).callT rfl ?_ _ ?_ _ _ ?_ ?_
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ws_var (by omega)
      · exact ws_var (by omega)
    · rintro ys m - ⟨xs, rfl, L, rfl, hL, hE, -⟩
      refine ⟨?_, hE⟩
      simp only [argVals, List.map_cons, List.map_nil, v]
      rw [Atom.ev, Atom.ev, getD_app_lt (by simp [hL.len]), getD_natCast, hL.e2,
        getD_app_ge (by simp [hL.len]), hEl]
      simp [hL.len]
    · intro ys m _ _; rw [hEl]
    · intro Z ys m _ _ _
      refine ⟨Nat.zero_le _, ?_⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> trivial
  have h2 : TM W Q osN a Bc (.bind .mul (v 3) (.lit 4) (outHP.call 2 22 [v 2, v 21]))
      (encNL (fun _ : Unit => (0 : ℤ)) 1 osN) (1 + (7 * (4 * osN.length) + 2)) := by
    refine TW5.bind .mul (v 3) (.lit 4) (ws_var (by omega)) trivial h1 ?_ (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
    · rintro xs m - hp
      refine ⟨xs, ?_, hp⟩
      obtain ⟨L, rfl, hL, -⟩ := hp
      simp only [v, Op.app, ev_var, ev_lit, hL.e3]
      push_cast; ring_nf
    · rintro Z xs m - ⟨L, rfl, hL, hE, -⟩ - - - - h2
      simp only [v, Op.app, ev_var, ev_lit, hL.e3]
      rw [show ((osN.length : ℤ) * 4) = ((osN.length * 4 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]
      have := hE.1
      rw [hEl] at this
      omega
  exact TM.seq' W Q osN a Bc h2 (gM W Q osN a Bc [.H 8, .H 20] _ (by simp [gsA, gA, Atom.WS]) (by omega)
    (fun L hL => by simp only [List.map_cons, List.map_nil, EG.map, hL.e8, hL.e20]))

/-- **The adjoint call**: `H (W + 1)`, `H W`, then `adjNLP` on the calls. -/
theorem adjM (hK : ∀ o ∈ osN, nopTlen o ≤ 1) (hBc : 4 ≤ Bc) :
    TM W Q osN a Bc adjP (encE [EG.H (W + 1), EG.H W] ++ encNL (fun _ : Unit => (0 : ℤ)) 1 (nopAdjL osN))
      (8 * 2 + (osN.length * (8 * 1 + 36) + 1 + 6)) := by
  refine TM.seq' W Q osN a Bc (gM W Q osN a Bc [.H 20, .H 8] _ (by simp [gsA, gA, Atom.WS]) (by omega)
    (fun L hL => by simp only [List.map_cons, List.map_nil, EG.map, hL.e8, hL.e20])) ?_
  refine (adjNL_twin (fun _ : Unit => (0 : ℤ)) 1 osN a hK).callT rfl ?_ _ ?_ _ _
    (fun _ _ _ _ => le_rfl) ?_
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ws_var (by omega)
    · exact ws_var (by omega)
    · trivial
  · rintro xs m - ⟨L, rfl, hL, hE, -⟩
    refine ⟨?_, hE⟩
    simp only [argVals, List.map_cons, List.map_nil, v, ev_var, ev_lit, hL.e2, hL.e3, Nat.cast_one]
  · intro Z xs m _ _ hZ
    refine ⟨by omega, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · trivial
    · trivial
    · show (1 : ℤ).natAbs < 2 ^ Z
      have : 2 ^ 0 < 2 ^ Z := Nat.pow_lt_pow_right (by norm_num) (by omega)
      simpa using this

/-! ### One triple (depth 22) -/

/-- The values a triple binds (levels 22, …, 27). -/
def tlT (Qa j : ℕ) : List ℕ :=
  [Qa + j, Q.getD j 0, j * 2, W + 2 + j * 2, W + 2 + j * 2 + 1, W + 2 + j * 2 + 2]

/-- The precondition inside a triple, after `r` of its bindings. -/
def PT (r : ℕ) (ys : List ℤ) (m : Mem) : Prop :=
  ∃ L j, ys = (L ++ j :: (tlT W Q (L.getD 14 0) j).take r).map Nat.cast ∧ MF W Q osN.length a L ∧
    j < Q.length ∧ HeapAt m a (encNL (fun _ : Unit => (0 : ℤ)) 1 osN) ∧ HeapAt m (L.getD 14 0) (encL Q)

/-- The output of a triple: a function of the index (level 21). -/
abbrev outI (F : ℕ → List ℤ) : List ℤ → Mem → List ℤ := fun ys _ => F (ys.getD 21 0).toNat

theorem outI_snoc (F : ℕ → List ℤ) {xs : List ℤ} (hx : 21 < xs.length) (x : ℤ) (m m' : Mem) :
    outI F xs m = outI F (xs ++ [x]) m' := by
  simp only [outI]
  rw [getD_append_lt hx]

theorem tBind (F : ℕ → List ℤ) {r w : ℕ} (hr : r < 6) {body : LProg} (o : Op) {x y : Atom}
    (hx : x.WS (22 + r)) (hy : y.WS (22 + r))
    (hb : IsTwin body (22 + r + 1) (PT W Q osN a (r + 1)) (outI F) (fun _ => w) (fun _ => Bc))
    (hval : ∀ L j, MF W Q osN.length a L → j < Q.length →
      o.app (x.ev ((L ++ j :: (tlT W Q (L.getD 14 0) j).take r).map Nat.cast))
        (y.ev ((L ++ j :: (tlT W Q (L.getD 14 0) j).take r).map Nat.cast)) =
        (((tlT W Q (L.getD 14 0) j).getD r 0 : ℕ) : ℤ))
    (hbnd : ∀ L j, MF W Q osN.length a L → j < Q.length →
      (tlT W Q (L.getD 14 0) j).getD r 0 < L.getD 14 0 + Q.length ∨
        (tlT W Q (L.getD 14 0) j).getD r 0 < 2 ^ Bc) :
    IsTwin (.bind o x y body) (22 + r) (PT W Q osN a r) (outI F) (fun _ => 1 + w) (fun _ => Bc) := by
  refine TW5.bind o x y hx hy hb ?_ ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨L, j, rfl, hL, hj, hE, hQ⟩
    refine ⟨L, j, ?_, hL, hj, hE, hQ⟩
    rw [hval L j hL hj, snoc_take (by simp [tlT]; omega)]
  · rintro xs m hl -
    exact outI_snoc F (by omega) _ m m
  · rintro Z xs m - ⟨L, j, rfl, hL, hj, hE, hQ⟩ hBZ - - - h2
    rw [hval L j hL hj, Int.natAbs_natCast]
    rcases hbnd L j hL hj with h | h
    · have := hQ.1
      simp only [encL, List.length_map] at this
      omega
    · exact lt_of_lt_of_le h (pow_ge hBZ)

theorem tGet (F : ℕ → List ℤ) {w : ℕ} {body : LProg}
    (hb : IsTwin body 24 (PT W Q osN a 2) (outI F) (fun _ => w) (fun _ => Bc)) :
    IsTwin (.hget (v 22) body) 23 (PT W Q osN a 1) (outI F) (fun _ => 2 + w) (fun _ => Bc) := by
  have hv : ∀ L j, MF W Q osN.length a L →
      Atom.ev ((L ++ j :: (tlT W Q (L.getD 14 0) j).take 1).map Nat.cast) (v 22) =
        ((L.getD 14 0 + j : ℕ) : ℤ) := by
    intro L j hL
    rw [v, ev_var, getD_L hL.len]
    simp [tlT]
  refine TW5.hget (v 22) (ws_var (by omega)) hb ?_ ?_ (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl) ?_
  · rintro xs m - ⟨L, j, rfl, hL, hj, hE, hQ⟩
    refine ⟨L, j, ?_, hL, hj, hE, hQ⟩
    rw [hv L j hL, Int.toNat_natCast, heapAt_get hQ hj]
    exact snoc_take (r := 1) (by simp [tlT])
  · rintro xs m hl -
    exact outI_snoc F (by omega) _ m m
  · rintro xs m - ⟨L, j, rfl, hL, hj, hE, hQ⟩
    rw [hv L j hL, Int.toNat_natCast]
    have := hQ.1
    simp only [encL, List.length_map] at this
    omega

theorem tLeaf (tm : List (EG ℕ)) (F : ℕ → List ℤ) (hws : ∀ x ∈ gsA tm, x.WS 28) (hBc : 2 ≤ Bc)
    (hF : ∀ L j, MF W Q osN.length a L → j < Q.length →
      encE (tm.map (EG.map (fun i => (L ++ j :: tlT W Q (L.getD 14 0) j).getD i 0))) = F j) :
    IsTwin (gP tm) 28 (PT W Q osN a 6) (outI F) (fun _ => 8 * tm.length) (fun _ => Bc) := by
  refine (gP_twin tm (PT W Q osN a 6) hws hBc).mono (fun _ _ _ h => h) ?_ (fun _ => le_rfl)
    (fun _ => le_rfl)
  rintro xs m - ⟨L, j, rfl, hL, hj, -⟩
  have ht : (tlT W Q (L.getD 14 0) j).take 6 = tlT W Q (L.getD 14 0) j := by simp [tlT]
  rw [ht, gP_val, hF L j hL hj]
  simp only [outI]
  rw [getD_natCast, getD_L hL.len]
  simp

/-- **One triple**: the template `tm` on `Q[j]` (23) and `W + 2 + 2j` (25), `+1` (26), `+2` (27). -/
theorem triT (tm : List (EG ℕ)) (F : ℕ → List ℤ) (hws : ∀ x ∈ gsA tm, x.WS 28) (hBc : 2 ≤ Bc)
    (hV : W + 2 + Q.length * 2 + 2 < 2 ^ Bc)
    (hF : ∀ L j, MF W Q osN.length a L → j < Q.length →
      encE (tm.map (EG.map (fun i => (L ++ j :: tlT W Q (L.getD 14 0) j).getD i 0))) = F j) :
    IsTwin (triB tm) 22 (PT W Q osN a 0) (outI F) (fun _ => 1 + (2 + (1 + (1 + (1 + (1 + 8 * tm.length))))))
      (fun _ => Bc) := by
  have t6 := tLeaf W Q osN a Bc tm F hws hBc hF
  have t5 := tBind W Q osN a Bc F (r := 5) (by omega) .add (x := v 25) (y := .lit 2) (ws_var (by omega))
    trivial t6
    (fun L j hL hj => by simp only [v, Op.app, ev_var, ev_lit, getD_L hL.len]; simp [tlT])
    (fun L j hL hj => Or.inr (by simp [tlT]; omega))
  have t4 := tBind W Q osN a Bc F (r := 4) (by omega) .add (x := v 25) (y := .lit 1) (ws_var (by omega))
    trivial t5
    (fun L j hL hj => by simp only [v, Op.app, ev_var, ev_lit, getD_L hL.len]; simp [tlT])
    (fun L j hL hj => Or.inr (by simp [tlT]; omega))
  have t3 := tBind W Q osN a Bc F (r := 3) (by omega) .add (x := v 15) (y := v 24) (ws_var (by omega))
    (ws_var (by omega)) t4
    (fun L j hL hj => by simp only [v, Op.app, ev_var, getD_L hL.len, hL.e15]; simp [tlT])
    (fun L j hL hj => Or.inr (by simp [tlT]; omega))
  have t2 := tBind W Q osN a Bc F (r := 2) (by omega) .mul (x := v 21) (y := .lit 2) (ws_var (by omega))
    trivial t3
    (fun L j hL hj => by simp only [v, Op.app, ev_var, ev_lit, getD_L hL.len]; simp [tlT])
    (fun L j hL hj => Or.inr (by simp [tlT]; omega))
  have t1 := tGet W Q osN a Bc F t2
  exact tBind W Q osN a Bc F (r := 0) (by omega) .add (x := v 14) (y := v 21) (ws_var (by omega))
    (ws_var (by omega)) t1
    (fun L j hL hj => by simp only [v, Op.app, ev_var, getD_L hL.len]; simp [tlT])
    (fun L j hL hj => Or.inl (by simp [tlT]; omega))

end Main

end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis

