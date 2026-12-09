import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Gate
set_option autoImplicit false

/-!
`fwdP rv` over `[k, aP, aG, len]` loops over the gates: `fwdTw` proves it writes
`encC (RCirc.lower (fwdRC pos k gs))` (`rv = false`) or `encC (RCirc.lower (RCirc.rev (fwdRC pos k gs)))`
(`rv = true`), with work `204 (|gs| + 1)` and bit width `3`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC

/-- The gate read at iteration `i`. -/
def jIdx (rv : Bool) (len i : ℕ) : ℕ := if rv then len - 1 - i else i

/-- Bind the gate index at level 6 (levels 5, 6). -/
def idxP (rv : Bool) (body : LProg) : LProg :=
  if rv then .bind .sub (V 3) (V 4) (.bind .sub (V 5) (L 1) body)
  else .bind .add (V 4) (L 0) (.bind .add (V 5) (L 0) body)

/-- One iteration: the gate `jIdx rv len i`, lowered. -/
def gateP (rv : Bool) : LProg := idxP rv (gateRest rv)

/-- **The forward pass (or its reverse), lowered**, over `[k, aP, aG, len]`. -/
def fwdP (rv : Bool) : LProg := .loop (V 3) (gateP rv)

/-- The value `fwdRC pos k gs` (or its reverse). -/
def fwdV (rv : Bool) (pos : ℕ → ℕ) (k : ℕ) (gs : List Gt) : RCirc ℕ :=
  if rv then RCirc.rev (fwdRC pos k gs) else fwdRC pos k gs

theorem idxP_spec (rv : Bool) (body : LProg) (k aP aG len i : ℕ) (hi : i < len) (m : Mem) :
    (idxP rv body).run [(k : ℤ), aP, aG, len, i] m =
      body.run [(k : ℤ), aP, aG, len, i, if rv then (len : ℤ) - i else i, (jIdx rv len i : ℕ)] m ∧
    (idxP rv body).work [(k : ℤ), aP, aG, len, i] m =
      2 + body.work [(k : ℤ), aP, aG, len, i, if rv then (len : ℤ) - i else i, (jIdx rv len i : ℕ)] m ∧
    ∀ Z : ℕ, len < 2 ^ Z → body.Fits Z [(k : ℤ), aP, aG, len, i, if rv then (len : ℤ) - i else i,
      (jIdx rv len i : ℕ)] m → (idxP rv body).Fits Z [(k : ℤ), aP, aG, len, i] m := by
  have e : ((len - 1 - i : ℕ) : ℤ) = (len : ℤ) - i - 1 := by omega
  cases rv
  · simp [idxP, LProg.run, LProg.work, LProg.Fits, jIdx, Op.app]
    refine ⟨by omega, fun Z hZ hF => ?_⟩
    simp only [hF, and_true]
    omega
  · simp [idxP, LProg.run, LProg.work, LProg.Fits, jIdx, Op.app, e]
    refine ⟨by omega, fun Z hZ hF => ?_⟩
    simp only [hF, and_true]
    omega

section Loop

variable (rv : Bool) (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (aP aG : ℕ)

/-- The precondition of one iteration. -/
def preG (ys : List ℤ) (m : Mem) : Prop :=
  ∃ i, i < gs.length ∧ ys = [(k : ℤ), aP, aG, gs.length, i] ∧ HeapAt m aP (tbl N pos) ∧
    HeapAt m aG (encGtL gs) ∧ WF k gs ∧ k + gs.length ≤ N

/-- The output of one iteration. -/
def outG (ys : List ℤ) : List ℤ :=
  encC (RCirc.lower (gp rv pos (k + jIdx rv gs.length (ys.getD 4 0).toNat)
    (gs.getD (jIdx rv gs.length (ys.getD 4 0).toNat) (.const 0))))

theorem jIdx_lt {rv : Bool} {len i : ℕ} (hi : i < len) : jIdx rv len i < len := by
  unfold jIdx; split <;> omega

theorem gateP_ws : (gateP rv).WS 5 := by
  cases rv <;> simp [gateP, idxP, gateRest, gConst, gNot, gAnd, gXor, LProg.WS, Atom.WS, emit, tXW, tH, tT,
    tTd, tCX, tCCX]

theorem gateP_lmax : (gateP rv).lmax ≤ 3 := by
  cases rv <;> simp [gateP, idxP, gateRest, gConst, gNot, gAnd, gXor, LProg.lmax, Atom.lmax, emit, tXW, tH,
    tT, tTd, tCX, tCCX]

/-- **One iteration is a twin.** -/
theorem gateTw : IsTwin (gateP rv) 5 (preG pos N k gs aP aG) (fun ys _ => outG rv pos k gs ys)
    (fun _ => 202) (fun _ => 3) := by
  refine isTwin_of (gateP_ws rv) ?_ ?_ ?_ (fun _ => gateP_lmax rv)
  · rintro xs m - ⟨i, hi, rfl, hP, hG, hwf, hN⟩
    obtain ⟨hr, -, -⟩ := idxP_spec rv (gateRest rv) k aP aG gs.length i hi m
    obtain ⟨hs, -, -⟩ := gateRest_spec (len := gs.length) (j := jIdx rv gs.length i) rv hP hG hwf hN (jIdx_lt hi) (i : ℤ) (if rv then (gs.length : ℤ) - i else i)
    simp only [gateP, hr, hs, outG]
    simp
  · rintro xs m - ⟨i, hi, rfl, hP, hG, hwf, hN⟩
    obtain ⟨-, hw, -⟩ := idxP_spec rv (gateRest rv) k aP aG gs.length i hi m
    obtain ⟨-, hs, -⟩ := gateRest_spec (len := gs.length) (j := jIdx rv gs.length i) rv hP hG hwf hN (jIdx_lt hi) (i : ℤ) (if rv then (gs.length : ℤ) - i else i)
    rw [gateP, hw]
    omega
  · rintro Z xs m - ⟨i, hi, rfl, hP, hG, hwf, hN⟩ hB hE hM h1 h2
    obtain ⟨-, -, hf⟩ := idxP_spec rv (gateRest rv) k aP aG gs.length i hi m
    obtain ⟨-, -, hs⟩ := gateRest_spec (len := gs.length) (j := jIdx rv gs.length i) rv hP hG hwf hN (jIdx_lt hi) (i : ℤ) (if rv then (gs.length : ℤ) - i else i)
    have hlen : ((gs.length : ℤ)).natAbs < 2 ^ Z := hE _ (by simp)
    exact hf Z (by simpa using hlen) (hs Z (by omega) hM.2.2.2 (by omega))

/-- The precondition of the pass. -/
def preF (xs : List ℤ) (m : Mem) : Prop :=
  xs = [(k : ℤ), (aP : ℤ), (aG : ℤ), (gs.length : ℤ)] ∧ HeapAt m aP (tbl N pos) ∧ HeapAt m aG (encGtL gs) ∧
    WF k gs ∧ k + gs.length ≤ N

theorem fwdP_loop : IsTwin (fwdP rv) 4 (preF pos N k gs aP aG)
    (fun xs _ => (List.range gs.length).flatMap fun i : ℕ => outG rv pos k gs (xs ++ [(i : ℤ)]))
    (fun _ => 2 + gs.length * (202 + 2)) (fun _ => 3) :=
  IsTwin.loop (gateTw rv pos N k gs aP aG) (V 3) (show 3 < 4 by omega) (fun _ => gs.length) (fun _ => 202)
    (fun xs m _ hp => by rw [hp.1]; simp)
    (fun xs m i _ hp hi => ⟨i, hi, by rw [hp.1]; simp, hp.2⟩)
    (fun xs m i _ hp _ => ⟨hp.1, HeapAt.run hp.2.1 _ _, HeapAt.run hp.2.2.1 _ _, hp.2.2.2⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 3) (fun _ _ _ _ _ _ => le_refl _)

end Loop

/-! ### The values -/

theorem fwdRC_eq (pos : ℕ → ℕ) : ∀ (k : ℕ) (gs : List Gt),
    fwdRC pos k gs = (List.range gs.length).flatMap fun i => gateRC pos (k + i) (gs.getD i (.const 0))
  | _, [] => rfl
  | k, g :: gs => by
    rw [fwdRC, fwdRC_eq pos (k + 1) gs, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ]
    congr 1
    apply List.flatMap_congr
    intro i _
    rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem reverse_flatMap' {α β : Type*} (f : α → List β) : ∀ l : List α,
    (l.flatMap f).reverse = l.reverse.flatMap fun a => (f a).reverse
  | [] => rfl
  | a :: l => by
    rw [List.flatMap_cons, List.reverse_append, reverse_flatMap' f l, List.reverse_cons, List.flatMap_append]
    simp

theorem range_reverse' (n : ℕ) : (List.range n).reverse = (List.range n).map fun i => n - 1 - i := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_reverse, List.getElem_range, List.getElem_map, List.length_range]

theorem fwdV_eq (rv : Bool) (pos : ℕ → ℕ) (k : ℕ) (gs : List Gt) :
    encC (RCirc.lower (fwdV rv pos k gs)) = (List.range gs.length).flatMap fun i =>
      encC (RCirc.lower (gp rv pos (k + jIdx rv gs.length i) (gs.getD (jIdx rv gs.length i) (.const 0)))) := by
  cases rv
  · simp only [fwdV, gp, jIdx, Bool.false_eq_true, ↓reduceIte, fwdRC_eq pos k gs, encC_lower_flatMap]
  · simp only [fwdV, gp, jIdx, ↓reduceIte, RCirc.rev, fwdRC_eq pos k gs, reverse_flatMap', range_reverse',
      List.flatMap_map, encC_lower_flatMap]

/-- **The forward pass, lowered (or its reverse)**: a twin with explicit constants. -/
theorem fwdTw (rv : Bool) (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (aP aG : ℕ) :
    IsTwin (fwdP rv) 4 (preF pos N k gs aP aG) (fun _ _ => encC (RCirc.lower (fwdV rv pos k gs)))
      (fun _ => 204 * (gs.length + 1)) (fun _ => 3) := by
  refine (fwdP_loop rv pos N k gs aP aG).mono (fun _ _ _ h => h) ?_ (fun _ => by omega) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, -⟩
  rw [fwdV_eq]
  apply List.flatMap_congr
  intro i _
  simp [outG]

end TwinRC

end LinearQuerySynthesis
