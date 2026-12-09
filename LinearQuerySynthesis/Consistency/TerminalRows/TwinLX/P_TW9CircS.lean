import LinearQuerySynthesis.Consistency.TerminalRows.TW5.Glue2
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Rv
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW9CircP
set_option autoImplicit false

/-!
* `loopTwin`: a loop of a straight-line body with fixed parameters is a twin, from the run, work and
  fits of one step (the body keeps a heap invariant `P`).
* `encGtL_fullAdd`, `heap_read`: the full-adder encoding, a cell of a table of naturals on the heap.
* `addT_twin`, `subT_twin`, `selT_twin`, `mulT_twin`, `cstT_twin`: the gates `addW`, `subG`, `selG`,
  `mulG` (by steps `mstepF`) and `natG` of the low bits of a constant. Every value is at most a
  parameter (`kEnd`, a bound of the wires) or a heap cell.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW9

open IBC IBC.LP Elem SLC Refined Refined.LX TwinRC

/-! ### Tools -/

/-- **A loop of a straight-line body** over fixed parameters `ps`, keeping the heap invariant `P`. -/
theorem loopTwin : type_of% @_root_.LinearQuerySynthesis.TwinLX.TW19.loopT :=
  @_root_.LinearQuerySynthesis.TwinLX.TW19.loopT

/-- **A twin under a hypothesis.** -/
theorem isTwin_guard {T : LProg} {k : ℕ} {Q : Prop} {pre : List ℤ → Mem → Prop} {out : List ℤ → Mem → List ℤ}
    {W B : List ℤ → ℕ} (hws : T.WS k) (h : Q → IsTwin T k pre out W B) :
    IsTwin T k (fun xs m => Q ∧ pre xs m) out W B where
  ws := hws
  run xs m hl hp := (h hp.1).run xs m hl hp.2
  work xs m hl hp := (h hp.1).work xs m hl hp.2
  fits Z xs m hl hp := (h hp.1).fits Z xs m hl hp.2

/-- **A twin for every value of a parameter of the precondition.** -/
theorem isTwin_exists {T : LProg} {k : ℕ} {α : Type} [Nonempty α] {P : α → List ℤ → Mem → Prop}
    {out : List ℤ → Mem → List ℤ} {W B : List ℤ → ℕ} (h : ∀ x, IsTwin T k (P x) out W B) :
    IsTwin T k (fun xs m => ∃ x, P x xs m) out W B where
  ws := (h (Classical.arbitrary α)).ws
  run xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).run xs m hl hx
  work xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).work xs m hl hx
  fits Z xs m hl hp := by obtain ⟨x, hx⟩ := hp; exact (h x).fits Z xs m hl hx

theorem encGtL_fullAdd (k a b c : ℕ) :
    encGtL (fullAdd k a b c) = [3, (a : ℤ), (b : ℤ), 3, (k : ℤ), (c : ℤ), 2, (a : ℤ), (b : ℤ), 2, (k : ℤ),
      (c : ℤ), 3, (k : ℤ) + 2, (k : ℤ) + 3] := by
  simp [encGtL, fullAdd, encGt]

theorem encGtL_flatMap {α : Type*} (l : List α) (f : α → List Gt) :
    encGtL (l.flatMap f) = l.flatMap fun x => encGtL (f x) := by
  simp [encGtL, List.flatMap_assoc]

/-- **A cell of a table of naturals on the heap.** -/
theorem heap_read {m : Mem} {a : ℕ} {l : List ℕ} (h : HeapAt m a (encL l)) {j : ℕ} (hj : j < l.length) :
    a + j < m.heap.length ∧ m.heap.getD (a + j) 0 = ((l.getD j 0 : ℕ) : ℤ) := by
  have := HeapAt.read h (j := j) (by rw [length_encL]; exact hj)
  rw [getD_encL _ hj] at this
  exact this

theorem toNat_add_cast : type_of% @_root_.LinearQuerySynthesis.IBC.LP.TW5.toNat_cast_add :=
  @_root_.LinearQuerySynthesis.IBC.LP.TW5.toNat_cast_add

attribute [local simp] LProg.run LProg.work LProg.Fits Atom.ev Op.app List.cons_append
  List.nil_append List.getD_cons_succ List.getD_cons_zero Int.natAbs_natCast outs faOut toNat_add_cast

/-! ### The adder -/

section Add

variable (k aI aJ cin W kEnd : ℕ) (ra rb : List ℕ)

/-- The parameters of `addT`. -/
def addPs : List ℤ := [(k : ℤ), (aI : ℤ), (aJ : ℤ), (cin : ℤ), (W : ℤ), (kEnd : ℤ)]

/-- The tables and bounds of `addT`. -/
def AddPre (m : Mem) : Prop :=
  HeapAt m aI (encL ra) ∧ HeapAt m aJ (encL rb) ∧ ra.length = W ∧ rb.length = W ∧
    2 * (k + 5 * W) + 8 ≤ kEnd ∧ cin ≤ kEnd

theorem addBody_spec {m : Mem} (hm : AddPre k aI aJ cin W kEnd ra rb m) {b : ℕ} (hb : b < W) :
    (addBody.run (addPs k aI aJ cin W kEnd ++ [(b : ℤ)]) m).buf = m.buf ++
        encGtL (fullAdd (k + 5 * b) (ra.getD b 0) (rb.getD b 0) (if b = 0 then cin else k + 5 * b - 1)) ∧
      addBody.work (addPs k aI aJ cin W kEnd ++ [(b : ℤ)]) m ≤ 60 ∧
      ∀ Z, kEnd < 2 ^ Z → m.buf.length + 16 < 2 ^ Z → m.heap.length < 2 ^ Z →
        addBody.Fits Z (addPs k aI aJ cin W kEnd ++ [(b : ℤ)]) m := by
  obtain ⟨hA, hB, hra, hrb, hK, hc⟩ := hm
  obtain ⟨hA1, hA2⟩ := heap_read hA (j := b) (by omega)
  obtain ⟨hB1, hB2⟩ := heap_read hB (j := b) (by omega)
  rw [encGtL_fullAdd]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Nat.add_zero] at hA1 hA2 hB1 hB2
    refine ⟨?_, ?_, fun Z hZ hB' hH => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, addBody, addPs, hA2, hB2]
    · simp [addBody, addPs]
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
      simp [-List.getD_eq_getElem?_getD, addBody, addPs]
      fits_close
  · have e1 : (((k + 5 * b - 1 : ℕ)) : ℤ) = (k : ℤ) + 5 * (b : ℤ) - 1 := by omega
    refine ⟨?_, ?_, fun Z hZ hB' hH => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, addBody, addPs, hA2, hB2, hb0, e1]
    · simp [addBody, addPs]
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
      simp [-List.getD_eq_getElem?_getD, addBody, addPs, hb0]
      fits_close

theorem addT_twin : IsTwin addT 6 (fun ys m => ys = addPs k aI aJ cin W kEnd ∧ AddPre k aI aJ cin W kEnd ra rb m)
    (fun _ _ => encGtL (addW k ra rb cin)) (fun _ => 2 + W * 62) (fun _ => 8) := by
  have h := loopTwin (k := 6) (addPs k aI aJ cin W kEnd) rfl (AddPre k aI aJ cin W kEnd ra rb) W
    (fun b => encGtL (fullAdd (k + 5 * b) (ra.getD b 0) (rb.getD b 0) (if b = 0 then cin else k + 5 * b - 1)))
    60 8 (by simp [addBody, faOut, outs, LProg.WS, Atom.WS]) (by simp [addBody, faOut, outs, LProg.lmax, Atom.lmax])
    (fun m i _ hm => ⟨HeapAt.run' hm.1 _ _, HeapAt.run' hm.2.1 _ _, hm.2.2⟩)
    (fun m i hi hm => (addBody_spec k aI aJ cin W kEnd ra rb hm hi).1)
    (fun m i hi hm => (addBody_spec k aI aJ cin W kEnd ra rb hm hi).2.1)
    (fun Z m i hi hm _ hE _ h1 h2 => (addBody_spec k aI aJ cin W kEnd ra rb hm hi).2.2 Z
      (by have := hE (kEnd : ℤ) (by simp [addPs]); simpa using this) (by omega) (by omega))
    (V 4) (by simp [Atom.WS]) (by simp [addPs])
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - ⟨-, hm⟩
  rw [addW_eq _ _ _ _ (by rw [hm.2.2.1, hm.2.2.2.1]), hm.2.2.1, encGtL_flatMap]

end Add

/-! ### The subtractor -/

section Sub

variable (k aI aJ z1 W kEnd : ℕ) (ra rb : List ℕ)

/-- The tables and bounds of `subT`. -/
def SubPre (m : Mem) : Prop :=
  HeapAt m aI (encL ra) ∧ HeapAt m aJ (encL rb) ∧ ra.length = W ∧ rb.length = W ∧
    2 * (k + 6 * W) + 8 ≤ kEnd ∧ z1 ≤ kEnd

theorem notBody_spec {m : Mem} (hm : SubPre k aI aJ z1 W kEnd ra rb m) {b : ℕ} (hb : b < W) :
    (notBody.run (addPs k aI aJ z1 W kEnd ++ [(b : ℤ)]) m).buf = m.buf ++ encGt (.not (rb.getD b 0)) ∧
      notBody.work (addPs k aI aJ z1 W kEnd ++ [(b : ℤ)]) m ≤ 10 ∧
      ∀ Z, kEnd < 2 ^ Z → m.buf.length + 3 < 2 ^ Z → m.heap.length < 2 ^ Z →
        notBody.Fits Z (addPs k aI aJ z1 W kEnd ++ [(b : ℤ)]) m := by
  obtain ⟨hA, hB, hra, hrb, hK, hc⟩ := hm
  obtain ⟨hB1, hB2⟩ := heap_read hB (j := b) (by omega)
  refine ⟨?_, ?_, fun Z hZ hB' hH => ?_⟩
  · simp [-List.getD_eq_getElem?_getD, notBody, addPs, hB2, encGt]
  · simp [notBody, addPs]
  · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
    simp [-List.getD_eq_getElem?_getD, notBody, addPs]
    fits_close

theorem sfaBody_spec {m : Mem} (hm : SubPre k aI aJ z1 W kEnd ra rb m) {b : ℕ} (hb : b < W) :
    (sfaBody.run (addPs k aI aJ z1 W kEnd ++ [(b : ℤ)]) m).buf = m.buf ++
        encGtL (fullAdd (k + W + 5 * b) (ra.getD b 0) (k + b) (if b = 0 then z1 else k + W + 5 * b - 1)) ∧
      sfaBody.work (addPs k aI aJ z1 W kEnd ++ [(b : ℤ)]) m ≤ 60 ∧
      ∀ Z, kEnd < 2 ^ Z → m.buf.length + 16 < 2 ^ Z → m.heap.length < 2 ^ Z →
        sfaBody.Fits Z (addPs k aI aJ z1 W kEnd ++ [(b : ℤ)]) m := by
  obtain ⟨hA, hB, hra, hrb, hK, hc⟩ := hm
  obtain ⟨hA1, hA2⟩ := heap_read hA (j := b) (by omega)
  rw [encGtL_fullAdd]
  by_cases hb0 : b = 0
  · subst hb0
    simp only [Nat.add_zero] at hA1 hA2
    refine ⟨?_, ?_, fun Z hZ hB' hH => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, sfaBody, addPs, hA2]
    · simp [sfaBody, addPs]
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
      simp [-List.getD_eq_getElem?_getD, sfaBody, addPs]
      fits_close
  · have e1 : (((k + W + 5 * b - 1 : ℕ)) : ℤ) = (k : ℤ) + (W : ℤ) + 5 * (b : ℤ) - 1 := by omega
    refine ⟨?_, ?_, fun Z hZ hB' hH => ?_⟩
    · simp [-List.getD_eq_getElem?_getD, sfaBody, addPs, hA2, hb0, e1]
    · simp [sfaBody, addPs]
    · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
      simp [-List.getD_eq_getElem?_getD, sfaBody, addPs, hb0]
      fits_close

theorem subT_twin : IsTwin subT 6 (fun ys m => ys = addPs k aI aJ z1 W kEnd ∧ SubPre k aI aJ z1 W kEnd ra rb m)
    (fun _ _ => encGtL (SLC.subG k ra rb z1)) (fun _ => 4 + W * 74) (fun _ => 8) := by
  have hP : ∀ (P : LProg) env m, SubPre k aI aJ z1 W kEnd ra rb m → SubPre k aI aJ z1 W kEnd ra rb (P.run env m) :=
    fun P env m hm => ⟨HeapAt.run' hm.1 _ _, HeapAt.run' hm.2.1 _ _, hm.2.2⟩
  have h1 := loopTwin (k := 6) (addPs k aI aJ z1 W kEnd) rfl (SubPre k aI aJ z1 W kEnd ra rb) W
    (fun b => encGt (.not (rb.getD b 0))) 10 8 (by simp [notBody, outs, LProg.WS, Atom.WS])
    (by simp [notBody, outs, LProg.lmax, Atom.lmax])
    (fun m i _ hm => hP _ _ _ hm)
    (fun m i hi hm => (notBody_spec k aI aJ z1 W kEnd ra rb hm hi).1)
    (fun m i hi hm => (notBody_spec k aI aJ z1 W kEnd ra rb hm hi).2.1)
    (fun Z m i hi hm _ hE _ h1 h2 => (notBody_spec k aI aJ z1 W kEnd ra rb hm hi).2.2 Z
      (by have := hE (kEnd : ℤ) (by simp [addPs]); simpa using this) (by omega) (by omega))
    (V 4) (by simp [Atom.WS]) (by simp [addPs])
  have h2 := loopTwin (k := 6) (addPs k aI aJ z1 W kEnd) rfl (SubPre k aI aJ z1 W kEnd ra rb) W
    (fun b => encGtL (fullAdd (k + W + 5 * b) (ra.getD b 0) (k + b) (if b = 0 then z1 else k + W + 5 * b - 1)))
    60 8 (by simp [sfaBody, faOut, outs, LProg.WS, Atom.WS]) (by simp [sfaBody, faOut, outs, LProg.lmax, Atom.lmax])
    (fun m i _ hm => hP _ _ _ hm)
    (fun m i hi hm => (sfaBody_spec k aI aJ z1 W kEnd ra rb hm hi).1)
    (fun m i hi hm => (sfaBody_spec k aI aJ z1 W kEnd ra rb hm hi).2.1)
    (fun Z m i hi hm _ hE _ h1 h2 => (sfaBody_spec k aI aJ z1 W kEnd ra rb hm hi).2.2 Z
      (by have := hE (kEnd : ℤ) (by simp [addPs]); simpa using this) (by omega) (by omega))
    (V 4) (by simp [Atom.WS]) (by simp [addPs])
  have h := IsTwin.seq h1 h2 (by rintro xs m - ⟨rfl, hm⟩; exact ⟨rfl, hP _ _ _ hm⟩)
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => by ring_nf; omega) (fun _ => le_refl _)
  rintro xs m - ⟨-, hm⟩
  obtain ⟨-, -, hra, hrb, -⟩ := hm
  simp only [SLC.subG]
  rw [notW_eq, addW_eq _ _ _ _ (by simp [hra, hrb]), hra, hrb, encGtL, List.flatMap_append, ← encGtL,
    ← encGtL, encGtL_flatMap]
  congr 1
  · conv_rhs => rw [map_getD_eq hrb]
    simp [encGtL, List.flatMap_map]
  · refine List.flatMap_congr fun b hb => ?_
    rw [List.mem_range] at hb
    simp [List.getD_eq_getElem?_getD, List.getElem?_range' hb]

end Sub

/-! ### The selection -/

section Sel

variable (k aC aI aJ W kEnd : ℕ) (rc ra rb : List ℕ)

/-- The tables and bounds of `selT`. -/
def SelPre (m : Mem) : Prop :=
  HeapAt m aC (encL rc) ∧ HeapAt m aI (encL ra) ∧ HeapAt m aJ (encL rb) ∧ rc.length = W ∧ ra.length = W ∧
    rb.length = W ∧ 2 * (k + 3 * W) + 8 ≤ kEnd

/-- The gates of bit `b` of a selection. -/
def selG1 (k c a b : ℕ) (i : ℕ) : List Gt := [Gt.xor a b, Gt.and c (k + 3 * i), Gt.xor b (k + 3 * i + 1)]

theorem selBody_spec {m : Mem} (hm : SelPre k aC aI aJ W kEnd rc ra rb m) {b : ℕ} (hb : b < W) :
    (selBody.run (addPs k aC aI aJ W kEnd ++ [(b : ℤ)]) m).buf = m.buf ++
        encGtL (selG1 k (rc.getD 0 0) (ra.getD b 0) (rb.getD b 0) b) ∧
      selBody.work (addPs k aC aI aJ W kEnd ++ [(b : ℤ)]) m ≤ 40 ∧
      ∀ Z, kEnd < 2 ^ Z → m.buf.length + 16 < 2 ^ Z → m.heap.length < 2 ^ Z →
        selBody.Fits Z (addPs k aC aI aJ W kEnd ++ [(b : ℤ)]) m := by
  obtain ⟨hC, hA, hB, hrc, hra, hrb, hK⟩ := hm
  obtain ⟨hC1, hC2⟩ := heap_read hC (j := 0) (by omega)
  obtain ⟨hA1, hA2⟩ := heap_read hA (j := b) (by omega)
  obtain ⟨hB1, hB2⟩ := heap_read hB (j := b) (by omega)
  simp only [Nat.add_zero] at hC1 hC2
  refine ⟨?_, ?_, fun Z hZ hB' hH => ?_⟩
  · simp [-List.getD_eq_getElem?_getD, selBody, addPs, hA2, hB2, hC2, selG1, encGtL, encGt]
  · simp [selBody, addPs]
  · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
    simp [-List.getD_eq_getElem?_getD, selBody, addPs]
    fits_close

theorem selT_twin : IsTwin selT 6 (fun ys m => ys = addPs k aC aI aJ W kEnd ∧ SelPre k aC aI aJ W kEnd rc ra rb m)
    (fun _ _ => encGtL ((List.range W).flatMap fun b => selG1 k (rc.getD 0 0) (ra.getD b 0) (rb.getD b 0) b))
    (fun _ => 2 + W * 42) (fun _ => 8) := by
  have h := loopTwin (k := 6) (addPs k aC aI aJ W kEnd) rfl (SelPre k aC aI aJ W kEnd rc ra rb) W
    (fun b => encGtL (selG1 k (rc.getD 0 0) (ra.getD b 0) (rb.getD b 0) b))
    40 8 (by simp [selBody, outs, LProg.WS, Atom.WS]) (by simp [selBody, outs, LProg.lmax, Atom.lmax])
    (fun m i _ hm => ⟨HeapAt.run' hm.1 _ _, HeapAt.run' hm.2.1 _ _, HeapAt.run' hm.2.2.1 _ _, hm.2.2.2⟩)
    (fun m i hi hm => (selBody_spec k aC aI aJ W kEnd rc ra rb hm hi).1)
    (fun m i hi hm => (selBody_spec k aC aI aJ W kEnd rc ra rb hm hi).2.1)
    (fun Z m i hi hm _ hE _ h1 h2 => (selBody_spec k aC aI aJ W kEnd rc ra rb hm hi).2.2 Z
      (by have := hE (kEnd : ℤ) (by simp [addPs]); simpa using this) (by omega) (by omega))
    (V 4) (by simp [Atom.WS]) (by simp [addPs])
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => le_refl _) (fun _ => le_refl _)
  rintro xs m - -
  rw [encGtL_flatMap]

end Sel


/-! ### The multiplier -/

@[simp] theorem mst_zero (W k : ℕ) : mst W k 0 = k := rfl

theorem mst_mono (W k : ℕ) {j j' : ℕ} (h : j ≤ j') : mst W k j ≤ mst W k j' := by
  induction j' with
  | zero => rw [Nat.le_zero.1 h]
  | succ j' ih =>
    rcases Nat.lt_or_ge j (j' + 1) with h1 | h1
    · rw [mst_succ]; have := ih (by omega); omega
    · rw [show j = j' + 1 by omega]

theorem mst_W_ge (W : ℕ) (hW : 1 ≤ W) : 6 * W ≤ mst W 0 W := by
  have := mst_mono W 0 hW
  simp [mst] at this
  omega

theorem mst_sq (W : ℕ) : 6 * (W * W) ≤ 2 * mst W 0 W := by
  have h := mst_closed W 0 W le_rfl
  have : (6 : ℤ) * ((W : ℤ) * W) ≤ 2 * (mst W 0 W : ℤ) := by nlinarith
  exact_mod_cast this

/-- The value of the first wire of step `j` as the program computes it. -/
theorem mst_val (W k j : ℕ) (hj : j ≤ W) :
    (k : ℤ) + (6 * (W : ℤ) * (j : ℤ) - (j : ℤ) * ((j : ℤ) - 1) / 2) = (mst W k j : ℤ) := by
  have h := mst_closed W k j hj
  rw [show (j : ℤ) * ((j : ℤ) - 1) = 2 * ((k : ℤ) + 6 * W * j - mst W k j) by linarith,
    Int.mul_ediv_cancel_left _ two_ne_zero]
  ring

section Mul

variable (k aI aJ z0 W kEnd : ℕ) (ra rb : List ℕ)

/-- The tables and bounds of `mulT`. -/
def MulPre (m : Mem) : Prop :=
  HeapAt m aI (encL ra) ∧ HeapAt m aJ (encL rb) ∧ ra.length = W ∧ rb.length = W ∧
    2 * (k + mst W 0 W) + 8 ≤ kEnd ∧ z0 ≤ kEnd

theorem MulPre.run {m : Mem} (h : MulPre k aI aJ z0 W kEnd ra rb m) (P : LProg) (env : List ℤ) :
    MulPre k aI aJ z0 W kEnd ra rb (P.run env m) :=
  ⟨HeapAt.run' h.1 _ _, HeapAt.run' h.2.1 _ _, h.2.2⟩

/-- The environment of the AND gates and the adder of step `j`. -/
def mulEnv (j : ℕ) : List ℤ := addPs k aI aJ z0 W kEnd ++ [(j : ℤ), 6 * (W : ℤ), 6 * (W : ℤ) * (j : ℤ),
  (j : ℤ) - 1, (j : ℤ) * ((j : ℤ) - 1), (j : ℤ) * ((j : ℤ) - 1) / 2, (mst W 0 j : ℤ), (mst W k j : ℤ),
  ((W - j : ℕ) : ℤ), (aJ : ℤ) + (j : ℤ), ((rb.getD j 0 : ℕ) : ℤ)]

theorem andBody_spec {m : Mem} (hm : MulPre k aI aJ z0 W kEnd ra rb m) {j t : ℕ} (hj : j < W) (ht : t < W - j) :
    (andBody.run (mulEnv k aI aJ z0 W kEnd rb j ++ [(t : ℤ)]) m).buf = m.buf ++
        encGt (.and (ra.getD t 0) (rb.getD j 0)) ∧
      andBody.work (mulEnv k aI aJ z0 W kEnd rb j ++ [(t : ℤ)]) m ≤ 12 ∧
      ∀ Z, m.buf.length + 3 < 2 ^ Z → m.heap.length < 2 ^ Z →
        andBody.Fits Z (mulEnv k aI aJ z0 W kEnd rb j ++ [(t : ℤ)]) m := by
  obtain ⟨hA, hB, hra, hrb, hK, hc⟩ := hm
  obtain ⟨hA1, hA2⟩ := heap_read hA (j := t) (by omega)
  refine ⟨?_, ?_, fun Z hB' hH => ?_⟩
  · simp [-List.getD_eq_getElem?_getD, andBody, mulEnv, addPs, hA2, encGt]
  · simp [andBody, mulEnv, addPs]
  · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
    simp [-List.getD_eq_getElem?_getD, andBody, mulEnv, addPs]
    fits_close

set_option maxHeartbeats 1000000 in
theorem maBody_spec {m : Mem} (hm : MulPre k aI aJ z0 W kEnd ra rb m) {j b : ℕ} (hj : j < W) (hb : b < W) :
    (maBody.run (mulEnv k aI aJ z0 W kEnd rb j ++ [(b : ℤ)]) m).buf = m.buf ++
        encGtL (fullAdd (mst W k j + (W - j) + 5 * b) ((macc W z0 k j).getD b 0)
          (if b < j then z0 else mst W k j + b - j)
          (if b = 0 then z0 else mst W k j + (W - j) + 5 * b - 1)) ∧
      maBody.work (mulEnv k aI aJ z0 W kEnd rb j ++ [(b : ℤ)]) m ≤ 80 ∧
      ∀ Z, kEnd < 2 ^ Z → m.buf.length + 16 < 2 ^ Z →
        maBody.Fits Z (mulEnv k aI aJ z0 W kEnd rb j ++ [(b : ℤ)]) m := by
  obtain ⟨hA, hB, hra, hrb, hK, hc⟩ := hm
  have hs1 : mst W k (j + 1) = mst W k j + (W - j) + 5 * W := by rw [mst_succ]; omega
  have hs2 := mst_mono W k (show j + 1 ≤ W by omega)
  have hs3 := mst_add W k W
  have hs4 := mst_W_ge W (by omega)
  have hs5 : j ≤ mst W k j := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · omega
    · have := mst_mono W k (show 1 ≤ j by omega)
      simp [mst] at this; omega
  have hacc : (macc W z0 k j).getD b 0 = if j = 0 then z0 else mst W k j - 5 * W + 5 * b + 1 := by
    unfold macc
    split_ifs <;> simp [List.getD_eq_getElem?_getD, hb]
  have hs6 : 0 < j → 5 * W ≤ mst W k j := by
    intro h0
    have := mst_mono W k (show 1 ≤ j by omega)
    simp [mst] at this; omega
  rw [encGtL_fullAdd, hacc]
  refine ⟨?_, ?_, fun Z hZ hB' => ?_⟩
  · have hbn : ¬ ((b : ℤ) < 0) := by omega
    by_cases hj0 : j = 0
    · subst hj0
      by_cases hb0 : b = 0
      · subst hb0
        simp [-List.getD_eq_getElem?_getD, maBody, mulEnv, addPs]
      · simp [-List.getD_eq_getElem?_getD, maBody, mulEnv, addPs, hb0, hbn]
        omega
    · have hjp : 0 < j := Nat.pos_of_ne_zero hj0
      have h6 := hs6 hjp
      by_cases hbj : b < j <;> by_cases hb0 : b = 0 <;>
        simp [-List.getD_eq_getElem?_getD, maBody, mulEnv, addPs, hj0, hjp, hbj, hb0] <;>
        (repeat' apply And.intro) <;> omega
  · simp [maBody, mulEnv, addPs]
  · have hZ0 : Z ≠ 0 := by rintro rfl; simp at hB'
    have h6 : j = 0 ∨ 5 * W ≤ mst W k j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · exact Or.inl h
      · exact Or.inr (hs6 h)
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · have hbn : ¬ ((b : ℤ) < 0) := by omega
      simp only [mst_zero] at hs1 hs5 h6
      by_cases hb0 : b = 0 <;>
        simp [-List.getD_eq_getElem?_getD, maBody, mulEnv, addPs, hb0, hbn] <;> fits_close
    · have hj0 : ¬ j = 0 := by omega
      have h6' := hs6 hjp
      by_cases hbj : b < j <;> by_cases hb0 : b = 0 <;>
        simp [-List.getD_eq_getElem?_getD, maBody, mulEnv, addPs, hj0, hjp, hbj, hb0] <;> fits_close

theorem mulBody_eq {m : Mem} (hm : MulPre k aI aJ z0 W kEnd ra rb m) {j : ℕ} (hj : j < W) :
    let S : LProg := .seq (.loop (V 14) andBody) (.loop (V 4) maBody)
    mulBody.run (addPs k aI aJ z0 W kEnd ++ [(j : ℤ)]) m = S.run (mulEnv k aI aJ z0 W kEnd rb j) m ∧
      mulBody.work (addPs k aI aJ z0 W kEnd ++ [(j : ℤ)]) m = 11 + S.work (mulEnv k aI aJ z0 W kEnd rb j) m ∧
      ∀ Z, kEnd < 2 ^ Z → m.heap.length < 2 ^ Z → MemB Z m → EnvB Z (addPs k aI aJ z0 W kEnd ++ [(j : ℤ)]) →
        EnvB Z (mulEnv k aI aJ z0 W kEnd rb j) ∧
        (S.Fits Z (mulEnv k aI aJ z0 W kEnd rb j) m → mulBody.Fits Z (addPs k aI aJ z0 W kEnd ++ [(j : ℤ)]) m) := by
  intro S
  obtain ⟨hA, hB, hra, hrb, hK, hc⟩ := hm
  obtain ⟨hB1, hB2⟩ := heap_read hB (j := j) (by omega)
  have e1 : 6 * (W : ℤ) * (j : ℤ) - (j : ℤ) * ((j : ℤ) - 1) / 2 = (mst W 0 j : ℤ) := by
    have := mst_val W 0 j hj.le; simpa using this
  have e2 : (k : ℤ) + (mst W 0 j : ℤ) = (mst W k j : ℤ) := by rw [mst_add W k j]; push_cast; ring
  have e3 : (W : ℤ) - (j : ℤ) = ((W - j : ℕ) : ℤ) := by omega
  have hsq := mst_sq W
  have hmo := mst_mono W 0 hj.le
  have hjj : (j : ℤ) * ((j : ℤ) - 1) ≤ (W : ℤ) * W := by nlinarith
  have hjj0 : 0 ≤ (j : ℤ) * ((j : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h]
    · exact mul_nonneg (by omega) (by omega)
  have h6 : 6 * (W : ℤ) * (j : ℤ) ≤ 6 * ((W : ℤ) * W) := by nlinarith
  have hsq' : (6 * ((W : ℤ) * W)) ≤ 2 * (mst W 0 W : ℤ) := by exact_mod_cast hsq
  have hs4 := mst_W_ge W (by omega)
  refine ⟨?_, ?_, fun Z hZ hH hM hE => ⟨?_, fun hS => ?_⟩⟩
  · simp only [mulBody, LProg.run, Atom.ev, Op.app, addPs, mulEnv, S, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_cast, hB2, e1, e2, e3]
  · simp only [mulBody, LProg.work, Atom.ev, Op.app, addPs, mulEnv, S, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_cast, hB2, e1, e2, e3]
    omega
  · have hrb : ((rb.getD j 0 : ℕ) : ℤ).natAbs < 2 ^ Z := by
      rw [← hB2]; exact getD_lt_of hM.2.1 _
    intro x hx
    simp only [mulEnv, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with hx | hx
    · exact hE x (List.mem_append_left _ hx)
    · rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hE _ (by simp)
      all_goals first | exact hrb | omega
  · simp only [mulBody, LProg.Fits, Atom.ev, Op.app, addPs, mulEnv, S, List.cons_append, List.nil_append,
      List.getD_cons_succ, List.getD_cons_zero, toNat_add_cast, hB2, e1, e2, e3] at hS ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, hS⟩ <;> omega

theorem mulStep_twin (j : ℕ) :
    IsTwin mulBody 7 (fun ys m => j < W ∧ (ys = addPs k aI aJ z0 W kEnd ++ [(j : ℤ)] ∧ MulPre k aI aJ z0 W kEnd ra rb m))
      (fun ys _ => encGtL (mstepF W z0 (fun t => ra.getD t 0) (fun t => rb.getD t 0) k (ys.getD 6 0).toNat))
      (fun _ => 17 + W * 96) (fun _ => 8) := by
  refine isTwin_guard (by simp [mulBody, andBody, maBody, faOut, outs, LProg.WS, Atom.WS]) fun hj => ?_
  have hP : ∀ m, MulPre k aI aJ z0 W kEnd ra rb m → ∀ (P : LProg) env, MulPre k aI aJ z0 W kEnd ra rb (P.run env m) :=
    fun m hm P env => hm.run k aI aJ z0 W kEnd ra rb P env
  have hEk : ∀ Z i, EnvB Z (mulEnv k aI aJ z0 W kEnd rb j ++ [(i : ℤ)]) → kEnd < 2 ^ Z := fun Z i hE => by
    have := hE (kEnd : ℤ) (by simp [mulEnv, addPs]); simpa using this
  have h1 := loopTwin (k := 17) (mulEnv k aI aJ z0 W kEnd rb j) rfl (MulPre k aI aJ z0 W kEnd ra rb) (W - j)
    (fun t => encGt (.and (ra.getD t 0) (rb.getD j 0))) 12 8
    (by simp [andBody, outs, LProg.WS, Atom.WS]) (by simp [andBody, outs, LProg.lmax, Atom.lmax])
    (fun m i _ hm => hP m hm _ _)
    (fun m i hi hm => (andBody_spec k aI aJ z0 W kEnd ra rb hm hj hi).1)
    (fun m i hi hm => (andBody_spec k aI aJ z0 W kEnd ra rb hm hj hi).2.1)
    (fun Z m i hi hm _ _ _ h1 h2 => (andBody_spec k aI aJ z0 W kEnd ra rb hm hj hi).2.2 Z (by omega) (by omega))
    (V 14) (by simp [Atom.WS]) (by simp [mulEnv, addPs])
  have h2 := loopTwin (k := 17) (mulEnv k aI aJ z0 W kEnd rb j) rfl (MulPre k aI aJ z0 W kEnd ra rb) W
    (fun b => encGtL (fullAdd (mst W k j + (W - j) + 5 * b) ((macc W z0 k j).getD b 0)
      (if b < j then z0 else mst W k j + b - j) (if b = 0 then z0 else mst W k j + (W - j) + 5 * b - 1))) 80 8
    (by simp [maBody, faOut, outs, LProg.WS, Atom.WS]) (by simp [maBody, faOut, outs, LProg.lmax, Atom.lmax])
    (fun m i _ hm => hP m hm _ _)
    (fun m i hi hm => (maBody_spec k aI aJ z0 W kEnd ra rb hm hj hi).1)
    (fun m i hi hm => (maBody_spec k aI aJ z0 W kEnd ra rb hm hj hi).2.1)
    (fun Z m i hi hm _ hE _ h1 h2 => (maBody_spec k aI aJ z0 W kEnd ra rb hm hj hi).2.2 Z (hEk Z i hE) (by omega))
    (V 4) (by simp [Atom.WS]) (by simp [mulEnv, addPs])
  have hS := IsTwin.seq h1 h2 (by rintro xs m - ⟨rfl, hm⟩; exact ⟨rfl, hP m hm _ _⟩)
  refine isTwin_of (by simp [mulBody, andBody, maBody, faOut, outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [mulBody, andBody, maBody, faOut, outs, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨rfl, hm⟩
    rw [(mulBody_eq k aI aJ z0 W kEnd ra rb hm hj).1, hS.run _ m (by simp [mulEnv, addPs]) ⟨rfl, hm⟩]
    have hidx : ((addPs k aI aJ z0 W kEnd ++ [(j : ℤ)]).getD 6 0).toNat = j := by simp [addPs]
    rw [hidx]
    congr 1
    simp only [mstepF, encGtL, List.flatMap_append, List.flatMap_map]
    rw [addW_eq _ _ _ _ (by simp [length_macc]), length_macc, List.flatMap_assoc]
    congr 1
    refine List.flatMap_congr fun b hb => ?_
    rw [List.mem_range] at hb
    simp [List.getD_eq_getElem?_getD, hb]
  · rintro ys m - ⟨rfl, hm⟩
    rw [(mulBody_eq k aI aJ z0 W kEnd ra rb hm hj).2.1]
    have := hS.work _ m (by simp [mulEnv, addPs]) ⟨rfl, hm⟩
    have : W - j ≤ W := Nat.sub_le W j
    nlinarith
  · rintro Z ys m - ⟨rfl, hm⟩ hZ hE hM h1 h2
    have hw := hS.work _ m (by simp [mulEnv, addPs]) ⟨rfl, hm⟩
    have hWj : (W - j) * (12 + 2) + W * (80 + 2) ≤ 17 + W * 96 := by
      have : W - j ≤ W := Nat.sub_le W j; nlinarith
    have hk : kEnd < 2 ^ Z := by have := hE (kEnd : ℤ) (by simp [addPs]); simpa using this
    obtain ⟨hEm, hF⟩ := (mulBody_eq k aI aJ z0 W kEnd ra rb hm hj).2.2 Z hk (by omega) hM hE
    exact hF (hS.fits Z _ m (by simp [mulEnv, addPs]) ⟨rfl, hm⟩ hZ hEm hM (by omega) (by omega)).1

theorem mulT_twin : IsTwin mulT 6 (fun ys m => ys = addPs k aI aJ z0 W kEnd ∧ MulPre k aI aJ z0 W kEnd ra rb m)
    (fun _ _ => encGtL (mulG W z0 k ra rb).1) (fun _ => 2 + W * (19 + W * 96)) (fun _ => 8) := by
  have hb := isTwin_exists (fun j => mulStep_twin k aI aJ z0 W kEnd ra rb j)
  have h := IsTwin.loop hb (V 4) (by simp [Atom.WS]) (fun _ => W) (fun _ => 17 + W * 96)
    (pre := fun ys m => ys = addPs k aI aJ z0 W kEnd ∧ MulPre k aI aJ z0 W kEnd ra rb m)
    (by rintro xs m - ⟨rfl, -⟩; simp [addPs])
    (by rintro xs m i - ⟨rfl, hm⟩ hi; exact ⟨i, hi, rfl, hm⟩)
    (by rintro xs m i - ⟨rfl, hm⟩ -; exact ⟨rfl, hm.run k aI aJ z0 W kEnd ra rb _ _⟩)
    (fun _ _ _ _ _ _ => le_refl _) (fun _ => 8) (fun _ _ _ _ _ _ => le_refl _)
  refine h.mono (fun _ _ _ hp => hp) ?_ (fun _ => le_of_eq (by ring)) (fun _ => le_refl _)
  rintro xs m - ⟨rfl, hm⟩
  rw [(mulG_eq k hm.2.2.1 hm.2.2.2.1).1, encGtL_flatMap]
  refine List.flatMap_congr fun j _ => ?_
  simp [addPs]
  rfl

end Mul

/-! ### The constant -/

/-- The bit loop of `cstT` keeps `c / 2^t` on top of the heap. -/
theorem cstBody_twin (c : ℤ) (W : ℕ) :
    IsTwin cstBody 3 (fun ys m => ∃ t : ℕ, ys = [c, (W : ℤ), (t : ℤ)] ∧ ∃ h, m.heap = h ++ [c / 2 ^ t])
      (fun ys _ => [0, c / 2 ^ (ys.getD 2 0).toNat % 2, 0]) (fun _ => 20) (fun _ => 8) := by
  refine isTwin_of (by simp [cstBody, outs, LProg.WS, Atom.WS]) ?_ ?_ ?_
    (fun _ => by simp [cstBody, outs, LProg.lmax, Atom.lmax])
  · rintro ys m - ⟨t, rfl, h, hh⟩
    simp [-List.getD_eq_getElem?_getD, cstBody, hh]
  · rintro ys m - ⟨t, rfl, h, hh⟩
    simp [cstBody]
  · rintro Z ys m - ⟨t, rfl, h, hh⟩ hZ hE hM h1 h2
    have hv : (c / 2 ^ t).natAbs < 2 ^ Z := hM.2.1 _ (by rw [hh]; simp)
    have hv2 : (c / 2 ^ t / 2).natAbs ≤ (c / 2 ^ t).natAbs := by omega
    have hm2 : (c / 2 ^ t % 2).natAbs < 2 := by omega
    have hZ2 : 2 ≤ 2 ^ Z := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hHl := hM.2.2.2
    rw [hh] at hHl h2
    simp [-List.getD_eq_getElem?_getD, cstBody, hh] at hHl h2 ⊢
    fits_close

theorem cstT_twin (c : ℤ) (W : ℕ) :
    IsTwin cstT 2 (fun ys _ => ys = [c, (W : ℤ)]) (fun _ _ => encGtL (natG W (c % 2 ^ W).toNat))
      (fun _ => 4 + W * 22) (fun _ => 8) := by
  have hL := TW5.loop (V 1) (by simp [Atom.WS]) (cstBody_twin c W)
    (pre := fun ys m => ys = [c, (W : ℤ)] ∧ ∃ h, m.heap = h ++ [c])
    (out := fun _ _ => (List.range W).flatMap fun t => [0, c / 2 ^ t % 2, 0])
    (W := fun _ => 2 + W * 22) (B := fun _ => 8)
    (fun _ _ t m' => ∃ h, m'.heap = h ++ [c / 2 ^ t]) (fun _ t => [0, c / 2 ^ t % 2, 0])
    (by rintro xs m - ⟨rfl, h, hh⟩; exact ⟨h, by simp [hh]⟩)
    (by
      rintro xs m t m' - ⟨rfl, -⟩ - ⟨h, hh⟩
      refine ⟨⟨t, rfl, h, hh⟩, by simp, ?_⟩
      refine ⟨h ++ [c / 2 ^ t], ?_⟩
      simp [-List.getD_eq_getElem?_getD, cstBody, hh, Int.ediv_ediv, pow_succ])
    (by rintro xs m - ⟨rfl, -⟩; simp)
    (by rintro xs m - ⟨rfl, -⟩; simp [Finset.sum_const])
    (fun _ _ _ _ _ _ => le_refl _) rfl
  have hP := TW5.push (k := 2) (V 0) (by simp [Atom.WS]) (fun ys _ => ys = [c, (W : ℤ)])
  have h := TW5.seq hP hL (pre := fun ys _ => ys = [c, (W : ℤ)])
    (out := fun _ _ => (List.range W).flatMap fun t => [0, c / 2 ^ t % 2, 0])
    (by rintro xs m - rfl; exact ⟨rfl, rfl, m.heap, by simp [LProg.run]⟩)
    (by rintro xs m - rfl; simp)
  refine TW5.weaken h (fun _ _ _ hp => hp) ?_ (fun _ _ _ _ => by ring_nf; omega) (fun _ _ _ _ => by simp [Atom.lmax])
  rintro xs m - -
  rw [natG_eq, encGtL, List.flatMap_map]
  refine List.flatMap_congr fun t ht => ?_
  rw [List.mem_range] at ht
  simp only [encGt, ZMod.val_natCast]
  rw [Nat.mod_mod_of_dvd _ (dvd_refl 2), cst_bit c ht]


end TW9

end TwinLX

end LinearQuerySynthesis
