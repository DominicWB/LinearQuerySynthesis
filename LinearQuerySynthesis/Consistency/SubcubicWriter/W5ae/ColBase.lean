import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.ColSubDefs
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ae.Kit

set_option autoImplicit false

/-! # The column part, base facts for the assembly -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

open IBC IBC.LP IBC.LP.W5aeK SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

/-! ## Multiplexers stop at the shorter word -/

theorem muxW_take : ∀ (k c : ℕ) (as bs : List ℕ),
    muxW k c as bs = muxW k c (as.take (min as.length bs.length)) (bs.take (min as.length bs.length))
  | k, c, a :: as, b :: bs => by
    have ih := muxW_take (k + 3) c as bs
    simp only [List.length_cons, Nat.add_min_add_right, List.take_succ_cons, muxW]
    rw [← ih]
  | k, c, [], bs => by simp [muxW]
  | k, c, _ :: _, [] => by simp [muxW]

theorem muxOut_range : ∀ (k : ℕ) (as bs : List ℕ),
    muxOut k as bs = (List.range (min as.length bs.length)).map fun t => k + 2 + 3 * t
  | k, a :: as, b :: bs => by
    have ih := muxOut_range (k + 3) as bs
    simp only [List.length_cons, Nat.add_min_add_right, muxOut, ih, List.range_succ_eq_map,
      List.map_cons, List.map_map]
    refine congrArg₂ _ (by ring) (List.map_congr_left fun t _ => ?_)
    simp only [Function.comp, Nat.succ_eq_add_one]; ring
  | k, [], bs => by simp [muxOut]
  | k, _ :: _, [] => by simp [muxOut]

theorem take_min_length (as bs : List ℕ) : (as.take (min as.length bs.length)).length = min as.length bs.length := by
  rw [List.length_take]; omega

theorem take_min_length' (as bs : List ℕ) : (bs.take (min as.length bs.length)).length = min as.length bs.length := by
  rw [List.length_take]; omega

/-! ## Parameters -/

section Args
variable (C₀ n p i b aC aπ : ℕ)

theorem pubArgs_length : (pubArgs C₀ n p i).length = 26 := rfl

theorem partArgs_length : (partArgs C₀ n p i b).length = 27 := rfl

theorem colArgs_length : (colArgs C₀ n p i b aC aπ).length = 29 := rfl

theorem colArgs_split : colArgs C₀ n p i b aC aπ = partArgs C₀ n p i b ++ [(aC : ℤ), (aπ : ℤ)] := rfl

theorem partArgs_split : partArgs C₀ n p i b = pubArgs C₀ n p i ++ [(b : ℤ)] := rfl

theorem getD_hi {l : List ℤ} {L : ℕ} (hl : l.length = L) (r : List ℤ) {j : ℕ} (hj : L ≤ j) :
    (l ++ r).getD j 0 = r.getD (j - L) 0 := by
  subst hl
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hj]

theorem getD_lo {l : List ℤ} (r : List ℤ) {j : ℕ} (hj : j < l.length) :
    (l ++ r).getD j 0 = l.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem ev_b (r : List ℤ) : (Atom.var 26).ev (colArgs C₀ n p i b aC aπ ++ r) = (b : ℤ) := by
  show (colArgs C₀ n p i b aC aπ ++ r).getD 26 0 = _
  rw [getD_lo r (by rw [colArgs_length]; norm_num)]
  rfl

theorem ev_K (r : List ℤ) :
    (Atom.var 21).ev (colArgs C₀ n p i b aC aπ ++ r) = (AssembledBit.K (final C₀ n p) : ℤ) := by
  show (colArgs C₀ n p i b aC aπ ++ r).getD 21 0 = _
  rw [getD_lo r (by rw [colArgs_length]; norm_num)]
  rfl

theorem ev_hi (r : List ℤ) (j : ℕ) :
    (Atom.var (29 + j)).ev (colArgs C₀ n p i b aC aπ ++ r) = r.getD j 0 := by
  show (colArgs C₀ n p i b aC aπ ++ r).getD (29 + j) 0 = _
  rw [getD_hi (colArgs_length C₀ n p i b aC aπ) r (by omega)]
  congr 1; omega

theorem args27 (r : List ℤ) :
    argVals (colArgs C₀ n p i b aC aπ ++ r) (idArgs 27) = partArgs C₀ n p i b := by
  rw [colArgs_split, List.append_assoc]
  exact argVals_idArgs (partArgs_length C₀ n p i b)

theorem args29 (r : List ℤ) :
    argVals (colArgs C₀ n p i b aC aπ ++ r) (idArgs 29) = colArgs C₀ n p i b aC aπ :=
  argVals_idArgs (colArgs_length C₀ n p i b aC aπ)

theorem args26 (r : List ℤ) (j q : ℕ) (hq : (Atom.var j).ev (colArgs C₀ n p i b aC aπ ++ r) = (q : ℤ)) :
    argVals (colArgs C₀ n p i b aC aπ ++ r) (idArgs 26 ++ [.var j]) = partArgs C₀ n p i q := by
  have e1 : argVals (colArgs C₀ n p i b aC aπ ++ r) (idArgs 26) = pubArgs C₀ n p i := by
    have e : colArgs C₀ n p i b aC aπ ++ r = pubArgs C₀ n p i ++ ([(b : ℤ), (aC : ℤ), (aπ : ℤ)] ++ r) := by
      rw [colArgs_split, partArgs_split]; simp
    rw [e]; exact argVals_idArgs (pubArgs_length C₀ n p i)
  rw [argVals, List.map_append, ← argVals, e1]
  simp only [List.map_cons, List.map_nil]
  rw [hq]; rfl

end Args

theorem ws_id {k d : ℕ} (h : k ≤ d) : ∀ a ∈ idArgs k, a.WS d := by
  have := @idArgs_ws k (d - k)
  rwa [Nat.add_sub_cancel' h] at this

theorem ws_id_var {d j : ℕ} (hj : j < d) (h : 26 ≤ d) : ∀ a ∈ idArgs 26 ++ [Atom.var j], a.WS d := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact ws_id h a ha
  · simp only [List.mem_singleton] at ha; subst ha; exact hj

theorem lit_vars {Z : ℕ} (l : List ℕ) : ∀ a ∈ l.map Atom.var, a.Lit Z := by
  intro a ha
  simp only [List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  trivial

theorem lit_id {Z k : ℕ} : ∀ a ∈ idArgs k, a.Lit Z := by
  intro a ha
  simp only [idArgs, List.mem_map] at ha
  obtain ⟨_, _, rfl⟩ := ha
  trivial

theorem lit_id_var {Z j : ℕ} : ∀ a ∈ idArgs 26 ++ [Atom.var j], a.Lit Z := by
  intro a ha
  rcases List.mem_append.1 ha with ha | ha
  · exact lit_id a ha
  · simp only [List.mem_singleton] at ha; subst ha; trivial

/-! ## Sizes -/

section Size
variable {C₀ n p i : ℕ}

/-- The common factor of the work measures. -/
noncomputable def X (C₀ n p i j : ℕ) : ℕ := (dim (final C₀ n p) (i+1) + 1) ^ 2 * (tailSmall C₀ n p i + 1) ^ j

theorem tailWork_eq (c j : ℕ) : tailWork C₀ n p i c j = c * X C₀ n p i j := by
  unfold tailWork X; ring

theorem X_pos (j : ℕ) : 1 ≤ X C₀ n p i j :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ (by omega)))

theorem small_le_X {j : ℕ} (hj : 1 ≤ j) : tailSmall C₀ n p i + 1 ≤ X C₀ n p i j := by
  unfold X
  have h1 : tailSmall C₀ n p i + 1 ≤ (tailSmall C₀ n p i + 1) ^ j := by
    calc tailSmall C₀ n p i + 1 = (tailSmall C₀ n p i + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hj
  have h2 : 1 ≤ (dim (final C₀ n p) (i+1) + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem K_le_X {j : ℕ} (hj : 1 ≤ j) : AssembledBit.K (final C₀ n p) + 1 ≤ X C₀ n p i j := by
  refine le_trans ?_ (small_le_X hj)
  have : AssembledBit.K (final C₀ n p) ≤ tailSmall C₀ n p i := by dsimp only [tailSmall]; omega
  omega

theorem tailWork_mono {c c' j j' : ℕ} (hc : c ≤ c') (hj : j ≤ j') :
    tailWork C₀ n p i c j ≤ tailWork C₀ n p i c' j' := by
  unfold tailWork
  have h1 : (tailSmall C₀ n p i + 1) ^ j ≤ (tailSmall C₀ n p i + 1) ^ j' := Nat.pow_le_pow_right (by omega) hj
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) h1

/-- A value below the fit width fits. -/
theorem fits_val {N M Z : ℕ} (h : N ≤ M) (hZ : M.size ≤ Z) : ((N : ℕ) : ℤ).natAbs < 2 ^ Z := by
  rw [show ((N : ℕ) : ℤ).natAbs = N by simp]
  calc N ≤ M := h
    _ < 2 ^ M.size := Nat.lt_size_self M
    _ ≤ 2 ^ Z := Nat.pow_le_pow_right (by omega) hZ

end Size

/-! ## The component twins at one instance -/

section Inst

/-- A1, A2 and C shape (parameters `partArgs C₀ n p i b`). -/
theorem instA {T : LProg} {c j : ℕ} {v : ℕ → ℕ → ℕ → ℕ → ℕ → List ℤ}
    (h : ∀ C₀ n p i b : ℕ, IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b) (fun _ _ => v C₀ n p i b)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)))
    {cc jj : ℕ} (hc : c ≤ cc) (hj : j ≤ jj) (C₀ n p i b : ℕ) :
    IsTwin T 27 (fun xs (_ : Mem) => xs = partArgs C₀ n p i b ∧ True) (fun _ _ => v C₀ n p i b)
      (fun _ => tailWork C₀ n p i cc jj) (fun _ => (b + tailWork C₀ n p i cc jj).size + cc * (tailSmall C₀ n p i + 1)) := by
  refine mono_K (pureT (h C₀ n p i b)) (tailWork_mono hc hj) ?_
  have := tailWork_mono (C₀ := C₀) (n := n) (p := p) (i := i) hc hj
  have e1 := Nat.size_le_size (Nat.add_le_add_left this b)
  have e2 := Nat.mul_le_mul_right (tailSmall C₀ n p i + 1) hc
  omega

/-- B shape (parameters `colArgs C₀ n p i b aC aπ`, heap `ColHeap`). -/
theorem instB {T : LProg} {c j : ℕ}
    {v : (C₀ n p i : ℕ) → ChildFrame C₀ n p i (final C₀ n p) → ℕ → List ℤ}
    (h : ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p)) (b aC aπ : ℕ),
      IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m) (fun _ _ => v C₀ n p i H b)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1)))
    {cc jj : ℕ} (hc : c ≤ cc) (hj : j ≤ jj) (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ) :
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m) (fun _ _ => v C₀ n p i H b)
      (fun _ => tailWork C₀ n p i cc jj) (fun _ => (b + tailWork C₀ n p i cc jj).size + cc * (tailSmall C₀ n p i + 1)) := by
  refine mono_K (h C₀ n p i H b aC aπ) (tailWork_mono hc hj) ?_
  have := tailWork_mono (C₀ := C₀) (n := n) (p := p) (i := i) hc hj
  have e1 := Nat.size_le_size (Nat.add_le_add_left this b)
  have e2 := Nat.mul_le_mul_right (tailSmall C₀ n p i + 1) hc
  omega

/-- The heap of the column part is stable. -/
theorem stable_colHeap {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    StableH (ColHeap H aC aπ) :=
  stableH_and (stableH_heapAt _ _) (stableH_heapAt _ _)

/-- Some memory holds the heap of the column part (for length bounds). -/
theorem colHeap_some {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    ColHeap H 0 (encAP H.chosen).length ⟨[], encAP H.chosen ++ encPerm (H.F.bank.perm i)⟩ := by
  refine ⟨⟨by simp, fun j hj => ?_⟩, heapAt_append_self _ _ _⟩
  simp only [Nat.zero_add, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hj]

/-- Output bound of a B-shape twin, independent of the heap addresses. -/
theorem lenB {T : LProg} {W : ℕ} {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {b : ℕ} {v : List ℤ}
    {B : List ℤ → ℕ}
    (h : IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b 0 (encAP H.chosen).length ∧
      ColHeap H 0 (encAP H.chosen).length m) (fun _ _ => v) (fun _ => W) B) : v.length ≤ W :=
  outLen h (colArgs_length _ _ _ _ _ _ _) ⟨rfl, colHeap_some H⟩

/-- Output bound of an A-shape twin. -/
theorem lenA {T : LProg} {W : ℕ} {ys : List ℤ} {v : List ℤ} {B : List ℤ → ℕ} (hl : ys.length = 27)
    (h : IsTwin T 27 (fun xs (_ : Mem) => xs = ys ∧ True) (fun _ _ => v) (fun _ => W) B) : v.length ≤ W :=
  outLen h (m := ⟨[], []⟩) hl ⟨rfl, trivial⟩

end Inst

/-! ## The value of the column part in the split -/

section Value
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The kept block of the level at `q`. -/
noncomputable def kb (C₀ n p i q : ℕ) : List Gt := RecordColumnKept.block (final C₀ n p) (exponent C₀ n p) i q
noncomputable def k0p (C₀ n p i q : ℕ) : List ℕ := RecordColumnKept.pins0 (final C₀ n p) (exponent C₀ n p) i q
noncomputable def k1p (C₀ n p i q : ℕ) : List ℕ := RecordColumnKept.pins1 (final C₀ n p) (exponent C₀ n p) i q

/-- The first wire of the kept block. -/
noncomputable def q7 (b : ℕ) : ℕ :=
  pos₇ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW H.F.layout.outW H.chosen b

/-- The first wire of the multiplexers. -/
noncomputable def q8 (b : ℕ) : ℕ := q7 H b + (kb C₀ n p i (q7 H b)).length

/-- The four stage lists before the kept block. -/
noncomputable def len4 (b : ℕ) : ℕ :=
  (phS (final C₀ n p) (exponent C₀ n p) i b).full.length + (readsG (final C₀ n p) (exponent C₀ n p) i b).length +
    (plan0 H b).code.length + (adjB H b).length

theorem q7_eq (b : ℕ) : q7 H b = b + len4 H b := by
  unfold q7 len4 pos₇ pos₆ pos₅ pos₄ pos₃ pos₂ pos₁ adjB plan0 readsG
  dsimp only [ChildFrame.C]
  simp only [List.length_append]
  omega

theorem q8_eq (b : ℕ) : pos₈ H.C (exponent C₀ n p) i (H.F.bank.perm i) H.F.layout.b H.F.layout.outW
    H.F.layout.outW H.chosen (RecordColumnKept.block H.C (exponent C₀ n p) i) b = q8 H b := rfl

/-- **The column part split**: stages 1-5, the kept block, the four multiplexers. -/
theorem gates_split (b : ℕ) :
    ColKinds.gates H b =
      (phS (final C₀ n p) (exponent C₀ n p) i b).full ++ (readsG (final C₀ n p) (exponent C₀ n p) i b ++
        ((plan0 H b).code ++ (adjB H b ++ (kb C₀ n p i (q7 H b) ++
          (muxW (q8 H b) (ctl (final C₀ n p) (exponent C₀ n p) i b) (plan0 H b).c₁.out (k0p C₀ n p i (q7 H b)) ++
            (muxW (q8 H b + 3 * AssembledBit.K (final C₀ n p)) (ctl (final C₀ n p) (exponent C₀ n p) i b)
                (plan0 H b).c₂.out (k1p C₀ n p i (q7 H b)) ++
              (muxW (q8 H b + 6 * AssembledBit.K (final C₀ n p)) (ctl (final C₀ n p) (exponent C₀ n p) i b)
                  (plan1 H b).c₁.out (k0p C₀ n p i (q7 H b)) ++
                muxW (q8 H b + 9 * AssembledBit.K (final C₀ n p)) (ctl (final C₀ n p) (exponent C₀ n p) i b)
                  (plan1 H b).c₂.out (k1p C₀ n p i (q7 H b))))))))) := by
  unfold ColKinds.gates ColKinds.gatesK colGates readsG muxG ColumnSelect.mux4
  simp only [List.append_assoc]
  rfl

/-- **The output pins of the column part.** -/
theorem pins_split (b : ℕ) (k : Fin 8) :
    ColKinds.pins H b k =
      if k = 0 then muxOut (q8 H b) (plan0 H b).c₁.out (k0p C₀ n p i (q7 H b))
      else if k = 1 then muxOut (q8 H b + 3 * AssembledBit.K (final C₀ n p)) (plan0 H b).c₂.out (k1p C₀ n p i (q7 H b))
      else if k = 4 then muxOut (q8 H b + 6 * AssembledBit.K (final C₀ n p)) (plan1 H b).c₁.out (k0p C₀ n p i (q7 H b))
      else muxOut (q8 H b + 9 * AssembledBit.K (final C₀ n p)) (plan1 H b).c₂.out (k1p C₀ n p i (q7 H b)) := by
  rfl

end Value

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis
