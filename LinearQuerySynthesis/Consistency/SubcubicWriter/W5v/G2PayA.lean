import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Pay
import LinearQuerySynthesis.Consistency.RowLayout.W5bh.Row

set_option autoImplicit false

/-!
Program (`payP`, 29 parameters `payArgs H aC aπ = pubArgs ++ [base, aC, aπ]`):
`blen L₀`; the column gates at `base`; `blen`, `(L - L₀)/3 = |colG|`, `b₂ = base + |colG|`; the row
gates at `b₂`; `blen`, `|rowG|`, `b₃ = b₂ + |rowG|`; the permutation gates at `b₃`; the pins of kinds
`0, …, 7`, each from the twin of the part serving it.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload

/-! ## The program -/

/-- `blen`, `L - L₀`, `/ 3`, `b + ·`, then `body` (the program of `stepBase`). -/
def stepP (k iL ib : ℕ) (body : LProg) : LProg :=
  .blen (.bind .sub (.var k) (.var iL) (.bind .div (.var (k + 1)) (.lit 3)
    (.bind .add (.var ib) (.var (k + 2)) body)))

/-- The column-part call for the pins of kind `k`, at depth 38. -/
def cpC (Tcp : LProg) (k : ℕ) : LProg := Tcp.call 30 38 (idArgs 29 ++ [.lit (k : ℤ)])
/-- The row-part call for the pins of kind `k` (first wire at level 33). -/
def rpC (Trp : LProg) (k : ℕ) : LProg := Trp.call 28 38 (idArgs 26 ++ [.var 33, .lit (k : ℤ)])
/-- The permutation-part call for the pins of kind `k` (first wire at level 37). -/
def ppC (Tpp : LProg) (k : ℕ) : LProg := Tpp.call 28 38 (idArgs 26 ++ [.var 37, .lit (k : ℤ)])

/-- The eight pin lists in the order of `encPay8`. -/
def pinsP (Tcp Trp Tpp : LProg) : LProg :=
  .seq (cpC Tcp 0) (.seq (cpC Tcp 1) (.seq (rpC Trp 2) (.seq (rpC Trp 3) (.seq (cpC Tcp 4)
    (.seq (cpC Tcp 5) (.seq (ppC Tpp 6) (ppC Tpp 7)))))))

/-- **The payload program.** -/
def payP (Tcg Tcp Trg Trp Tpg Tpp : LProg) : LProg :=
  .blen (.seq (Tcg.call 29 30 (idArgs 29))
    (stepP 30 29 26 (.seq (Trg.call 27 34 (idArgs 26 ++ [.var 33]))
      (stepP 34 30 33 (.seq (Tpg.call 27 38 (idArgs 26 ++ [.var 37])) (pinsP Tcp Trp Tpp))))))

/-! ## Facts about the parameters -/

theorem pubArgs_length (C₀ n p i : ℕ) : (pubArgs C₀ n p i).length = 26 := rfl

theorem payArgs_eq {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    payArgs H aC aπ = colArgs C₀ n p i (H.base + H.front.length) aC aπ := by
  unfold payArgs colArgs partArgs; rw [List.append_assoc]; rfl

theorem payArgs_split {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    payArgs H aC aπ = pubArgs C₀ n p i ++ [((H.base + H.front.length : ℕ) : ℤ), (aC : ℤ), (aπ : ℤ)] := rfl

theorem payArgs_length {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    (payArgs H aC aπ).length = 29 := by
  rw [payArgs_split, List.length_append, pubArgs_length]; rfl

theorem argVals_id29 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) (s : List ℤ) :
    argVals (payArgs H aC aπ ++ s) (idArgs 29) = payArgs H aC aπ :=
  argVals_idArgs (payArgs_length H aC aπ)

theorem argVals_id26 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) (s : List ℤ) :
    argVals (payArgs H aC aπ ++ s) (idArgs 26) = pubArgs C₀ n p i := by
  rw [payArgs_split, List.append_assoc]; exact argVals_idArgs (pubArgs_length C₀ n p i)


theorem colArgs_length (C₀ n p i b aC aπ : ℕ) : (colArgs C₀ n p i b aC aπ).length = 29 := by
  rw [colArgs, List.length_append, partArgs_length]; rfl

theorem getD_append_at {l s : List ℤ} {j : ℕ} (h : l.length ≤ j) :
    (l ++ s).getD j 0 = s.getD (j - l.length) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

theorem getD_payArgs26 {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    (payArgs H aC aπ).getD 26 0 = ((H.base + H.front.length : ℕ) : ℤ) := by
  rw [payArgs_split, getD_append_at (by rw [pubArgs_length]), pubArgs_length]; rfl

/-- A memory holding the column part's heap inputs (for static bounds). -/
noncomputable def colMem {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) : Mem :=
  ⟨[], encAP H.chosen ++ encPerm (H.F.bank.perm i)⟩

theorem colMem_heap {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    ColHeap H 0 (encAP H.chosen).length (colMem H) := by
  refine ⟨⟨by simp [colMem], fun j hj => ?_⟩, ⟨by simp [colMem], fun j hj => ?_⟩⟩
  · simp only [colMem, Nat.zero_add]; rw [getD_append_lt hj]
  · simp only [colMem]; rw [getD_append_at (by omega), Nat.add_sub_cancel_left]

theorem colHeap_run {C₀ n p i : ℕ} {H : ChildFrame C₀ n p i (final C₀ n p)} {aC aπ : ℕ} {m : Mem}
    (h : ColHeap H aC aπ m) (P : LProg) (env : List ℤ) : ColHeap H aC aπ (P.run env m) :=
  ⟨TW5.heapAt_run h.1 P env, TW5.heapAt_run h.2 P env⟩

/-! ## The output -/

/-- `encPay8` spelled out. -/
theorem encPay8_eq (ps : Fin 8 → List ℕ) :
    encPay8 ps = encL (ps 0) ++ (encL (ps 1) ++ (encL (ps 2) ++ (encL (ps 3) ++ (encL (ps 4) ++
      (encL (ps 5) ++ (encL (ps 6) ++ encL (ps 7))))))) := by
  simp [encPay8, encRows, List.range_succ, RecordDispatchKinds.row]
  rfl

theorem encGtL_append (a b : List Gt) : encGtL (a ++ b) = encGtL a ++ encGtL b := by
  simp [encGtL]

/-! ## The payload as its three parts (by the equations of `Part.seq`, not by `rfl`) -/

section Split
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- First wire of the row part. -/
noncomputable abbrev b₂ : ℕ := H.base + H.front.length + ((SubcubicFile.colPart H).gates (H.base + H.front.length)).length
/-- First wire of the permutation part. -/
noncomputable abbrev b₃ : ℕ :=
  b₂ H + ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates (b₂ H)).length

theorem payGates_split : SubcubicFile.payGates H = (SubcubicFile.colPart H).gates (H.base + H.front.length) ++
    ((p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).gates (b₂ H) ++
      (p1 (final C₀ n p) (exponent C₀ n p) i).gates (b₃ H)) := by
  simp only [SubcubicFile.payGates, SubcubicFile.payPart, SubcubicFile.payWith, Part.seq]

theorem payPins_col (k : Fin 8) (hk : k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5) :
    SubcubicFile.payPins H k = (SubcubicFile.colPart H).pins (H.base + H.front.length) k := by
  simp only [SubcubicFile.payPins, SubcubicFile.payPart, SubcubicFile.payWith, Part.seq]
  rcases hk with rfl | rfl | rfl | rfl <;> simp [SubcubicFile.colPart]

theorem payPins_row (k : Fin 8) (hk : k = 2 ∨ k = 3) :
    SubcubicFile.payPins H k = (p2 (final C₀ n p) (exponent C₀ n p) i (SubcubicFile.rowQ n p)).pins (b₂ H) k := by
  simp only [SubcubicFile.payPins, SubcubicFile.payPart, SubcubicFile.payWith, Part.seq]
  rcases hk with rfl | rfl <;> simp [SubcubicFile.colPart, p2, b₂]

theorem payPins_perm (k : Fin 8) (hk : k = 6 ∨ k = 7) :
    SubcubicFile.payPins H k = (p1 (final C₀ n p) (exponent C₀ n p) i).pins (b₃ H) k := by
  simp only [SubcubicFile.payPins, SubcubicFile.payPart, SubcubicFile.payWith, Part.seq]
  rcases hk with rfl | rfl <;> simp [SubcubicFile.colPart, p2, p1, b₂, b₃]

end Split

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
