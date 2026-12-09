import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FPure

set_option autoImplicit false

/-!
`envA` (levels `0 … 69`, after segment A), `envB` (`0 … 86`), `envC` (`0 … 98`) and the heap conditions
`QA`, `QB`, `QC` (left-nested, as `FrE.matE` builds them); the work of each segment (`WA`, `WB`, `WC`,
`WD`); the parameter lookups (`fa_*`) and the tactic `fsimp` (inherited, for these names).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace FrW

open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

noncomputable section

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-! ## Parameter lookups -/

theorem fa_getD (aK aU : ℕ) (l : List ℤ) (j : ℕ) (hj : 38 ≤ j) :
    (frontArgs H aK aU ++ l).getD j 0 = l.getD (j - 38) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [frontArgs_length]; omega),
    frontArgs_length, ← List.getD_eq_getElem?_getD]

theorem fa_getD_lt (aK aU : ℕ) (l : List ℤ) (j : ℕ) (hj : j < 36) :
    (frontArgs H aK aU ++ l).getD j 0 = (((frontPub H).getD j 0 : ℕ) : ℤ) := by
  have hl : (frontPub H).length = 36 := by simp [frontPub]
  rw [frontArgs, List.append_assoc, getD_append_lt (by simp [encL, hl]; omega), TW5.encL_getD]

theorem fa_getD_lt' (aK aU : ℕ) (j : ℕ) (hj : j < 36) :
    (frontArgs H aK aU).getD j 0 = (((frontPub H).getD j 0 : ℕ) : ℤ) := by
  have := fa_getD_lt H aK aU [] j hj
  rwa [List.append_nil] at this

theorem encL_length (l : List ℕ) : (encL l).length = l.length := by simp [encL]

/-- Parameter lookups, the operations and list shapes only (`frontArgs` is never unfolded). -/
macro "fsimp0" : tactic => `(tactic| (simp (disch := omega) only [Atom.ev, Op.app, argVals, List.map_cons,
  List.map_nil, List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, fa_getD,
  fa_getD_lt, fa_getD_lt', frontPub, List.getD_cons_zero, List.getD_cons_succ, List.cons.injEq, and_true,
  true_and, Nat.reduceSub, Nat.cast_ofNat, List.append_cancel_left_eq, encL_length] <;> (try push_cast)))

/-- `fsimp0`, then close by reducible `rfl`, `ring1` or `omega`. -/
macro "fsimp" : tactic => `(tactic| (fsimp0 <;> first | done | (with_reducible rfl) | ring1 | omega))

/-! ## Environments and heaps -/

/-- The source words of the level on the heap. -/
abbrev srcE : List ℤ := RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source

/-- The selector's pins. -/
abbrev pinsE : List ℤ := encL (H.F.layout.mux (nxt H) H.ds).pins

/-- **After segment A** (levels `38 … 69`). -/
def envA (aK aU aR aQ aG aP aMx aS : ℕ) : List ℤ :=
  frontArgs H aK aU ++
    [((H.W + 2 : ℕ) : ℤ),
     ((encL H.regW).length : ℤ), ((aR + (encL H.regW).length : ℕ) : ℤ), (aR : ℤ),
     ((encGtL (qG H)).length : ℤ), ((aQ + (encGtL (qG H)).length : ℕ) : ℤ), (aQ : ℤ),
     ((qG H).length : ℤ), ((after H : ℕ) : ℤ), ((H.C.L + 1 : ℕ) : ℤ), ((H.C.K * (H.C.L + 1) : ℕ) : ℤ),
     ((encL (grid H)).length : ℤ), ((aG + (encL (grid H)).length : ℕ) : ℤ), (aG : ℤ),
     ((encGtL (phG H)).length : ℤ), ((aP + (encGtL (phG H)).length : ℕ) : ℤ), (aP : ℤ),
     ((phG H).length : ℤ), ((nxt H : ℕ) : ℤ), ((H.W * 2 : ℕ) : ℤ), ((2 + 2 * H.W : ℕ) : ℤ),
     ((H.e + 4 : ℕ) : ℤ), ((H.d * H.d : ℕ) : ℤ), ((H.d * H.d * 2 : ℕ) : ℤ),
     ((2 * H.d * H.d * (H.e + 4) : ℕ) : ℤ),
     ((encAP (RecordRoot.matrix H.d H.W H.e)).length : ℤ),
     ((aMx + (encAP (RecordRoot.matrix H.d H.W H.e)).length : ℕ) : ℤ), (aMx : ℤ),
     ((H.F.layout.w + 2 : ℕ) : ℤ),
     ((srcE H).length : ℤ), ((aS + (srcE H).length : ℕ) : ℤ), (aS : ℤ)]

/-- The heap after segment A. -/
def QA (aK aU aR aQ aG aP aMx aS : ℕ) (m : Mem) : Prop :=
  (((((FrontHeap H aK aU m ∧ HeapAt m aR (encL H.regW)) ∧ HeapAt m aQ (encGtL (qG H))) ∧
    HeapAt m aG (encL (grid H))) ∧ HeapAt m aP (encGtL (phG H))) ∧
    HeapAt m aMx (encAP (RecordRoot.matrix H.d H.W H.e))) ∧ HeapAt m aS (srcE H)

/-- **After segment B** (levels `70 … 86`). -/
def envB (aK aU aR aQ aG aP aMx aS aC aMu aA aF : ℕ) : List ℤ :=
  envA H aK aU aR aQ aG aP aMx aS ++
    [((encGtL (circG H)).length : ℤ), ((aC + (encGtL (circG H)).length : ℕ) : ℤ), (aC : ℤ),
     ((circG H).length : ℤ), ((top H : ℕ) : ℤ),
     ((pinsE H).length : ℤ), ((aMu + (pinsE H).length : ℕ) : ℤ), (aMu : ℤ), (H.pass : ℤ),
     ((encAP (cpins H)).length : ℤ), ((aA + (encAP (cpins H)).length : ℕ) : ℤ), (aA : ℤ),
     ((encGtL (finG H)).length : ℤ), ((aF + (encGtL (finG H)).length : ℕ) : ℤ), (aF : ℤ),
     ((finG H).length : ℤ), ((H.M : ℕ) : ℤ)]

/-- The heap after segment B. -/
def QB (aK aU aR aQ aG aP aMx aS aC aMu aA aF : ℕ) (m : Mem) : Prop :=
  (((QA H aK aU aR aQ aG aP aMx aS m ∧ HeapAt m aC (encGtL (circG H))) ∧ HeapAt m aMu (pinsE H)) ∧
    HeapAt m aA (encAP (cpins H))) ∧ HeapAt m aF (encGtL (finG H))

/-- **After segment C** (levels `87 … 98`). -/
def envC (aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB : ℕ) : List ℤ :=
  envB H aK aU aR aQ aG aP aMx aS aC aMu aA aF ++
    [((encGtL H.tailG).length : ℤ), ((aT + (encGtL H.tailG).length : ℕ) : ℤ), (aT : ℤ),
     (H.tailG.length : ℤ), ((H.M₂ : ℕ) : ℤ),
     ((encGtL H.capG).length : ℤ), ((aCap + (encGtL H.capG).length : ℕ) : ℤ), (aCap : ℤ),
     (([(H.capBit : ℤ)]).length : ℤ), ((aCB + ([(H.capBit : ℤ)]).length : ℕ) : ℤ), (aCB : ℤ),
     (H.capBit : ℤ)]

/-- The heap after segment C. -/
def QC (aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB : ℕ) (m : Mem) : Prop :=
  ((QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF m ∧ HeapAt m aT (encGtL H.tailG)) ∧
    HeapAt m aCap (encGtL H.capG)) ∧ HeapAt m aCB [(H.capBit : ℤ)]

theorem envA_length (aK aU aR aQ aG aP aMx aS : ℕ) : (envA H aK aU aR aQ aG aP aMx aS).length = 70 := by
  simp only [envA, List.length_append, List.length_cons, List.length_nil, frontArgs_length]

theorem envB_length (aK aU aR aQ aG aP aMx aS aC aMu aA aF : ℕ) :
    (envB H aK aU aR aQ aG aP aMx aS aC aMu aA aF).length = 87 := by
  simp only [envB, List.length_append, List.length_cons, List.length_nil, envA_length]

theorem envC_length (aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB : ℕ) :
    (envC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB).length = 99 := by
  simp only [envC, List.length_append, List.length_cons, List.length_nil, envB_length]

theorem hp_front (aK aU : ℕ) : HP (FrontHeap H aK aU) := by
  intro m m' t h e
  exact ⟨hp_heapAt _ _ m m' t h.1 e, hp_heapAt _ _ m m' t h.2 e⟩

theorem hp_QA (aK aU aR aQ aG aP aMx aS : ℕ) : HP (QA H aK aU aR aQ aG aP aMx aS) :=
  (((((((hp_front H aK aU).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and
    (hp_heapAt _ _)).and (hp_heapAt _ _)).and (hp_heapAt _ _))

theorem hp_QB (aK aU aR aQ aG aP aMx aS aC aMu aA aF : ℕ) : HP (QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF) :=
  ((((hp_QA H aK aU aR aQ aG aP aMx aS).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and
    (hp_heapAt _ _)).and (hp_heapAt _ _)

theorem hp_QC (aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB : ℕ) :
    HP (QC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB) :=
  (((hp_QB H aK aU aR aQ aG aP aMx aS aC aMu aA aF).and (hp_heapAt _ _)).and (hp_heapAt _ _)).and
    (hp_heapAt _ _)

/-! ## Work of the segments and the fit width -/

variable (K : Subs)

/-- Work of segment A. -/
def WA : ℕ := 100 * (K.Ca * frontWork H) + 100 * (K.Cq * frontWork H) + 100 * (K.Cr * frontWork H) +
  100 * (K.Cp * frontWork H) + 100 * (K.Ci * frontWork H) + 1000 * frontWork H

/-- Work of segment B. -/
def WB : ℕ := 100 * (K.Cc * frontWork H) + 100 * (K.Cm * frontWork H) + 100 * (K.Cf * frontWork H) +
  10000 * (K.Cg * frontWork H) + 1000 * frontWork H

/-- Work of segment C. -/
def WC : ℕ := 100 * (K.Ct * frontWork H) + 100000 * (K.Ck * frontWork H) + 10000 * (K.Cb * frontWork H) +
  1000 * frontWork H

/-- Work of the output segment. -/
def WD : ℕ := 100 * (K.Cq * frontWork H) + 100 * (K.Cp * frontWork H) + 100 * (K.Cc * frontWork H) +
  10000 * (K.Cg * frontWork H) + 100 * (K.Ct * frontWork H) + 100000 * (K.Ck * frontWork H) + 1000 * frontWork H

end

end FrW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
