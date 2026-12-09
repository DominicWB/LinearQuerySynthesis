import LinearQuerySynthesis.Consistency.SubcubicWriter.B3MC.UncondB3
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5as.B1Facts
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PhaseG
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.PhPure
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5at.B4Main
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5al.AsmColSubJ

set_option autoImplicit false

/-!
# Conditional `W5al` (`BSub` / `ColSubJS`) assembly verification

Conditionally plugs the internal-column components (given `A : A12Rows` and `hAg : W5at.RowAngEnc`; unconditional closure is proved in `SubcubicWriter/SubcubicJoin/BodyUncond.lean`) into `ColTwin.w0_twin_of` … `ColTwin.w1c2_twin_of`:
* B1 (`W5as.B1Main`, `W5as.B1Facts`): `floorsG_twin`, `seedR_twin`, `massF_twin`, `r_length`, `F_length`;
* B2 (`W5at.PhaseG`, `W5at.PhPure`): `W5at.phaseG_twin_of`, `W5at.phaseAp_twin_of`, `Ap_length`
  (parameterized by `W5at.RowAngEnc`, discharged unconditionally via `TermTwin.FrontW5r.angEnc_twin`
  in `SubcubicWriter/SubcubicJoin/BodyUncond.lean`);
* B3 (`B3MC.UncondB3` — the unconditional column-stage mux, index, and connector twins):
  `c1_twin_of_b12` … `c2out_twin_of_b12`;
* B4 (`W5at.B4Main`): `negL_twin`, `adjPins_twin`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace ColTwin

namespace B3MCCheck

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload BodyTwin ColumnKinds PlanTwin

attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ

noncomputable section

/-- Auxiliary specification `A12Rows`. -/
structure A12Rows : Prop where
  phase : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (phS (final C₀ n p) (exponent C₀ n p) i b).full)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  refs : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encAP (phS (final C₀ n p) (exponent C₀ n p) i b).phase.refs)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  reads : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encGtL (readsG (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  idx : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (idxP (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  pinO : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinO (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))
  pinL : ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i b : ℕ), i < (final C₀ n p).J →
    IsTwin T 27 (fun xs _ => xs = partArgs C₀ n p i b)
      (fun _ _ => encL (pinL (final C₀ n p) (exponent C₀ n p) i b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

theorem mkBRowsJ (A : A12Rows) (hAg : W5at.RowAngEnc) : BRowsJ :=
  let hPhG : W5auCheck.S_phaseG_twin :=
    W5at.phaseG_twin_of floorsG_twin seedR_twin (@r_length) Kit.resize_twin hAg
  let hPhAp : W5auCheck.S_phaseAp_twin :=
    W5at.phaseAp_twin_of floorsG_twin hAg
  { phase := A.phase
    refs := A.refs
    reads := A.reads
    idx := A.idx
    pinO := A.pinO
    pinL := A.pinL
    floors := floorsG_twin
    phaseG := hPhG
    c1 := B3MC.c1_twin_of_b12 floorsG_twin hPhG massF_twin hPhAp (@F_length) (@Ap_length)
    c1out := B3MC.c1out_twin_of_b12 floorsG_twin hPhG massF_twin hPhAp (@F_length) (@Ap_length)
    c2 := B3MC.c2_twin_of_b12 floorsG_twin hPhG massF_twin hPhAp (@F_length) (@Ap_length)
    c2out := B3MC.c2out_twin_of_b12 floorsG_twin hPhG massF_twin hPhAp (@F_length) (@Ap_length)
    negL := negL_twin
    adjPins := adjPins_twin }

/-! ## Section definitions (`S_w0_twin`, `S_w0c1_twin`, `S_w0c2_twin`, `S_adj_twin`, `S_w1c1_twin`, ...) -/

abbrev S_w0_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (plan0 H b).code)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev S_w0c1_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan0 H b).c₁.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev S_w0c2_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan0 H b).c₂.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev S_adj_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encGtL (adjB H b))
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev S_w1c1_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan1 H b).c₁.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

abbrev S_w1c2_twin : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (b aC aπ : ℕ), i < (final C₀ n p).J →
    IsTwin T 29 (fun xs m => xs = colArgs C₀ n p i b aC aπ ∧ ColHeap H aC aπ m)
      (fun _ _ => encL (plan1 H b).c₂.out)
      (fun _ => tailWork C₀ n p i c j) (fun _ => (b + tailWork C₀ n p i c j).size + c * (tailSmall C₀ n p i + 1))

theorem w0_twin (A : A12Rows) (hAg : W5at.RowAngEnc) : S_w0_twin := w0_twin_of (mkBRowsJ A hAg)
theorem w0c1_twin (A : A12Rows) (hAg : W5at.RowAngEnc) : S_w0c1_twin := w0c1_twin_of (mkBRowsJ A hAg)
theorem w0c2_twin (A : A12Rows) (hAg : W5at.RowAngEnc) : S_w0c2_twin := w0c2_twin_of (mkBRowsJ A hAg)
theorem adj_twin (A : A12Rows) (hAg : W5at.RowAngEnc) : S_adj_twin := adj_twin_of (mkBRowsJ A hAg)
theorem w1c1_twin (A : A12Rows) (hAg : W5at.RowAngEnc) : S_w1c1_twin := w1c1_twin_of (mkBRowsJ A hAg)
theorem w1c2_twin (A : A12Rows) (hAg : W5at.RowAngEnc) : S_w1c2_twin := w1c2_twin_of (mkBRowsJ A hAg)

/-! ## Verbatim `with_reducible rfl` checks -/

example (A : A12Rows) (hAg : W5at.RowAngEnc) : (type_of% (w0_twin A hAg)) = S_w0_twin := by with_reducible rfl
example (A : A12Rows) (hAg : W5at.RowAngEnc) : (type_of% (w0c1_twin A hAg)) = S_w0c1_twin := by with_reducible rfl
example (A : A12Rows) (hAg : W5at.RowAngEnc) : (type_of% (w0c2_twin A hAg)) = S_w0c2_twin := by with_reducible rfl
example (A : A12Rows) (hAg : W5at.RowAngEnc) : (type_of% (adj_twin A hAg)) = S_adj_twin := by with_reducible rfl
example (A : A12Rows) (hAg : W5at.RowAngEnc) : (type_of% (w1c1_twin A hAg)) = S_w1c1_twin := by with_reducible rfl
example (A : A12Rows) (hAg : W5at.RowAngEnc) : (type_of% (w1c2_twin A hAg)) = S_w1c2_twin := by with_reducible rfl

end

end B3MCCheck

end ColTwin

end RandomSubcubic

end LinearQuerySynthesis

