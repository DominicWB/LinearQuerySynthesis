import LinearQuerySynthesis.Consistency.SubcubicWriter.W5j.G0Iface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5u.G1dIface
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5h.Levels
import LinearQuerySynthesis.Consistency.TerminalRows.W5v.G2Defs

set_option autoImplicit false

/-!
**Inputs.** The body twin reads the inputs (`frontArgs H aK aU`, `FrontHeap`: the kernel emission
and the level's code list on the heap) and the public numbers of the level (`pubArgs`, 26 parameters,
as `frontPub`: computing them is not part of the twin). It runs `front_twin`,
`ports_twin_stmt` and `chosen_twin_pf`; the payload twin reads the chosen array (`encAP H.chosen`, the
encoding) and the level's row permutation; the body twin computes the table of `GateFactor.front`.

**Hypotheses** of `body_twin`, `bodyC_spec` beyond the machine's: `FrontOK` (public front
permutation, certified kernel), `i < J` and `BaseIdentity` of the formula: those of
`payload_spec` and `levels`, which give the common pin width `K` the eight-way read needs.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule FrontTwin

/-! ## Encodings and public data -/

/-- **A level body**: its gates (`encGtL`), the active wire and the child flag, then the winner,
payload and child pins, each list after its length. -/
def encBody (B : Body) : List ℤ :=
  encGtL B.code ++ [(B.active : ℤ), (B.childOK : ℤ), (B.winner.length : ℤ)] ++ encL B.winner ++
    [(B.payload.length : ℤ)] ++ encL B.payload ++ [(B.child.length : ℤ)] ++ encL B.child

/-- **The eight payload pin lists**, kind `j` as row `j` of the read table
(`RecordDispatchKinds.row`). -/
def encPay8 (ps : Fin 8 → List ℕ) : List ℤ := encRows (RecordDispatchKinds.row ps) 3

/-- **A row permutation** of level `i` as the table of `finSumFinEquiv ∘ π ∘ finSumFinEquiv.symm`. -/
def encPerm {C : Config} {i : ℕ} (π : Equiv.Perm (Split C i)) : List ℤ :=
  (List.finRange (dim C i + C.drop (i+1))).map fun t =>
    (((finSumFinEquiv (π (finSumFinEquiv.symm t)) : Fin (dim C i + C.drop (i+1))) : ℕ) : ℤ)




/-- Parameters of the payload twin: the public numbers, the first payload wire, the addresses of
the chosen array and of the permutation table (29 parameters). -/
noncomputable def payArgs {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) :
    List ℤ :=
  pubArgs C₀ n p i ++ [((H.base + H.front.length : ℕ) : ℤ), (aC : ℤ), (aπ : ℤ)]


/-! ## The body -/

/-- **Fit width of a level body**: the front's numbers and literals (G1d), the body's wire numbers,
its work, and the public constants. -/
noncomputable def bodyFit {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i c j : ℕ) : ℕ :=
  (frontNum (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) +
      width (final C₀ n p) (exponent C₀ n p) (i+1) + (SubcubicFile.bodies R i).code.length +
      c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
      tailWork C₀ n p i c j).size +
    frontLit (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + c * (tailSmall C₀ n p i + 1)

end BodyTwin

namespace SubcubicFile

open IBC IBC.LP RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin FrontTwin

/--
 **GEN, machine form.** The counted generator of one level body: value `bodies R i`,
cost `(c (frontWork H + 1) + tailWork) · Kc Z` for the frame `H = ⟨R, R.lists i⟩` (the work
measure of the front), with the constants `c, j` of `bodyC_spec`.
-/
noncomputable def bodyC {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i c j Z : ℕ) : Exec.Cnt Body :=
  ⟨bodies R i, (c * (frontWork (⟨R, R.lists i⟩ : ChildFrame C₀ n p i (final C₀ n p)) + 1) +
    tailWork C₀ n p i c j) * Kc Z⟩

end SubcubicFile

end RandomSubcubic

end LinearQuerySynthesis
