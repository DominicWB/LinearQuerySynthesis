import LinearQuerySynthesis.Consistency.SubcubicWriter.W5v.G2Defs
import LinearQuerySynthesis.Consistency.TerminalRows.W5ae.PayDefs

set_option autoImplicit false

/-!
**Shape**: component twins are uniform list programs (`IBC.LP.IsTwin`; lowered by `twin_machine`)
parameterized by level `(C₀, n, p, i)` and first wire `b` (with pins twins also taking record kind `k`),
with work `tailWork C₀ n p i c j = c (dim (i+1) + 1)^2 (tailSmall + 1)^j` and fit width
`(b + tailWork).size + c (tailSmall + 1)`. By contrast, the assembled theorem `pay_twin_lt_proved_stmt`
(`SubcubicWriter/W5v/G2PayTJ.lean:259-266`) quantifies over `H : ChildFrame` and `i < J` with two
heap predicates (`HeapAt` on `encAP H.chosen` and `encPerm`), fixes the base wire at
`H.base + H.front.length`, and emits all eight pin lists without a separate `b` or `k` argument.
The public numbers of the level are the 26 parameters `pubArgs C₀ n p i`; `partArgs` appends the supplied
wire `b`, `colArgs` further appends the supplied heap addresses `aC, aπ`, and pins twins take the record
kind `k` (all remaining level quantities are computed by the twin). The column part also reads the chosen array `encAP H.chosen` (the encoding,
written by `chosen_twin_pf`) and the level's row permutation `encPerm (H.F.bank.perm i)` from the
heap. A pins twin takes the record kind `k` as its last parameter (the part's `pins b k`; only the
kinds the part serves are read).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace BodyTwin

open IBC IBC.LP SLC TwinRC GateTwin HornerTwin OracleRecords RecordRoot RecordDispatchStage
open RecursiveSchedule RecordPayload


/-- Parameters of the column part: `partArgs`, then the heap addresses of the chosen array and of the
permutation table (29 parameters). -/
noncomputable def colArgs (C₀ n p i b aC aπ : ℕ) : List ℤ := partArgs C₀ n p i b ++ [(aC : ℤ), (aπ : ℤ)]

/-- The heap of the column part: the chosen array at `aC`, the row permutation at `aπ`. -/
def ColHeap {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (aC aπ : ℕ) (m : Mem) : Prop :=
  HeapAt m aC (encAP H.chosen) ∧ HeapAt m aπ (encPerm (H.F.bank.perm i))

/-! Column-part twins (`colGates_twin_lt`, `colPins_twin_lt`) live in `SubcubicWriter/SubcubicJoin/BodyUncond.lean:220-221`. -/

/-! Row-part twins live in `RowLayout/W5bh/Row.lean`. -/

/-! Permutation-part twins (`permGates_twin_lt`, `permPins_twin_lt`) live in `SubcubicWriter/W5ag/Perm.lean`. -/

end BodyTwin

end RandomSubcubic

end LinearQuerySynthesis
