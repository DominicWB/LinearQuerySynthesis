import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3IfaceV3
import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
set_option autoImplicit false

/-!
* **e1, `pre_twin`** (field reads, tag tests, guard): output `preRec C es ++ encGtL (pre C es)`.
 At `h`: `h+0` `flagP`, `h+1` `q₁`, `h+2` `q₂`, `h+3` `base₆`, `h+4` `|jP|`, `h+5` `|tP|`,
 `h+6` `|nP|`; then the wires of `jP` from `h+7`, of `tP` from `h+7+|jP|`, of `nP` from
 `h+7+|jP|+|tP|`; then the prefix gates (`TwinRC.encGtL`, three numbers per gate) from
 `h+7+|jP|+|tP|+|nP|` to the end of the copy. (All names in namespace `RecordTerminalLeaf`.)
* **e2, `sel_twin`** (column selection at any first wire `base` and selector `idx`): output
 `encGtL sel.code ++ encWords (2 d₀) (coord sel.out (es 0 + 4))`. At `h`: the selection gates, then
 the `2 d₀` selected column words of width `es 0 + 4` (the stack's input words `cols`), which fill the
 last `2 d₀ (es 0 + 4)` cells of the copy.
* **Terminal stack (`stack_twin_statement`)** at any first wire `base`: output `encCirc stack =
 encGtL stack.code ++ encL stack.out`. At `h`: the stack gates, then the `K₁ + K₂`
 (`stack_out_length`) output wires, which fill the last `K₁ + K₂` cells of the copy.

The configuration enters through `termArgs C es` (nine parameters), which every twin reads first.
The prefix and stack twins assume `C.Q = 2 ^ C.prec` (making `Q.size`, `colD.size`, `labD.size`
and the `clog` of `fexp` computable within `poly (termSize)`); e2 needs no hypothesis on `C`.
Work `c (termSize + 1)^j`; fit width `c (termSize + 1)` (e1), `(base + c (termSize + 1)^j).size +
c (termSize + 1)` (e2, e3: `base` is a run-time wire number).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP TwinRC

/-- **The record e1 exposes** (see the module docstring for the cell addresses): the guard flag, the
two tag-test outputs, the first wire of the selection, the lengths of the three field-read pin lists,
then the three pin lists. -/
def preRec (C : OracleRecords.Config) (es : ℕ → ℕ) : List ℤ :=
  [(RecordTerminalLeaf.flagP C es : ℤ), (RecordTerminalLeaf.q₁ C es : ℤ), (RecordTerminalLeaf.q₂ C es : ℤ),
    (RecordTerminalLeaf.base₆ C es : ℤ), ((RecordTerminalLeaf.jP C es).length : ℤ),
    ((RecordTerminalLeaf.tP C es).length : ℤ), ((RecordTerminalLeaf.nP C es).length : ℤ)] ++
  (encL (RecordTerminalLeaf.jP C es) ++ (encL (RecordTerminalLeaf.tP C es) ++ encL (RecordTerminalLeaf.nP C es)))


abbrev stack_twin_statement : Prop := ∃ (T : LProg) (c j : ℕ), ∀ (C : OracleRecords.Config) (es : ℕ → ℕ) (base z o q₁ q₂ : ℕ) (ps : ℕ → List ℕ) (Ts Ns : List ℕ) (aP aT aN : ℕ), C.Q = 2 ^ C.prec → (∀ i < 2 * C.d₀, (ps i).length = es 0 + 4) → Ts.length = RecordTerminalLeaf.idxW C → Ns.length = RecordTerminalLeaf.idxW C → IsTwin T 19 (fun xs m => xs = termArgs C es ++ [(base : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ), (q₂ : ℤ), (aP : ℤ), (aT : ℤ), (Ts.length : ℤ), (aN : ℤ), (Ns.length : ℤ)] ∧ HeapAt m aP (encWords (2 * C.d₀) ps) ∧ HeapAt m aT (encL Ts) ∧ HeapAt m aN (encL Ns)) (fun _ _ => encCirc (RecordTerminalStack.circuit (RecordTerminalLeaf.prm C es) (RecordTerminalLeaf.fexp C) C.K₁ C.K₂ base z o q₁ q₂ ps Ts Ns)) (fun _ => c * (termSize C es + 1) ^ j) (fun _ => (base + c * (termSize C es + 1) ^ j).size + c * (termSize C es + 1))


end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
