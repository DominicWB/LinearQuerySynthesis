import LinearQuerySynthesis.Gen.FqCost
import LinearQuerySynthesis.Gen.RowCost
import LinearQuerySynthesis.Consistency.TerminalRows.W5af.TCP
set_option autoImplicit false

/-!
# Twins of the two let-programs of the row circuit

The row block of a level body (`RecordRowKinds.block`) compiles two let-programs with the
package's word compiler: the frequency decoder `FqC.QPar.Dec pz o` (`RecordWordFreq.Layout.gateList`)
and the row prefix `List.ofFn (RwC.RPar.preE pq pm pu pok o)` (`RecordWordRow.Layout.es`). Their
templates are the package's `Gen.FqT.decT` and `Gen.RowT.preP` (`decT_eval`, `preP_eval`).

* `dec_twin`: the compiled `decT` writes `encLEs ((R.Dec pz o).map LE.e)` from the 19 numbers
  `FqT.prms R pz o` and the three tables `fqTab R` (points, coordinates, inverses) in the heap, with
  work `23098 (fqOps R + 1)` (`FqT.decT_ob`) and fit width `(13 M³).size + 19`.
* `pre_twin`: the compiled `preP` writes `encLEs` of the row prefix from the used numbers of
  `RowT.prms` and the table `RowT.mgL R`, with work `11582 (rowOps R + 1)` and fit width
  `(17 M).size + 47`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen




/-! ### The row prefix -/

/-- The numbers of `RowT.prms` the prefix reads. -/
def preIdx : List ℕ := ((usP RowT.preP).filter (fun x => x % 3 = 0)).map (· / 3)


end TC

end LP

end IBC

end LinearQuerySynthesis

