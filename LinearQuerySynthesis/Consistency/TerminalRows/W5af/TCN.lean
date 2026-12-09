import LinearQuerySynthesis.Gen.RowT
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.TwinLibA
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.Iface
set_option autoImplicit false

/-!
# The compiled natural and integer expressions are correct

`NSpec P v w L`: the continuation-passing program `P` binds the value `v` at the last of the levels it
adds and continues, with work at most `w` before the continuation and fitting at every width `Z` with
`L Z`. Combinators for the shapes of `cN`, `cZ` (`binP`, `minP`, `iteP`, `cTab`, leaves), then
`cN_spec`, `cZ_spec` by induction.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen

/-! ### Used parameters and tables, node counts -/

/-- Used parameters and tables: `3 i` parameter `i`, `3 t + 1` integer table `t`, `3 t + 2` natural
table `t`. -/
def usN : NE → List ℕ
  | .lit _ => []
  | .prm i => [3 * i]
  | .lv _ => []
  | .tab t i => (3 * t + 2) :: usN i
  | .add a b => usN a ++ usN b
  | .sub a b => usN a ++ usN b
  | .mul a b => usN a ++ usN b
  | .div a b => usN a ++ usN b
  | .mod a b => usN a ++ usN b
  | .min a b => usN a ++ usN b
  | .ite _ x y a b => usN x ++ usN y ++ usN a ++ usN b

def usZ : ZE → List ℕ
  | .ofN a => usN a
  | .prm _ => []
  | .tab t i => (3 * t + 1) :: usN i
  | .add a b => usZ a ++ usZ b
  | .sub a b => usZ a ++ usZ b
  | .mul a b => usZ a ++ usZ b
  | .ite _ x y a b => usN x ++ usN y ++ usZ a ++ usZ b




end TC

end LP

end IBC

end LinearQuerySynthesis
