import LinearQuerySynthesis.Consistency.TerminalRows.W5af.TCN
set_option autoImplicit false

/-!
# The compiled templates are correct (`cT_spec`, `cP_spec`)

* `cT_spec`: `cT Y lvs t` writes `encWE (t.eval E ctx)`, works at most `wbT E bctx t` and fits at every
  width at which the template's numbers do (`TE.Lt`).
* `cP_spec`: `cP Y lvs q` writes `encLEs ((q.eval E ctx).map LE.e)`, works at most `wbP E bctx q`.
* `wbT_le`, `wbP_le`: the work bound is at most a static constant of the template (`AT`, `AP`) times
  the package's operation count plus one (`TE.ob`, `PE.ob`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TC

open Gen SLC TwinLX

/-! ### Used parameters and tables, work bounds -/

def usT : TE → List ℕ
  | .var a => usN a
  | .cst z => usZ z
  | .add x y => usT x ++ usT y
  | .sub x y => usT x ++ usT y
  | .mul x y => usT x ++ usT y
  | .sar x c => usT x ++ usN c
  | .sum m t => usN m ++ usT t
  | .ite _ x y a b => usN x ++ usN y ++ usT a ++ usT b
  | .letN a t => usN a ++ usT t

def usP : PE → List ℕ
  | .nil => []
  | .one t => usT t
  | .app p q => usP p ++ usP q
  | .ofFn m t => usN m ++ usT t
  | .letN a q => usN a ++ usP q





end TC

end LP

end IBC

end LinearQuerySynthesis
