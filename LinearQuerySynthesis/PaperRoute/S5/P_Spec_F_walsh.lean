/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build
import LinearQuerySynthesis.PaperRoute.S5.Walsh

/-!
# Appendix F, Theorem F.1: block F (the fast Walsh preprocessing), discharged

`Col.Spec_F_walsh` (`S5/Build.lean`) is, verbatim up to the name of its constant, the statement of
`Walsh.walsh_preprocessing` (`S5/Walsh.lean`), which proves the preprocessing conjunct of
`labelled_columns`: the padded fast Walsh
transform of `A` and `B` is a well-formed straight-line program computing `walshOut σ` with at
most `4 k (k + s) log₂(k + 1)` additions and subtractions.
-/

namespace LinearQuerySynthesis

namespace Sec6

namespace Col

/-- **Block F**: the preprocessing conjunct of `labelled_columns`, by
`Walsh.walsh_preprocessing`. -/
theorem Spec_F_walsh_holds : Spec_F_walsh :=
  Walsh.walsh_preprocessing

end Col

end Sec6

end LinearQuerySynthesis
