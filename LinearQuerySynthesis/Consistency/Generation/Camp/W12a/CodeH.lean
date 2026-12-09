import LinearQuerySynthesis.Consistency.Generation.Camp.W12a.Code

set_option autoImplicit false

/-!
# The hinted constant program (`CstVH`)

Hints in the absolute registers `4` (`Zl`) and `5` (`Zh`, `|c| < 2^Zh`). Phase (0) as before, with the target
`M₁ = min (W, Zl)` in `b+19` instead of a probe; (1) the ladder squares while `2^t < M_t` (`b+19`), no
comparison with `|c|`; (1½) one test `|c| < P_T₁ ∨ W ≤ 2^T₁`: if it fails, the target becomes
`M₂ = min (W, Zh)` and the ladder continues (a second loop of `W + 1` rounds); phases (2)-(4) unchanged.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace CstW12a

open Exec Gen SLC Refined Refined.XC RandomSubcubic

/-- (0) The sign, `|c|`, the target `min (W, Zl)`, the ladder start. -/
def setupH (b a : ℕ) : Prog := Prog.seqs [
  opI .lt (b + 9) (b + 8) 0, opR .add (b + 15) (b + 9) (b + 9), opIR .sub (b + 15) 1 (b + 15),
  opR .mul (b + 10) (b + 8) (b + 15),
  opR .monus (b + 15) (b + 1) 4, opR .monus (b + 19) (b + 1) (b + 15),
  mvI (b + 11) 2, mvI (b + 12) 1, mvI (b + 13) 0, mvI (b + 14) 1, opI .add (b + 16) (b + 1) 1,
  wrA a (b + 13) (b + 11)]

/-- One active round: stop if the target is reached (`M ≤ E`), else square. -/
def ladActH (b a : ℕ) : Prog := Prog.seqs [
  opR .le (b + 15) (b + 19) (b + 12),
  .ite (.reg (b + 15)) (mvI (b + 14) 0) (ladSq b a)]

/-- One round of the hinted ladder. -/
def ladBodyH (b a : ℕ) : Prog := .ite (.reg (b + 14)) (ladActH b a) .skip

/-- The hinted ladder: `W + 1` rounds. -/
def ladderH (b a : ℕ) : Prog := .rep (.reg (b + 16)) (ladBodyH b a)

/-- The single test: done iff `|c| < P` or `W ≤ E`; if not done, the target becomes `min (W, Zh)`. -/
def midH (b _a : ℕ) : Prog := Prog.seqs [
  opR .lt (b + 15) (b + 10) (b + 11), opR .le (b + 20) (b + 1) (b + 12), opR .add (b + 15) (b + 15) (b + 20),
  opI .eq (b + 14) (b + 15) 0,
  .ite (.reg (b + 14)) (Prog.seqs [opR .monus (b + 15) (b + 1) 5, opR .monus (b + 19) (b + 1) (b + 15)]) .skip]

/-- **The hinted constant program.** -/
def cstProgH (b a : ℕ) : Prog :=
  Prog.seqs [setupH b a, ladderH b a, midH b a, ladderH b a, modPh b a, split b a, emPh b a]

end CstW12a

end IBC

end LinearQuerySynthesis
