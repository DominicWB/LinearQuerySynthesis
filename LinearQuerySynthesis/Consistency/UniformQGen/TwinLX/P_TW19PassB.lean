import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.P_TW19PassA
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19PassB

set_option autoImplicit false

/-!
`passB_twin`: `passB` writes, for every closing token, the register of its entry (`rgB`), a variable
`o ≥ nIn` read back from its own output: the register table `regL` (`lletsReg` of every variable
`nIn + u`). The output so far is the prefix of the table of the entries closed so far
(`prefB_getD`), and every token reads only those (`TokOK`, from `prog_spec`).
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX
open TW9 (V isTwin_of natAbs_lt')



theorem tokOK_f2 {B : ℤ} {t : Tok} (h : TokOK B t) (h2 : t.1 = 2 ∨ t.1 = 3 ∨ t.1 = 4 ∨ t.1 = 7) :
    t.2.2.1 < B := by
  rcases h with h | h | h | h
  · omega
  · exact h.2.2
  · omega
  · exact h.2.2.1

theorem tokOK_f3 {B : ℤ} {t : Tok} (h : TokOK B t) (h7 : t.1 = 7) : t.2.2.2 < B := by
  rcases h with h | h | h | h
  · omega
  · omega
  · omega
  · exact h.2.2.2






section PassB

variable (nIn : ℕ) (xs : List LE) (a : ℕ)




















end PassB

end TW19

end TwinLX

end LinearQuerySynthesis
