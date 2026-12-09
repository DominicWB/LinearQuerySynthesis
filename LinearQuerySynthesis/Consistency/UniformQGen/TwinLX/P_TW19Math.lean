import LinearQuerySynthesis.Consistency.UniformQGen.TwinLX.Iface
import LinearQuerySynthesis.Consistency.TerminalRows.TwinLX.P_TW19Math

set_option autoImplicit false

/-!
The encoding `encLEs xs` is a list of tokens, four numbers each (`toks`, `encLEs_eq`): the postorder
tokens `1 … 5` of every expression, closed by an end token `6`, and the selection and shift tokens
`7`, `8`. Before token `p` the compiler has emitted `curA p - nIn` instructions (every token but an
end token emits one) and closed `clsA p` entries (tokens `6, 7, 8` close one).

* `emC R cur t`: the instruction of token `t` (`[]` for an end token), its operands resolved by `rr`:
  a variable `o ≥ 0` through `R`, an earlier instruction `-d` as the register `cur - d`.
* `rgB R cur t`: the register of the entry a closing token closes.
* `toks_spec`: folding `emC` over the tokens of a let-program gives `encLIs` of its compiled program,
  folding `rgB` gives the registers of its variables, and every token reads only variables already
  defined (`TokOK`), provided `R` is the final environment of `lletsComp`.
* `foldT_eq`, `allT_iff`: the folds as maps over the token index.
-/

namespace LinearQuerySynthesis

namespace TwinLX

namespace TW19

open IBC IBC.LP Elem SLC Refined Refined.LX













/-! ### Steps and folds -/
























theorem clsA_succ (ts : List Tok) (j₀ : ℕ) {p : ℕ} (hp : p < ts.length) :
    clsA ts j₀ (p + 1) = clsA ts j₀ p + cls (ts.getD p dT) := by
  rw [clsA, clsA, List.take_add_one, List.getElem?_eq_getElem hp, scls_append]
  simp [scls, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  omega












section Lit

variable (R : ℤ → ℤ) (cur f1 f2 f3 : ℤ)


end Lit












section Spec

variable (nIn : ℕ) (R : ℤ → ℤ)









end Spec





section Prog

variable (nIn : ℕ) (xs : List LE)




end Prog

end TW19

end TwinLX

end LinearQuerySynthesis
