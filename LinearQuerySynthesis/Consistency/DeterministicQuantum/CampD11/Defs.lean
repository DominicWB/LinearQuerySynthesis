import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements

-- Defines `yletsEval` and `YIsFix` alongside the Boolean-block compiler definitions imported from `CampD11.Statements`.

/-!
# The bit-level decoder `LevD` (Boolean blocks), the row stage and the circuit `oracleCircD`

Formalises the evaluation and fixed-point predicates (`yletsEval`, `YIsFix`) for the bit-level
Boolean implementation of the binary multiplicity decoder in Appendix H:

> "Using a polynomial basis and schoolbook reduction, a field product costs $\mathcal{O}(m^2)$ Boolean
> gates and a field inverse costs $\mathcal{O}(m^3)$ by square-and-multiply. […] For the single decoder
> the cost is $\mathcal{O}(N^2 L m^2+L m^3)$, within the second term of
> Eq.~\eqref{eq:stream-booleansize}."

* `YC`: the builder monad `Bld` and the gadgets (parities, field product `fmulL` by schoolbook
 reduction, squaring `fsqL`, low-bit integer arithmetic on the package's `addW`); the instructions
 `YIns`, the compiler `ycomp` with the sharing cache, let-programs `YE` and their cost `ylcost`.
* `DecC.DPar.LevD`: the decoder with **the layout and the values of `DecC.DPar.Lev`** (same offsets
 `oPR`, `oIv`, …, `nLev`), every word a Boolean block.
* `WireRD`: the row stage `progRD` (`progRB` with `LevD` for `LevB`), at the same word length.
* `WireD`: the generic four-slot assembly `oracleCircG` (`oracleCircB` is an instance, `rfl`),
 `oracleCircD` with the new row slot, its value (`= oracleCircB`'s), its tables, Eq. (H.33) term by term.

Defines `yletsEval` and `YIsFix` for the Boolean-block let-program layer; the row stage, four-slot
assembly `oracleCircD`, Eq. (H.33), and classical proofs live in `CampD11.StatementsW` and the Boolean-block stage modules.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

deriving instance DecidableEq for SLC.Gt

namespace YC

open SLC XC

/-! ## Builders and gadgets (virtual wires) -/


instance : Monad Bld where
  pure a := ⟨fun _ => ([], a)⟩
  bind f g := ⟨fun k =>
    let p := f.run k
    let q := (g p.2).run (k + p.1.length)
    (p.1 ++ q.1, q.2)⟩


/-! ## Boolean blocks in the word compiler -/


namespace YIns


end YIns


/-! ### Let-programs -/


namespace YE


end YE

def yletsEval : List YE → (ℕ → ℤ) → ℕ → ℕ → ℤ
  | [], v, _ => v
  | y :: ys, v, t => yletsEval ys (Function.update v t (y.eval v)) (t + 1)


def YIsFix (ys : List YE) (F : ℕ → ℤ) (t : ℕ) : Prop :=
  ∀ (j : ℕ) (hj : j < ys.length), F (t + j) = (ys[j]).eval F


end YC


namespace DecC

namespace DPar

open SLC YC

variable (D : DPar)


section Col

variable (t : ℕ) (pM : ℕ → ℕ → ℕ → ℕ) (pr c o : ℕ)


end Col

section Round

variable (j : ℕ)


end Round

section Lev

variable (pg o : ℕ)


end Lev


variable {D} {n : ℕ}

variable (D)



namespace LIn

variable {D} {n pg o : ℕ} {G : ℕ → ℤ} {z : BGrid D.L (fieldDeg n)}

end LIn

end DPar

end DecC

end Refined

end LinearQuerySynthesis
