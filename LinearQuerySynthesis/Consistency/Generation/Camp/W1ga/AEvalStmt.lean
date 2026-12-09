import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Gen.AExpr

set_option autoImplicit false

/-!
Register layout (one frame for both statements):
* the atoms `as` in registers `c, c + 1, …, c + k - 1` (`k = as.length`), the value width `Z` in register `zr`
 (the loop count of the bit-length and `⌈log₂⌉` nodes), all below the scratch base `w`;
* scratch registers `w, w + 1, …, w + scr e - 1`, `scr e = 4 ops(e) + 8`;
* the result in register `d` (`AEval`: any register below `2^Zi`), or the results of a list in registers
 `d, …, d + m - 1` below `w`, outside the atoms and `zr` (`AEvalL`);
* every other register, every array and the output tape are kept.

The program family takes only program-text parameters (`c, k, zr, w, d` and the expression), so it is chosen
before the data, as `EnvGenZAB` needs.

* **`AEval`**: one expression; time `K · (ops e + 1) · AE.opC Z · cB Zi`;
* **`AEvalL`**: a list (`AE.evalLC`'s values, `es.map (AE.eval as)`); time `K · (opsL es + |es|) · AE.opC Z · cB Zi`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ga

open Exec Gen

/-- The atoms `as` in registers `c, c + 1, …` and the value width `Z` in register `zr`. -/
def AtomsAt (s : St) (c : ℕ) (as : List ℕ) (zr Z : ℕ) : Prop :=
  (∀ i < as.length, s.reg (c + i) = ((as.getD i 0 : ℕ) : ℤ)) ∧ s.reg zr = (Z : ℤ)

/-- The scratch window of an expression: `4 ops + 8` registers from the base. -/
def scr (e : AE) : ℕ := 4 * e.ops + 8

/-- The scratch window of a list of expressions. -/
def scrL (es : List AE) : ℕ := 4 * AE.opsL es + 8

/-- **The evaluator of one expression**: from the atoms in registers `c … c + k - 1` and `Z` in register
`zr`, the value `e.eval as` into register `d`; the registers other than `d` outside the scratch window
`[w, w + scr e)`, the arrays and the tape kept; time `K · (ops e + 1) · AE.opC Z · cB Zi`. -/
def AEval : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → ℕ → ℕ → AE → Prog) (K : ℕ),
    ∀ (c k zr w d : ℕ) (e : AE) (as : List ℕ) (Z Zi : ℕ),
      as.length = k → c + k ≤ w → zr < w → 2 ≤ Z → e.Lt as Z → d < 2 ^ Zi → w + scr e < 2 ^ Zi →
      Triple (fun s => AtomsAt s c as zr Z) (P c k zr w d e)
        (fun s s' => s'.reg d = ((e.eval as : ℕ) : ℤ) ∧
          (∀ j, j ≠ d → (j < w ∨ w + scr e ≤ j) → s'.reg j = s.reg j) ∧
          s'.arr = s.arr ∧ s'.out = s.out)
        (K * (e.ops + 1) * AE.opC Z * cB Zi)

/-- **The evaluator of a list of expressions** (the values of `AE.evalLC`): the values into registers
`d, …, d + |es| - 1` (below the scratch base, outside the atoms and `zr`); the registers outside the results
and the scratch window `[w, w + scrL es)`, the arrays and the tape kept; time
`K · (opsL es + |es|) · AE.opC Z · cB Zi`. -/
def AEvalL : Prop :=
  ∃ (P : ℕ → ℕ → ℕ → ℕ → ℕ → List AE → Prog) (K : ℕ),
    ∀ (c k zr w d : ℕ) (es : List AE) (as : List ℕ) (Z Zi : ℕ),
      as.length = k → c + k ≤ w → zr < w → d + es.length ≤ w →
      (d + es.length ≤ c ∨ c + k ≤ d) → (zr < d ∨ d + es.length ≤ zr) →
      2 ≤ Z → (∀ e ∈ es, e.Lt as Z) → w + scrL es < 2 ^ Zi →
      Triple (fun s => AtomsAt s c as zr Z) (P c k zr w d es)
        (fun s s' => (∀ j < es.length, s'.reg (d + j) = (((es.map (AE.eval as)).getD j 0 : ℕ) : ℤ)) ∧
          (∀ j, (j < d ∨ d + es.length ≤ j) → (j < w ∨ w + scrL es ≤ j) → s'.reg j = s.reg j) ∧
          s'.arr = s.arr ∧ s'.out = s.out)
        (K * (AE.opsL es + es.length) * AE.opC Z * cB Zi)

end W1ga

end IBC

end LinearQuerySynthesis
