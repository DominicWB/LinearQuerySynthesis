import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Kit
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Pairs

set_option autoImplicit false

/-!
`pairP v` over `[aP, aO, aT, s, L]` writes, for the pairs `(o_j, t_j)` read at `aO + s j`, `aT + s j`
(`j < L`), the lowered `CNOT o_j t_j` (`v = cp`), `CNOT (pos o_j) t_j` (`v = cpPos`, `pos` a table at
`aP`) or the exchange `swapRC o_j t_j` (`v = sw`): `pairTw`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC











attribute [local simp] fits_emit_iff tCX encC IBC.LP.encG pairV


section Loop

variable (v : PV) (pos : ℕ → ℕ) (N : ℕ) (l : List (ℕ × ℕ)) (aP aO aT s : ℕ)







end Loop

theorem encC_copy (l : List (ℕ × ℕ)) (pos : ℕ → ℕ) :
    encC (RCirc.lower (copyRC l)) = l.flatMap fun q => encC (pairV .cp pos q) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [copyRC, List.map_cons, RCirc.lower, List.flatMap_cons, encC_append] at ih ⊢
    rw [ih]
    rfl



end TwinRC

end LinearQuerySynthesis
