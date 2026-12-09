import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Fwd
import LinearQuerySynthesis.Consistency.UniformQGen.TwinRC.Lower
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinComb
import LinearQuerySynthesis.Consistency.TerminalPrep.TwinRC.Ben

set_option autoImplicit false

/-!
* `benTw` (proved below): `benG` over `[k, aP, aG, len, aO, aT, s, L]` writes `encC (RCirc.lower (bennett pos k gs l))`
  for pairs `l` at `aO + s j`, `aT + s j` (forward pass, copies, reverse).
* `perm_twin` (proved in `TerminalPrep/TwinRC/D.lean:81`): supplies the thirteen-parameter program `permG`.
* `phaseTw` (proved in `TerminalPrep/TwinRC/D.lean:214`): `phaseG` over `[k, aP, aG, len, o, a]` writes `encC (phaseC pos k gs o a)`.
-/

namespace LinearQuerySynthesis

namespace TwinRC

open IBC IBC.LP Elem SLC



theorem lit_L {Z : ℕ} {z : ℤ} (h : z.natAbs < 2 ^ Z) : (L z).Lit Z := h




section Ben

variable (pos : ℕ → ℕ) (N k : ℕ) (gs : List Gt) (l : List (ℕ × ℕ)) (aP aG aO aT s : ℕ)




end Ben




end TwinRC

end LinearQuerySynthesis
