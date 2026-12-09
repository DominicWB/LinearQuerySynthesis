import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubDefs
set_option autoImplicit false

/-!
# Front of the terminal stack

The terminal stack `RecordTerminalStack.circuit s a K₁ K₂ base z o q₁ q₂ ps T lb` is
`G ++ c.code` with `G = s.gates base ps` (the front) and `c` the stack connector at
`base + G.length`, fed with the front's output words `s.F base j` (`j ≤ s.d`) and `s.A base k`
(`k < s.d`). `s.gates base ps = s.tier₁ base ps ++ s.tier₂ base ps`: one job of the floor block
(`floors s.d s.Q s.E s.wf`: canonical circuit of the let-program `WiredTerminalFloor.block d Q E` on
`2d` input words, constant `Q`) on the `2d` input words resized to `s.wf`, then `s.d` jobs of the phase
block (`phases s.M s.prec s.b`: canonical circuit of `AngC.Ang`, constants `rre`, `rim` of (b)) on the
input word pairs `(2k, 2k+1)` resized to the phase width. Only the words `ps i`, `i < 2 s.d`, are read.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

open IBC IBC.LP TwinRC RecordTerminalFront

/-- The parameters of the front, in this order. -/
def frontArgs (s : Params) (base : ℕ) : List ℤ :=
  [(s.d : ℤ), (s.Q : ℤ), (s.E : ℤ), (s.M : ℤ), (s.prec : ℤ), (s.b : ℤ), (s.wf : ℤ), (base : ℤ)]


end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
