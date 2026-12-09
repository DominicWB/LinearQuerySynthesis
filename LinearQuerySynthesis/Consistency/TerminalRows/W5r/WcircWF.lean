import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0Pure
import LinearQuerySynthesis.Consistency.TerminalRows.W5j.G0WF
import LinearQuerySynthesis.Gen.CompileCost
import LinearQuerySynthesis.Consistency.TerminalRows.W5r.AngTwin
set_option autoImplicit false

/-! Supporting definitions and lemmas (`compIns_len`). -/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace FrontW5r

open SLC

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (wwf_cons)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (addSum_lt')

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (below_append)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (below_replicate)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (mulStep_wf)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (mulAux_wf)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (compIns_wf)

theorem compIns_len {W z0 z1 k : ℕ} {R : ℕ → List ℕ} (hRl : ∀ i, (R i).length = W) (ins : WIns) :
    (compIns W z0 z1 k R ins).2.length = W := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.compIns_snd_length, *]

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (comp_WF)

export _root_.LinearQuerySynthesis.RandomSubcubic.GateTwin (wcirc_drop_WF)

end FrontW5r

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
