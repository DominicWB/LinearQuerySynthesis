import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseCells

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP IBC.LP.FrE IBC.LP.TW5 SLC TwinRC Refined Refined.PhaseC Refined.XC WiredPhase HornerTwin
abbrev refNumbers (A : Layout) := pinCount A + 2 + refTop A + bias A + A.s*stride A + stride A + A.K + 4
abbrev sourceTime (A : Layout) (Ca : ℕ) := Ca*(pinCount A+2+1)+7*(pinCount A+2)+25

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
