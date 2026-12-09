import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BuildIntegrated
import LinearQuerySynthesis.Consistency.Candidates.W5ao.FullPublic

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.BuildB
theorem lane_from_components : FrontTwin.lane_twin_stmt :=
  lane_twin_of RowsTwin.decode_twin_concrete RowsTwin.Candidate.front_twin RowsTwin.Candidate.port_twin
    RowsTwin.Candidate.full_twin ScreenTwin.completeFlag_twin'
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.BuildB
