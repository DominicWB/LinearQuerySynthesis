import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BMain
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidatePublic
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aDec2

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.BuildB
theorem make_from_screen (h : ScreenTwin.complete_twin_S) : FrontTwin.make_twin_stmt :=
  make_twin_of RowsTwin.decode_twin_concrete RowsTwin.Candidate.front_twin RowsTwin.Candidate.port_twin h
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.BuildB
