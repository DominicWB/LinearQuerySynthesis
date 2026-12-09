import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PPorts

set_option maxRecDepth 16384
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen
theorem encode_three_append (a b c : ℕ) (l m : List ℕ) :
    [(a : ℤ),(b : ℤ),(c : ℤ)] ++ (encL l ++ encL m) = encL ([a,b,c] ++ l ++ m) := by
  simp [encL]

theorem port_list_encoded {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) :
    [((H.base + H.front.length : ℕ) : ℤ), ((H.active : ℕ) : ℤ), ((H.flag : ℕ) : ℤ)] ++
      (encL H.winner ++ encL H.fullChild) = encL (portList H) :=
  encode_three_append (H.base + H.front.length) H.active H.flag H.winner H.fullChild

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
