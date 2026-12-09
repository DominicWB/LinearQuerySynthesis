import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateFront
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateFit
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section

theorem front_twin : ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encGtL L.front)
      (fun _ => C * candWork L g) (fun _ => (candNums L w₀ + C * candWork L g).size + C) := by
  refine ⟨Data.pf Data.frontK', Data.cFinal, ?_⟩
  intro Cf L m g w₀ src aU aP aR h
  let x : Data := ⟨Cf,L,m,g,w₀,src,aU,aP,aR,h⟩
  exact x.frontWith x.envelope

theorem port_twin : ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR : ℕ), CandOK L m g w₀ src →
    IsTwin T 18 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encPort L.V L.P)
      (fun _ => C * candWork L g) (fun _ => (candNums L w₀ + C * candWork L g).size + C) := by
  refine ⟨Data.pf Data.portK', Data.cFinal, ?_⟩
  intro Cf L m g w₀ src aU aP aR h
  let x : Data := ⟨Cf,L,m,g,w₀,src,aU,aP,aR,h⟩
  exact x.portWith x.envelope

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
