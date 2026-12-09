import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidatePublic
import LinearQuerySynthesis.Consistency.Candidates.W5ao.FullFit
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section

theorem full_twin : ∃ (T : LProg) (C : ℕ), ∀ (Cf : Config) (L : WiredRowsCandidate.Layout Cf)
    (m g w₀ : ℕ) (src : ℕ → List ℕ) (aU aP aR V' : ℕ), CandOK L m g w₀ src →
    IsTwin T 19 (fun xs mm => xs = candArgs L m g w₀ aU aP aR ++ [(V' : ℤ)] ∧ CandHeap L src aU aP aR mm)
      (fun _ _ => encAP fun x y c => WiredScreen.resize (L.full x y c) V')
      (fun _ => C * (candWork L g + L.d * L.d * (V' + 1)))
      (fun _ => (candNums L w₀ + V' + C * (candWork L g + L.d * L.d * (V' + 1))).size + C) := by
  refine ⟨Data.fp,Data.cFinal,?_⟩
  intro Cf L m g w₀ src aU aP aR v h
  let x : Data := ⟨Cf,L,m,g,w₀,src,aU,aP,aR,h⟩
  exact x.fullWith v (x.fullEnvelope v)
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
