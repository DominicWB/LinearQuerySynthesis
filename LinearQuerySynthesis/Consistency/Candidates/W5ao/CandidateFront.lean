import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidatePrefix
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data) (hb : Envelope x)

abbrev frontK' := frontK (progOf rhoBits_twin) (progOf patch_twin) (progOf gauss_twin)
abbrev portK' := portK (progOf gport_twin)

theorem corner_width : ∀ i j k,(x.L.corner i j k).length=x.L.W := by
  intro i j k
  unfold WiredRowsCandidate.Layout.corner
  rw [sarW_length,full_eq]
  apply wordlen x.L x.ok
  have idx := (WiredRowsFinish.index x.L.d x.L.d (WiredRowsPort.row x.L.bank x.L.level i,
    WiredRowsPort.col x.Cf x.L.level j,k)).isLt
  have hz : (zesC x.L).length = x.rc*x.cell+x.L.d*(x.L.d*2) := by
    simp [zesC, WiredRowsFinish.complete,WiredRowsFinish.finBlock]
  change x.rc*x.cell+x.cell+_ < x.cell+(zesC x.L).length
  rw [hz]
  omega

include hb in
theorem frontWith :
    PT (pf frontK') (candArgs x.L x.m x.g x.w₀ x.aU x.aP x.aR) x.heap (encGtL x.L.front)
      (cFinal*x.F) ((x.D+cFinal*x.F).size+cFinal) := by
  have out := front_eq x.L
  rw [out,encGtL_append]
  apply pt_mono _ hb.frontW hb.bits
  apply x.pref hb
  intro ls q aZ aC hE hq hh
  apply frontK_pt (vR:=encL (rhoBits x.L.b x.L.W)) (Wr:=x.rW) (Wpa:=x.paW) (Wga:=x.gaW) hE hq hh
  · intro R
    exact atInput (spec rhoBits_twin x.L.b x.L.W) rfl (fun _ _=>rfl) le_rfl hb.rho
  · intro aR R hr
    exact atInput (spec patch_twin x.L.W x.L.b (circuit x.L) aZ aR) rfl
      (fun mm h=>⟨rfl,hr mm h⟩) le_rfl hb.patch
  · intro R hr
    exact atInput (spec gauss_twin x.L.s x.L.W x.L.V (x.L.base+x.zlen) x.L.z₀ x.L.z₁
      x.L.corner aC x.corner_width) rfl (fun mm h=>⟨rfl, hr mm h⟩) le_rfl hb.gauss

include hb in
theorem portWith :
    PT (pf portK') (candArgs x.L x.m x.g x.w₀ x.aU x.aP x.aR) x.heap (encPort x.L.V x.L.P)
      (cFinal*x.F) ((x.D+cFinal*x.F).size+cFinal) := by
  rw [port_eq]
  apply pt_mono _ hb.portW hb.bits
  apply x.pref hb
  intro ls q aZ aC hE _ hh
  apply portK_pt (vZ:=x.vZ) (vC:=x.vC) hE hh
  intro R hr
  exact atInput (spec gport_twin x.L.s x.L.W x.L.V (x.L.base+x.zlen) x.L.z₀ x.L.z₁ x.L.corner
    aC x.corner_width) rfl (fun mm h=>⟨rfl,hr mm h⟩) le_rfl hb.gateport

end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
