import LinearQuerySynthesis.Consistency.Candidates.W5ao.FullPlumb
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateFront
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateFit
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
variable (x : Data)
abbrev fu := usF x.L
abbrev nF := x.L.d*x.L.d+x.L.d*x.L.d
abbrev Nf (v : ℕ) := x.N+v
abbrev Bf (v : ℕ) := (x.Nf v+64).size+c
abbrev Wo := coeff compLetsOut_twin*(x.cell+x.es.length+x.fu.length+1)*(x.L.W+1)^3
abbrev Wu := 2+x.nF*5
abbrev Wr (v : ℕ) := coeff resizeTab_twin*(x.nF+1)*(v+1)
abbrev Ff (v : ℕ) := x.F+x.L.d*x.L.d*(v+1)
abbrev fp := fullP (progOf decode_twin) (progOf resizeTab_twin) (progOf compLetsOut_twin)

structure FullEnvelope (x : Data) (v : ℕ) : Prop where
  core : x.rc+(x.L.w+x.L.b+(x.rc+x.rc)+4)+(x.L.E+x.rc)+x.L.d*x.L.d*4+(x.rc+1)*x.cell+x.nF+1≤x.Nf v
  words : (x.L.base+x.Wo).size+coeff compLetsOut_twin≤x.Bf v
  resize : (x.nF+x.L.W+v+1).size+coeff resizeTab_twin≤x.Bf v
  work : 8*(x.dW+x.pW+x.eW+x.sW+x.Wu+x.Wo)+x.Wr v+180≤cFinal*x.Ff v
  bits : x.Bf v≤(x.D+v+cFinal*x.Ff v).size+cFinal

theorem fullWith (v : ℕ) (hf : FullEnvelope x v) :
    PT fp (candArgs x.L x.m x.g x.w₀ x.aU x.aP x.aR++[(v:ℤ)]) x.heap
      (encAP (fun i j k=>WiredScreen.resize (x.L.full i j k) v)) (cFinal*x.Ff v)
      ((x.D+v+cFinal*x.Ff v).size+cFinal) := by
  have hb := x.envelope
  have rr := rows_len x.L x.ok
  have hw : 1≤x.L.W := by rw [width];omega
  have hu : x.fu.length=x.nF := by simp [fu,usF,nF]
  have hn : x.nF=x.L.d*(x.L.d*2) := by unfold nF;ring
  have hbits : x.B≤x.Bf v := Nat.add_le_add_right (Nat.size_le_size (Nat.add_le_add_right (Nat.le_add_right _ _) _)) _
  have hnle : x.N≤x.Nf v := Nat.le_add_right _ _
  let wf := fun j=>wordC x.L (x.fu.getD j 0)
  have wl : ∀ j<x.nF,(wf j).length=x.L.W := fun j hj=>wordlen x.L x.ok (usF_lt x.L _ (getInRange x.fu (hu.symm ▸ hj)))
  rw [full_enc,←hn]
  apply pt_mono _ hf.work hf.bits
  refine fullP_pt (vG:=encGs x.G) (vP:=encL (pows x.m)) (vE:=x.es) (vS0:=x.srcs)
    (vU:=encL x.fu) (vF:=encL (x.fu.flatMap (wordC x.L))) (nG:=x.rc) (cells:=x.cell)
    (Wd:=x.dW) (Wp:=x.pW) (We:=x.eW) (Ws:=x.sW) (Wu:=x.Wu) (Wf:=x.Wo) (Wr:=x.Wr v)
    x.heapM (width x.L) (by unfold cell cells WiredRows.cells;ring)
    ((encGs_length _).trans (congrArg (·*3) rr.symm)) hf.core ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact atInput (spec decode_twin x.m x.g x.K x.L.code x.aU) rfl (fun _ h=>⟨rfl,h.1⟩) le_rfl (hb.dec.trans hbits)
  · intro q hq
    exact pt_mono (powP_pt hq (hb.pow.trans hnle)) le_rfl (Nat.le_add_right _ _)
  · intro aG aPw q hq hh
    exact pt_mono (elp x.L x.ok hq hh) le_rfl
      ((Nat.size_le_size (Nat.add_le_add_right (hb.exp.trans hnle) 64)).trans (Nat.le_add_right _ _))
  · intro q _ hh
    exact atInput (spec resizeTab_twin x.cell x.w₀ x.L.W x.src x.aP x.ok.width) rfl
      (fun mm h=>⟨rfl,(hh mm h).2.1⟩) le_rfl (hb.src.trans hbits)
  · intro q hq
    have hC := hf.core
    have he : x.cell=x.L.d*x.L.d*4 := by unfold cell cells WiredRows.cells;ring
    apply pt_mono (pt_eq (rangeP_pt hq (show (x.rc+1)*x.cell+x.nF≤x.Nf v by omega)) ?_) le_rfl (Nat.le_add_right _ _)
    rw [he]
    rfl
  · intro aE aS aU q _ hh
    apply atInput (spec compLetsOut_twin x.L.W x.cell x.L.base x.L.z₀ x.L.z₁ x.L.pins (zesC x.L) x.fu aE aS aU)
      rfl _ le_rfl hf.words
    intro mm h
    have ht := (hh mm h).2.1
    rw [←source_eq x.L x.ok] at ht
    exact ⟨by simp only [encL,List.length_map],(hh mm h).1,ht,(hh mm h).2.2,letsOK_zero_complete _ _ _,hw,pinlens x.L x.ok,usF_lt x.L⟩
  · intro aF q _ hh
    apply atInput (spec resizeTab_twin x.nF x.L.W v wf aF wl) rfl _ le_rfl hf.resize
    intro mm h
    refine ⟨rfl,?_⟩
    have hp := hh mm h
    rw [listWords,hu] at hp
    exact hp
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate.Data
