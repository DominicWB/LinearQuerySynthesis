import LinearQuerySynthesis.Consistency.TerminalPrep.TwinNum.PrmTwin
import LinearQuerySynthesis.Consistency.Candidates.W5ao.CandidateEnvelope
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
open IBC IBC.LP IBC.LP.TW5 SLC TwinRC Elem OracleRecords WordNumerics HornerTwin GateTwin
noncomputable section
namespace Data

variable (x : Data) (hb : Envelope x)
abbrev vZ := encGtL (circuit x.L)
abbrev vC := encAP x.L.corner
abbrev pf (ct : LProg) := pfx (progOf decode_twin) (progOf resizeTab_twin) (progOf compLets_twin)
  (progOf compLetsOut_twin) ct

theorem getInRange (l : List ℕ) {j : ℕ} (hj : j<l.length) : l.getD j 0∈l := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.IBC.LP.TN.getD_mem', *]

include hb in
theorem pref {ct : LProg} {o : List ℤ} {cw : ℕ}
    (cont : ∀ (ls : List ℤ) (q : Mem→Prop) (aZ aC : ℕ),
      EnvK ls x.L.d x.m x.g x.K x.L.s (dim x.Cf x.L.level) x.L.b x.L.e x.L.E x.L.w x.L.V
        x.L.base x.L.z₀ x.L.z₁ x.w₀ x.aU x.aP x.aR x.L.W x.zlen aZ aC →
      HMono q → (∀ mm,q mm→HeapAt mm aZ x.vZ ∧ HeapAt mm aC x.vC) → PT ct ls q o cw x.B) :
    PT (pf ct) (candArgs x.L x.m x.g x.w₀ x.aU x.aP x.aR) x.heap o (x.wr+cw) x.B := by
  have rr := rows_len x.L x.ok
  have hu : x.U.length=x.nc := usC_length x.L
  have hw : 1≤x.L.W := by rw [width]; omega
  have hWv : ∀ j<x.nc, (wordC x.L (x.U.getD j 0)).length=x.L.W :=
    fun j hj=>wordlen x.L x.ok (usC_lt x.L _ (getInRange x.U (hu.symm ▸ hj)))
  refine pfx_pt (vG:=encGs x.G) (vP:=encL (pows x.m)) (vE:=x.es) (vS0:=x.srcs) (vZ:=x.vZ)
    (vU:=encL x.U) (vF:=corners x.L) (vC:=x.vC) (nG:=x.rc) (nZ:=x.zlen) (cells:=x.cell)
    (Wd:=x.dW) (Wp:=x.pW) (We:=x.eW) (Ws:=x.sW) (Wz:=x.zW) (Wu:=x.uW) (Wf:=x.fW) (Wcc:=x.shW)
    x.heapM (width x.L) (by unfold cell cells WiredRows.cells; ring)
    ((encGs_length _).trans (congrArg (·*3) rr.symm)) (encGtL_length _) hb.core ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact atInput (spec decode_twin x.m x.g x.K x.L.code x.aU) rfl
      (fun _ h=>⟨rfl,h.1⟩) le_rfl hb.dec
  · intro q hq
    exact pt_mono (powP_pt hq hb.pow) le_rfl (Nat.le_add_right _ _)
  · intro aG aPw q hq hh
    exact pt_mono (elp x.L x.ok hq hh) le_rfl
      ((Nat.size_le_size (Nat.add_le_add_right hb.exp 64)).trans (Nat.le_add_right _ _))
  · intro q _ hh
    exact atInput (spec resizeTab_twin x.cell x.w₀ x.L.W x.src x.aP x.ok.width) rfl
      (fun mm h=>⟨rfl,(hh mm h).2.1⟩) le_rfl hb.src
  · intro aE aS q _ hh
    apply atInput (spec compLets_twin x.L.W x.cell x.L.base x.L.z₀ x.L.z₁ x.L.pins (zesC x.L) aE aS) rfl _ le_rfl hb.circ
    intro mm h
    have ht := (hh mm h).2
    rw [←source_eq x.L x.ok] at ht
    exact ⟨rfl,(hh mm h).1,ht,letsOK_zero_complete _ _ _,hw,pinlens x.L x.ok⟩
  · intro q hq hh
    exact pt_mono (slotP_pt hq (rowsC_length x.L)
      (fun j hj=>by rw [rowsC_getD x.L j hj]; exact Fin.isLt _) (fun mm h=>(hh mm h).2.2) hb.slot)
      le_rfl (Nat.le_add_right _ _)
  · intro aE aS aU q _ hh
    apply atInput (spec compLetsOut_twin x.L.W x.cell x.L.base x.L.z₀ x.L.z₁ x.L.pins (zesC x.L) x.U aE aS aU)
      rfl _ le_rfl hb.words
    intro mm h
    have ht := (hh mm h).2.1
    rw [←source_eq x.L x.ok] at ht
    exact ⟨by simp only [encL,List.length_map],(hh mm h).1,ht,(hh mm h).2.2,letsOK_zero_complete _ _ _,hw,pinlens x.L x.ok,usC_lt x.L⟩
  · intro aF q hq hh
    have eqc : corners x.L=encWords x.nc (fun j=>wordC x.L (x.U.getD j 0)) := by
      rw [corners,listWords,hu]
    have hg := sarP_pt (c:=x.L.b-x.L.e) hq hWv (fun mm h=>eqc ▸ hh mm h) hb.shift
    rw [show x.L.s*x.L.s+x.L.s*x.L.s=x.nc by unfold nc cornerCount; ring]
    exact pt_mono (pt_eq hg (corner_enc x.L).symm) le_rfl (Nat.le_add_right _ _)
  · intro ls q aZ aC hl ha hW hZ hn hC he hq hh
    exact cont ls q aZ aC ⟨hl,ha,hW,hZ,hn,hC,he⟩ hq hh

end Data
end
end LinearQuerySynthesis.RandomSubcubic.RowsTwin.Candidate
