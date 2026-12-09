import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortLive
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortTailFormat
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5k.G1aPins
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortTailOutput
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PortTailBound

set_option maxRecDepth 16384
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen
theorem ports_normalized_of_parts
    {TA TQ TR TI TG TM TC TL TRm TRp : LProg} {Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl : ℕ}
    (hA : AffT TA Ca) (hQ : QuotT TQ Cq) (hR : RefsT TR Cr) (hI : InT TI Ci)
    (hG : PhT TG Cg) (hM : MuxT TM Cm) (hCc : CircT TC Cc) (hL1 : LiveT TL Cl)
    (hRm : RemT TRm Crm) (hRp : RpT TRp Crp)
    (hl : ∀ (base w e d : ℕ) (P : ArrayPins d),
      WiredScreenGuard.live base w e P ≤ base + cl * ((d * d + 1) * (w + e + 6) ^ 3)) : ∃ (T : LProg) (C : ℕ), ∀ (C₀ n p i : ℕ) (H : ChildFrame C₀ n p i (final C₀ n p))
    (aK aU : ℕ), FrontOK H →
    IsTwin T 38 (fun xs mm => xs = frontArgs H aK aU ∧ FrontHeap H aK aU mm)
      (fun _ _ => [((H.base + H.front.length : ℕ) : ℤ), ((H.active : ℕ) : ℤ), ((H.flag : ℕ) : ℤ)] ++
        (encL H.winner ++ encL H.fullChild))
      (fun _ => C * frontWork H)
      (fun _ => (frontNum H + C * frontWork H).size + frontLit H + C) := by
  refine ⟨preP TA TQ TR TI TG TM (midP TC TL TRm TRp outP),
    8192 * (Ca + Cq + Cr + Ci + Cg + Cm + Cc + Cl + Crm + Crp + cl + 1),
    fun C₀ n p i H aK aU hOK => ?_⟩
  have hCpre : cPre Ca Cq Cr Ci Cg Cm ≤
      8192 * (Ca + Cq + Cr + Ci + Cg + Cm + Cc + Cl + Crm + Crp + cl + 1) := by unfold cPre; omega
  have hCmid : cP Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl ≤
      8192 * (Ca + Cq + Cr + Ci + Cg + Cm + Cc + Cl + Crm + Crp + cl + 1) := by unfold cP; omega
  have hMle : H.M ≤ frontNum H +
      8192 * (Ca + Cq + Cr + Ci + Cg + Cm + Cc + Cl + Crm + Crp + cl + 1) * frontWork H :=
    (M_le H hOK hQ hG hCc hl).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have key := pre_twin H aK aU hOK hA hQ hR hI hG hM _ hCpre (fun aR aG aX aS aM =>
    mid_twin H aK aU hOK hQ hG hCc hL1 hRm hRp hl _ hCmid aR aG aX aS aM (fun af aa aRf =>
      out_twin H aK aU _ (by omega) hMle aR aG aX aS aM af aa aRf))
  refine wmono key ?_ le_rfl
  have e : (wPre Ca Cq Cr Ci Cg Cm + (wMid Cc Cl Crm Crp + 128)) * frontWork H ≤
      8192 * (Ca + Cq + Cr + Ci + Cg + Cm + Cc + Cl + Crm + Crp + cl + 1) * frontWork H :=
    Nat.mul_le_mul_right _ (by unfold wPre wMid; omega)
  simp only [Nat.add_mul] at e
  exact e

theorem ports_of_parts
    {TA TQ TR TI TG TM TC TL TRm TRp : LProg} {Ca Cq Cr Ci Cg Cm Cc Cl Crm Crp cl : ℕ}
    (hA : AffT TA Ca) (hQ : QuotT TQ Cq) (hR : RefsT TR Cr) (hI : InT TI Ci)
    (hG : PhT TG Cg) (hM : MuxT TM Cm) (hCc : CircT TC Cc) (hL1 : LiveT TL Cl)
    (hRm : RemT TRm Crm) (hRp : RpT TRp Crp)
    (hl : ∀ (base w e d : ℕ) (P : ArrayPins d),
      WiredScreenGuard.live base w e P ≤ base + cl * ((d * d + 1) * (w + e + 6) ^ 3)) : ports_twin_stmt := by
  obtain ⟨T,C,h⟩ := ports_normalized_of_parts hA hQ hR hI hG hM hCc hL1 hRm hRp hl
  exact ⟨T,C,fun c n p i H ak au hok => omono (h c n p i H ak au hok) (port_list_encoded H)⟩



end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
