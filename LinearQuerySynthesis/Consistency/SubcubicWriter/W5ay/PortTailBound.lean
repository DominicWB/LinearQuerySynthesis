import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ay.PPorts

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain IBC.LP.HorE Exec Gen
/-- Bound on `H.M` for the tail's `fcVals` arithmetic. -/
theorem M_le {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (hOK : FrontOK H)
    {Cq Cg Cc cl : ℕ} {TQ TG TC : LProg}
    (hQ : QuotT TQ Cq) (hG : PhT TG Cg) (hCc : CircT TC Cc)
    (hl : ∀ (base w e d : ℕ) (P : ArrayPins d),
      WiredScreenGuard.live base w e P ≤ base + cl * ((d * d + 1) * (w + e + 6) ^ 3)) :
    H.M ≤ frontNum H + (Cq + Cg + Cc + 512 * cl + 11) * frontWork H := by
  obtain ⟨-, -, -, -, -, -, base1, -, -, -, -, -, -, -, -, -⟩ := pubs H
  obtain ⟨-, mq, -, -, -, -, -, -, ml1, -, -, -, mres, -, -, -, -⟩ := meas H
  change (dim H.C i * dim H.C i + 1) * (H.V + bw H + 6) ^ 3 ≤ 512 * frontWork H at ml1
  change dim H.C i * dim H.C i * 2 * (bw H + 4) ≤ 10 * frontWork H at mres
  have f1 := fW1 H
  have lq : 3 * (qG H).length ≤ 2 * (Cq * frontWork H) := by
    have h := olen_heap (hQ H.base H.Q.d (WiredPhaseAddressIndex.divisor H.C i) H.regW 0) rfl
    rw [HorW.encGtL_length] at h
    have := mulc (c := Cq) mq
    rw [qG_eq]
    omega
  have lp : 3 * (phG H).length ≤ Cg * frontWork H := by
    have h := olen_heap (hG (HorW.phA H (after H)) (grid H) 0) rfl
    rw [HorW.encGtL_length] at h
    have := Nat.mul_le_mul_left Cg (HorW.phWork_le H (after H))
    show 3 * ((HorW.phA H (after H)).numbered (grid H)).gates.length ≤ _
    omega
  have lc : 3 * (circG H).length ≤ Cc * frontWork H := by
    obtain ⟨m₀, bK, bU, bS, bG, hm₀⟩ := horHeap_ex H (grid H)
    have h := HorW.out_len_le (hCc C₀ n p i H bK bU bS (after H) bG (grid H) hOK) (m := m₀)
      (xs := horArgs H bK bU bS (after H) bG (grid H))
      (by simp only [horArgs, List.length_append, frontArgs_length, List.length_cons, List.length_nil])
      ⟨rfl, hm₀⟩
    rw [HorW.encGtL_length] at h
    exact h
  have hafter : after H ≤ frontNum H + Cq * frontWork H := by show H.base + (qG H).length ≤ _; omega
  have hnxt : nxt H ≤ frontNum H + Cq * frontWork H + Cg * frontWork H := by rw [nxt_eq]; omega
  have htop : top H ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H := by
    rw [top_eq]; omega
  have hflag : H.flag ≤ frontNum H + Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
      512 * (cl * frontWork H) := by
    rw [flag_eq]
    change WiredScreenGuard.live (top H) H.V (bw H) (cpins H) ≤ _
    have h1 := hl (top H) H.V (bw H) (dim H.C i) (cpins H)
    have h2 := mulc (c := cl) ml1
    exact le_trans h1 (by omega)
  have hres : dim H.C i * (dim H.C i * 2) * (bw H + 4) = dim H.C i * dim H.C i * 2 * (bw H + 4) := by ring
  have hsum : (Cq + Cg + Cc + 512 * cl + 11) * frontWork H =
      Cq * frontWork H + Cg * frontWork H + Cc * frontWork H +
      512 * (cl * frontWork H) + 11 * frontWork H := by ring
  rw [M_flag, hres, hsum]
  omega


end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PortW
