import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ax.FBound

set_option autoImplicit false

/-!
`segD_twin`: from level 99 (`envC`, heap `QC`), `outD` writes `encGtL H.front` (`enc_front`): the six
heap pieces by `outH` and the final AND gate `[2, capBit, pass]`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace FrW

open IBC IBC.LP IBC.LP.FrE SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

variable (K : Subs) {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- The heap facts of `QC`, flat. -/
theorem QC_parts {aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB : ℕ} {m : Mem}
    (h : QC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB m) :
    HeapAt m aQ (encGtL (qG H)) ∧ HeapAt m aP (encGtL (phG H)) ∧ HeapAt m aC (encGtL (circG H)) ∧
      HeapAt m aF (encGtL (finG H)) ∧ HeapAt m aT (encGtL H.tailG) ∧ HeapAt m aCap (encGtL H.capG) := by
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hQ⟩, _⟩, hP⟩, _⟩, _⟩, hC⟩, _⟩, _⟩, hF⟩, hT⟩, hK⟩, _⟩ := h
  exact ⟨hQ, hP, hC, hF, hT, hK⟩

theorem segD_twin (aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB : ℕ) (hOK : FrontOK H) :
    IsTwin outD 99 (fun ys m => ys = envC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB ∧
        QC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB m)
      (fun _ _ => encGtL H.front) (fun _ => WD H K) (fun _ => Bfix H K.Cfin) := by
  have hP := hp_QC H aK aU aR aQ aG aP aMx aS aC aMu aA aF aT aCap aCB
  have l1 := lQ K H; have l2 := lP K H; have l3 := lC K H hOK; have l4 := lF K H
  have l5 := lT K H; have l6 := lK K H; have hW := one_le_work H
  have hB := bfix_ge K H
  rw [enc_front]
  refine wmono (seqE hP (outHE (ia := 44) (il := 42) (by omega) (by omega) (by simp only [envC, envB, envA]; fsimp)
      (by simp only [envC, envB, envA]; fsimp) (fun m h => (QC_parts H h).1) l1)
    (seqE hP (outHE (ia := 54) (il := 52) (by omega) (by omega) (by simp only [envC, envB, envA]; fsimp)
      (by simp only [envC, envB, envA]; fsimp) (fun m h => (QC_parts H h).2.1) l2)
    (seqE hP (outHE (ia := 72) (il := 70) (by omega) (by omega) (by simp only [envC, envB, envA]; fsimp)
      (by simp only [envC, envB, envA]; fsimp) (fun m h => (QC_parts H h).2.2.1) l3)
    (seqE hP (outHE (ia := 84) (il := 82) (by omega) (by omega) (by simp only [envC, envB, envA]; fsimp)
      (by simp only [envC, envB, envA]; fsimp) (fun m h => (QC_parts H h).2.2.2.1) l4)
    (seqE hP (outHE (ia := 89) (il := 87) (by omega) (by omega) (by simp only [envC, envB, envA]; fsimp)
      (by simp only [envC, envB, envA]; fsimp) (fun m h => (QC_parts H h).2.2.2.2.1) l5)
    (seqE hP (outHE (ia := 94) (il := 92) (by omega) (by omega) (by simp only [envC, envB, envA]; fsimp)
      (by simp only [envC, envB, envA]; fsimp) (fun m h => (QC_parts H h).2.2.2.2.2) l6)
    (outsE (as := [.lit 2, .var 98, .var 78]) (by simp [Atom.WS]) (by simp [Atom.lmax]; omega)
      (by simp only [envC, envB, envA]; fsimp)))))))) ?_ le_rfl
  unfold WD
  simp only [List.length_cons, List.length_nil]
  omega

end FrW

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
