import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseEndpoints

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase
set_option maxHeartbeats 1300000 in
theorem wb_budget (A : Layout) : wWB A.W A.L A.s A.K ≤ 1000 * phWork A := by
  have hK : A.K ≤ A.W := by unfold Layout.W; omega
  have hRow (j : ℕ) (hj : j < A.s) :
      wRow A.W A.L A.s A.K j + 2 ≤ 200 * (A.L+1) * (A.s+1) * (A.W+1) := by
    unfold wRow wCFT wCF0 wCFP
    rw [cfTab_length]
    have m1 := Nat.mul_le_mul_left (40 * (A.L+1)) (show (j+1)+A.W+1 ≤ A.s+A.W+1 by omega)
    have m2 := Nat.mul_le_mul_left (30 * (A.L+1)) (show A.K+A.W+1 ≤ A.W+A.W+1 by omega)
    ring_nf at m1 m2 ⊢
    omega
  have hSum := Finset.sum_le_sum (s := Finset.range A.s) (f := fun j => wRow A.W A.L A.s A.K j + 2)
    (g := fun _ => 200*(A.L+1)*(A.s+1)*(A.W+1)) (fun j hj => hRow j (Finset.mem_range.1 hj))
  unfold wWB phWork
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at hSum ⊢
  ring_nf at hSum ⊢
  omega

theorem zero_primitive_budget (A : Layout) : (zeroPrim A).length ≤ 1202 * phWork A := by
  let es := (expressions A).map RowsTwin.zeroCst
  have hw : 1 ≤ A.W := by unfold Layout.W; omega
  have h := (prim0_spec (A.L+1) A.s A.K A.e (WiredPhaseGrid.cf A.K A.L A.s A.P) (rootRe A.e A.K) (rootIm A.e A.K) hw).2
  change (zeroPrim A).length ≤ 2 + 6 * A.W^2 * letsSize es at h
  have e := letsSize_le_enc es
  rw [show TwinLX.encLEs (es.map LX.LE.e) = encPh (A.L+1) A.s A.K A.e from encLEs_zero _ _ _ _ _ _ _] at e
  have h2 := encPh_length_le (A.L+1) A.s A.K A.e
  have h3 := Nat.mul_le_mul_left (6*A.W^2) (show letsSize es ≤ 200*(A.s+1)*((A.L+1)+A.K+1) by omega)
  unfold phWork
  ring_nf at h h3 ⊢
  omega

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT