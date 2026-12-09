import LinearQuerySynthesis.Consistency.ElemJ1V7Main
import LinearQuerySynthesis.Consistency.ClosedMixing

/-! # Theorem J.1 in elementary gates with the walk constant bound once (`j1_elementary_closed`) -/


open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/-- **Theorem J.1 in elementary gates, the walk constant bound once** (`j1_elementary` at the walk
constant of `ClosedMixing.MixingHolds`, the mixing premise discharged). -/
theorem j1_elementary_closed (hRz : Elem.RzSynth) (hM : ClosedMixing.MixingHolds) :
    ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X X3 : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Fintype X3)
      (_ : DecidableEq X3)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ι : X ↪ X3) (ops : List (Elem.EOp Unit 1 X))
      (ops3 : List (Elem.EOp Unit 1 X3))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St X3),
      DataPort dW e ∧ DataPort (dW.trans ι) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks ops3 = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ ops3, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans ι)) ∧
      Fintype.card X3 ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops3 ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        2^r * badCount C₀ n (p+1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ι ops ops3 e e3 U ((1/2 : ℝ)^p)) ≤
          2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨C₀, ⟨mix⟩⟩ := hM
  obtain ⟨c, k, h⟩ := j1_elementary hRz C₀
  refine ⟨C₀, c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, X3, i1, i2, i3, i4, aW, dW, ι, ops, ops3, e, e3, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10⟩ := h n p
  exact ⟨Kh, bF, X, X3, i1, i2, i3, i4, aW, dW, ι, ops, ops3, e, e3, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, fun s hs hk r Xd U hU hin => h10 s hs hk r mix Xd U hU hin⟩

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
