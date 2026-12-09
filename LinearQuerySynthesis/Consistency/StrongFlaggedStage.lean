import LinearQuerySynthesis.Consistency.FlaggedBoundF

/-! # Theorem J.1, flagged level bound: `mixed_stageF_strong` without `0 <= alpha` -/

/-! ## Section definitions (`mixed_stageF_strong`, `mixed_stageF_of_strong`) -/

namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
noncomputable section
open Matrix OracleRecords RecursiveCircuit
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8000

variable {C : Config} {Kh bF : ℕ} [NeZero C.Q]

/-- **One flagged level** (`mixed_stageF` without `0 ≤ α`, which follows from `hch`). -/
theorem mixed_stageF_strong {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    {i : ℕ} (n : NodeF C Kh bF i) (b : Bank C) (length : ℕ → ℕ)
    (X A : ArrayAt C (i+1)) (w : Code C) (hf : fits X = true) (hp : choose b i X = some (w,A))
    (U : RecordHistory.Mat C (i+1)) (hU : U ∈ unitaryGroup _ ℂ)
    {α η δ : ℝ} (S : StageBud C i η δ)
    (hg : StageGood C.prime C.Q (2^C.Bbits) η (GateBank.matrix C length i w * U) (out b i A))
    (hc : n.prog.IsUnitary) (ht : n.prog.TagsIn (fun t => t.1.val ≤ 2*i+1))
    (hi : i+1 ≤ C.J)
    (hch : ∀ z, ‖(portF n)ᴴ * n.prog.evalW (valuesF n b (child b i A z)) * portF n -
      feedback (stageMat (GateBank.matrix C length i w * U) (b.perm i)) (gridPhase C.prime z)‖ ≤ α) :
    ‖(portF (nextF F length n))ᴴ * (nextF F length n).prog.evalW (valuesF (nextF F length n) b X) *
      portF (nextF F length n) - U‖ ≤ α + 16*((1/2:ℝ)^(2*C.L)+η) :=
  mixed_stageF hF n b length X A w hf hp U hU S ((norm_nonneg _).trans (hch 0)) hg hc ht hi hch

theorem mixed_stageF_of_strong {F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2^C.Bbits)} (hF : CompleteWords F)
    {i : ℕ} (n : NodeF C Kh bF i) (b : Bank C) (length : ℕ → ℕ)
    (X A : ArrayAt C (i+1)) (w : Code C) (hf : fits X = true) (hp : choose b i X = some (w,A))
    (U : RecordHistory.Mat C (i+1)) (hU : U ∈ unitaryGroup _ ℂ)
    {α η δ : ℝ} (S : StageBud C i η δ) (_hα : 0 ≤ α)
    (hg : StageGood C.prime C.Q (2^C.Bbits) η (GateBank.matrix C length i w * U) (out b i A))
    (hc : n.prog.IsUnitary) (ht : n.prog.TagsIn (fun t => t.1.val ≤ 2*i+1))
    (hi : i+1 ≤ C.J)
    (hch : ∀ z, ‖(portF n)ᴴ * n.prog.evalW (valuesF n b (child b i A z)) * portF n -
      feedback (stageMat (GateBank.matrix C length i w * U) (b.perm i)) (gridPhase C.prime z)‖ ≤ α) :
    ‖(portF (nextF F length n))ᴴ * (nextF F length n).prog.evalW (valuesF (nextF F length n) b X) *
      portF (nextF F length n) - U‖ ≤ α + 16*((1/2:ℝ)^(2*C.L)+η) :=
  mixed_stageF_strong hF n b length X A w hf hp U hU S hg hc ht hi hch

example : @mixed_stageF_of_strong = @mixed_stageF := rfl

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
