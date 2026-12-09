import LinearQuerySynthesis.RandomSubcubic.PhysicalDesign

/-! The public one-word hypothesis in the terminal theorem can be supplied
in the determinant-normalised SU(4) slot convention of the cited design
theorem. No change of the subgroup phase is made to the physical circuit. -/
namespace LinearQuerySynthesis.RandomSubcubic.BHHLift
noncomputable section
open Matrix MeasureTheory PhysicalDesign

local instance (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-- Multiply the matrices of the actual one-letter Clifford+T operations;
empty instruction slots have the identity matrix. -/
theorem product_raw (a : ℕ) (w : List ℕ) :
    WalkPhase.product (fun j => raw a [j]) w = raw a w := by
  induction w with
  | nil => simp [WalkPhase.product, raw, UndoBasis.eval, Matrix.submatrix_one_equiv]
  | cons j w ih =>
    rw [WalkPhase.product, ih]
    cases h : GateFields.localGate a j with
    | none => simp [raw, h, UndoBasis.eval, Matrix.submatrix_one_equiv]
    | some x =>
      simp only [raw, List.filterMap_cons, h, List.filterMap_nil, UndoBasis.eval,
        Matrix.one_mul]
      rw [Matrix.submatrix_mul_equiv]

/-- Turn a bound on the actual determinant-one generator slot twirl into
the sole external design input of the completed terminal comparison. The
right-invariant Haar witness and the tolerance are identical on both sides. -/
def walkInput (a s g : ℕ) (ha : 2≤a) (μ : Measure (HaarMatrix.GroupM (2^a)))
    [hp : IsProbabilityMeasure μ] [hv : μ.IsMulRightInvariant]
    (design : let ws := Walk.wordSeeds (List.range (11*(a-1))) g
      let t := HaarCutoff.order s
      Channels.DiamondNormLE
        (TwirlChannel.walkTwirl (fun i : Fin ws.length =>
          WalkPhase.product (fun j => SlotTwirl.phaseSlot (Fin.ofNat 11 j) •
            raw a [SampledCodes.slot j]) (ws.get i)) t -
         TwirlChannel.lawTwirl μ (fun u : HaarMatrix.GroupM (2^a) => u.val) t (HaarMatrix.integral μ t))
        (HaarCutoff.twirlTolerance s t)) : WalkInput a s g where
  μ := μ
  prob := hp
  inv := hv
  design := by
    dsimp only at design ⊢
    have h := SlotTwirl.actual_bhh_walk (fun j => raw a [j]) ha g (HaarCutoff.order s)
    dsimp only at h
    simp only [product_raw] at h
    rwa [h] at design

end
end LinearQuerySynthesis.RandomSubcubic.BHHLift
