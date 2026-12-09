import LinearQuerySynthesis.Consistency.SubcubicCounts.Defs

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.FrontFrame` (`zeroState`, `zeroState_adm`, `quad`, `lin`, `bill_eq`, `front_le`). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace FrontCount
open WiredScreenNumber

/-- The zero state at level `i+1`. -/
def zeroState (C₀ n p i : ℕ) : WiredChainOracle.State (final C₀ n p) (i+1) :=
  (QArr.ofMat (0 : Matrix (Fin (dim (final C₀ n p) (i+1))) (Fin (dim (final C₀ n p) (i+1))) QC),
    (⟨0,Nat.succ_pos _⟩,⟨0,by decide⟩), 0)

theorem zeroState_adm (C₀ n p i : ℕ) :
    admissible (final C₀ n p) (exponent C₀ n p) (i+1) (zeroState C₀ n p i) := by
  refine ⟨?_, AssembledBit.card_pos _ _⟩
  change StageWidths.Fits _ 2 (QArr.ofMat _).get
  rw [QArr.get_ofMat]
  exact fun _ _ => ⟨DenC.zero _, by simp [QC.toC_zero]⟩

section frame
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

/-- Every term of the front bound without a linked product. -/
def quad : ℕ :=
  SignedDivision.width H.Q.d+(2+42*(SignedDivision.width H.Q.d)^2)+1+
  ((Stage.template H.F.layout (H.base+H.Q.qG.length)).cap+2+
   H.ds.length*(WiredScreenCost.rowsAndFlags H.F.layout (ComplexStageSchedule.G C₀ n)+
     3*WiredScreenCost.muxWidth H.F.layout)+
   (H.F.layout.d*H.F.layout.d+H.F.layout.s*H.F.layout.s)*(6*H.F.K.W)+
   WiredScreenGuard.budget (dim (final C₀ n p) i) H.V (ComplexStageSchedule.nextBits C₀ n p i))+
  (H.W+3+132*H.W^2)+H.capCharge

/-- The number of linked products of the front. -/
def lin : ℕ := H.ds.length*(H.F.layout.U+1)+(ComplexStageSchedule.shape C₀ n p i).m+2

theorem bill_eq : H.bill = SignedDivision.width H.Q.d+(2+42*(SignedDivision.width H.Q.d)^2)+1+
     ((Stage.template H.F.layout (H.base+H.Q.qG.length)).cap+
      (2+H.ds.length*((H.F.layout.U+1)*H.F.K.cost+
          WiredScreenCost.rowsAndFlags H.F.layout (ComplexStageSchedule.G C₀ n)+
          3*WiredScreenCost.muxWidth H.F.layout)
        +(H.F.layout.d*H.F.layout.d+H.F.layout.s*H.F.layout.s)*(6*H.F.K.W)
        +((ComplexStageSchedule.shape C₀ n p i).m+2)*H.F.K.cost)
      +WiredScreenGuard.budget (dim (final C₀ n p) i) H.V (ComplexStageSchedule.nextBits C₀ n p i)) := rfl

/-- The front of a level: every gate is counted, only `lin H` linked products. -/
theorem front_le (hi : i<(final C₀ n p).J) (ct : Certified H.F.K) :
    H.front.length ≤ quad H + lin H * H.F.K.cost := by
  obtain ⟨-,len,-⟩ := H.parent hi ct (zeroState C₀ n p i) (zeroState_adm C₀ n p i)
  refine len.trans (le_of_eq ?_)
  rw [bill_eq]
  unfold quad lin
  ring

end frame
end FrontCount
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
