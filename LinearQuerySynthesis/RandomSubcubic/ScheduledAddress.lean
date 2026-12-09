import LinearQuerySynthesis.RandomSubcubic.AddressedStep
import LinearQuerySynthesis.RandomSubcubic.ComplexScheduledLevel

/-! The actual addressed numerical step with the manuscript's public schedule.
All intermediate width and loop caps are discharged. An admissible incoming
array and its numbered request are the only dynamic inputs. -/
namespace LinearQuerySynthesis.RandomSubcubic.ScheduledAddress
noncomputable section
open SLC Exec OracleRecords ComplexWireChain ComplexFeedbackInput ComplexScheduledLevel
open WiredPhaseAddressIndex
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

theorem validIndex (C : Config) [NeZero C.Q] (i v : ℕ) (h : v<card C (i+1)) :
    v/card C i<count C i := (Nat.div_lt_iff_lt_mul (AssembledBit.card_pos C i)).mpr h

def wide (C₀ n p : ℕ) := ComplexStageSchedule.U n p+
  32*ComplexStageSchedule.U n p*(ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n)+4

theorem step {C₀ n p i : ℕ} (F : Args (D C₀ n p) i) (hi : i<PublicDepth.levels n)
    (X : ArrayAt (D C₀ n p) (i+1)) (ds : List (Code (D C₀ n p))) (w base U : ℕ)
    (x : WiredProduct.Mem) (he : F.e≤ComplexStageSchedule.U n p) (ct : Certified F.K)
    (hz : F.z<base) (ho : F.o<base) (z0 : x F.z=0) (o1 : x F.o=1)
    (atX : ArrayAtPins w base F.e 2 X F.pins x)
    (v : ℕ) (reg : List ℕ) (hu : 0<U) (hv : Holds x reg U (v:ℤ))
    (bd : Below base reg) (range : InRange U (v:ℤ))
    (inRange : v<card (D C₀ n p) (i+1)) :
    letI : NeZero (D C₀ n p).Q := inferInstanceAs (NeZero (RecursiveSchedule.config n p).Q)
    let valid := validIndex _ _ v inRange
    let S := F.layout
    let A := F.stage
    let Q := AddressedStep.src S base U reg
    let n₁ := base+Q.qG.length
    let V := wide C₀ n p
    let buf := Q.qr
    let e := (A.lay n₁ buf ds).b
    let res := WiredScreenStep.reference S X ds (point (D C₀ n p) i v valid)
    let gs := Q.qG++WiredScreenStep.gates A n₁ buf ds V
    let out := run x base gs
    let flag := WiredScreenStep.live A n₁ buf ds V
    WF base gs ∧ gs.length ≤ SignedDivision.width Q.d+(2+42*(SignedDivision.width Q.d)^2)+1+
      WiredScreenStep.budget A n₁ buf ds V (ComplexStageSchedule.G C₀ n) ∧
      flag<base+gs.length ∧ (out flag=1 ↔ res.isSome) ∧
      ArrayAtPins (e+4) (base+gs.length) e 2 (res.getD (QArr.ofMat 0)) (WiredScreenStep.output A n₁ buf ds V) out := by
  let Q := AddressedStep.src F.layout base U reg
  let D' := D C₀ n p
  let g := ScheduledBank.steps (RecursiveSchedule.scheduled C₀ n p) C₀
  have cnt (u : Code D') (_m : u ∈ ds) : (F.layout.bank.rows F.layout.i u).length≤ComplexStageSchedule.G C₀ n := by
    let gs := GateFields.decode (GateBank.wires D' i) (g i) u
    have len := @List.length_map _ _ gs (GateRows.row (GateBank.loc D' i))
    exact len.le.trans ((GateFields.decode_length _ _ _).trans (ScheduledBank.stage_bounds (RecursiveSchedule.config n p) C₀ n i hi).2.1)
  have R := F.resources hi
  have widths := R.2.2.2.2 (base+Q.qG.length) Q.qr ds
  have side := ((ComplexStageSchedule.shape C₀ n p i).guards F.formula F.hk F.hr F.coeff F.S).2.2.1
  let _ : NeZero D'.Q := inferInstanceAs (NeZero (RecursiveSchedule.config n p).Q)
  exact AddressedStep.level F.stage X base U reg x ds (F.input hi he ct hz ho z0 o1 atX ds) v (validIndex _ _ v inRange) hu hv bd range
    ct side (wide C₀ n p) (ComplexStageSchedule.G C₀ n) cnt widths.1 widths.2

end
end LinearQuerySynthesis.RandomSubcubic.ScheduledAddress
