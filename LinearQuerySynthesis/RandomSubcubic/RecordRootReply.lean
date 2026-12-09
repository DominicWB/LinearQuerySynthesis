import LinearQuerySynthesis.RandomSubcubic.RecordRootChild
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
/-! Both child fields of the local dispatcher, for the very bank and
certified exact fast multiplier that are used by the scheduled file. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot.ChildFrame
noncomputable section
open SLC Exec WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput RecursiveSchedule
open WiredPhaseAddressIndex
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 8192
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

private theorem chosen {C : Config} (S : WiredScreenCandidate.Public C) (ds : List (Code C))
    (X A : ArrayAt C (S.i+1)) (u : Code C) (z : Grid (2^C.K) C.L)
    (choice : chooseList S.bank S.i X ds=some (u,A)) :
    WiredScreenStep.reference S X ds z=(if fits (child S.bank S.i A z) then some (child S.bank S.i A z) else none) := by
  unfold WiredScreenStep.reference
  rw [choice]
  rfl

theorem child_words (hi : i<H.C.J) (ct : Certified H.F.K)
    (bankRows : H.ds=H.F.bank.codes i) (idn : Bilinear.BaseIdentity H.recipe.formula)
    (x : WiredChainOracle.State H.C (i+1)) (ok : admissible H.C (exponent C₀ n p) (i+1) x) :
    let _ : NeZero H.C.Q := inferInstanceAs (NeZero (config n p).Q)
    let out := run (state H.C (exponent C₀ n p) (i+1) x) H.base H.allG
    let E := engine H.F.bank (ExactQArr.fastKernel H.recipe.formula H.recipe.hk)
    let z := point H.C i x.2.2 (ScheduledAddress.validIndex H.C i x.2.2 ok.2)
    ∀ u A, RecordDispatchLocal.picked E i x=some (u,A) →
      let y := E.next i A z
      (out H.flag=1 ↔ fits y=true) ∧
      (fits y=true → input out H.fullChild=state H.C (exponent C₀ n p) i (y,x.2.1,x.2.2%card H.C i) ∧
        admissible H.C (exponent C₀ n p) i (y,x.2.1,x.2.2%card H.C i)) := by
  let _ : NeZero H.C.Q := inferInstanceAs (NeZero (config n p).Q)
  rw [ExactQArr.kernel_eq H.recipe.formula idn H.recipe.hk,engine_ref]
  let z := point H.C i x.2.2 (ScheduledAddress.validIndex H.C i x.2.2 ok.2)
  let v := run (state H.C (exponent C₀ n p) (i+1) x) H.base H.allG
  let res := WiredScreenStep.reference H.F.layout x.1 H.ds z
  obtain ⟨_,_,_,bit,_,_,val,ad⟩ := H.circuit hi ct x ok
  change (v H.flag=1 ↔ res.isSome) at bit
  change input v H.fullChild=state _ _ _ (res.getD (QArr.ofMat 0),x.2.1,x.2.2%card H.C i) at val
  change admissible H.C (exponent C₀ n p) i (res.getD (QArr.ofMat 0),x.2.1,x.2.2%card H.C i) at ad
  dsimp only
  intro u A picked
  have choice : chooseList H.F.layout.bank i x.1 H.ds=some (u,A) := by
    rw [bankRows]
    unfold RecordDispatchLocal.picked at picked
    split at picked
    · exact picked
    · cases picked
  let y := child H.F.bank i A z
  have refval : res=if fits y then some y else none := by
    exact chosen H.F.layout H.ds x.1 A u z choice
  change (v H.flag=1 ↔ fits y=true) ∧
    (fits y=true → input v H.fullChild=state _ _ _ (y,x.2.1,x.2.2%card H.C i) ∧ _)
  constructor
  · rw [bit,refval];cases fits y <;> rfl
  · intro fit
    have ry : res.getD (QArr.ofMat 0)=y := by rw [refval,fit];rfl
    rw [ry] at val ad
    exact ⟨val,ad⟩

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot.ChildFrame
