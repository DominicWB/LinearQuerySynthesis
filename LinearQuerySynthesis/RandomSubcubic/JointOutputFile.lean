import LinearQuerySynthesis.RandomSubcubic.JointOutputRoot
import LinearQuerySynthesis.RandomSubcubic.RecordDispatchOracle

/-! All three quantum output tests use the bits decoded from the actual file whenever the local semantic interfaces hold. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
open SLC OracleRecords WiredChain WiredProduct AssembledBit ProductSerial
variable {C : Config} [NeZero C.Q] {k rank : ℕ}

theorem joint_file_iff {sch : Bilinear.Scheme k rank} {hk : 1<k} (b : Bank C)
    (es : ℕ→ℕ) (X : ArrayAt C C.J) (htarget : StageWidths.Fits (es C.J) 2 X.get)
    (B : ℕ→Body) (t : Circuit) (ht : CircuitOK (width C es 0) (K C) t)
    (hl : ∀ i<C.J, Body.Layout C es i (B i)) :
    let E := engine b (ExactQArr.fastKernel sch hk)
    (∀ x, RecordRoot.admissible C es 0 x → evaluate (width C es 0) t (RecordRoot.state C es 0 x)=
      List.ofFn (WiredChainOracle.leaf b E x)) →
    (∀ i<C.J, Body.Words b E es i (B i)) →
    ∀ (length : ℕ→ℕ) (cut q : ℕ) (ε : ℝ) (U : RecordHistory.Mat C C.J),
    let g := (gateList C es X B t).length
    let w := EvaluateBit.width (K C+A C) g
    let bits := (encoded C es X B t).val
    JointOutputRoot.uses C (fun a => (EvaluateBit.evaluate w g bits (PublishedBit.cells a)).val) length cut U q ε ↔
      JointOutputRoot.outputs sch hk length b cut X U q ε := by
  intro E leaf words length cut q ε U
  have vals := (published (sch:=sch) (hk:=hk) b es X htarget B t ht hl leaf words).2.2.2.2.2
  have eq := funext fun a => (vals a).1
  exact (congrArg (fun f : PublishedQuery.Raw C => JointOutputRoot.uses C f length cut U q ε) eq).to_iff

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
