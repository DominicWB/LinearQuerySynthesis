import LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
import LinearQuerySynthesis.RandomSubcubic.PublishedQuery

/-! From canonical local numerical/record writers to the actual byte file,
and from that file back to the quantum theorem on the very same tape.
The only circuit obligations are the local bodies and the leaf. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
open SLC OracleRecords WiredChain WiredProduct AssembledBit ProductSerial
variable {C : Config} [NeZero C.Q] {k rank : ℕ}

def stages (C : Config) (es : ℕ→ℕ) (B : ℕ→Body) (i : ℕ) := (B i).step C es i
def gateList (C : Config) (es : ℕ→ℕ) (X : ArrayAt C C.J) (B : ℕ→Body) (t : Circuit) :=
  AssembledBit.emit C (RecordRoot.rootPorts (W C) (es C.J) X) (build (width C es) (stages C es B) t C.J)
def encoded (C : Config) (es : ℕ→ℕ) (X : ArrayAt C C.J) (B : ℕ→Body) (t : Circuit) :=
  let gs := gateList C es X B t
  ProductSerial.emit (EvaluateBit.width (K C+A C) gs.length) gs

theorem published {sch : Bilinear.Scheme k rank} {hk : 1<k} (b : Bank C)
    (es : ℕ→ℕ) (X : ArrayAt C C.J) (htarget : StageWidths.Fits (es C.J) 2 X.get)
    (B : ℕ→Body) (t : Circuit) (ht : CircuitOK (width C es 0) (K C) t)
    (hl : ∀ i<C.J, Body.Layout C es i (B i)) :
    let E := engine b (ExactQArr.fastKernel sch hk)
    (∀ x, RecordRoot.admissible C es 0 x → evaluate (width C es 0) t (RecordRoot.state C es 0 x)=
      List.ofFn (WiredChainOracle.leaf b E x)) →
    (∀ i<C.J, Body.Words b E es i (B i)) →
    let gs := gateList C es X B t
    let g := gs.length
    let w := EvaluateBit.width (K C+A C) g
    let bytes := encoded C es X B t
    WF (K C+A C) gs ∧
    g≤count (width C es) (K C) (stages C es B) t C.J + width C es C.J+7+W C+132*(W C)^2+2*K C+2 ∧
    parse w g bytes.val=(gs,[]) ∧ bytes.val.length=g*(3+2*w) ∧ bytes.cost≤g*gateCharge w ∧
    ∀ a, let ans := EvaluateBit.evaluate w g bytes.val (PublishedBit.cells a)
         ans.val=fastBit sch hk b X a ∧ ans.cost≤(K C+A C+g+4)*Gen.cB w+g*(1024*(w+1)^3) := by
  intro E leaf words
  have H (i : ℕ) (hi : i<C.J) := (B i).assembled b E es i (hl i hi) (words i hi)
  let pins := RecordRoot.rootPorts (W C) (es C.J) X
  have P := RecordDispatch.file (sch:=sch) (hk:=hk) b X (width C es) (stages C es B) t
    (RecordRoot.state C es) (RecordRoot.admissible C es) pins (RecordRoot.root_length ..)
    ht (fun i hi => (H i hi).1) leaf (fun i hi => (H i hi).2.2) (RecordRoot.root es X htarget)
  dsimp only at P
  rw [show pins.length=width C es C.J from RecordRoot.root_length ..] at P
  exact P

/-- Reuse exactly that serialised file as the Boolean oracle in the cleaned
circuit for a fixed target. No re-sampling or comparison of differently
quantified success events is involved. -/
theorem query_iff {sch : Bilinear.Scheme k rank} {hk : 1<k} (b : Bank C)
    (es : ℕ→ℕ) (X : ArrayAt C C.J) (htarget : StageWidths.Fits (es C.J) 2 X.get)
    (B : ℕ→Body) (t : Circuit) (ht : CircuitOK (width C es 0) (K C) t)
    (hl : ∀ i<C.J, Body.Layout C es i (B i)) :
    let E := engine b (ExactQArr.fastKernel sch hk)
    (∀ x, RecordRoot.admissible C es 0 x → evaluate (width C es 0) t (RecordRoot.state C es 0 x)=
      List.ofFn (WiredChainOracle.leaf b E x)) →
    (∀ i<C.J, Body.Words b E es i (B i)) →
    ∀ (length : ℕ→ℕ) (cut q p : ℕ) (U : RecordHistory.Mat C C.J),
    let g := (gateList C es X B t).length
    let w := EvaluateBit.width (K C+A C) g
    let bits := (encoded C es X B t).val
    PublishedQuery.uses C length cut q p (fun a => (EvaluateBit.evaluate w g bits (PublishedBit.cells a)).val) U ↔
      RecursiveAccuracy.Passes sch hk length b cut q p X U := by
  intro E leaf words length cut q p U
  have vals := (published (sch:=sch) (hk:=hk) b es X htarget B t ht hl leaf words).2.2.2.2.2
  have eq := funext fun a => (vals a).1
  exact (congrArg (fun f : PublishedQuery.Raw C => PublishedQuery.uses C length cut q p f U) eq).to_iff

end LinearQuerySynthesis.RandomSubcubic.RecordDispatchStage
