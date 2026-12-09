import LinearQuerySynthesis.RandomSubcubic.WiredScreenWinner

/-! Numerical invariants for the fallback as well as the winner of an actual
bounded-fan-in candidate bank. The success flag remains separately available.
Thus speculative evaluation of a later circuit never assumes success. -/
namespace LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
open SLC Exec OracleRecords WiredScreenBank WiredChoice ComplexFeedbackInput ComplexWireChain
set_option maxHeartbeats 1500000
variable {C : Config}
namespace Public
variable (S : Public C)

structure Input (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (us : List (Code C)) where
  inW : ℕ
  mag : ℕ
  inputs : Parts S.d
  sourceEq : S.source=WiredRowsInput.pins (S.w+2) S.z inputs
  ct : Certified S.K
  hz : S.z<base
  ho : S.o<base
  v0 : src S.z=0
  v1 : src S.o=1
  fine : S.e≤S.b
  dim : S.s≤2^S.c
  kernelWidth : ∀ u, (S.U+1)*((S.e+S.e)+((S.work u+S.work u+S.c)+S.c)) ≤ S.K.w
  fits : StageWidths.Fits S.E mag X.get
  numSize : S.E+mag≤S.w
  pos : 1 ≤ inW
  data : ∀ i j a, let n := WiredRowsInput.lane (ComplexWire.encode S.E X.get) i j a
           Holds src (inputs i j a) inW n ∧ Below base (inputs i j a) ∧ InRange inW n
  outPos : 1 ≤ S.outW
  wide : ∀ u∈us, S.work u≤S.outW

def mux (base : ℕ) (us : List (Code C)) := WiredScreenBank.choose S.make base (matrixWidth S.d S.outW) us
def slices (base : ℕ) (us : List (Code C)) : Parts S.d := wordSlice (C.K₁+C.K₂) S.outW (S.mux base us).pins
def actual (X : ArrayAt C (S.i+1)) (us : List (Code C)) : ArrayAt C (S.i+1) :=
  ((chooseList S.bank S.i X us).map Prod.snd).getD (QArr.ofMat 0)
def passWire (base : ℕ) (us : List (Code C)) := (S.mux base us).pins.getD 0 0

theorem check_result (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (us : List (Code C))
    (I : S.Input X base src us) :
    let F := S.mux base us
    WF base F.gs ∧ Below (base+F.gs.length) F.pins ∧ F.pins.length=width (C.K₁+C.K₂) (matrixWidth S.d S.outW) ∧
      F.gs.length ≤ (us.map S.bound).sum+2+3*width (C.K₁+C.K₂) (matrixWidth S.d S.outW)*us.length ∧
      F.pins.map (SLC.run src base F.gs)=result S.b S.outW (chooseList S.bank S.i X us) :=
  S.from_complex_words X base I.inW I.mag src I.inputs I.sourceEq I.ct I.hz I.ho I.v0 I.v1 I.fine I.dim
    I.kernelWidth I.fits I.numSize I.pos I.data us

theorem selected (X : ArrayAt C (S.i+1)) (base : ℕ) (src : Mem) (us : List (Code C))
    (I : S.Input X base src us) :
    let F := S.mux base us
    let w := SLC.run src base F.gs
    S.passWire base us<base+F.gs.length ∧
      (w (S.passWire base us)=1 ↔ (chooseList S.bank S.i X us).isSome) ∧
      ArrayAtPins S.outW (base+F.gs.length) S.b S.outW (S.actual X us) (S.slices base us) w := by
  let F := S.mux base us
  let w := SLC.run src base F.gs
  have H := S.check_result X base src us I
  have bounded := H.2.1
  have len := H.2.2.1
  have out : F.pins.map w=result S.b S.outW (chooseList S.bank S.i X us) := H.2.2.2.2
  have zlen : 0<F.pins.length := by rw [len];unfold width;omega
  have zeroPin : S.passWire base us<base+F.gs.length := by
    apply bounded
    change F.pins.getD 0 0∈F.pins
    rw [List.getD_eq_getElem _ _ zlen]
    exact List.getElem_mem ..
  have val : w (S.passWire base us)=(result S.b S.outW (chooseList S.bank S.i X us)).getD 0 0 := by
    rw [←out, List.getD_eq_getElem _ _ (by rw [List.length_map];exact zlen),List.getElem_map]
    change w (F.pins.getD 0 0)=_
    rw [List.getD_eq_getElem _ _ zlen]
  refine ⟨zeroPin,?_,?_⟩
  ·
    change w (S.passWire base us)=1 ↔ _
    rw [val]
    cases chooseList S.bank S.i X us with
    | none => simp [result,width]
    | some p => obtain ⟨u,A⟩ := p; simp [result]
  · cases he : chooseList S.bank S.i X us with
    | some p =>
      obtain ⟨u,A⟩ := p
      have h := S.winner_array X base I.inW I.mag src I.inputs I.sourceEq I.ct I.hz I.ho I.v0 I.v1 I.fine
        I.dim I.kernelWidth I.fits I.numSize I.pos I.data us I.wide u A he
      simpa only [actual,he,Option.map_some,Option.getD_some,mux,slices] using h
    | none =>
      rw [he] at out
      have zeros j (hj : j∈F.pins) : w j=0 :=
        (List.mem_replicate.mp (out ▸ List.mem_map_of_mem (f:=w) hj)).2
      have hfit : StageWidths.Fits S.b S.outW (QArr.ofMat (0:Matrix (Fin S.d) (Fin S.d) QC)).get :=
        fun i j => ⟨by simp [DenC],by simp [QC.toC_zero]⟩
      simp only [actual,he,Option.map_none,Option.getD_none]
      refine ⟨I.outPos,hfit,?_⟩
      intro i j a
      let n := componentIndex i j a
      let k := C.K₁+C.K₂
      have bounds (t : ℕ) (ht : t<S.outW) : 1+k+n*S.outW+t<F.pins.length := by
        have inc := Nat.mul_le_mul_right S.outW (show n+1≤2*S.d*S.d from index_lt i j a)
        rw [Nat.add_mul,Nat.one_mul] at inc
        rw [len]; unfold width matrixWidth
        dsimp only [k];omega
      have hmem (t : ℕ) (ht : t<S.outW) : F.pins.getD (1+k+n*S.outW+t) 0∈F.pins := by
        rw [List.getD_eq_getElem _ _ (bounds t ht)];exact List.getElem_mem ..
      have eq0 : DyadicM10b.word S.b (coordQ ((QArr.ofMat (0:Matrix (Fin S.d) (Fin S.d) QC)).get i j) a) = 0 := by
        fin_cases a <;> simp [coordQ,DyadicM10b.word]
      rw [eq0]
      have hold : Holds w (S.slices base us i j a) S.outW 0 := by
        apply WiredScreen.holds_of_digits
        intro t ht
        exact (zeros _ (hmem t ht)).trans (by simp [digit])
      refine ⟨hold,WiredScreen.wordPins_below _ (fun t ht => bounded _ (hmem t ht)),?_⟩
      exact ⟨neg_nonpos.mpr (by positivity),by positivity⟩

end Public
end LinearQuerySynthesis.RandomSubcubic.WiredScreenCandidate
