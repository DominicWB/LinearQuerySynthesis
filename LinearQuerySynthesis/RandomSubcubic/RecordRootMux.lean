import LinearQuerySynthesis.RandomSubcubic.RecordWordUndo
/-! The ordinary record writer may read the winning matrix, winner bits
and the pre-feedback pass flag from the very same stage. Transporting them
through the suffix does not repeat the selection or multiply any matrices. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRootMux
open SLC Exec OracleRecords WiredProduct ComplexWireChain WiredScreenCandidate WiredScreenNumber ComplexFeedbackInput
set_option synthInstance.maxSize 8192

theorem addressed {C : Config} {S : Public C} (A : Stage S) (X : ArrayAt C (S.i+1))
    (base U : ℕ) (reg : List ℕ) (x : Mem) (us : List (Code C)) (I : S.Input X base x us) (V : ℕ) :
    let Q := AddressedStep.src S base U reg
    let b₁ := base+Q.qG.length
    let b₂ := Stage.next S b₁ Q.qr
    let G := Q.qG++WiredScreenStep.gates A b₁ Q.qr us V
    let bound := base+G.length
    let out := run x base G
    let pass := S.passWire b₂ us
    pass<bound ∧ (out pass=1 ↔ (chooseList S.bank S.i X us).isSome) ∧
    ArrayAtPins S.outW bound S.b S.outW (S.actual X us) (S.slices b₂ us) out ∧
      Below bound (RecordWordUndo.pins S b₂ us) ∧
      (RecordWordUndo.pins S b₂ us).map out=List.ofFn (RecordWordUndo.word (chooseList S.bank S.i X us)) := by
  obtain ⟨undoB,undoV⟩ := RecordWordUndo.addressed A X base U reg x us I V
  let Q := AddressedStep.src S base U reg
  let b₁ := base+Q.qG.length
  let P := Stage.phase S b₁ Q.qr
  let b₂ := b₁+P.gates.length
  let x₂ := run (run x base Q.qG) b₁ P.gates
  let F := S.mux b₂ us
  let pass := S.passWire b₂ us
  let b₃ := b₂+F.gs.length
  let suffix := ((A.hor b₁ Q.qr).lay b₂ us).gates (A.hor b₁ Q.qr).padded ++
    WiredScreenStep.finish A b₁ Q.qr us V
  let G := Q.qG++WiredScreenStep.gates A b₁ Q.qr us V
  have eq : G=Q.qG++(P.gates++(F.gs++suffix)) := by
    simp only [G,WiredScreenStep.gates,Stage.gs,WiredScreenChild.Horner.circ,List.append_assoc];rfl
  have size : base+G.length=b₃+suffix.length := by rw [eq];simp only [List.length_append,b₃,b₂,b₁,Nat.add_assoc]
  have eval : run x base G=run (run x₂ b₂ F.gs) b₃ suffix := by rw [eq];simp only [run_append];rfl
  obtain ⟨bound,sval,arr⟩ := S.selected X b₂ x₂ us (extend (extend I Q.qG) P.gates)
  change pass<b₃ at bound
  refine ⟨size.symm ▸ bound.trans_le (Nat.le_add_right _ _),?_,?_,undoB,undoV⟩
  · change run x base G pass=1 ↔ _
    rw [eval,run_lt _ _ _ bound];exact sval
  · change ArrayAtPins _ (base+G.length) _ _ _ _ (run x base G)
    rw [size,eval];exact arr.persist suffix

end LinearQuerySynthesis.RandomSubcubic.RecordRootMux
