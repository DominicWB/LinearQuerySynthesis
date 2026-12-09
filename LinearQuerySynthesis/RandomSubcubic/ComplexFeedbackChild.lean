import LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackFull
import LinearQuerySynthesis.RandomSubcubic.OracleRecords

/-! The wired output agrees with the random reader's actual child, component
by component. The phase and four selected subblocks are precisely those used
by the reference stage; the closing grid is the reader's own storage grid. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackChild
open ComplexWire ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackFull WiredProduct SLC Exec Matrix OracleRecords

def blocks {d s : ℕ} (W : Matrix (Fin d ⊕ Fin s) (Fin d ⊕ Fin s) QC) (Z : QArr s s) : Data d s :=
  ⟨W.toBlocks₁₁,W.toBlocks₁₂,W.toBlocks₂₁,W.toBlocks₂₂,Z.get⟩

theorem numer (b : ℕ) (x : ℚ) : DyadicM10b.word b (rndQ b x)=DyadicM10b.word b x := by
  simp [DyadicM10b.word,rndQ]

theorem ref_raw {d s : ℕ} (W : Matrix (Fin d ⊕ Fin s) (Fin d ⊕ Fin s) QC) (Z : QArr s s) (m : ℕ) :
    ComplexFeedbackFull.reference (blocks W Z) m = (FeedbackM10b.raw m W Z).1.get := by
  unfold ComplexFeedbackFull.reference FeedbackM10b.raw
  rw [← ComplexFeedback.result_ref,←ComplexFeedback.result_ref]
  simp [blocks]

theorem same_grid {d s : ℕ} (W : Matrix (Fin d ⊕ Fin s) (Fin d ⊕ Fin s) QC) (Z : QArr s s)
    (m b : ℕ) (sg : Bool) (i j : Fin d) :
    DyadicM10b.word b (sideVal sg (ComplexFeedbackFull.reference (blocks W Z) m i j)) =
    DyadicM10b.word b (sideVal sg ((FeedbackM10b.eval b m W Z).1.get i j)) := by
  rw [ref_raw]
  cases sg <;> simp [FeedbackM10b.eval,sideVal,rndM,rndC,numer]

def source {C : Config} (bank : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) (pt : Grid (2^C.K) C.L) :=
  blocks (working bank i A) (phaseQ (phaseBits (C.drop (i+1)) C.K (C.tolerance i+1)) C.K C.prime pt)

theorem from_selected {C : Config} (bank : Bank C) (i : ℕ) (A : ArrayAt C (i+1)) (pt : Grid (2^C.K) C.L)
    {base z o e v c : ℕ} (K : Kernel) (ct : Certified K) (target : ℕ)
    (R : Ports (dim C i) (C.drop (i+1))) (x : Mem)
    (H : side (dim C i) (C.drop (i+1))+side (dim C i) (C.drop (i+1)) ≤ K.k^K.h)
    (hd : side (dim C i) (C.drop (i+1)) ≤ 2^c) (hw : guard e v c (stepIters (C.tolerance i+1)) ≤ K.w)
    (src : SourceOK K.W base e v x (source bank i A pt) R)
    (hz : z<base) (ho : o<base) (v0 : x z=0) (v1 : x o=1) :
    let t := C.tolerance i+1
    let m := stepIters t
    let b := stepBits (dim C i) (C.drop (i+1)) t
    let p := ComplexFeedbackFull.plan K base z o e m R H
    WF base p.gs ∧ p.gs.length=(m+2)*K.cost ∧ ∀ sg y j,
      let wires := outWord K base z o e m b target R H sg y j
      Holds (run x base p.gs) wires target (DyadicM10b.word b (sideVal sg ((child bank i A pt).get y j))) ∧
      Below (base+p.gs.length) wires := by
  obtain ⟨wf,len,values⟩ := rounded K ct _ (stepBits (dim C i) _ (C.tolerance i+1)) target R
    (source bank i A pt) x H hd hw src hz ho v0 v1
  refine ⟨wf,len,?_⟩
  intro sg y j
  have eq := same_grid (working bank i A) (phaseQ (phaseBits (C.drop (i+1)) C.K (C.tolerance i+1)) C.K C.prime pt)
    (stepIters (C.tolerance i+1)) (stepBits (dim C i) (C.drop (i+1)) (C.tolerance i+1)) sg y j
  have h := values sg y j
  change DyadicM10b.word _ (sideVal _ (ComplexFeedbackFull.reference (source bank i A pt) _ y j)) =
    DyadicM10b.word _ (sideVal _ ((child bank i A pt).get y j)) at eq
  rw [eq] at h
  exact h

end LinearQuerySynthesis.RandomSubcubic.ComplexFeedbackChild
