import LinearQuerySynthesis.RandomSubcubic.TraceQC

/-!
# Iterating the actual screened update along a changing-dimension history

Each step has its own block sizes, basis word, grid point and selected
working matrix. A link specifies the two actual matrix equalities (numerical
and exact outputs become the next inputs under the same wire relabelling).
Local precision and successful-screening hypotheses are needed only when
the input is within the error budget. No separate stage-error recurrence is
assumed. This is a deterministic invariant conditional on a successful history.
-/
namespace LinearQuerySynthesis.RandomSubcubic.TracePath
open Matrix Exec
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- One realised stage address. No after-the-fact choice of an ideal word. -/
structure Stage where
  k : ℕ
  s : ℕ
  levels : ℕ
  gridBits : ℕ
  prime : ℕ
  exponent : ℕ
  phase : Grid (2^gridBits) levels
  trueInput : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ
  numInput : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ
  rotation : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℂ
  stored : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) QC
  coarse : QArr s s

namespace Stage

noncomputable def incoming (a : Stage) : ℝ := ‖a.numInput - a.trueInput‖

noncomputable def trueOut (a : Stage) : Matrix (Fin a.k) (Fin a.k) ℂ :=
  feedback (a.rotation * a.trueInput) (gridPhase a.prime a.phase)

def storedOut (a : Stage) (t : ℕ) : QArr a.k a.k :=
  (FeedbackM10b.eval (stepBits a.k a.s (t+1)) (stepIters (t+1)) a.stored
    (phaseQ (phaseBits a.s a.gridBits (t+1)) a.gridBits a.prime a.phase)).1

noncomputable def outgoing (a : Stage) (t : ℕ) : ℝ :=
  ‖cm (a.storedOut t).get - a.trueOut‖

/-- Both copies have explicit, independent error specifications. -/
structure Valid (a : Stage) (t : ℕ) : Prop where
  rot : a.rotation ∈ unitaryGroup _ ℂ
  unitary : a.trueInput ∈ unitaryGroup _ ℂ
  word : ‖cm a.stored - a.rotation * a.numInput‖ ≤ (1/2 : ℝ)^t / 32
  exponent_ne : a.exponent ≠ 0
  passes : TraceQC.accepts a.coarse a.exponent = true
  coarse_close : ‖cm a.coarse.get - blkD (a.rotation * a.trueInput)‖ ≤ 1/64

/-- Equality of both output arrays with the next input up to relabelling,
even though the two Lean index types need not be definitionally equal. -/
def Links (a b : Stage) (t : ℕ) : Prop :=
  ∃ f : (Fin b.k ⊕ Fin b.s) ≃ Fin a.k,
    b.numInput = (cm (a.storedOut t).get).submatrix f f ∧
    b.trueInput = a.trueOut.submatrix f f

theorem incoming_le_outgoing {a b : Stage} {t : ℕ} (h : a.Links b t) :
    b.incoming ≤ a.outgoing t := by
  obtain ⟨f, hn, he⟩ := h
  unfold incoming outgoing
  rw [hn, he]
  change ‖(cm (a.storedOut t).get - a.trueOut).submatrix f f‖ ≤ _
  exact norm_submatrix_le _ f.injective f.injective

theorem stage_bound {a : Stage} {t : ℕ} (h : a.Valid t)
    (hsmall : a.incoming ≤ 1/32) :
    ‖blkD (a.rotation * a.trueInput)‖ ≤ 1/2 ∧
    a.outgoing t ≤ 16 * a.incoming + (1/2 : ℝ)^t := by
  have ht : (1/2 : ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact TraceQC.screened_feedback a.stored h.rot h.unitary (e := a.incoming)
    (le_refl _) h.word (by linarith) a.coarse h.exponent_ne h.passes h.coarse_close
    a.gridBits a.prime t a.phase (le_refl _)

end Stage

/-- The error on the root input at 0, otherwise that of the last actual stage
output. Keeping the final output explicit also covers an empty history. -/
noncomputable def observed (st : ℕ → Stage) (t : ℕ) : ℕ → ℝ
  | 0 => (st 0).incoming
  | j+1 => (st j).outgoing t

theorem screened_path {J t : ℕ} {cap : ℝ} (st : ℕ → Stage)
    (hcap : cap ≤ 1/32) (hreserve : (1/2 : ℝ)^t * 16^(J+1) ≤ cap)
    (hinit : (st 0).incoming ≤ (1/2 : ℝ)^t)
    (hlocal : ∀ j, j < J → (st j).incoming ≤ cap → (st j).Valid t)
    (hlinks : ∀ j, j+1 < J → (st j).Links (st (j+1)) t) :
    (∀ j, j ≤ J → observed st t j ≤ cap) ∧
    (∀ j, j < J → ‖blkD ((st j).rotation * (st j).trueInput)‖ ≤ 1/2) := by
  have hin (j : ℕ) (hj : j < J) : (st j).incoming ≤ observed st t j := by
    cases j with
    | zero => exact le_refl _
    | succ j => exact Stage.incoming_le_outgoing (hlinks j hj)
  have hglobal := FeedbackM10b.accepted_path (by positivity : 0 ≤ (1/2 : ℝ)^t)
    hreserve (observed st t) hinit (by
      intro j hj he
      have hcurr := (hin j hj).trans he
      have hl := (Stage.stage_bound (hlocal j hj hcurr) (hcurr.trans hcap)).2
      change (st j).outgoing t ≤ _
      have hg := hin j hj
      linarith)
  refine ⟨hglobal, ?_⟩
  intro j hj
  have hcurr := (hin j hj).trans (hglobal j hj.le)
  exact (Stage.stage_bound (hlocal j hj hcurr) (hcurr.trans hcap)).1

end LinearQuerySynthesis.RandomSubcubic.TracePath
