import LinearQuerySynthesis.Consistency.SubcubicWriter.W5bo.PhPins0
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhEnc
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5y.PPure

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP SLC TwinRC Refined Refined.PhaseC Refined.XC
open WiredPhase WiredPhaseGrid WiredProduct
noncomputable section
abbrev expressions (A : Layout) := phW (A.L+1) A.s A.K A.e (cf A.K A.L A.s A.P) (rootRe A.e A.K) (rootIm A.e A.K)
abbrev zeroPrim (A : Layout) := prim0 (A.L+1) A.s A.K A.e (cf A.K A.L A.s A.P) (rootRe A.e A.K) (rootIm A.e A.K) A.W
abbrev patched (A : Layout) := RowsTwin.patch (fun j => (((wbits A.W (expressions A)).getD j 0 : ℕ) : ZMod 2)) 0 (zeroPrim A)

theorem numbered_gates_patch (A : Layout) (ws : List ℕ) :
    (A.numbered ws).gates = link A.base (pack A.K A.L A.W A.z₀ (Layout.numberPin A.K A.L ws)) (patched A) := by
  unfold Layout.gates Layout.ps Layout.primitive
  change link A.base _ (phCirc _ _ _ _ _ _ _ _) = link A.base _ _
  rw [phCirc_eq,wcirc_patch_pf]
  rfl

theorem numbered_raw_zero (A : Layout) (ws : List ℕ) (i : Fin A.s) (a : Fin 2) :
    (A.numbered ws).raw i a =
      wout A.W (A.L+1) (letsProg (A.L+1) ((expressions A).map RowsTwin.zeroCst))
        (letsReg (A.L+1) ((expressions A).map RowsTwin.zeroCst) (xI (A.L+1) A.s A.K i A.K a)) := by
  unfold Layout.raw
  rw [phOut_eq, wout_zeroCst_pf]
  rfl

theorem patched_length (A : Layout) : (patched A).length = (zeroPrim A).length :=
  patch_length _ _ _

theorem patched_reads (A : Layout) : ∀ g ∈ patched A, g.Reads ((A.L+1)*A.W + (zeroPrim A).length) := by
  apply patch_reads _ 0 (zeroPrim A)
  exact reads_of_WF (prim0_spec _ _ _ _ _ _ _ (by unfold Layout.W; omega : 1 ≤ A.W)).1
end
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT