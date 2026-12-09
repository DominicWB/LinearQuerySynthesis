import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ab.PhaseWord

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT
open IBC IBC.LP SLC TwinRC Exec Refined Refined.PhaseC Refined.XC WiredPhase WiredPhaseGrid
theorem raw_length (A : Layout) (ws : List ℕ) (i : Fin A.s) (a : Fin 2) :
    ((A.numbered ws).raw i a).length = A.W := by
  have pars := step_params 0 A.s A.K A.t
  have hz : ∀ j < A.L+1, 0 ≤ (fun _ : ℕ => (0 : ℤ)) j ∧ (fun _ : ℕ => (0 : ℤ)) j < 2^A.K := by
    intro j hj; exact ⟨le_rfl,by positivity⟩
  have h := (ph_circuit (s := A.s) (rootOK pars.1 pars.2.1) (rootQ_num A.e A.K) (by omega)
    hz (cf_lt A.K A.L A.s A.P) A.width_ok).2.2 i i.isLt
  fin_cases a
  · exact h.1.1
  · exact h.2.1
end LinearQuerySynthesis.RandomSubcubic.FrontTwin.PhT