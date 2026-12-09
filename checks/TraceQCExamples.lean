import LinearQuerySynthesis.RandomSubcubic.TraceQC

/-! Executable checks on both sides of the strict trace screen, at equality,
and on a genuinely complex, nondiagonal test matrix. -/

open LinearQuerySynthesis.Exec LinearQuerySynthesis.RandomSubcubic.TraceQC
private def entry (a b : ℚ) : QArr 1 1 :=
  QArr.ofMat fun _ _ => (⟨a, b⟩ : QC)

#guard accepts (entry (1/4) 0) 4
#guard !(accepts (entry (3/8) 0) 4)
#guard !(accepts (entry 0 (1/2)) 4)

private def offdiag : QArr 2 2 :=
  QArr.ofMat fun i j => if i.val = 0 ∧ j.val = 1 then (⟨0, 1/2⟩ : QC) else 0

#guard fraction offdiag 2 == (1, 16)
#guard !(accepts offdiag 2)
