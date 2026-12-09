import LinearQuerySynthesis.Consistency.UniformQGen.W3i.LPDefs
import LinearQuerySynthesis.Consistency.TerminalRows.W3i.LPBase

set_option autoImplicit false

/-! Supporting definitions and lemmas (`setArr_out`, `run_len_le`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

open Exec Gen

/-! ### Machine state updates -/





@[simp] theorem setArr_out (s : St) (A i : ℕ) (x : ℤ) : (s.setArr A i x).out = s.out := rfl












section InvLemmas

variable {env : List ℤ} {m : Mem} {s : St}






end InvLemmas



section Atoms

variable {Z : ℕ} {env : List ℤ} {m : Mem} {s : St}




end Atoms

/-! ### Semantic facts -/





theorem run_len_le (P : LProg) (env : List ℤ) (m : Mem) : m.buf.length ≤ (P.run env m).buf.length := by
  obtain ⟨t, h⟩ := run_prefix P env m
  rw [h, List.length_append]
  omega



end LP

end IBC

end LinearQuerySynthesis
