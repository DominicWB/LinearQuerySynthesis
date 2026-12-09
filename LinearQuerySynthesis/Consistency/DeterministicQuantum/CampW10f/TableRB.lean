import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampI10.CopyW4b
import LinearQuerySynthesis.Refined.LinW
import LinearQuerySynthesis.Consistency.DeterministicQuantum.CampW10e.RowWS
import LinearQuerySynthesis.Consistency.Generation.AFExtra.RowBounds
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.D4.Statements
import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements

-- Exports the public row-stage program-size and gate-count bounds (`rowBS_size_le`, `pre4_size`, `sel_size`, `dec_m_le`, `pre3_size`, `fin_size`, and `circRB_table`).

/-!
Proved from stronger forms (no `1 ≤ n`, explicit constants):

* **`WireRB.xletsMul_progRB_le`**: the row-stage program has at most `74583560 N² (N + V)` products, and
 **`WireRB.xletsSize_progRB_le`** at most `1479862280 N² (N + V) V` nodes, at EVERY precision `r`, with
 `N = 2ⁿ` and `V = 16384 (n + p + 1) + r` (`WireM.V`);
* **`WireRB.circRB_le_V`**: at every precision `r`, `|circRB n p r| ≤ C_V N² (N + V) V²`;
* **`WireRB.circRB_le_ch`**: at `rCh`, for every `n` (also `n = 0`),
 `|circRB n p (rCh n p)| ≤ C_V · 16512 · 16511² · N² (N + p) (n + p + 1)²`.

Uses the imported public row-stage and word-cost lemmas.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace LinearQuerySynthesis


namespace Refined


namespace XC

open SLC




end XC

/-! ## The row stage with the bit-level decoder: products, nodes, gates -/

namespace WireRB

open SLC SLC.WExp XC Exec FbC Bin





/-! ### One level -/

section Level

variable (n p r : ℕ)





theorem dec_m_le (W i : ℕ) : (AddrR.dP n p W i).m + 1 ≤ n + 2 := by
  show fieldDeg n + 1 ≤ n + 2
  unfold fieldDeg
  omega




end Level

/-! ### The whole stage -/


/-- **Table-form gate-count bound for the bit-level row stage (`circRB_table`)**, Eq. (A.9)
(`oracle_synthesis_10-12-26.tex:875-878`): `|circRB n p (rCh n p)| ≤ C N² (N + p) (n + p + 1)²`
for all `n ≥ 1` (following directly from `circRB_le_ch`). -/
theorem circRB_table : ∃ C : ℕ, ∀ n p : ℕ, 1 ≤ n →
    (circRB n p (RS.rCh n p)).length ≤ C * IBC.SA2 n p := by
  exact ⟨_, fun n p _ => circRB_le_ch n p⟩

end WireRB

end Refined

end LinearQuerySynthesis
