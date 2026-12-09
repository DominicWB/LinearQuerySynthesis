import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.StageVSQ
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11z.ShadowY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD

set_option autoImplicit false

/-! Supporting definitions and lemmas (`yCostV`, `yCostV_mono`). -/

namespace LinearQuerySynthesis

namespace IBC

namespace W11z

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin Refined.YC F1bW1i W1k D12 D11G

/-- **The third stage's two-width step cost at multipliers** `m` (traffic, index width) and `mb` (wide constants). -/
noncomputable def yCostV (q : YGen.YP) (E : Env) (m Zs mb : ℕ) : ℕ :=
  ycm.szY q * (ycm.obY E q + 1) * m + ycm.szY q * ycm.bgY E Zs q * mb

theorem yCostV_mono (q : YGen.YP) (E : Env) {m m' Zs mb mb' : ℕ} (h : m ≤ m') (hb : mb ≤ mb') :
    yCostV q E m Zs mb ≤ yCostV q E m' Zs mb' := by
  unfold yCostV
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ hb)


end W11z

end IBC

end LinearQuerySynthesis
