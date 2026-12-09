import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11t.GDC
import LinearQuerySynthesis.Consistency.Generation.Camp.W12h.C2All
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Statements
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

set_option autoImplicit false

/-! # Theorem A.2 generation time for `oracleCircD` -/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace W11t

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-! ## Sizes -/


/-- **The non-gate sizes with a word third stage and a Boolean-block third stage differ only in that stage.** -/
theorem HwGD_add (S₁ S₂ : TStage) (S₃ : TStageY) (S₃' S₄ : TStage) (n p : ℕ) (Uin : UM n p) :
    HwGD S₁ S₂ S₃ S₄ n p Uin + S₃'.sz n p Uin = HwG S₁ S₂ S₃' S₄ n p Uin + S₃.sz n p Uin := by
  unfold HwGD HwG
  omega


end W11t

end D11G

end IBC

end LinearQuerySynthesis
