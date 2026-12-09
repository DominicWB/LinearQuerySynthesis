import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD3
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCMInst
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Interfaces
import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.GenV2L
import LinearQuerySynthesis.Consistency.Generation.Camp.W1j.EnvStmtB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB

/-! # Generation-side interface of `oracleCircD` on `GenV2L` and `A1V` -/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i D12

/--  **Width monotonicity of a template cost model** (`YMono`). -/
structure YMonoY (M : YCM) : Prop where
  lt_mono : ∀ (E : Env) (q : YGen.YP) {Zs Zb Zs' Zb' : ℕ}, Zs ≤ Zs' → Zb ≤ Zb' → M.LtY E Zs Zb q →
    M.LtY E Zs' Zb' q
  bg_anti : ∀ (E : Env) (q : YGen.YP) {Zs Zs' : ℕ}, Zs ≤ Zs' → M.bgY E Zs' q ≤ M.bgY E Zs q
  bg_zero : ∀ (E : Env) (q : YGen.YP) {Zs Zb Zs' : ℕ}, M.LtY E Zs Zb q → Zb ≤ Zs' → M.bgY E Zs' q = 0


/--
 **The inputs of a `TStageY` on the corrected forms** (`TStageInV2W` for a `TStageY`, model `ycm`,
blocks within the word length).
-/
structure TStageInVY4 (Bd Zw : ℕ → ℕ → ℕ) (S : TStageY) (T : ℕ) : Prop where
  tmpl : ∃ (q : YGen.YP) (E : (n p : ℕ) → UM n p → Env),
    (∀ n p Uin, AddrP.AdmW n p Uin → q.eval (E n p Uin) [] = S.prog n p Uin) ∧
    (∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd E g T) ∧ W1jB.EnvOKA E T ∧
    (∃ c : ℕ, ∀ n p Uin, AddrP.AdmW n p Uin → ycm.LtY (E n p Uin) (c * Zw n p) (c * Prm.Tb n p) q) ∧
    ∃ c C : ℕ, 1 ≤ c ∧ ∀ n p Uin, AddrP.AdmW n p Uin →
      stepCostVY ycm (E n p Uin) q (S.W n p Uin) (c * Zw n p) (Prm.Tb n p) ≤
        C * (((S.circ n p Uin).length + S.sz n p Uin) * cB (Zw n p) + Bd n p)
  src : W12l.SrcInL Bd Zw S.src S.nIn T
  nums : W12l.NumsInL Bd Zw 3 (fun n p Uin j => [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin].getD j 0) T
  ok : ∀ n p Uin, AddrP.AdmW n p Uin → YC.YLetsOK (S.prog n p Uin) (S.nIn n p Uin)
  srcLt : ∀ n p Uin, AddrP.AdmW n p Uin → ∀ k < S.nIn n p Uin,
    S.src n p Uin k < WireP.nIn n p (RS.rCh n p) + (WireP.prog n p (RS.rCh n p) (AddrP.Mtop n p Uin)).length
  uoLt : ∀ n p Uin, AddrP.AdmW n p Uin → S.uo n p Uin < S.nIn n p Uin + (S.prog n p Uin).length
  W : ∀ n p Uin, AddrP.AdmW n p Uin → 1 ≤ S.W n p Uin
  bcW : ∀ n p Uin, AddrP.AdmW n p Uin → BcW (S.W n p Uin) (S.prog n p Uin)

/-- **The chain's offsets at the index width**. -/
def ChOffWD (Zw : ℕ → ℕ → ℕ) : Prop :=
  ∃ c : ℕ, ∀ n p, W12l.ChOff (W1k.chCut n p) (c * Zw n p) (Prm.J n) (WireP.oA n p (RS.rCh n p))


end D11G

end IBC

end LinearQuerySynthesis
