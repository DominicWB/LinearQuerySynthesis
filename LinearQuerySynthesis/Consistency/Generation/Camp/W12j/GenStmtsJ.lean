import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.GenAB
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.SrcTR
import LinearQuerySynthesis.Consistency.Generation.Camp.W1k.SrcC

set_option autoImplicit false

/-!
* `GenSrc1 Bd`, `GenSrcR Bd`: the source environments `W1kSrc.envSrc1`, `W1kSrc.envSrcR` (`SrcTR.lean`;
 five and seven numbers, no table) at `r = rCh n p`, at every table count `T`;
* `GenSrcC Bd`: `W1kSrcC.envSrcC` (`SrcC.lean`; four numbers and six number tables: the level table
 of the input words and five per-level tables) at `r = rCh n p`, at every `T ≥ 6`;
* `envN3 S`, `GenNums3 Bd S`: for a stage `S` (`TStage`), the environment of its three numbers
 `[S.W, S.nIn, S.uo]` (no table), at every `T`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W12jG

open Exec Gen Refined Refined.GenS Refined.Bin

/-- **The source environment of the terminal stage** (`W1kSrc.envSrc1 n p (rCh n p)`: `K_M`, `n_in`,
`m_B`, `p_Lb`, `o_A + b_0`), at every table count. -/
def GenSrc1 (Bd : ℕ → ℕ → ℕ) : Prop :=
  ∀ T g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => W1kSrc.envSrc1 n p (RS.rCh n p)) g T

/-- **The source environment of the row stage** (`W1kSrc.envSrcR n p (rCh n p)`: `K_M`, `n_in`, `K₁`,
`p_Lb`, `p_M`, `p_A`, `o_A`), at every table count. -/
def GenSrcR (Bd : ℕ → ℕ → ℕ) : Prop :=
  ∀ T g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => W1kSrc.envSrcR n p (RS.rCh n p)) g T

/-- **The source environment of the column stage** (`W1kSrcC.envSrcC n p (rCh n p)`: numbers `K_M`,
`n_in`, `iB 0`, `p_Lb`; tables `levL`, `iB`, `sB`, `nWL`, `dL²`, `phC`), at every table count `T ≥ 6`. -/
def GenSrcC (Bd : ℕ → ℕ → ℕ) : Prop :=
  ∀ T, 6 ≤ T → ∀ g, 4 ≤ g → W1jB.EnvGenZAB Bd (fun n p _ => W1kSrcC.envSrcC n p (RS.rCh n p)) g T

/-- **The environment of the numbers of a stage**: `en 0 = W`, `en 1 = nIn`, `en 2 = uo`, nothing else. -/
def envN3 (S : W1k.TStage) : (n p : ℕ) → UM n p → Env :=
  fun n p Uin => envG [S.W n p Uin, S.nIn n p Uin, S.uo n p Uin] [] [] []

/-- **The numbers of a stage**: a generator of `envN3 S`, at every table count. -/
def GenNums3 (Bd : ℕ → ℕ → ℕ) (S : W1k.TStage) : Prop :=
  ∀ T g, 4 ≤ g → W1jB.EnvGenZAB Bd (envN3 S) g T

end W12jG

end IBC

end LinearQuerySynthesis
