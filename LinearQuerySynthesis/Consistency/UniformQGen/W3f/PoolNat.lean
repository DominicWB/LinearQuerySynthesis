import LinearQuerySynthesis.Consistency.UniformQGen.W3f.GadNat
import LinearQuerySynthesis.Consistency.TerminalPrep.W3f.PoolNat

/-!
# The circuits of a preparation relabelled along the pool

The constructors of `Refined/PrepGW*.lean`, `LinHh`, `LinMix`, `LinSwap` and the degree test of
`StgW3` depend on their pool only through the ancilla embedding. Relabelling the pool along an
embedding `g: P ↪ P'` (`pwE g`, `xwE g`: the identity on the register wires) is the constructor
with the ancilla embedding composed with `g`:

* `pSubWC_relabel`, `lpXorC_relabel`, `lpHhC_relabel`, `hhC_relabel`, `flipC_relabel`,
  `nRιC_relabel`, `rυC_relabel`, `crC_relabel`, `phC_relabel`, `udC_relabel`;
* **`pOpsW_relabel`**: a preparation with the ancillas `pa` and the exchange `ex` is the canonical
  preparation (`pa = refl`, no exchange) relabelled along `pa`, then the exchange;
* `lpMixC_relabel`, `lpDecC_relabel`, `dtCX_relabel`.
-/

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace NatW

open Elem Elem.GenQ CoefG PrepG PrepGW






section Prep

variable {K₁ q Kh r β : ℕ} {WT : Type*} [Fintype WT] [DecidableEq WT] {P P' : Type*} [Fintype P]
  [DecidableEq P] [Fintype P'] [DecidableEq P'] (g : P ↪ P')






















end Prep

section Lin

variable {P P' : Type*} [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P'] (g : P ↪ P')

omit [Fintype P] [Fintype P'] in
theorem lpMixC_relabel (pp : PPar) (mX mY ℓ cY D : ℕ) (pa : LX.LPMixA pp mX mY ℓ ↪ P) :
    ECirc.map (pwE g) (LX.lpMixC pp mX mY ℓ cY D pa) = LX.lpMixC pp mX mY ℓ cY D (pa.trans g) := by
  unfold LX.lpMixC LX.lpMixRC
  rw [lowerPerm_map]
  have hs : (LX.lpMixIn pp mX mY (P := P)).trans (pwE g) = LX.lpMixIn pp mX mY (P := P') := by
    ext d
    simp only [Function.Embedding.trans_apply, LX.lpMixIn, Function.Embedding.coeFn_mk, pMixIn,
      pMixInF, pwE]
    split_ifs <;> rfl
  rw [hs]
  rfl

omit [Fintype P] [Fintype P'] in
theorem lpDecC_relabel (pp : PPar) (D : ℕ) (pa : LX.LPDecA pp ↪ P) :
    ECirc.map (pwE g) (LX.lpDecC pp D pa) = LX.lpDecC pp D (pa.trans g) := by
  unfold LX.lpDecC LX.lpDecRC
  rw [lowerPerm_map]
  have hs : (LX.lpDecIn pp (P := P)).trans (pwE g) = LX.lpDecIn pp (P := P') := by
    ext d
    simp only [Function.Embedding.trans_apply, LX.lpDecIn, Function.Embedding.coeFn_mk, pDecIn,
      pDecInF, pwE]
    split_ifs <;> rfl
  rw [hs]
  rfl

theorem dtCX_relabel (K₁ q Kh r β L nR mb : ℕ) (pd : LX.LDtA (estar L) mb ↪ P) :
    ECirc.map (pwE g) (dtCX K₁ q Kh r β L nR mb pd) = dtCX K₁ q Kh r β L nR mb (pd.trans g) := by
  unfold dtCX
  rw [lowerPerm_map]
  have hs : (dtInX1 K₁ q Kh r β L nR mb (P' := P)).trans (pwE g) =
      dtInX1 K₁ q Kh r β L nR mb (P' := P') := by
    ext d
    simp only [Function.Embedding.trans_apply, dtInX1, Function.Embedding.coeFn_mk, dtInXF, pwE]
    split_ifs <;> rfl
  rw [hs]
  rfl

end Lin

end NatW

end GenA2

end RS

end Refined

end LinearQuerySynthesis

