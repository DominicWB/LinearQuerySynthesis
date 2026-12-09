import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.NodesY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Word
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.Statements
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.DefsY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.W11yCopy.Bridge
import LinearQuerySynthesis.Consistency.Generation.Camp.D1.Machine
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs

set_option autoImplicit false

/-!
# The word-entry leaf with the cache in memory

* `ycompC_eq_F`, `ycc_eq`, `ynext_eq`: `ycompF`, `ycc`, `ynext` are this file's `ycompC`, `CSY.gc`/`lc`,
 `CSY.next` (the same recursion);
* **`wdY`**: save the register counter `b + 6` in `SL d`, run `codeXT` one depth deeper, compare the counter and
 clear the cache (`LeafC.clr`) if it moved (`ynext_x_cache`: a word entry resets the cache exactly when it emits an
 instruction; `codeXT` keeps the cache arrays, which lie below `Y.a`);
* Downstream: `wd_leafY` (showing `wdY` satisfies the word-leaf specification) is proved in `NewDH/BLeaf.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

/-!  ## the compile state is `CSY` -/

theorem ycompC_eq_F (W z0 z1 : ℕ) : ∀ (is : List YC.YIns) (k : ℕ) (R : ℕ → List ℕ) (n : ℕ) (c : YC.Cache),
    ycompC W z0 z1 k R n c is = W11y.ycompF W z0 z1 k R n c is
  | [], _, _, _, _ => rfl
  | ins :: is, k, R, n, c => by
    simp only [ycompC, W11y.ycompF]
    rw [ycompC_eq_F W z0 z1 is]

theorem ycc_eq (F : Fx) (y : CSY) (xs : List YC.YE) :
    W11y.ycc F y.cs y.c xs = (y.gc F xs, y.lc xs) := by
  simp only [W11y.ycc, CSY.gc, CSY.lc, CSY.cs, ycompC_eq_F]

theorem ynext_eq (F : Fx) (y : CSY) (xs : List YC.YE) :
    W11y.ynext F y.cs y.c xs = ((y.next F xs).cs, (y.next F xs).c) := by
  simp only [W11y.ynext, ycc_eq]; rfl

/-! ## The word leaf -/

/--  **The word-entry leaf**: save `b + 6`, the entry code one depth deeper, clear the cache if `b + 6` moved. -/
def wdY (clr : Lay → Prog) (Y : Lay) (x : RT.XT) (L d : ℕ) : Prog :=
  .seq (mv (Y.SL d) (Y.b + 6)) (.seq (codeXT Y x L (d + 1))
    (.seq (opr (cmpOp .eq) (Y.ST d) (Y.b + 6) (Y.SL d)) (.ite (.reg (Y.ST d)) .skip (clr Y))))

variable {Y : Lay} {F : Fx} {Zb KN KZ KB Kx Ki : ℕ} {CR : CRep}


end GY

end D11G

end IBC

end LinearQuerySynthesis
