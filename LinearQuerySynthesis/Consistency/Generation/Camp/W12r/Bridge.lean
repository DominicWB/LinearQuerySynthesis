import LinearQuerySynthesis.Consistency.Generation.Camp.W12l.BlocksV
import LinearQuerySynthesis.Consistency.Generation.Camp.W12r.Off

set_option autoImplicit false

/-! # `ChOffW` premise at the index width `vA2` (Theorem A.2) -/

namespace LinearQuerySynthesis

namespace IBC

namespace W12r

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12 Gen.PrmC W12f

/--  the flat offsets are `ChOff`. -/
theorem chOff_of_R {C : LvT.ChEnvs} {Z : ℕ} : ∀ i c, ChOffR C Z i c → W12l.ChOff C Z i c
  | 0, _, _ => trivial
  | i + 1, _, ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨h3, h4, h5, h6⟩, h1, h2, chOff_of_R i _ h7⟩

/--  `ChOff` is the flat offsets. -/
theorem chOffR_of_chOff {C : LvT.ChEnvs} {Z : ℕ} : ∀ i c, W12l.ChOff C Z i c → ChOffR C Z i c
  | 0, _, _ => trivial
  | i + 1, _, ⟨⟨h3, h4, h5, h6⟩, h1, h2, h7⟩ => ⟨h1, h2, h3, h4, h5, h6, chOffR_of_chOff i _ h7⟩

/--  **The chain offsets of the first stage at every width `Z ≥ 208 vA2`** (`ChOff`). -/
theorem chOff_A2_W (n p Z : ℕ) (hZ : 208 * vA2 n p ≤ Z) :
    W12l.ChOff (chCut n p) Z (Prm.J n) (WireP.oA n p (RS.rCh n p)) :=
  chOff_of_R _ _ (chOff_A2_le n p Z hZ)

/--  **the premise `ChOffW vA2`**: `∃ c, ∀ n p, ChOff (chCut n p) (c · vA2) (J n) oA`, with `c = 208`. -/
theorem chOffW_A2 : W12l.ChOffW vA2 :=
  ⟨208, fun n p => chOff_A2_W n p _ le_rfl⟩

end W12r

end IBC

end LinearQuerySynthesis

