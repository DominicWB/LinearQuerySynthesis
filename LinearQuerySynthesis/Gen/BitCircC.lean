/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.Gen.AsmCost
import LinearQuerySynthesis.Gen.CompileCost
import LinearQuerySynthesis.CircuitSynthesis

/-!
# Counted generation: the Boolean circuit of one oracle bit

* **`bitCircC`**: the counted generator of the Boolean circuit `Prm.bitCirc U_in` — the counted assembly of the
  program `oprog4` from its blocks (`AsmT.oprog4C`), the counted compiler to a word program (`letsProgC`) and the
  counted circuit of the word program (`wcircC`).
* **`bitCircC_val`**: it emits `Prm.bitCirc U_in`.
* **`bitCircC_cost_le`**: its cost is at most `asmOps · cB Z + (letsSize P + |P|) · cB Z
  + (W + 1 + n_X (W + 1) + 25 (W + 1)² |prog| + 4) · cB Z_c` (`P = oprog4`, `prog` its word program, `W = W₄`,
  `n_X = widthX`), when the parameters of the blocks are at most `M` (`AsmT.Bnds`), `64 M³ < 2^Z`, and the wire
  numbers, registers, constants and shifts of the compilation are within `Z`, `Z_c` bits.

The parameters of the blocks (the numbers and tables of their environments) are taken as given here; their counted
computation is a separate stage.
-/

namespace LinearQuerySynthesis

namespace Gen

open Exec SLC SLC.WExp FbC Prm

variable (n p : ℕ)

/-- **The counted generator of the Boolean circuit of one oracle bit**, the parameters of the blocks given. -/
def bitCircC (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) : Cnt (List Gt) := do
  let es ← AsmT.oprog4C n p (wJ4 n p) (eJ4 n p) Uin
  let prog ← letsProgC (widthX n p) es
  wcircC (wJ4 n p) (widthX n p) prog

/-- **The counted generator emits the circuit.** -/
theorem bitCircC_val (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) :
    (bitCircC n p Uin).val = bitCirc n p Uin := by
  simp only [bitCircC, val_bind, AsmT.oprog4C_val, letsProgC_val, wcircC_val, bitCirc]

/-- **The cost of the counted generator**, the parameters of the blocks at most `M` and the compilation within
`Z`, `Z_c` bits. -/
theorem bitCircC_cost_le (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (inExp n p))) {M Z Zc D : ℕ}
    (hM : 1 ≤ M) (hZ1 : 1 ≤ Z) (h : 64 * M ^ 3 < 2 ^ Z)
    (hB : AsmT.Bnds n p (wJ4 n p) (eJ4 n p) Uin M D) (hZ : Z ≤ Zc) (hWc : wJ4 n p + 2 ≤ Zc)
    (hW1 : wJ4 n p + 1 < 2 ^ Z)
    (hS : widthX n p + letsSize (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) < 2 ^ Z)
    (hL : widthX n p + (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length < 2 ^ Z)
    (hk : widthX n p * wJ4 n p + 2 + (SLC.comp (wJ4 n p) (widthX n p * wJ4 n p) (widthX n p * wJ4 n p + 1)
      (widthX n p * wJ4 n p + 2) (inWords (wJ4 n p)) (widthX n p)
      (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin))).1.length < 2 ^ Z)
    (hn : widthX n p + (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin)).length < 2 ^ Z)
    (hs : ∀ ins ∈ letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin), insSmall Z Zc ins) :
    (bitCircC n p Uin).cost ≤
      AsmT.asmOps n p (wJ4 n p) (eJ4 n p) D * cB Z +
        (letsSize (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) + (oprog4 n p (wJ4 n p) (eJ4 n p) Uin).length) * cB Z +
        (wJ4 n p + 1 + widthX n p * (wJ4 n p + 1) +
          (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin)).length * (25 * (wJ4 n p + 1) ^ 2) + 4) *
          cB Zc := by
  have h1 := AsmT.oprog4C_cost_le hM hZ1 h hB
  have h2 := letsProgC_cost_le (Z := Z) (nIn := widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin) hS hL
  have h3 := wcircC_cost_le (Z := Z) (W := wJ4 n p) (nIn := widthX n p) (Zc := Zc)
    (letsProg (widthX n p) (oprog4 n p (wJ4 n p) (eJ4 n p) Uin)) hZ hWc hW1 hk hn hs
  simp only [bitCircC, cost_bind, AsmT.oprog4C_val, letsProgC_val]
  omega

end Gen

end LinearQuerySynthesis
