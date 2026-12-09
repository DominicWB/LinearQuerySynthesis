import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.LvExprs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1ge.Round

set_option autoImplicit false

/-!
The package's static analysis (`AE.lt_of_static`) at two scales:

* **small**: `T = vA2 n p = 1 + n + ⌈log₂(n + p + 3)⌉`, width `Zs = 256 vA2 + 2`, for everything the writers do per
  round and per entry of the round tables (every such number is below `2^{O(vA2)}`: `nRd ≤ 2^{16 v}`,
  `oRd ≤ 2^{36 v}`, `nE ≤ 2^{204 v}`, `oc ≤ 2^{214 v}`);
* **big**: `T = Tb n p = 2000 (n + p + 1)`, width `Zb = 2^20 Tb + 2`, for the numbers of the levels (some have
  `Θ(n + p)` bits) and the setup.

`caS`, `caB`: the bounds of the 29 registers of the block; `atomsOK_blk`, `atomsOK_lv`: the block meets them;
`ltS`, `ltB`: the widths; the static facts (`wf`, `mx`, `st`) by evaluation.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W1ge

open Exec Gen Gen.AE Gen.PrmC SLC Refined Refined.XC RandomSubcubic GenS Refined.Bin W1jB

/-! ### The bounds -/

/-- The small bounds of the 29 registers of the block (`T = vA2`). -/
def caS : List SB :=
  [(0, dInf, 214, 1), (1, 1, 1, 1), (0, dInf, 1, 1), (180, 1, 8, 1), (255, 0, 8, 0), (0, dInf, 20, 1),
   (180, 1, 8, 1), (0, dInf, 1, 1), (0, dInf, 1, 1), (0, dInf, 1, 1),
   (1, 1, 1, 1), (0, dInf, 1, 1), (180, 1, 8, 1), (0, 0, 0, 0), (255, 0, 8, 0), (180, 1, 8, 1),
   (0, dInf, 9, 1), (0, dInf, 1, 1), (0, dInf, 9, 1), (0, dInf, 1, 1), (0, 0, 0, 0),
   (0, dInf, 20, 1), (0, dInf, 214, 1), (0, dInf, 36, 1), (0, dInf, 36, 1), (0, dInf, 36, 1),
   (0, dInf, 20, 1), (0, dInf, 1, 1), (0, dInf, 16, 1)]

/-- The big bounds of the block of a level table (`T = Tb`; `p` and `y = i` polynomial). -/
def caB : List SB :=
  [(0, dInf, 214, 1), (1, 1, 1, 1), (1, 1, 1, 1), (180, 1, 8, 1), (255, 0, 8, 0), (1, 1, 1, 1),
   (180, 1, 8, 1), (0, dInf, 1, 1), (0, dInf, 1, 1), (0, dInf, 1, 1),
   (1, 1, 1, 1), (1, 1, 1, 1), (180, 1, 8, 1), (0, 0, 0, 0), (255, 0, 8, 0), (180, 1, 8, 1),
   (0, dInf, 9, 1), (0, dInf, 1, 1), (0, dInf, 9, 1), (0, dInf, 1, 1), (0, 0, 0, 0),
   (0, 0, 0, 0), (0, dInf, 214, 1), (0, dInf, 36, 1), (0, 0, 0, 0)]

/-- `[n, p, J, d₀]`, small. -/
def ca4 : List SB := [(1, 1, 1, 1), (0, dInf, 1, 1), (180, 1, 8, 1), (255, 0, 8, 0)]

/-- `[n, p, J, d₀]`, big. -/
def ca4b : List SB := [(1, 1, 1, 1), (1, 1, 1, 1), (1, 1, 1, 1), (255, 0, 8, 0)]

/-- The registers `n, p, J, d₀, y, i, X₀, X₁, X₂` (`amE`), small. -/
def ca9 : List SB := caS.drop 1

/-- The small width. -/
def Zs (n p : ℕ) : ℕ := 256 * vA2 n p + 2

/-- The big width. -/
def Zb (n p : ℕ) : ℕ := 1048576 * Prm.Tb n p + 2

ae_def zsE (n p : ℕ) : ([n, p, Prm.J n, Prm.d₀ n]) ↦ (256 * vA2 n p + 2)

/-! ### Static facts, by evaluation -/

set_option maxRecDepth 100000 in
theorem oc0E_st : oc0E.st ca4 = (37821, 1002, 199, 1) := by decide
set_option maxRecDepth 100000 in
theorem oc0E_wf : oc0E.wf 1 ca4 = true := by decide
set_option maxRecDepth 100000 in
theorem oc0E_mx : oc0E.mx ca4 ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem nrdE_st : nrdE.st caS = (12, 3001, 16, 1) := by decide
set_option maxRecDepth 100000 in
theorem nEE_st : nEE.st caS = (9837, 1001, 204, 1) := by decide
set_option maxRecDepth 100000 in
theorem small_wf : ttE.wf 1 caS && nrdE.wf 1 caS && addE.wf 1 caS && incE.wf 1 caS && cpyE.wf 1 caS &&
    lp1E.wf 1 caS && wfL 1 caS uE && rdI.wf 1 caS && rdJ.wf 1 caS && rdUpd.wf 1 caS && rd2E.wf 1 caS &&
    rd3E.wf 1 caS && rd4E.wf 1 caS && lvI.wf 1 caS && lvJ.wf 1 caS && lvUpd.wf 1 caS &&
    (AE.atom 0).wf 1 caS && nEE.wf 1 caS && nrdE.wf 1 caS && wfL 1 ca9 amE = true := by decide
set_option maxRecDepth 100000 in
theorem small_mx : ttE.mx caS ≤ 256 ∧ nrdE.mx caS ≤ 256 ∧ addE.mx caS ≤ 256 ∧ incE.mx caS ≤ 256 ∧
    cpyE.mx caS ≤ 256 ∧ lp1E.mx caS ≤ 256 ∧ mxL caS uE ≤ 256 ∧ rdI.mx caS ≤ 256 ∧ rdJ.mx caS ≤ 256 ∧
    rdUpd.mx caS ≤ 256 ∧ rd2E.mx caS ≤ 256 ∧ rd3E.mx caS ≤ 256 ∧ rd4E.mx caS ≤ 256 ∧ lvI.mx caS ≤ 256 ∧
    lvJ.mx caS ≤ 256 ∧ lvUpd.mx caS ≤ 256 ∧ (AE.atom 0).mx caS ≤ 256 ∧ mxL ca9 amE ≤ 256 := by decide
set_option maxRecDepth 100000 in
theorem big_wf : zsE.wf 1 ca4b && rdLen.wf 1 ca4b && lvLen.wf 1 ca4b && wfL 1 caB lvE = true := by decide
set_option maxRecDepth 100000 in
theorem big_mx : zsE.mx ca4b ≤ 1048576 ∧ rdLen.mx ca4b ≤ 1048576 ∧ lvLen.mx ca4b ≤ 1048576 ∧
    mxL caB lvE ≤ 1048576 := by decide
set_option maxRecDepth 100000 in
theorem gE_small : wfL 1 ca4 gE = true ∧ mxL ca4 gE ≤ 256 := by decide

end W1ge

end IBC

end LinearQuerySynthesis
