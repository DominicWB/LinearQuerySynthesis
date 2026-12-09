import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.REIte
import LinearQuerySynthesis.Consistency.Generation.Camp.W12c.C.RELet
import LinearQuerySynthesis.Consistency.Generation.Camp.W12i.C.XPBase
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11af.LoopY
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YCM
import LinearQuerySynthesis.Consistency.DeterministicGeneration.Camp.W11d.YTmpl
import LinearQuerySynthesis.Consistency.Generation.Camp.W12b.EVC2
import LinearQuerySynthesis.Consistency.Generation.Camp.W1i.Stmt
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Defs
import LinearQuerySynthesis.Consistency.Generation.Camp.W1l.Loop

set_option autoImplicit false

/-!
# The program nodes and the branch of the Boolean-block compiler

The XP nodes (`C/XPBase`, `XPOfFn`, `XPLoop`, `XPLet`) and its branch `C/XTIte`, for the compile state with the
cache and the specifications `YTSpecY`, `YPSpecY` (no counted part: every template number the node evaluates
costs `≤ szNE · cB Z`, `NE.cost_le` with `ne_ob_le_sz`, inside the node's traffic):

* Local traffic and size bounds (`trafficY_app`, `trafficY_let`, `trafficY_br`, `ne_costY`, `loop_costY`,
 `KX_ge`); the node specifications `yt_specY` and `yp_specY` are proved downstream in `NewDH/BNodes.lean`.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

namespace GY

open Exec Gen SLC Refined Refined.XC RandomSubcubic F1bW1i F1bW1l F1bW1l.TwoW Refined.YGen

variable {Y : Lay} {F : Fx} {Zb KN KZ KB Kx : ℕ} {CR : CRep} {lc : LeafC}

/-!  ## Arithmetic (the private `traffic_app`, `traffic_let`, `traffic_br`) -/

theorem trafficY_app : type_of% @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_app :=
  @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_app

theorem trafficY_let : type_of% @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_let :=
  @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_let

theorem trafficY_br : type_of% @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_br :=
  @_root_.LinearQuerySynthesis.IBC.F1bW1l.TwoW.traffic_br

/-- **A number template evaluated at the index width costs at most its size** (no counted part). -/
theorem ne_costY {E : Env} {ctx : List ℕ} {Z : ℕ} (m : NE) (hm : m.Lt E ctx Z) :
    (m.evalC E ctx).cost ≤ szNE m * cB Z :=
  (NE.cost_le E ctx m hm).trans (Nat.mul_le_mul_right _ (D12.W12b.ne_ob_le_sz m))

theorem one_le_szYT : ∀ x : YT, 1 ≤ szYT x := by intro x; cases x <;> simp [szYT]

theorem one_le_szYP : ∀ q : YP, 1 ≤ szYP q := by intro q; cases q <;> simp [szYP]

theorem KX_ge (KN KZ KB : ℕ) : 2 * (KN + 1) + 26 ≤ KX KN KZ KB := by unfold KX; omega

/-! ## The program nodes -/


/-- The cost of a loop node from the loop step (`loopPY_spec`), the body charges `Cb`, `Sb` uniform. -/
theorem loop_costY (Kx KN A Q M V mob o G I W P c Ev Bs Bt Zc : ℕ) (hK1 : 9 ≤ Kx) (hK2 : 2 * (KN + 1) + 18 ≤ Kx)
    (hMV : M ≤ V) (hcP : c ≤ P) (hEv : Ev ≤ A * c) (hBs : Bs ≤ Kx * (A + Q + 1) * Bt * Zc) :
    Ev + Bs + Kx * (M * (Q * (o + 1)) + G + I * (W + 1)) * P + (2 * KN * A + 18 + 9 * M) * c ≤
      Kx * (A + Q + 1) * Bt * Zc + Kx * ((A + Q + 1) * (mob + V * (o + 1) + 1) + G + I * (W + 1)) * P := by
  have ha := loop_arith (K := Kx) (KN := KN + 1) (A := A) (Q := Q) (M := M) (V := V) (mob := mob) (o := o) (G := G)
    (I := I) (W := W) (P := P) (c := c) hK1 hK2 hMV hcP
  have e : (2 * (KN + 1) * A + 18 + 9 * M) * c = (2 * KN * A + 18 + 9 * M) * c + A * c + A * c := by ring
  omega


end GY

end D11G

end IBC

end LinearQuerySynthesis
