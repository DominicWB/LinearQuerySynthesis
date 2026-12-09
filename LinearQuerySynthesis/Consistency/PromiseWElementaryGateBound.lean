import LinearQuerySynthesis.Consistency.PromiseBaseB
import LinearQuerySynthesis.Consistency.ElementaryGateBound
import LinearQuerySynthesis.Consistency.PromiseWElemMainEG

/-! # Input promise: `Consistency.ElementaryGateBound` re-threaded at the operator tolerance `tolW` (`_w`) -/

/-! ## Declarations -/

open scoped Matrix.Norms.L2Operator

open scoped Matrix Matrix.Norms.L2Operator Kronecker

namespace LinearQuerySynthesis

namespace Elem

open Matrix SLC

section Final

variable (n p : ℕ)

end Final

-- the statement of the endpoint (as in `Elem/MainEG.lean`) needs the larger limits
set_option synthInstance.maxSize 100000
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 400000

/--
 **Theorem A.1 in elementary gates with the compiled Boolean oracle, with the gate count of
Eq. (elementarygatebound).** `thm11_elementary_bit` with the gate count
`gatesE n p Lw ≤ 11·10⁹ (J+1)[(J+1) X + X²](b⁴ + Lw)` (`X = XE n p`, `b = bE n p`).
-/
theorem thm11_elementary_bit_ms_w (n p : ℕ) {wd : ℝ → List OG} {η : ℝ} (hwd : WordsOK wd η)
    {Lw : ℕ} (hwL : ∀ β, (wd β).length ≤ Lw) :
    ∃ (Wr : Type) (_ : Fintype Wr) (_ : DecidableEq Wr)
      (ops : List (EOp Unit 1 (CW Wr (Kq n p) (Aq n))))
      (dW : Fin n ↪ CW Wr (Kq n p) (Aq n)) (nIn Wd : ℕ) (eIn : Fin nIn ≃ Aq n ⊕ Wr)
      (adC : List Gt) (adO : Fin (awq n p) → ℕ),
      EOps.looks ops = 26 * Prm.J n + 106 ∧ Prm.J n ≤ 180 * n ∧
      Fintype.card (CW Wr (Kq n p) (Aq n)) ≤ widthE n p ∧
      EOps.gates ops ≤ 11000000000 *
        ((Prm.J n + 1) * ((Prm.J n + 1) * XE n p + XE n p ^ 2)) * (bE n p ^ 4 + Lw) ∧
      nIn ≤ widthE n p ∧ Wd = awq n p + 1 ∧ WF (nIn * Wd) adC ∧ adC.length ≤ convG nIn Wd ∧
      ∀ U : unitaryGroup (Fin (2 ^ n)) ℂ,
      ∀ Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)),
        (‖Exec.cm (Prm.inQC n p Uin) - (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)‖ ≤ Prm.tolW n p) →
        (WF (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin) ∧
          (Prm.bitCirc n p Uin).length ≤ 2 ^ 35 * (2 ^ n) ^ 4 * Prm.Tb n p ^ 13 ∧
          ∀ a : Fin (Prm.widthX n p) → ZMod 2,
            run (Prm.bitIn n p a) (Prm.widthX n p * Prm.wJ4 n p) (Prm.bitCirc n p Uin)
              (Prm.bitOut n p Uin) = Prm.oracleBitX n p Uin a) ∧
        Channels.HasDiscardedWorkspaceError
          ((EOps.eval (qWord (qOracle n p Wd eIn adC adO Uin)) ops).submatrix
              (dataSplit dW).symm (dataSplit dW).symm * basisEmb fun u : Fin (2 ^ n) =>
                (u, (0 : {x : CW Wr (Kq n p) (Aq n) // ∀ j, dW j ≠ x} → ZMod 2)))
          (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
          (4 * ((1 / 2 : ℝ) ^ (p + 1) / 8 + εE n p η)) := by
  obtain ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3, h4, h5⟩ :=
    thm11_elementary_bit_w (n := n) (p := p) hwd hwL
  exact ⟨Wr, i1, i2, ops, dW, nIn, Wd, eIn, adC, adO, h1, h2, h3,
    h4.trans (gatesE_le_ms n p Lw), h5⟩

end Elem

end LinearQuerySynthesis
