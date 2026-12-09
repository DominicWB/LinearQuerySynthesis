import LinearQuerySynthesis.RandomSubcubic.PublishedBit
import LinearQuerySynthesis.RandomSubcubic.WiredGridRound
import LinearQuerySynthesis.RandomSubcubic.WiredArrayCap
import LinearQuerySynthesis.RandomSubcubic.WiredTerminal

/-! Executable regression cases for the physical list and its binary encoding.
The inputs exercise both arms of a compiled node, a reused wire, and negative
rounding on the stored two's-complement bits. -/
open LinearQuerySynthesis LinearQuerySynthesis.SLC LinearQuerySynthesis.RandomSubcubic
private def step : WiredChain.Step := ⟨[],0,[1],[1]⟩
private def child : WiredChain.Circuit := ⟨[Gt.not 0],[1]⟩
private def node := WiredChain.node 2 step child
private def applyNode (flag x : ZMod 2) := Id.run do
  let cells := #[flag,x]
  let v := EvaluateBit.width 2 node.code.length
  let bytes := (ProductSerial.emit v node.code).val
  return (EvaluateBit.evaluate v node.code.length bytes cells).val
#guard applyNode 0 0 == 1
#guard applyNode 0 1 == 0
#guard applyNode 1 0 == 0
#guard applyNode 1 1 == 1

private def rawWord : Fin 3 → ℕ := fun i => [1,1,2][i.val]!
private def rawMask : Fin 3 → ℕ := fun i => 3+i.val
private def parity := ParityAnswer.finish 6 0 rawWord rawMask
private def applyParity (flag p q a b c : ZMod 2) :=
  let v := EvaluateBit.width 6 parity.length
  (EvaluateBit.evaluate v parity.length (ProductSerial.emit v parity).val #[flag,p,q,a,b,c]).val
#guard applyParity 1 1 1 1 1 1 == 1
#guard applyParity 1 1 1 1 1 0 == 0
#guard applyParity 0 1 1 1 1 1 == 0
private def before (j : ℕ) : ZMod 2 := if j=0 || j=2 || j=3 then 1 else 0
-- Word 1101 is -3. Halving floors to -2 (1110); doubling gives -6 (11010).
#guard numW before (WiredGridRound.output 1 0 4 4 [0,1,2,3]) == 14
#guard numW before (WiredGridRound.output 1 2 5 4 [0,1,2,3]) == 26

-- Both ±2 endpoints pass. A one-unit perturbation of either stored
-- numerator fails. These tests use ±6 as the integer cap.
#guard WiredOverflow.within (fun i => if i=0 then (-6:ℤ) else 6) 6 2
#guard !(WiredOverflow.within (fun _ => (-7:ℤ)) 6 1)
#guard !(WiredOverflow.within (fun _ => (7:ℤ)) 6 1)

-- Q=4; both masses one, so the total floor is 8. Lookup 1 is zero,
-- but lookup 2 returns a nonzero packed record for the second label.
private def overMass : Fin 2 → ℚ := fun _ => 1
#guard bitsNat (WiredTerminal.first 3 10 4 8 overMass (fun _ => 3) 2) == 0
#guard bitsNat (WiredTerminal.second 3 10 4 8 overMass (fun _ => 3) 2) != 0
