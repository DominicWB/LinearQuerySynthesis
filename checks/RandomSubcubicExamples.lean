import LinearQuerySynthesis.RandomSubcubic.Strassen
import LinearQuerySynthesis.RandomSubcubic.Pipeline
import LinearQuerySynthesis.RandomSubcubic.BilinearEmit

/-! Executable examples of signed operands, repeated proposals and missed tests.
The kernel-checked proofs in the library apply at arbitrary dimension. -/
open LinearQuerySynthesis.RandomSubcubic
open Pipeline
#guard firstPass (fun n : Nat => decide (n < 7)) [1,4,4,9,8] == some 9
#guard firstPass (fun n : Nat => decide (n < 7)) [1,4,4] == none
#guard (List.range 16).map (readWord 16 [1,2,3] 0) ==
  [1,2,3,1,2,3,1,2,3,1,2,3,1,2,3,1]

open Bilinear BilinearEmit
private def A : Refs 2 1 := xy 2 1
private def B : Refs 2 1 := fun i j => 4+xy 2 1 i j
private def inputs (i : Nat) : Int := ([-2,3,4,1,5,-1,-3,2] : List Int)[i]?.getD 0
private def result (i j : Fin 2) : Int :=
  execute (generate Strassen.formula 1 8 A B) inputs (outWire 2 7 1 8 (i,()) (j,()))
#guard [result 0 0, result 0 1, result 1 0, result 1 1] == [-19,8,17,-2]
