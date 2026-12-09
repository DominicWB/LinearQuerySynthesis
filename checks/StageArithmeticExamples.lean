import LinearQuerySynthesis.RandomSubcubic.StageArithmetic
import LinearQuerySynthesis.RandomSubcubic.Strassen

open LinearQuerySynthesis.Exec LinearQuerySynthesis.RandomSubcubic
open StageArithmetic

private def sample (w : ℕ) (a : ℚ) : Candidate ℕ 1 1 :=
  ⟨w,QArr.ofMat (fun _ _ => QC.ofQ a), fun i j => match i,j with
    | .inl _, .inl _ => QC.ofQ w | _, _ => 0⟩
private def z : QArr 1 1 := QArr.ofMat 0
private def f := sample 99 0
private def kernel := ExactQArr.fastKernel Strassen.formula (by decide)
private def observe (xs : List (Candidate ℕ 1 1)) :=
  let ((opt, out), count) := stage kernel f xs z 4 2 8
  (opt, (out.get 0 0).re, count)
#guard observe [sample 1 (3/8),sample 7 (1/4),sample 9 0] == (some 7,7,20)
#guard observe [sample 1 (3/8)] == (none,99,10)
#guard observe [] == (none,99,5)
