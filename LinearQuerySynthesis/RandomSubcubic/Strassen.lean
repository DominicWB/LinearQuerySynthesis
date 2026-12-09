import LinearQuerySynthesis.RandomSubcubic.Bilinear

/-!
# Concrete rank-seven example

Checks all coefficients of the standard two-by-two Strassen formula by Lean's
kernel reduction. This gives an unconditional instance of the integer
recursion; its exponent is log₂ 7, not the newer all-fields exponent.
-/

namespace LinearQuerySynthesis.RandomSubcubic.Strassen

open Bilinear

def formula : Scheme 2 7 where
  den := 1
  den_pos := by decide
  left t i j := match t.val, i.val, j.val with
    | 0,0,0 | 0,1,1 | 1,1,0 | 1,1,1 | 2,0,0 | 3,1,1 | 4,0,0 | 4,0,1
    | 5,1,0 | 6,0,1 => 1
    | 5,0,0 | 6,1,1 => -1
    | _,_,_ => 0
  right t i j := match t.val, i.val, j.val with
    | 0,0,0 | 0,1,1 | 1,0,0 | 2,0,1 | 3,1,0 | 4,1,1 | 5,0,0 | 5,0,1
    | 6,1,0 | 6,1,1 => 1
    | 2,1,1 | 3,0,0 => -1
    | _,_,_ => 0
  out i j t := match i.val, j.val, t.val with
    | 0,0,0 | 0,0,3 | 0,0,6 | 0,1,2 | 0,1,4 | 1,0,1 | 1,0,3 | 1,1,0 | 1,1,2
    | 1,1,5 => 1
    | 0,0,4 | 1,1,1 => -1
    | _,_,_ => 0

theorem certificate : TensorCertificate formula := by
  unfold TensorCertificate
  decide +kernel

theorem exact_product (h : Nat) (a b : Mat (Digits 2 h)) (i j : Digits 2 h) :
    fast formula h a b i j = mul 2 h a b i j := by
  rw [fast_eq_scaled_mul _ (base_of_certificate _ certificate)]
  change (1 : Int) ^ h * _ = _
  rw [Int.one_pow, Int.one_mul]

end LinearQuerySynthesis.RandomSubcubic.Strassen
