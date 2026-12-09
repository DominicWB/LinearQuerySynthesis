import LinearQuerySynthesis.Consistency.UniformQGen.TW5.EcTop

set_option autoImplicit false

/-!
`codeZ_eq`: at the parameters of an `AP` (and `S = 2 K + KW + q + r + 3`), the code `codeZ` the builder
writes is the code `codeN` of the address computation.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace TW5

open Refined.RS.GenA2

theorem kind_bit (k d : ℕ) (hd : d < 3) : k / ((d * d + d + 2) / 2) % 2 = k / 2 ^ d % 2 := by
  interval_cases d <;> rfl

theorem codeZ_eq (P : AP) {S : ℕ} (hS : S = 2 * P.K + P.KW + P.q + P.r + 3) (j k a : ℕ) :
    codeZ P.J P.jW P.cE P.K P.q P.KW P.G S j k a = codeN P j k a := by
  unfold codeZ codeQ codeN
  by_cases h1 : a < P.jW
  · simp only [h1, ite_true]
  by_cases h2 : a < P.jW + 3
  · simp only [h1, h2, ite_true, ite_false]
    exact kind_bit k (a - P.jW) (by omega)
  simp only [h1, h2, ite_false]
  by_cases hj : j = 0
  · subst hj
    simp only [e0Z, offZ, ite_true, Nat.sub_zero, Nat.sub_self, Nat.zero_mul, Nat.one_mul, Nat.add_zero,
      Nat.zero_add]
    unfold tw5_trmN
    split_ifs <;> simp only [Option.elim_some, Option.elim_none] <;> omega
  · simp only [e0Z, offZ, hj, ite_false, Nat.sub_zero, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    unfold stN fZ
    subst hS
    split_ifs <;> omega

end TW5

end LP

end IBC

end LinearQuerySynthesis

