import LinearQuerySynthesis.Consistency.UniformQGen.TW7.CfMath

/-!
`encCF (cfE n p)` is `[attAE r d, attBE r d]` followed by the Givens pairs `gvAE r d k, gvBE r d k`,
`k < d - 1` (`encCF_cfE`), at `r = rCh n p`, `d = Prm.d₀ n`; `cfI n p` writes the same list from the
integer forms of `CfMath` (`cfI_eq`).
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace CfT

open IBC.LP

theorem encCF_cfE (n p : ℕ) :
    encCF (cfE n p) = [attAE (rCh n p) (Prm.d₀ n), attBE (rCh n p) (Prm.d₀ n)] ++
      (List.range (Prm.d₀ n - 1)).flatMap fun k => [gvAE (rCh n p) (Prm.d₀ n) k, gvBE (rCh n p) (Prm.d₀ n) k] := by
  simp [encCF, cfE, List.flatMap_map]

/-- The Givens pair `k` over the integers. -/
def gvI (r d k : ℕ) : List ℤ :=
  [(2 * (Nat.sqrt (4 ^ (r + 4) / (d - k)) : ℤ) + 2 ^ 4) / (2 * 2 ^ 4),
    (2 * (Nat.sqrt ((d - k - 1) * 4 ^ (r + 4) / (d - k)) : ℤ) + 2 ^ 4) / (2 * 2 ^ 4)]

/-- **The integer reference**: the list the twin writes. -/
def cfI (n p : ℕ) : List ℤ :=
  [(2 * (cfX (rCh n p) (Prm.d₀ n) : ℤ) + 2 ^ (rCh n p + 40)) / (2 * 2 ^ (rCh n p + 40)),
    (2 * (Nat.sqrt (cfY2 (rCh n p) (Prm.d₀ n)) : ℤ) + 2 ^ 20) / (2 * 2 ^ 20)] ++
  (List.range (Prm.d₀ n - 1)).flatMap fun k => gvI (rCh n p) (Prm.d₀ n) k

theorem cfI_eq (n p : ℕ) : encCF (cfE n p) = cfI n p := by
  rw [encCF_cfE, cfI, attAE_eqI, attBE_eqI]
  congr 1
  apply List.flatMap_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [gvAE_eqI, gvBE_eqI _ _ _ (by omega)]
  rfl

end CfT

end GenA2

end RS

end Refined

end LinearQuerySynthesis

