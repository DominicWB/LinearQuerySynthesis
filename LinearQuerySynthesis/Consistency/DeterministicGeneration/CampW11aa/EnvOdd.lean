import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampD11.StatementsGD

set_option autoImplicit false

/-!
# Odd-power table `envOdd` and irreducibility window `findIrr_window`

Definitions and helper lemma for the finite-field odd-powers generator (`g5_oddPowersA` and
`g5_oddPowersA_fits`, Appendix H.5, “Decoding at the requested depth”).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace D11G

open Exec Gen SLC Refined Refined.XC RandomSubcubic Refined.GenS Refined.Bin F1bW1i W1k D12

/-- The table of the bits of the odd powers of the labels: entry `(j L' + u) m + h` is bit `h` of
`α_j^{2u+1}`, `α_j = DecC.lab n j`, for `j < N`, `u < L' = L + 1`, `h < m` (`m = fieldDeg n`); the tables
`bn` of every decoder `AddrR.dP n p W i` are its restrictions (`j < s_{i+1}`, `u < L`). -/
def envOdd (n p : ℕ) : Env where
  en := fun _ => 0
  tz := fun t i =>
    if t = 0 ∧ i < 2 ^ n * (Prm.L n p + 1) * fieldDeg n then
      GFB.bz n (DecC.lab n (i / fieldDeg n / (Prm.L n p + 1)) ^ (2 * (i / fieldDeg n % (Prm.L n p + 1)) + 1))
        (i % fieldDeg n)
    else 0

/-- **The search window of `findIrr`** (proved from the package's `GF2.findIrr_spec`): the first irreducible of
degree `d` is found among the `2^d` monic candidates `2^d + t`, `t < 2^d`, so its search length is at most
`2^d = 2^m ≤ 2N` (Appendix H.5, “Decoding at the requested depth”: "Enumerate at most $2^m$ monic binary polynomials of degree $m$"). -/
theorem findIrr_window {d : ℕ} (hd : 1 ≤ d) : 2 ^ d ≤ Refined.GF2.findIrr d ∧ Refined.GF2.findIrr d < 2 ^ (d + 1) := by
  have h := (Refined.GF2.findIrr_spec hd).1
  exact ⟨Nat.lt_size.mp (by omega), Nat.size_le.mp (by omega)⟩

end D11G

end IBC

end LinearQuerySynthesis
