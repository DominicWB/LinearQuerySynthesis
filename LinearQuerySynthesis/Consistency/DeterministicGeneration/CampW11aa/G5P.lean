import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.TabT
import LinearQuerySynthesis.Consistency.DeterministicGeneration.CampW11aa.PrmT

set_option autoImplicit false

/-!
# The generator of the odd-power table (`g5P`)

`g5P g b a` (registers from `b`, scratch array `a`, output array `g + 2`):
1. `prmM b`, `prmL b`: the numbers `m = fieldDeg n`, `2^m`, `2^{m+1}`, `4^{m+1}`, `m + 2`, `2m + 3`, `⌊m/2⌋`,
   `K = ⌊m/2⌋ + 1`, `2^K`, `2^n`, `L + 1`;
2. `xtabP a`: the exclusive-or table of `K`-bit chunks in array `a`;
3. `findT`: the modulus `findIrr m = modulus n` by the gcd test (`GF2.gcdTest`), into `b + 12`;
4. `tabT`: the bits of the odd powers `α_j^{2u+1}` into array `g + 2` (`envOdd`'s table `0`).
-/

namespace LinearQuerySynthesis

namespace IBC

namespace W11aa

open Exec Gen W1jB W1y

/-- **The generator of `D11G.envOdd`.** -/
def g5P (g b a : ℕ) : Prog := Prog.seqs [
  prmM b,
  prmL b,
  xtabP a (b + 9) (b + 30),
  findT a (b + 9) (b + 2) (b + 3) (b + 4) (b + 5) (b + 6) (b + 7) b (b + 40),
  .ins (.mov (.reg (b + 12)) (.reg (b + 40))),
  tabT a (b + 9) (b + 12) (b + 3) (b + 4) (b + 5) b (b + 2) (b + 11) (b + 10) (g + 2) (b + 110)]

end W11aa

end IBC

end LinearQuerySynthesis
