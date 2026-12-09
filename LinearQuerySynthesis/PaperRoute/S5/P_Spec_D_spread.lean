/-
Copyright (c) 2026 The LinearQuerySynthesis authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LinearQuerySynthesis.PaperRoute.S5.Build
import LinearQuerySynthesis.PaperRoute.S5.Probability

/-!
# Appendix F, Theorem F.1, block D: the signed Walsh spreading event

`Spec_D_spread` (`S5/Build.lean`) is the statement of `Prob.walsh_spread_unitary_M0`
(`S5/Probability.lean`), quoted. That lemma carries the paper's argument of the
manuscript: pad to `k' = 2^{⌈log₂ k⌉}` rows, `W = H_{k'} S_σ`; for a unit vector `x`,
`√k' (W x)_a` is a signed sum with squared magnitudes summing to one, so the real-sign tail bound
(from `cosh u ≤ e^{u²/2}`) applied to the real and imaginary parts gives
`Pr{√k' |(W x)_a| > t} ≤ 4 e^{-t²/4}`; a union bound over the at most `2^{b} k k'` triples
`(λ, j, a)` gives the event with `M₀ = 4 √B_λ` with probability at least `1 - δ`. The columns of
`pad · U_λ` are unit vectors because `U_λ` is unitary (`Prob.colNormSq_padRows_mul`).

This file only discharges the interface by that lemma; it adds no hypothesis.
-/

namespace LinearQuerySynthesis

namespace Sec6

open LinearQuerySynthesis.Gates

namespace Col

/-- **Block D** of Theorem F.1: the interface `Spec_D_spread` holds, by
`Prob.walsh_spread_unitary_M0`. -/
theorem Spec_D_spread_holds : Spec_D_spread :=
  fun _ _ hk _ hδ0 hδ1 U hU => Prob.walsh_spread_unitary_M0 hk hδ0 hδ1 U hU

end Col

end Sec6

end LinearQuerySynthesis
