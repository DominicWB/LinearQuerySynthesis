import LinearQuerySynthesis.Consistency.ElemJ1LevelRE
import LinearQuerySynthesis.Consistency.ElemJ1V5Iface

/-! # Theorem J.1 in elementary gates: the top level in the form `ElemJ1.TopSpecRE` -/

/-!
* `completeWords_of_heq`: a family equal to the elementary family `pp.famE` reads complete words
  (`CompleteWords`, the input hypothesis of `boundF`).
* **`topSpecRE_of_levels`**: proves `TopSpecRE` at the top level `J` (consumed by the polynomial resource bounds
  and elementary-synthesis theorem) from the level induction `levelSpecRE_chain_of`, with explicit error, wire, and
  gate counts at `i = J`, given the wrap interface `WrapImpl` at every level `< J`.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
noncomputable section
open Matrix OracleRecords Elem
attribute [local instance] RecursiveCircuit.nzDim RecursiveCircuit.nzD0

/-- A family equal to the elementary family `pp.famE` (configuration with the widths of `pp`)
reads complete record words. -/
theorem completeWords_of_heq (C : Config) (pp : PPar) (hK₂C : C.K₂ = pp.K₂) (hQC : C.Q = pp.Qn)
    (hBC : C.Bbits = pp.bB) (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    [NeZero C.Q] (F : PrepFam (C.K₂ + (pp.Kh + pp.b)) C.Q (2 ^ C.Bbits))
    (hF : HEq F (pp.famE hp hKh hb)) : CompleteWords F := by
  obtain ⟨J, d₀, pos, drop, L, K, K₁, K₂, Q, Bbits, prime, prec, rowBits, zBits, mixBits,
    testBits, tol⟩ := C
  dsimp only at hK₂C hQC hBC
  subst hK₂C hQC hBC
  obtain rfl := eq_of_heq hF
  exact fun _ => rfl

/-- **The top level of the flagged randomised recursion in elementary gates**
(`ElemJ1.TopSpecRE`) for a configuration with the gate-level widths of `pp` and a family equal to
the elementary family: error `tErr (tUnErr pp d₀ η_r) q + J (18 (L+1) qftErr(η_r, K) + 12 ε_P + εA)`
(`q = rounds cut`), `nRmaxR` register wires, `|TPool| + J (poolB + nA)` pool wires and
`trmB + J (stGB + gA)` gates. -/
theorem topSpecRE_of_levels (C : Config) [NeZero C.Q] (pp : PPar) (hK₁C : C.K₁ = pp.K₁)
    (hK₂C : C.K₂ = pp.K₂) (hQC : C.Q = pp.Qn) (hBC : C.Bbits = pp.bB)
    (hp : pp.OK) (hKh : flagH pp.Qn < 2 ^ pp.Kh) (hb : 2 ≤ pp.b)
    (F : PrepFam (C.K₂ + (pp.Kh + pp.b)) C.Q (2 ^ C.Bbits)) (hF : HEq F (pp.famE hp hKh hb))
    (hK : 0 < pp.K₁) {wd : ℝ → List OG} {ηr : ℝ} (hwd : WordsOK wd ηr) {Lw : ℕ}
    (hwL : ∀ β, (wd β).length ≤ Lw) {mb : ℕ} (hmb : C.L + 1 ≤ 2 ^ mb) (hmbK : mb ≤ pp.K₁)
    {Nmax : ℕ} (hDmax : ∀ i ≤ C.J, dim C i ≤ Nmax) (hK₁ : 2 * (C.L + 1) * Nmax ≤ 2 ^ pp.K₁)
    (hK' : Nmax + C.L ≤ 2 ^ pp.K₁) (cut : ℕ) (length : ℕ → ℕ) {nA gA : ℕ} {εA : ℝ}
    (hW : ∀ i < C.J, WrapImpl F length i (nRmaxR C pp mb) nA gA εA) :
    ElemJ1.TopSpecRE C F cut length
      (tErr (tUnErr pp C.d₀ ηr) (FixedTerminal.rounds cut) +
        C.J * (18 * ((C.L + 1) * qftErr ηr C.K) + 12 * pErrS pp ηr + εA))
      (nRmaxR C pp mb)
      (Fintype.card (TPool pp) + C.J * (poolB pp C.K C.L mb (nRmaxR C pp mb) + nA))
      (trmB pp C.d₀ Lw (FixedTerminal.rounds cut) +
        C.J * (stGB pp C.K C.L mb Lw (nRmaxR C pp mb) + gA)) :=
  levelSpecRE_chain_of C pp hK₁C hK₂C hQC hBC hp hKh hb F hF hK hwd hwL hmb hmbK hDmax hK₁ hK'
    cut length hW C.J le_rfl

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveCircuitF
