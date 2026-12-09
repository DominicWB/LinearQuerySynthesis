import LinearQuerySynthesis.Consistency.ElemJ1Defs
import LinearQuerySynthesis.Consistency.FlaggedBoundF

/-! # Theorem J.1 in elementary gates: elementary level-induction interface (`TopSpecRE`, `TopSpecT`) -/

/-!
* `size C cut g`: the size of a configuration for the elementary counts (the bit widths of the
 record and label words, the grid and phase widths, the levels, the terminal dimension and rounds,
 the total walk length). It contains no dimension of an internal block (those are exponential).
* `TopSpecRE`: the top-level specification for `buildF C F cut length C.J`.
* `TopSpecT`: the top-level product at target accuracy `2^{-t}` with polynomial counts in
 `size + t`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix OracleRecords RecursiveSchedule RecordPrecision RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/-- **The size of a configuration** for the elementary counts. -/
def size (C : Config) (cut : ℕ) (g : ℕ → ℕ) : ℕ :=
  C.J + C.d₀ + C.L + C.K + C.K₁ + C.K₂ + C.Bbits + Nat.clog 2 C.Q + Nat.clog 2 C.prime +
    C.prec + C.rowBits + C.zBits + FixedTerminal.rounds cut + ∑ i ∈ Finset.range C.J, g i

/-- Auxiliary specification `TopSpecRE`. -/
def TopSpecRE (C : Config) [NeZero C.Q] {Kh bF : ℕ}
    (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2 ^ C.Bbits)) (cut : ℕ) (length : ℕ → ℕ) (ε : ℝ)
    (nR nP gc : ℕ) : Prop :=
  ∃ (WR WP : Type) (_ : Fintype WR) (_ : DecidableEq WR) (_ : Fintype WP) (_ : DecidableEq WP)
    (NE : Elem.NumEnc (RecursiveCircuitF.buildF C F cut length C.J).R WR)
    (_ : Elem.ChildIdx NE (RecursiveCircuitF.buildF C F cut length C.J).idx C.K₁) (cX : WR → ℕ)
    (e : List (Elem.EOp (Tag C) (C.K₁ + (C.K₂ + (Kh + bF))) (WR ⊕ WP))),
    (∀ y, Elem.wNum cX (NE.E.enc y) = ((RecursiveCircuitF.buildF C F cut length C.J).read y : ℕ)) ∧
      NE.E.enc (childPort (RecursiveCircuitF.buildF C F cut length C.J).idx
        (RecursiveCircuitF.buildF C F cut length C.J).z 0) = 0 ∧
      Elem.WImpl (NE.addClean WP).E e (RecursiveCircuitF.buildF C F cut length C.J).prog ε ∧
      Fintype.card WR ≤ nR ∧ Fintype.card WP ≤ nP ∧ Elem.EOps.gates e ≤ gc

/--
**top-level product at target accuracy `2^{-t}`.** There are `cW, kW` such that for all
`n, p, t` and every family of rotation words within `η_r ∈ (0, 1]` of length at most `Lw`, with
`η_r · cW (size + t + 1)^kW ≤ 2^{-t}`, at the public schedule (`final C₀ n p`, cutoff
`PublicDepth.cutoff`, walk lengths `ScheduledBank.steps`) some gate-field widths `Kh, bF` and a
preparation family `F` reading complete words give the top level of the flagged randomised
recursion (`buildF`) an elementary implementation with error `ε ≤ 2^{-t}`, at most `cW (size + t + 1)^kW`
gate-field, register and pool wires together and at most `cW (size + t + 1)^kW (Lw + 1)` elementary
gates.
-/
def TopSpecT (C₀ : ℕ) : Prop :=
  ∃ cW kW : ℕ, ∀ (n p t : ℕ) {wd : ℝ → List Elem.OG} {ηr : ℝ},
    Elem.WordsOK wd ηr → 0 < ηr → ηr ≤ 1 → ∀ {Lw : ℕ}, (∀ β, (wd β).length ≤ Lw) →
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let g := ScheduledBank.steps (scheduled C₀ n p) C₀
    ηr * ((cW * (size C PublicDepth.cutoff g + t + 1) ^ kW : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ t →
    ∃ (Kh bF nR nP gc : ℕ) (ε : ℝ) (F : PrepFam (C.K₂ + (Kh + bF)) C.Q (2 ^ C.Bbits)),
      RecursiveCircuitF.CompleteWords F ∧ ε ≤ (1 / 2 : ℝ) ^ t ∧
      Kh + bF + nR + nP ≤ cW * (size C PublicDepth.cutoff g + t + 1) ^ kW ∧
      gc ≤ cW * (size C PublicDepth.cutoff g + t + 1) ^ kW * (Lw + 1) ∧
      TopSpecRE C F PublicDepth.cutoff g ε nR nP gc

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
