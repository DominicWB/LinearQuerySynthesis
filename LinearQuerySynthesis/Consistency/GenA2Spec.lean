import LinearQuerySynthesis.Consistency.GenA2Chain
import LinearQuerySynthesis.Consistency.GenA2ExStgW5
import LinearQuerySynthesis.Consistency.GenA2ExCntS
import LinearQuerySynthesis.Consistency.GenA2ExTrmW5
import LinearQuerySynthesis.Consistency.GenA2ExCmpW

/-! # Theorem A.2, explicit chain: the level specification with explicit witnesses -/

/-!
`LevelSpecXW … ab R RW WR WP idxEq rw₀ E hw lw e eo` is the package's `RS.LevelSpecXEI`
(`Consistency/AddressWires.lean:174`) with the register types, the index map, the clean rest, the
encoding, the history and local-field wires and the two circuits (`e` with the reference prepared,
`eo` with the cores of the transforms) as parameters instead of existential witnesses, and with
reference coefficients `ab` in place of `RefP.abR r (estar L)`. Only the logical objects (the word
circuit `c`, its words `wd`, the history `hist` and the local fields `loc`) stay existential: they
are not part of the written circuit.
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

open Matrix SLC Elem PrepX PrepG PrepGW CoefG Bin WireA

section Spec

variable (J L nR K₁ q Kh r β : ℕ) (F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)) (d₀ : ℕ)
  (hd0 : 1 ≤ d₀) (s : ℕ → ℕ)
  (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The level specification in elementary gates for given circuits** (`LevelSpecXEI` with explicit
witnesses): some word circuit `c` with the words, history and local fields of level `i` is within
`α` of every good unitary, is implemented within `ε` by `e`, `e` is `eo` with the reference
`prefX r L ab` prepared, and the counts, the clean code of the port `0` and the distinctness of the
history wires hold. -/
def LevelSpecXW (i d : ℕ) (α : ℝ) (good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop)
    (ε : ℝ) (wR wP gC gO : ℕ) (ab : Fin (estar L) → ℤ × ℤ) (R RW WR WP : Type) [Fintype R]
    [DecidableEq R] [Fintype WR] [DecidableEq WR] [Fintype WP] [DecidableEq WP]
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW) (E : Enc R WR) (hw : ℕ → GridQ.GW L nR → WR)
    (lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR)
    (e eo : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L)))) :
    Prop :=
  ∃ (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) R)
    (wd : Bin.EvalTree L nR d₀ s i → Fin (J + 1) × Fin 8 → R → Fin (K₁ + CoefW.KW q Kh r β) → ZMod 2)
    (hist : R → ℕ → BGrid L nR) (loc : Fin (J + 1) × Fin 8 → R → LocX K₁ (2 ^ q)),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
    (∀ t y, (t.1 : ℕ) ≤ i → (loc t y).1 < 2 ^ K₁ ∧ (loc t y).2.1 < 2 ^ K₁ ∧
      (loc t y).2.2.1 < 2 ^ K₁) ∧
    (∀ o t y, (t.1 : ℕ) ≤ i → wd o t y = OW.wordW F L nR K₁ d₀ hd0 s RR (hist y) (loc t y).1
      (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 i o) ∧
    (∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o, good U o →
      ‖(Matrix.of fun a a' => c.evalW (wd o) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α) ∧
    (∀ y l g, 1 ≤ l → l ≤ i → E.enc y (hw l g) = (GridQ.bgEnc L nR).enc (hist y l) g) ∧
    (∀ t y u, (t.1 : ℕ) ≤ i → locBit K₁ q (loc t y) u = (lw t u).elim 0 (E.enc y)) ∧
    (∃ ε', ε' ≤ ε ∧ WImpl (encPool E (WP ⊕ QA r L)) e c ε') ∧
    Fintype.card WR ≤ wR ∧ Fintype.card (WP ⊕ QA r L) ≤ wP ∧ EOps.gates e ≤ gC ∧
    RefC.RefRel (prefX r L ab WR WP) e eo ∧ EOps.gates eo ≤ gO ∧
    (∀ a : Fin d, (a : ℕ) = 0 → E.enc (idxEq.symm (Sum.inl a, rw₀)) = 0) ∧
    (∀ l l' g g', 1 ≤ l → l ≤ i → 1 ≤ l' → l' ≤ i → hw l g = hw l' g' → l = l' ∧ g = g')

end Spec

section Mono

variable {J L nR K₁ q Kh r β : ℕ} {F : PrepFam (CoefW.KW q Kh r β) (2 ^ q) (2 ^ β)} {d₀ : ℕ}
  {hd0 : 1 ≤ d₀} {s : ℕ → ℕ}
  {RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k))}

/-- **Weakening the errors and the counts** (`LevelSpecXEI.mono`). -/
theorem LevelSpecXW.mono {i d : ℕ} {α α' ε ε' : ℝ} {wR wR' wP wP' gC gC' gO gO' : ℕ}
    {good : Matrix (Fin d) (Fin d) ℂ → Bin.EvalTree L nR d₀ s i → Prop}
    {ab : Fin (estar L) → ℤ × ℤ} {R RW WR WP : Type} [Fintype R] [DecidableEq R] [Fintype WR]
    [DecidableEq WR] [Fintype WP] [DecidableEq WP] {idxEq : R ≃ (Fin d ⊕ Fin L) × RW} {rw₀ : RW}
    {E : Enc R WR} {hw : ℕ → GridQ.GW L nR → WR}
    {lw : Fin (J + 1) × Fin 8 → Fin (4 * K₁ + q) → Option WR}
    {e eo : List (EOp (Fin (J + 1) × Fin 8) (K₁ + CoefW.KW q Kh r β) (WR ⊕ (WP ⊕ QA r L)))}
    (h : LevelSpecXW J L nR K₁ q Kh r β F d₀ hd0 s RR i d α good ε wR wP gC gO ab R RW WR WP idxEq
      rw₀ E hw lw e eo) (hα : α ≤ α')
    (hε : ε ≤ ε') (hwR : wR ≤ wR') (hwP : wP ≤ wP') (hgC : gC ≤ gC') (hgO : gO ≤ gO') :
    LevelSpecXW J L nR K₁ q Kh r β F d₀ hd0 s RR i d α' good ε' wR' wP' gC' gO' ab R RW WR WP idxEq
      rw₀ E hw lw e eo := by
  obtain ⟨c, wd, hist, loc, h1, h2, h3, h0, h4, h5, h6, h7, ⟨ε₀, hε₀, he⟩, h8, h9, h10, hR, hO,
    h11, h12⟩ := h
  exact ⟨c, wd, hist, loc, h1, h2, h3, h0, h4, fun U hU o ho => (h5 U hU o ho).trans hα, h6, h7,
    ⟨ε₀, hε₀.trans hε, he⟩, h8.trans hwR, h9.trans hwP, h10.trans hgC, hR, hO.trans hgO, h11, h12⟩

end Mono

end GenA2

end RS

end Refined

end LinearQuerySynthesis
