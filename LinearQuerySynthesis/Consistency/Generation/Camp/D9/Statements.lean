import LinearQuerySynthesis.Consistency.Generation.CampD10.Statements
import LinearQuerySynthesis.Consistency.PromiseAddrLeafW
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.OracleA
import LinearQuerySynthesis.Consistency.Generation.Camp.D9.ColBlkA

/-!
# Frozen interfaces of the amplitude-coefficient route inside assembly

Manuscript H.4 (`oracle_synthesis_10-12-26.tex:2588`: "Instead of an angle, store signed dyadics
$\widehat c_{\rm rot},\widehat s_{\rm rot}$ with $b_{\rm rot}$ fractional bits, errors at most $2^{-b_{\rm rot}}$ […] for the phase of a nonzero dyadic amplitude
they are its real and imaginary parts divided by its modulus"; l.2675; l.679: "We use a fixed default
phase when $a_x=0$"): the coefficient words of a record carry the phase coefficients of its amplitude
(`Coeffs.phaseCoeffs`); no binary angle, no angle bisection. The package's oracle
(`OW.oracleBitWire`) carries a residue `angleIdx` (an exact bisection, word length `Θ(b_B · prec)`),
which makes Eq. (A.9) fail for `WireM.oracleCircW` already from its terminal stage (`WireM.oracleCircW_not_table_one`, via `WireT.circT_length_ge`).
-/

open scoped Matrix Matrix.Norms.L2Operator Kronecker

set_option linter.unusedSectionVars false

namespace LinearQuerySynthesis

namespace Refined

/-! ## The slots -/

namespace WireBA

open SLC SLC.WExp XC Exec Bin WireB

variable (n p r : ℕ)

/-- **The terminal stage (`WireTA.circTA`) as a slot**: `WireTA.circTA` (no angle block, word length
`WireTA.WTA`), on the inputs of `WireT` (`WireT.src1`, `WireT.nT`). -/
def termSlotA : Slot :=
  ⟨WireTA.circTA n p r, WireT.src1 n p r, WireTA.WTA n p r, WireT.nT n p r,
    WireTA.outWA n p r (WireTA.outTA n p r)⟩

/-- **The column stage (`WireCA.circCA`) as a slot**: `WireCA.circCA` (no angle block, word length
`WireCA.WWA`), on the inputs of `WireC` (`WireC.srcC`, `WireC.nC`). -/
def colSlotA : Slot :=
  ⟨WireCA.circCA n p r, WireC.srcC n p r, WireCA.WWA n p r, WireC.nC n p r,
    WireCA.outWCA n p r (WireCA.outCA n p r)⟩

/-- The value of the terminal slot: the output word of `WireTA.GTA`. -/
noncomputable abbrev vTA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) : ℤ :=
  WireTA.GTA n p r Uin a (WireTA.outTA n p r)

/-- The value of the column slot: the output word of `WireCA.GCA`. -/
noncomputable abbrev vCA (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) (DyC (Prm.inExp n p)))
    (a : Fin (OW.width n p r) → ZMod 2) : ℤ :=
  WireCA.GCA n p r Uin a (WireCA.outCA n p r)





/-- `(n + p + 1)^3 ≤ S_{A.2}`. -/
theorem cube_le_SA2 : (n + p + 1) ^ 3 ≤ IBC.SA2 n p := by
  unfold IBC.SA2
  have h0 : n < 2 ^ n := Nat.lt_two_pow_self
  have h1 : n + p + 1 ≤ 2 ^ n + p := by omega
  have h2 : 1 ≤ (2 ^ n) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos n)
  calc (n + p + 1) ^ 3 = (n + p + 1) * (n + p + 1) ^ 2 := by ring
    _ ≤ (2 ^ n + p) * (n + p + 1) ^ 2 := Nat.mul_le_mul_right _ h1
    _ = 1 * ((2 ^ n + p) * (n + p + 1) ^ 2) := by ring
    _ ≤ (2 ^ n) ^ 2 * ((2 ^ n + p) * (n + p + 1) ^ 2) := Nat.mul_le_mul_right _ h2
    _ = (2 ^ n) ^ 2 * (2 ^ n + p) * (n + p + 1) ^ 2 := by ring




variable {n p r}






end WireBA

/-! ## The quantum side -/

namespace Bin

open Matrix PrepX Exec

section SpecA

variable (J L nR K₁ KW : ℕ) {Q B : ℕ} [NeZero Q] [NeZero B]
  (cw : RecT Q B → QC → Fin KW → ZMod 2) (d₀ : ℕ) (hd0 : 1 ≤ d₀)
  (s : ℕ → ℕ) (RR : (s k : ℕ) → BGrid L nR × (Fin (L + 1) × Fin k) → Recs (TgR L s (Fin k)))

/-- **The level specification with the amplitude-coefficient words** (`LevelSpecX`, the circuit of
Appendix H.4, subsec:binary-gates, `oracle_synthesis_10-12-26.tex:2583-2675`): the words `wd o am` are those of
`OWA.wordWA` for the evaluator output `o` and its amplitude companion `am`, and the compressed block
is within `α` of `U` whenever `good U o am`. -/
def LevelSpecXA (i d : ℕ) (α : ℝ)
    (good : Matrix (Fin d) (Fin d) ℂ → EvalTree L nR d₀ s i → AmpTree L nR d₀ s i → Prop) : Prop :=
  ∃ (R RW : Type) (_ : Fintype R) (_ : DecidableEq R) (_ : Fintype RW) (_ : DecidableEq RW)
    (idxEq : R ≃ (Fin d ⊕ Fin L) × RW) (rw₀ : RW) (c : WCirc (Fin (J + 1) × Fin 8) (K₁ + KW) R)
    (wd : EvalTree L nR d₀ s i → AmpTree L nR d₀ s i → Fin (J + 1) × Fin 8 → R →
      Fin (K₁ + KW) → ZMod 2)
    (hist : R → ℕ → BGrid L nR) (loc : Fin (J + 1) × Fin 8 → R → LocX K₁ Q),
    c.IsUnitary ∧ c.TagsIn (fun t => t.1.val ≤ i) ∧ c.queries = 26 * i + 106 ∧
    (∀ t y, (t.1 : ℕ) ≤ i → (loc t y).1 < 2 ^ K₁ ∧ (loc t y).2.1 < 2 ^ K₁ ∧
      (loc t y).2.2.1 < 2 ^ K₁) ∧
    (∀ o am t y, (t.1 : ℕ) ≤ i → wd o am t y = OWA.wordWA cw L nR K₁ d₀ hd0 s RR (hist y)
      (loc t y).1 (loc t y).2.1 (loc t y).2.2.1 (loc t y).2.2.2.1 (loc t y).2.2.2.2 t.2 t.1 i o am) ∧
    ∀ U ∈ unitaryGroup (Fin d) ℂ, ∀ o am, good U o am →
      ‖(Matrix.of fun a a' => c.evalW (wd o am) (idxEq.symm (Sum.inl a, rw₀))
        (idxEq.symm (Sum.inl a', rw₀))) - U‖ ≤ α

end SpecA

section TopA

variable (n p r : ℕ)


/-- **The top error with the residue term** (`top_err_le` plus `(L₂₆ + 128 J) θ_B`). PROVED. -/
theorem top_err_leA :
    ampLip 26 * (Prm.ν n p + (32 * (1 / 2 ^ r) + PrmB.thetaB n p)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) +
          (Prm.η n p + 8 * (32 * (1 / 2 ^ r) + PrmB.thetaB n p)))) ≤
      (1 / 2 : ℝ) ^ (p + 1) / 8 + (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
        (ampLip 26 + 128 * Prm.J n) * PrmB.thetaB n p := by
  have h := (Prm.ok n p).hacc
  have e : ampLip 26 * (Prm.ν n p + (32 * (1 / 2 ^ r) + PrmB.thetaB n p)) +
        Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) +
          (Prm.η n p + 8 * (32 * (1 / 2 ^ r) + PrmB.thetaB n p)))) =
      (ampLip 26 * Prm.ν n p + Prm.J n * (16 * ((1 / 2 : ℝ) ^ (2 * Prm.L n p) + Prm.η n p))) +
        (32 * ampLip 26 + 4096 * Prm.J n) * (1 / 2 ^ r) +
          (ampLip 26 + 128 * Prm.J n) * PrmB.thetaB n p := by ring
  rw [e]
  linarith


end TopA

end Bin

end Refined

end LinearQuerySynthesis

