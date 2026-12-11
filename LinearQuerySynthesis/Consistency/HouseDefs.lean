/- Definitions and lemmas for `LinearQuerySynthesis.Consistency.HouseDefs` (`HReg`, `hClean`, `zeroRefl`, `stepPerm`, `prepW`, `reflW`, ...). -/
import LinearQuerySynthesis.Consistency.HouseKill
import LinearQuerySynthesis.DenseState
import LinearQuerySynthesis.Refined.Coeffs
import LinearQuerySynthesis.Consistency.HouseQRDefs

/-! ## Proposition G.1: the Householder oracle circuit and the parameters (definitions) -/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate Kronecker

set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis

namespace Householder

open Matrix Exec

/-! Sections 1-2 (the definitions `refl`, `sqrtG`, `sgnQ`, `hhNu`, `hhPhase`, `QRState`, `qrStep`, `qrRun`, `qH`) are `Consistency/HouseQRDefs.lean`, imported here. -/


section Total

variable {X : Type*} [Fintype X] [DecidableEq X] {N : ℕ}


end Total

/-! ### 4. The circuit: one Boolean oracle, a reused work register (Appendix G.1, “Implementation and total error”) -/

section Circuit

open _root_.LinearQuerySynthesis.Dense

variable (N e : ℕ) [NeZero N]

/-- The register: a public step counter and the register of the two-query preparation of
Corollary D.2 (`Dense.Reg`), whose logical target is the data index. The same work register is used
by every reflection. -/
abbrev HReg : Type := Fin (N + 1) × Dense.Reg N e

/-- The clean register with data index `x` and step counter `0`. -/
def hClean (x : Fin N) : HReg N e := (0, pClean x)

/-- The reflection about the joint zero state `|0,0⟩` of the preparation register. -/
noncomputable def zeroRefl : Matrix (Dense.Reg N e) (Dense.Reg N e) ℂ :=
  1 - (2 : ℂ) • (ket (pClean (0 : Fin N)) * (ket (pClean (0 : Fin N)))ᴴ)

/-- The step counter advances by one (a fixed permutation gate). -/
def stepPerm : Equiv.Perm (HReg N e) := (Equiv.addRight (1 : Fin (N + 1))).prodCongr (Equiv.refl _)

/-- The preparation `P_v` of Corollary D.2 as a word circuit on the preparation register. -/
noncomputable def prepW : WCirc Bool (K₁ N + K₂ N e) (Dense.Reg N e) :=
  stdPrep (K₁ N) (K₂ N e) (Qn N e) (Bn e) (code N) false true

/-- **One reflection** (Eq. (G.6), `eq:housephysicalreflection`): advance the step counter, then
`P_v (I - 2|0,0⟩⟨0,0|) P_v†`, i.e. `P_v†`, the zero reflection, `P_v`; four lookups, whose words
depend on the step counter. -/
noncomputable def reflW : WCirc Bool (K₁ N + K₂ N e) (HReg N e) :=
  .seq (.gate (permMat (stepPerm N e)))
    (.seq (WCirc.lift (Equiv.refl _) (prepW N e).adj)
      (.seq (.gate (ctrl fun _ : Fin (N + 1) => zeroRefl N e))
        (WCirc.lift (Equiv.refl _) (prepW N e))))

/-- **The diagonal operation** (Appendix G.1, “Implementation and total error”): "loading the bits of its phase angle with one Boolean
query, rotating by that angle and erasing the bits with a second query". The record word of the
data index is loaded into the record slot, the phase `e^{2πik/B}` of its residue field is applied,
and the same lookup erases the word. -/
noncomputable def diagW : WCirc Bool (K₁ N + K₂ N e) (Dense.Reg N e) :=
  .seq (.look false lensLR)
    (.seq (.gate (ctrl fun c : PCtl (Fin N) (K₁ N) (K₂ N e) =>
        binPhase (Bn e) (kFld (K₂ N e) (Qn N e) (Bn e) c.2.2.1) •
          (1 : Matrix (Fin (Qn N e)) (Fin (Qn N e)) ℂ)))
      (.look false lensLR))

/-- `i` reflections in sequence. -/
noncomputable def reflLoop : ℕ → WCirc Bool (K₁ N + K₂ N e) (HReg N e)
  | 0 => .gate 1
  | i + 1 => .seq (reflLoop i) (reflW N e)

/-- **The Householder word circuit**: the diagonal operation at step `0`, then `N` reflections at
the steps `1, …, N` (the reflection `H_N` first, `H_1` last), and a last advance of the counter,
which returns it to `0`. Target-independent. -/
noncomputable def hhW : WCirc Bool (K₁ N + K₂ N e) (HReg N e) :=
  .seq (WCirc.lift (Equiv.refl _) (diagW N e))
    (.seq (reflLoop N e N) (.gate (permMat (stepPerm N e))))

/-- **The Householder oracle circuit**: every lookup compiled to one Boolean query. -/
noncomputable def hhCirc : OCirc (CAddr Bool (K₁ N + K₂ N e) (HReg N e)) Unit :=
  compile (hhW N e)

/-- **The words of the one Boolean oracle**: at step `0` the record word carrying the phase residue
`κ x` of the data index `x`; at step `σ ≥ 1` the two words of the preparation of the supplied unit
vector `y σ` (`Dense.words`). -/
def hhWords (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) (t : Bool)
    (r : HReg N e) : Fin (K₁ N + K₂ N e) → ZMod 2 :=
  if r.1 = 0 then
    Fin.append 0 (recCode (K₂ N e) (Qn N e) (Bn e) (0, 0, κ r.2.1.1))
  else Dense.words N e (y r.1) t r.2

/-- **The one Boolean oracle** of the construction. -/
def hhOracle (y : Fin (N + 1) → Fin N → QC) (κ : Fin N → Fin (Bn e)) :
    CAddr Bool (K₁ N + K₂ N e) (HReg N e) → ZMod 2 :=
  tagOracle (hhWords N e y κ)

/-- The clean embedding `J x = x ⊗ |0⟩_work` of Eq. (G.1b), on the compiled register. -/
def hhEmb : Matrix (CReg Bool (K₁ N + K₂ N e) (HReg N e)) (Fin N) ℂ :=
  basisEmb fun x => cleanPt (hClean N e x)




end Circuit

/-! ### 5. Proposition G.1: error, queries and qubits -/

section Main

open _root_.LinearQuerySynthesis.Dense

/-- The preparation accuracy: `e = p + n + 6`, so that `4N·2^{-e} ≤ ε/16`. -/
def hhE (n p : ℕ) : ℕ := p + n + 6

/-- The fixed-point working precision `t = p + 3n + 16` (`O(n + p)` bits, Proposition G.1), so that
`c_QR N² 2^{-t} ≤ ε/(64N)`. -/
def hhT (n p : ℕ) : ℕ := p + 3 * n + 16

/-- The supplied unit vector of step `σ ≥ 1`: the stored vector of the pivot `N - σ`, normalised
and rounded to `bIn` bits per coordinate as in `Dense.corollary_4_2`. -/
noncomputable def hhVecs (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC)
    (σ : Fin (2 ^ n + 1)) (x : Fin (2 ^ n)) : QC :=
  if h : (σ : ℕ) = 0 then 0 else
    let j : Fin (2 ^ n) := ⟨2 ^ n - (σ : ℕ), by have := σ.2; omega⟩
    let w : Fin (2 ^ n) → ℂ := fun i => QC.toC ((qrRun (hhT n p) Uin).V i j)
    roundC (bIn (2 ^ n) (hhE n p)) (w x / (Real.sqrt (∑ i, ‖w i‖ ^ 2) : ℂ))

/-- The supplied phase residues: those of the diagonal of the stored triangular factor. -/
def hhPhases (n p : ℕ) (Uin : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) QC) (x : Fin (2 ^ n)) :
    Fin (Bn (hhE n p)) :=
  Fin.ofNat (Bn (hhE n p)) (angleIdx (prec (hhE n p)) (bP (hhE n p)) ((qrRun (hhT n p) Uin).M x x))


end Main

end Householder

end LinearQuerySynthesis
