import LinearQuerySynthesis.RandomSubcubic.BHHLift
import LinearQuerySynthesis.RandomSubcubic.ScheduledBank
import LinearQuerySynthesis.Consistency.ClosedMixing

/-! # Theorem J.1 (historical diagnostic): bhh Corollary 7 and Lemma 3 interface -/

/-!
* `Published.pairGate`, `siteGate`, `walk`: the `G`-local random circuit of Brandão, Harrow and
  Horodecki (arXiv:1208.0692v4, Sec. II.C "Other Universal Sets of Gates") for an ARBITRARY finite
  family `G` of two-qubit matrices on `a` qubits.
* `Published.GateSet`: the three hypotheses of their Corollary 7 on `G`.
* `Published.IsApproxDesign`: their Definition 2.
* `Published.Corollary7`, `Published.Lemma3`, `Published.BHH`: the two cited statements.
* `Published.CliffordTUniversal`: the universality of `{H, T, T†, CNOT}` on two qubits (derived from
  single-qubit density `Cited.Boykin_Sec3` in `MixingBridge/CliffordT2Q.lean`, `cliffordTUniversal_of_boykin`).
* `Published.G11`: the eleven determinant-one slots of the package, as a family of two-qubit matrices.

No statement here is proved or assumed; the live mixing closure from `Cited.Boykin_Sec3`,
`Published.BourgainGamburd_Theorem1`, and `Published.BHH_Theorem5_Item1` is in `MixingBridge/MixingClosure.lean`.
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix MeasureTheory Channels TwirlChannel TwirlTrace

local instance (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-- Two qubits. -/
abbrev Two := Elem.St (Fin 2)

/-- A two-qubit matrix `g` on the wires `l` (first tensor factor) and `r` (second) of `a` qubits,
the identity on the other wires. -/
def pairGate {a : ℕ} (l r : Fin a) (g : Matrix Two Two ℂ) :
    Matrix (Elem.St (Fin a)) (Elem.St (Fin a)) ℂ :=
  Matrix.of fun x y =>
    if ∀ k, k ≠ l → k ≠ r → x k = y k then g ![x l, x r] ![y l, y r] else 0

/-- "the unitary `g_k` is applied to the two neighboring qudits `i` and `i+1`" (bhh, l. 733-735),
for the letter `j = i·m + k` with `i < a - 1` and `k < m`; in the basis-state numbering
`wordEquiv a` used by `PhysicalDesign.raw`. A letter with no edge is the identity. -/
def siteGate {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ) (a j : ℕ) :
    Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
  if h : j / m + 1 < a then
    (pairGate (⟨j / m, by omega⟩ : Fin a) ⟨j / m + 1, h⟩ (G (Fin.ofNat m j))).submatrix
      (wordEquiv a).symm (wordEquiv a).symm
  else 1

/-- All words of `g` letters over the `m (a-1)` (edge, generator) pairs: the support, with
multiplicity, of the `G`-local random circuit of length `g` on `a` qubits ("In each step of the walk
two indices `i, k` are chosen uniformly at random from `[n-1]` and `[m]`"). -/
def words (m a g : ℕ) : List (List ℕ) := Walk.wordSeeds (List.range (m * (a - 1))) g

/-- The matrix of each word; the first letter acts first. -/
def walk {m : ℕ} [NeZero m] (G : Fin m → Matrix Two Two ℂ) (a g : ℕ)
    (i : Fin (words m a g).length) : Matrix (Fin (2 ^ a)) (Fin (2 ^ a)) ℂ :=
  WalkPhase.product (siteGate G a) ((words m a g).get i)

/-- The hypotheses of bhh Corollary 7 on the gate set, at `d = 2`: "Let `G = {g_i}_{i=1}^m` be a
universal set of gates containing inverses, with each `g_i ∈ SU(d²)` composed of algebraic entries."
Historical transcription (omitting an injectivity field `Function.Injective G`, which `Published.GateSetSU`
includes when interpreting "a set of gates"). `universal` follows the source's
definition (arXiv:1208.0692v4, Sec. II.C, l. 722-729): "We say `G` is universal if the group generated
by it is dense in `U(d²)`, i.e. for every `g ∈ U(d²)` and for every `ε > 0` we can find a sequence
`(i_1, ..., i_L) ∈ [m]^L` such that `‖g - g_{i_1} ... g_{i_L}‖ ≤ ε`." Because `special` and `universal`
exclude each other via the determinant obstruction (`Published.gateSet_false`),
the class `GateSet` is empty regardless of injectivity; the `SU(4)` reading is `Published.GateSetSU`
(not a published statement). -/
structure GateSet {m : ℕ} (G : Fin m → Matrix Two Two ℂ) : Prop where
  /-- "each `g_i ∈ SU(d²)`" -/
  special : ∀ i, G i ∈ Matrix.specialUnitaryGroup Two ℂ
  /-- "containing inverses": `g⁻¹ ∈ G` whenever `g ∈ G` -/
  inverses : ∀ i, ∃ j, G j = (G i)ᴴ
  /-- "composed of algebraic entries" -/
  algebraic : ∀ i x y, IsAlgebraic ℚ (G i x y)
  /-- "for every `g` and for every `ε > 0` we can find a sequence `(i_1, ..., i_L) ∈ [m]^L` such
  that `‖g - g_{i_1} ... g_{i_L}‖ ≤ ε`", "for every `g ∈ U(d²)`" -/
  universal : ∀ V ∈ Matrix.unitaryGroup Two ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ w : List (Fin m), ‖V - (w.map G).prod‖ ≤ ε

variable {τ : Type} [Fintype τ] [DecidableEq τ]

/-- bhh Definition 2 for two `t`-copy maps: `(1-ε) Δ_Haar ⪯ Δ_ν ⪯ (1+ε) Δ_Haar`, where
`N₁ ⪯ N₂` iff `N₂ - N₁` is completely positive. -/
def IsApproxDesign {t : ℕ} (ΔH Δν : Space τ t →ₗ[ℂ] Space τ t) (ε : ℝ) : Prop :=
  IsCompletelyPositive (Δν - ((1 - ε : ℝ) : ℂ) • ΔH) ∧
  IsCompletelyPositive (((1 + ε : ℝ) : ℂ) • ΔH - Δν)

/-- `Δ_{μ_Haar,t}` on `q` dimensions, for a right-invariant Borel probability measure `μ` on the
unitary group (the Haar measure). -/
def haarTwirl (q t : ℕ) (μ : Measure (HaarMatrix.GroupM q)) [IsFiniteMeasure μ] :
    Space (Fin q) t →ₗ[ℂ] Space (Fin q) t :=
  lawTwirl μ (fun u : HaarMatrix.GroupM q => u.val) t (HaarMatrix.integral μ t)

/-- The published length of bhh Corollary 7, item 1, at `d = 2`:
`C n ⌈log_2(4t)⌉² t^5 t^{3.1/log 2} (n t log 2 + log(1/ε))`, `log` the natural logarithm
(`Nat.clog 2 (4t) = ⌈log_2(4t)⌉`). -/
def publishedLength (C : ℝ) (n t : ℕ) (ε : ℝ) : ℝ :=
  C * n * (Nat.clog 2 (4 * t) : ℝ) ^ 2 * (t : ℝ) ^ 5 * (t : ℝ) ^ ((3.1 : ℝ) / Real.log 2) *
    (n * t * Real.log 2 + Real.log (1 / ε))

/-- **bhh Corollary 7, item 1** (arXiv:1208.0692v2-v4), at `d = 2`: "Then there exists `C = C(G) > 0`
such that `G`-local random circuits of length `C n ⌈log_d(4t)⌉² t^5 t^{3.1/log(d)} (n t log(d) +
log(1/ε))` [form `ε`-approximate `t`-designs]." The predicate "form `ε`-approximate `t`-designs" is printed after item 2 only and is read for both
items. The real length is rounded up. The corollary prints no range relating `n` and `t` (the range
`⌈2.5 log_2(4t)⌉ ≤ n` of their Lemma 18 is in the proof, not in the statement), so none is assumed
here; `2 ≤ n` is the range in which the walk has an edge ("chosen uniformly at random from `[n-1]`"),
`0 < ε ≤ 1` and `1 ≤ t` the ranges in which the printed length is meaningful. The class of gate sets
is the source's (`GateSet`, universal in `U(d²)`). -/
def Corollary7 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : Fin m → Matrix Two Two ℂ), GateSet G →
    ∃ C : ℝ, 0 < C ∧ ∀ (n t : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ t → 0 < ε → ε ≤ 1 →
      ∀ (μ : Measure (HaarMatrix.GroupM (2 ^ n))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant],
        IsApproxDesign (haarTwirl (2 ^ n) t μ)
          (walkTwirl (walk G n ⌈publishedLength C n t ε⌉₊) t) ε

/-- **bhh Lemma 3, first sentence**: "If `ν` is an `ε`-approximate unitary `t`-design, then
`‖Δ_{μ_Haar,t} - Δ_{ν,t}‖_◇ ≤ 2ε`", for `ν` the uniform distribution on a finite indexed family of
unitaries (the only distributions the manuscript uses); `‖·‖_◇ = sup_d ‖· ⊗ id_d‖_{1→1}`. -/
def Lemma3 : Prop :=
  ∀ (q t : ℕ) (ι : Type) [Fintype ι] [Nonempty ι] (W : ι → Matrix (Fin q) (Fin q) ℂ),
    (∀ i, W i ∈ unitaryGroup (Fin q) ℂ) → ∀ ε : ℝ, 0 ≤ ε →
    ∀ (μ : Measure (HaarMatrix.GroupM q)) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant],
      IsApproxDesign (haarTwirl q t μ) (walkTwirl W t) ε →
      DiamondNormLE (haarTwirl q t μ - walkTwirl W t) (2 * ε)

/-- The published mixing estimate: Corollary 7 with Lemma 3 of Brandão, Harrow and Horodecki. -/
structure BHH : Prop where
  corollary7 : Corollary7
  lemma3 : Lemma3

/-- **Universality of Clifford+T on two qubits**, up to a scalar phase: every two-qubit unitary is
approximated by words in `H`, `T`, `T†` on either qubit and CNOT in either direction. In the live derivation (`MixingBridge/CliffordT2Q.lean`), `Published.cliffordTUniversal_of_boykin`
deduces this two-qubit universality from single-qubit Clifford+T density (`Cited.Boykin_Sec3`). -/
def CliffordTUniversal : Prop :=
  ∀ V ∈ unitaryGroup Two ℂ, ∀ ε : ℝ, 0 < ε →
    ∃ (w : List (Elem.EG (Fin 2))) (θ : ℝ),
      ‖V - Complex.exp ((θ : ℂ) * Complex.I) • UndoBasis.eval Elem.EG.mat w‖ ≤ ε

/-- The physical two-qubit matrix of slot `j`: `H`, `T`, `T†` on either site, CNOT either way, idle. -/
def slotMat (j : Fin 11) : Matrix Two Two ℂ :=
  match GateFields.localGate 2 (SampledCodes.slot j) with
  | some e => Elem.EG.mat e
  | none => 1

/-- The eleven determinant-one generators of the package. -/
def G11 (j : Fin 11) : Matrix Two Two ℂ := SlotTwirl.phaseSlot j • slotMat j

end
end LinearQuerySynthesis.RandomSubcubic.Published
