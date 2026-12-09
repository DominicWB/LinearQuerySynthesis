import LinearQuerySynthesis.Consistency.MixingU2
import LinearQuerySynthesis.Consistency.MixingU3
import LinearQuerySynthesis.Consistency.MixingU5
import LinearQuerySynthesis.Consistency.MixingU6

/-!
# Historical diagnostic route for Theorem J.1 mixing from `BHHSU` and `CliffordTUniversal`

Retains the diagnostic derivation of `ClosedMixing.MixingHolds` and the quantum endpoints of
Theorem J.1 from `BHHSU` (Brandão, Harrow and Horodecki Corollary 7 with universality read as
density in `SU(d²)` together with their Lemma 3) and `CliffordTUniversal`.
-/

/-!
## Live derivation pointer and summary of `mixing_of_designBound`

For the live manuscript derivation of `ScheduledBank.Mixing C₀` directly from
`Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`, and `Published.BHH_Theorem5_Item1`
(matching `oracle_synthesis_10-12-26.tex`, without using Corollary 7), see
`LinearQuerySynthesis/Consistency/MixingBridge/MixingClosure.lean`
(`Published.mixingHolds_of_published`).

* `mixing_of_designBound`: from the conclusion of Corollary 7 for the eleven-slot gate set `G11`
  (`DesignBound C`, assuming `⌈2.5 log₂(4t)⌉ ≤ n` and `2 ≤ n`), Lemma 3, and `G11 i ∈ SU(4)`,
  builds `ClosedMixing.MixingHolds` with `C₀ = ⌈C⌉` from the eleven-slot embedding (`siteGate_g11`), Haar absorption (`haar_absorbs`), walk monotonicity (`longer_walk`), and length/size bounds (`published_length_le`, `published_size`).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.Published
noncomputable section
open Matrix MeasureTheory Channels TwirlChannel TwirlTrace

local instance instMeasurableSpaceGroupMW6h (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) :=
  borel _
local instance instBorelSpaceGroupMW6h (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-! ## Small lemmas -/

/-- `‖A - B‖_◇ ≤ c` gives `‖B - A‖_◇ ≤ c` (bhh Lemma 3 bounds `Δ_Haar - Δ_ν`, the package's
`WalkInput` bounds `Δ_ν - Δ_Haar`). -/
theorem diamondNormLE_sub_comm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {A B : Matrix X X ℂ →ₗ[ℂ] Matrix Y Y ℂ} {c : ℝ} (h : DiamondNormLE (A - B) c) :
    DiamondNormLE (B - A) c := by
  intro R _ _ M
  have hneg : ampliation (B - A) R M =
      (-1 : Matrix (Y × R) (Y × R) ℂ) * ampliation (A - B) R M * 1 := by
    rw [ampliation_sub_ci1, ampliation_sub_ci1]
    simp
  have hm : ‖toOp (-1 : Matrix (Y × R) (Y × R) ℂ)‖ ≤ 1 := by
    rw [map_neg, toOp_one, norm_neg]
    exact ContinuousLinearMap.norm_id_le
  have h1 : ‖toOp (1 : Matrix (Y × R) (Y × R) ℂ)‖ ≤ 1 := by
    rw [toOp_one]
    exact ContinuousLinearMap.norm_id_le
  rw [hneg]
  calc traceNorm ((-1 : Matrix (Y × R) (Y × R) ℂ) * ampliation (A - B) R M * 1)
      ≤ 1 * traceNorm (ampliation (A - B) R M) * 1 := traceNorm_mul_mul_le_of_le _ hm h1
    _ ≤ c * traceNorm M := by simpa using h R M

/-- Every letter of a word of the walk law lies in the step list. -/
theorem mem_wordSeeds_letter {α : Type} {xs : List α} {g : ℕ} {w : List α}
    (hw : w ∈ Walk.wordSeeds xs g) {j : α} (hj : j ∈ w) : j ∈ xs := by
  induction g generalizing w with
  | zero =>
    have hw0 : w = [] := by simpa [Walk.wordSeeds] using hw
    simp [hw0] at hj
  | succ g ih =>
    obtain ⟨x, hx, hw'⟩ := List.mem_flatMap.mp hw
    obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hw'
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hx
    · exact ih hys hj

/-- The chronological product depends only on the letters of the word. -/
theorem product_congr_mem {α τ : Type} [Fintype τ] [DecidableEq τ] {A B : α → Matrix τ τ ℂ}
    (w : List α) (h : ∀ j ∈ w, A j = B j) : WalkPhase.product A w = WalkPhase.product B w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    show WalkPhase.product A xs * A x = WalkPhase.product B xs * B x
    rw [ih fun j hj => h j (by simp [hj]), h x (by simp)]

/-- A chronological product of unitaries is unitary. -/
theorem product_mem_unitaryGroup {α τ : Type} [Fintype τ] [DecidableEq τ] {A : α → Matrix τ τ ℂ}
    (w : List α) (h : ∀ j ∈ w, A j ∈ unitaryGroup τ ℂ) :
    WalkPhase.product A w ∈ unitaryGroup τ ℂ := by
  induction w with
  | nil => exact (unitaryGroup τ ℂ).one_mem
  | cons x xs ih =>
    show WalkPhase.product A xs * A x ∈ unitaryGroup τ ℂ
    exact (unitaryGroup τ ℂ).mul_mem (ih fun j hj => h j (by simp [hj])) (h x (by simp))

/-- The phase-adjusted one-letter matrix of slot `j` is unitary for every `a` and `j` (for in-range slots `j < 11 * (a - 1)`, the local slot gate has determinant `1` by `g11_special`). -/
theorem slotGate_mem_unitaryGroup (a j : ℕ) :
    SlotTwirl.phaseSlot (Fin.ofNat 11 j) • PhysicalDesign.raw a [SampledCodes.slot j] ∈
      unitaryGroup (Fin (2 ^ a)) ℂ := by
  have hraw : PhysicalDesign.raw a [SampledCodes.slot j] ∈ unitaryGroup (Fin (2 ^ a)) ℂ := by
    have he := UndoBasis.eval_unitary (gate := Elem.EG.mat)
      (fun e => Elem.EG.mat_mem_unitaryGroup e)
      ([SampledCodes.slot j].filterMap (GateFields.localGate a))
    dsimp only [PhysicalDesign.raw]
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose] at he ⊢
    rw [conjTranspose_submatrix, Matrix.submatrix_mul_equiv, he, Matrix.submatrix_one_equiv]
  have hc : SlotTwirl.phaseSlot (Fin.ofNat 11 j) * star (SlotTwirl.phaseSlot (Fin.ofNat 11 j)) = 1 :=
    SlotTwirl.phaseSlot_unit _
  rw [mem_unitaryGroup_iff] at hraw ⊢
  rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, hraw, smul_smul, hc, one_smul]

/-- The published walk of `G11` agrees word by word with the determinant-one slot walk consumed by
`BHHLift.walkInput` (applying `siteGate_g11` on each letter). -/
theorem walk_g11_eq (a g : ℕ) (i : Fin (words 11 a g).length) :
    walk G11 a g i = WalkPhase.product (fun j => SlotTwirl.phaseSlot (Fin.ofNat 11 j) •
      PhysicalDesign.raw a [SampledCodes.slot j]) ((words 11 a g).get i) := by
  unfold walk
  refine product_congr_mem _ fun j hj => ?_
  have hjr : j ∈ List.range (11 * (a - 1)) := mem_wordSeeds_letter (List.get_mem _ _) hj
  exact siteGate_g11 a j (List.mem_range.mp hjr)

/-- Each word matrix of the published walk of `G11` is unitary. -/
theorem walk_g11_mem_unitaryGroup (a g : ℕ) (i : Fin (words 11 a g).length) :
    walk G11 a g i ∈ unitaryGroup (Fin (2 ^ a)) ℂ := by
  rw [walk_g11_eq]
  exact product_mem_unitaryGroup _ fun j _ => slotGate_mem_unitaryGroup a j

/-- With at least two qubits the walk law has at least one word. -/
theorem words_length_pos {a : ℕ} (ha : 2 ≤ a) (g : ℕ) : 0 < (words 11 a g).length := by
  rw [words, Walk.wordSeeds_size, List.length_range]
  exact Nat.pow_pos (by omega)

/-- The twirl of the published walk of `G11` is the twirl in the form of `BHHLift.walkInput`. -/
theorem walkTwirl_walk_g11 (a g t : ℕ) :
    walkTwirl (walk G11 a g) t =
      walkTwirl (fun i : Fin (Walk.wordSeeds (List.range (11*(a-1))) g).length =>
        WalkPhase.product (fun j => SlotTwirl.phaseSlot (Fin.ofNat 11 j) •
          PhysicalDesign.raw a [SampledCodes.slot j])
          ((Walk.wordSeeds (List.range (11*(a-1))) g).get i)) t := by
  congr 1
  funext i
  exact walk_g11_eq a g i

/-! ## The chain -/

/-- **The conclusion of bhh Corollary 7, item 1, for the eleven-slot gate set `G11`** with constant
`C`, in its weakest form: both the range `2 ≤ n` (the walk has an edge) and the range
`⌈2.5 log₂(4t)⌉ ≤ n` of their Lemma 18 are assumed. It is exactly the conclusion of `Corollary7SU`
at `G11` (which assumes both ranges), and it follows from `Published.Corollary7` (the
historical Corollary 7 interface, which also assumes `2 ≤ n`) once `G11` is in the corollary's class of gate sets.
It is an intermediate notion for the historical diagnostic route, not a premise of the live endpoints in
`MixingBridge/MixingClosure.lean`. -/
def DesignBound (C : ℝ) : Prop :=
  ∀ (n t : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ t → 0 < ε → ε ≤ 1 →
    ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ n →
    ∀ (μ : Measure (HaarMatrix.GroupM (2 ^ n))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant],
      IsApproxDesign (haarTwirl (2 ^ n) t μ)
        (walkTwirl (walk G11 n ⌈publishedLength C n t ε⌉₊) t) ε

/-- **One admissible size (historical diagnostic route via BHH Lemma 3).** Taking `ε' = ξ/4` and
applying `Lemma3` converts the design bound into diamond error at most `2ε' = ξ/2 ≤ ξ` (the live
derivation in `MixingBridge/MixingClosure.lean` uses `diamondNormLE_of_hsOpNorm` directly without
BHH Lemmas 3–4). For each size admitted by `ScheduledBank.Mixing` and each right-invariant
probability measure, the walk of the package length is within the tolerance. -/
theorem walk_bound (hG : ∀ i, G11 i ∈ Matrix.specialUnitaryGroup Two ℂ) {C : ℝ} (hC : 0 < C)
    (hD : DesignBound C) (hL : Lemma3) (a s : ℕ) (ha : 30 ≤ a) (hs : 0 < s)
    (hsa : 32768 * s ≤ 2 ^ a) (hsize : 3 * Nat.clog 2 (4 * HaarCutoff.order s) ≤ a)
    (μ : Measure (HaarMatrix.GroupM (2 ^ a))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] :
    DiamondNormLE (walkTwirl (walk G11 a (WalkParams.steps ⌈C⌉₊ a (HaarCutoff.order s)))
        (HaarCutoff.order s) - haarTwirl (2 ^ a) (HaarCutoff.order s) μ)
      (HaarCutoff.twirlTolerance s (HaarCutoff.order s)) := by
  have ha2 : 2 ≤ a := by omega
  have hsq : s ≤ 2 ^ a := le_trans (Nat.le_mul_of_pos_left s (by norm_num)) hsa
  have ht : 1 ≤ HaarCutoff.order s := by
    have hk : 0 < Nat.clog 2 (s + 1) := Nat.clog_pos (by decide) (by omega)
    unfold HaarCutoff.order
    omega
  have hτ0 : 0 < HaarCutoff.twirlTolerance s (HaarCutoff.order s) := by
    unfold HaarCutoff.twirlTolerance
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  have hτ1 : HaarCutoff.twirlTolerance s (HaarCutoff.order s) ≤ 1 := by
    unfold HaarCutoff.twirlTolerance
    have h64 : (1 : ℝ) ≤ 64 * s := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ h64
  set t := HaarCutoff.order s with ht_def
  set τ := HaarCutoff.twirlTolerance s t with hτ_def
  set ε : ℝ := τ / 4 with hε_def
  have hε0 : 0 < ε := by rw [hε_def]; linarith
  have hε1 : ε ≤ 1 := by rw [hε_def]; linarith
  set L := ⌈publishedLength C a t ε⌉₊ with hL_def
  -- [bhh] Corollary 7 at `ε' = ξ/4` (size condition: `published_size`)
  have hdes : IsApproxDesign (haarTwirl (2 ^ a) t μ) (walkTwirl (walk G11 a L) t) ε :=
    hD a t ε ha2 ht hε0 hε1 (published_size a t ht hsize) μ
  -- bhh Lemma 3: diamond error `2ε' = ξ/2`
  have : Nonempty (Fin (words 11 a L).length) := ⟨⟨0, words_length_pos ha2 L⟩⟩
  have h2 : DiamondNormLE (haarTwirl (2 ^ a) t μ - walkTwirl (walk G11 a L) t) (2 * ε) :=
    hL (2 ^ a) t (Fin (words 11 a L).length) (walk G11 a L) (walk_g11_mem_unitaryGroup a L) ε
      hε0.le μ hdes
  -- length envelope (`published_length_le`) and monotonicity (`longer_walk`)
  have hgL : L ≤ WalkParams.steps ⌈C⌉₊ a t :=
    published_length_le C hC ⌈C⌉₊ a s (Nat.le_ceil C) hs hsq
  have h4 := longer_walk G11 hG ha2 t L (WalkParams.steps ⌈C⌉₊ a t) hgL μ (by linarith)
    (diamondNormLE_sub_comm h2)
  -- `ξ/2 ≤ ξ`
  exact h4.mono (by linarith)

/-- **Historical diagnostic chain from `DesignBound C` and `Lemma3` to `ClosedMixing.MixingHolds`.**
From `DesignBound C` for `G11`, [bhh] Lemma 3, and `G11 i ∈ SU(4)`, the walk premise of every quantum
endpoint of Theorem J.1 holds with `C₀ = ⌈C⌉`: for each admissible size the Haar witness comes from
`haar_exists` and the bound is `walk_bound`, put in the form of `BHHLift.walkInput`. -/
theorem mixing_of_designBound (hG : ∀ i, G11 i ∈ Matrix.specialUnitaryGroup Two ℂ) {C : ℝ}
    (hC : 0 < C) (hD : DesignBound C) (hL : Lemma3) : ClosedMixing.MixingHolds := by
  have h : ∀ (a s : ℕ), 30 ≤ a → 0 < s → 32768 * s ≤ 2 ^ a →
      3 * Nat.clog 2 (4 * HaarCutoff.order s) ≤ a →
      Nonempty (PhysicalDesign.WalkInput a s (WalkParams.steps ⌈C⌉₊ a (HaarCutoff.order s))) := by
    intro a s ha hs hsa hsize
    obtain ⟨μ, hprob, hinv⟩ := haar_exists (2 ^ a)
    have hb := walk_bound hG hC hD hL a s ha hs hsa hsize μ
    rw [walkTwirl_walk_g11] at hb
    exact ⟨BHHLift.walkInput a s _ (by omega) μ hb⟩
  exact ⟨⌈C⌉₊, ⟨fun a s ha hs hsa hsize => Classical.choice (h a s ha hs hsa hsize)⟩⟩

/-!
 ## The premise of the endpoints

The printed Corollary 7 (`Published.Corollary7`) takes gates `g_i ∈ SU(d²)` and requires density in
`U(d²)`; no gate set satisfies both (`gateSet_false`), so
`Published.Corollary7` is vacuous (`corollary7_holds`) and `BHH` reduces to `Lemma3`
(`bhh_iff_lemma3`), as recorded by `mixing_of_published_iff`. The historical diagnostic endpoints
`mixing_of_publishedSU` and `probability_publishedSU` below therefore take `BHHSU` (Corollary 7 with
universality read as density in `SU(d²)` via `GateSetSU` and the range `⌈2.5 log₂(4t)⌉ ≤ n` of
Lemma 18, together with `Lemma3`). The live derivation of `ClosedMixing.MixingHolds` from Boykin,
Bourgain–Gamburd Theorem 1, and BHH Theorem 5 item 1 is in `MixingBridge/MixingClosure.lean`.
-/

/-- **The printed-premise diagnostic equivalence.** Because the printed class of gate sets is empty
(`gateSet_false`, `bhh_iff_lemma3`), deriving `MixingHolds` from `BHH` and
`CliffordTUniversal` is the same as deriving it from `Lemma3` and `CliffordTUniversal`; Lemma 3
converts a design bound into a diamond bound and never produces one. -/
theorem mixing_of_published_iff :
    (BHH → CliffordTUniversal → ClosedMixing.MixingHolds) ↔
      (Lemma3 → CliffordTUniversal → ClosedMixing.MixingHolds) :=
  ⟨fun h hL hU => h (bhh_iff_lemma3.mpr hL) hU, fun h hB hU => h (bhh_iff_lemma3.mp hB) hU⟩

/-- **Modified [bhh] Corollary 7 (item 1, `d = 2`) with `SU(4)` density (`GateSetSU`) and Lemma 18 range.**
States the `d = 2` design bound of [bhh] Corollary 7, item 1 (arXiv:1208.0692v2–v4) for gate sets in
`GateSetSU` (distinct gates in `SU(4)` generating a dense subgroup of `SU(4)`, avoiding the vacuity
`gateSet_false` of `U(4)` density) under the [bhh] Lemma 18 regime `⌈2.5 log₂(4t)⌉ ≤ n`, together with
`2 ≤ n`, `1 ≤ t`, and `0 < ε ≤ 1`. Used only by the historical diagnostic route in this file (the live
derivation in `MixingBridge/MixingClosure.lean` uses Boykin, Bourgain–Gamburd Theorem 1, and [bhh]
Theorem 5 item 1 directly). -/
def Corollary7SU : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : Fin m → Matrix Two Two ℂ), GateSetSU G →
    ∃ C : ℝ, 0 < C ∧ ∀ (n t : ℕ) (ε : ℝ), 2 ≤ n → 1 ≤ t → 0 < ε → ε ≤ 1 →
      ⌈(2.5 : ℝ) * Real.logb 2 (4 * t)⌉₊ ≤ n →
      ∀ (μ : Measure (HaarMatrix.GroupM (2 ^ n))) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant],
        IsApproxDesign (haarTwirl (2 ^ n) t μ)
          (walkTwirl (walk G n ⌈publishedLength C n t ε⌉₊) t) ε


/-- **Historical conditional mixing premise (`BHHSU`)**: BHH Corollary 7 with universality read as
density in `SU(d²)` (`Corollary7SU`) together with bhh Lemma 3 (`Lemma3`). The live quantum endpoints
in `MixingBridge/MixingClosure.lean` instead derive `ScheduledBank.Mixing` from `Cited.Boykin_Sec3`,
`Published.BourgainGamburd_Theorem1`, and `Published.BHH_Theorem5_Item1`. -/
structure BHHSU : Prop where
  corollary7 : Corollary7SU
  lemma3 : Lemma3

/-- **Historical conditional mixing endpoint (`BHHSU`).** The mixing premise follows from bhh Corollary 7
with universality read as density in `SU(d²)` as the source's proof uses, bhh Lemma 3, and the
universality of Clifford+T: the eleven determinant-one slots are in the corollary's class
(`g11_gateSetSU`, from `g11_universalSU`) and the chain `mixing_of_designBound`
gives `ScheduledBank.Mixing` with `C₀ = ⌈C(G11)⌉`. -/
theorem mixing_of_publishedSU (hB : BHHSU) (hU : CliffordTUniversal) :
    ClosedMixing.MixingHolds := by
  obtain ⟨C, hC, hD⟩ := hB.corollary7 11 G11 (g11_gateSetSU hU)
  exact mixing_of_designBound g11_special hC
    (fun n t ε hn ht hε0 hε1 hsz μ _ _ => hD n t ε hn ht hε0 hε1 hsz μ) hB.lemma3

open JointOutputSchedule RecursiveSchedule RecordPrecision OracleRecords in
/-- **Historical conditional output-probability endpoint under `BHHSU`**: bounds `badCount` for the
output-test event `JointOutputSchedule.event` by discharging `MixingHolds` in `ClosedMixing.probability`
(the simultaneous all-phase-histories guarantee at the manuscript tolerance is proved in
`Consistency/SubcubicManuscriptTol.lean`, `ManuscriptTol.allPaths_manuscript_tol` and
`event_of_allPaths_ms`; live endpoints without `BHHSU` are in `MixingBridge/MixingClosure.lean`). -/
theorem probability_publishedSU (hB : BHHSU) (hU : CliffordTUniversal) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ‖Exec.cm X.get-U‖ ≤ PrecisionSchedule.budget (u n p+8) (scheduled C₀ n p).J →
      ∀ {ε δ : ℝ}, (1/2:ℝ)^p ≤ ε → (1/2:ℝ)^r ≤ δ →
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p X U ε) : ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ClosedMixing.probability (mixing_of_publishedSU hB hU)


section Endpoints
open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit
  JointOutputSchedule

/-- Historical conditional dense-input endpoint (`ClosedMixing.oracle` with `MixingHolds` discharged
by `mixing_of_publishedSU` from `BHHSU` and `CliffordTUniversal`), in closed form together with the query count,
the logical register bound and the input precision for the same constant:
`DenseInputGuarantee.oracle`, `JointOutputSchedule.queries`,
`QuantumRegisterCount.registers` and `RecursiveSchedule.inputBits_bound`. -/
theorem oracle_publishedSU (hB : BHHSU) (hU : CliffordTUniversal) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ),
      3*singleBudget C₀ n p ≤ 11010048*n+786462 ∧
      (let C := final C₀ n p
       letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
       let g := ScheduledBank.steps (scheduled C₀ n p) C₀
       Nat.clog 2 (Fintype.card (QuantumRegisterCount.one C PublicDepth.cutoff g)) ≤
          QuantumRegisterCount.envelope C₀ n p ∧
       Nat.clog 2 (Fintype.card (QuantumRegisterCount.three C PublicDepth.cutoff g)) ≤
          QuantumRegisterCount.envelope C₀ n p) ∧
      inputBits C₀ n p ≤ 655369*n+4*p+4*Nat.clog 2 (RecursiveAccuracy.lipBound
        (FixedTerminal.rounds PublicDepth.cutoff)+33)+108 ∧
      ∀ (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ {ε δ : ℝ}, (1/2:ℝ)^p ≤ ε → (1/2:ℝ)^r ≤ δ →
      StageWidths.Fits (inputBits C₀ n p) 2 (DenseInputGuarantee.data y).get ∧
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p (DenseInputGuarantee.data y) U ε) : ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ClosedMixing.oracle (mixing_of_publishedSU hB hU)

/-- Historical conditional Strassen endpoint (`ClosedMixing.strassen` with `MixingHolds` discharged
by `mixing_of_publishedSU` from `BHHSU` and `CliffordTUniversal`), giving `RecursiveSchedule.strassen`
(rounded exact target) in closed form. -/
theorem strassen_publishedSU (hB : BHHSU) (hU : CliffordTUniversal) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J), U ∈ unitaryGroup _ ℂ →
    let D := scheduled C₀ n p
    let g := ScheduledBank.steps D C₀
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let bits := ScheduledBank.seedBits C₀ n
    let X := rounded C₀ n p U
    let S := PhysicalBank.setup C g bits X
    let R := D.K*(D.L+1)*D.J+Nat.clog 2 (D.J+1)+r+2
    let bad := fun t => @decide (¬RecursiveAccuracy.Passes Strassen.formula (by decide) g
      (SampledCodeBank.fill S t) PublicDepth.cutoff (11010048*n+786462) p X U) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) R (fun t => History.bit (bad t)) D.J [] ≤
      (((List.range (2^bits)).length)^R)^D.J :=
  ClosedMixing.strassen (mixing_of_publishedSU hB hU)

/-- Historical conditional rational-formula endpoint (`ClosedMixing.quantum_and_product` with
`MixingHolds` discharged by `mixing_of_publishedSU`), taking the three external hypotheses
`BHHSU`, `CliffordTUniversal`, and `Exponent.RationalNineQuarters` together with exponent slack
`γ > 0`: one fixed formula and one walk constant serve the probability statement. -/
theorem quantum_and_product_publishedSU (hB : BHHSU) (hU : CliffordTUniversal) (extRank : Exponent.RationalNineQuarters)
    (γ : ℝ) (hg : 0<γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9/4+γ)), ∀ (n p r : ℕ) (U : Target C₀ n p),
      U ∈ unitaryGroup _ ℂ →
      ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
      DenseInputGuarantee.Near y U → ∀ (ε δ : ℝ), (1/2:ℝ)^p≤ε → (1/2:ℝ)^r≤δ →
      (badCount C₀ n p r (event (Rational.clear f.formula) f.side C₀ n p (DenseInputGuarantee.data y) U ε):ℝ) /
        2^(RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  ClosedMixing.quantum_and_product (mixing_of_publishedSU hB hU) extRank γ hg

end Endpoints

end
end LinearQuerySynthesis.RandomSubcubic.Published
