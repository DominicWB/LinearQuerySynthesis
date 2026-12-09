import Mathlib.Analysis.SpecialFunctions.Log.Base
import LinearQuerySynthesis.Consistency.ElementaryPhysicalReadout
import LinearQuerySynthesis.Consistency.SubcubicOperatorBridge

/-!
# Verbatim manuscript operator-norm input tolerance for Theorem J.1

Establishes that the unmodified randomised subcubic compiler (`RecursiveSchedule.final C₀ n p`
for logical endpoints and `RecursiveSchedule.final C₀ n (p + 1)` for elementary endpoints)
succeeds for every input matrix `X` meeting the verbatim manuscript operator-norm tolerance
`τ = 16^{-(J + 1)} e_mat`, where:

* `η := 2^{-p} / (128 (J + 1))`,
* `L_ms := max{1, ⌈log₂(1 / η) / 2⌉}`,
* `e_mat := min{1 / 128, η / (2^{12} (L_ms + 1)^2 max{1, L_q})}`,
* `τ := 16^{-(J + 1)} e_mat`,

with `J = PublicDepth.levels n` and `L_q = ampLip (FixedTerminal.rounds PublicDepth.cutoff)`.

The proof replaces only the proof-level budget function `B : ℕ → ℝ` in `RecordHistory.Accuracy`,
`PhysicalComparator`, `PhysicalDesign`, `StageRecordPaths`, `RecursiveCircuit.Public`, and
`JointOutputRoot` by `budgetMs u e i := (1 / 16)^(i + 1) * e + PrecisionSchedule.budget u i`
without altering `final C₀ n p`, `SubcubicCounts`, or `SubcubicWriter`:

* `RandomSubcubic.ManuscriptTol.etaMs`, `LMs`, `eMatMs`, `tauMs`: the larger `128`-based
  operator-norm radius accepted by Lean, together with `etaMs256`, `LMs256`, `eMatMs256`,
  `tauMs256`, `tauMs256_lt_tauMs` (`tauMs256 n p < tauMs n p`), and `tauMs256_le_tauMs`
  (`tauMs256 n p ≤ tauMs n p`) proving that `tauMs n p` strictly subsumes the `256`-based
  joint-output allocation selected for both outputs.
* `RandomSubcubic.ManuscriptTol.event_of_allPaths_ms`, `allPaths_manuscript_tol`, and
  `probability_manuscript_tol`: logical Theorem J.1 all-phase-histories implication and probability
  endpoints under `‖Exec.cm X.get - U‖ ≤ tauMs n p`.
* `RandomSubcubic.Published.quantum_and_product_of_published_ms`: combined logical Theorem J.1
  probability and `N^{9/4 + γ}` certified product-kernel endpoint under
  `‖Exec.cm X.get - U‖ ≤ tauMs n p` (zero `DenseInputGuarantee.Near` assumption).
* `RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_allPaths_of_published_ms{,_vmw}` and
  `j1_elementary_amp3_phys_of_published_ms{,_vmw}`: elementary Theorem J.1 (both on the single
  `JoinedHistory.AllPaths` event and as a bad-tape bound) with explicit `Elem.amp3Ops dW ops` and
  direct physical partial-trace readout `ElemJ1.usesE_phys` under the same
  `‖Exec.cm X.get - U‖ ≤ tauMs n p`.
* `RandomSubcubic.SubcubicFile.manuscript_costs_of_tauMs`: classical gate-count and
  all-address evaluation-cost contract under `‖Exec.cm (data y).get - U‖ ≤ tauMs n p`.

Every declaration depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

namespace LinearQuerySynthesis.RandomSubcubic.ManuscriptTol

noncomputable section

open Matrix MeasureTheory OracleRecords RecordHistory SampledRecords SampledCodeBank
open GateFactor PrecisionSchedule RecordPrecision RecursiveSchedule RecursiveCircuit
open JointOutputSchedule

local instance instMeasGroupM (d : ℕ) : MeasurableSpace (HaarMatrix.GroupM d) := borel _
local instance instBorelGroupM (d : ℕ) : BorelSpace (HaarMatrix.GroupM d) := ⟨rfl⟩

/-! ## Section 1: Verbatim manuscript tolerances and proof-only budget -/

/-- Local block-error allowance `η = 2^{-p} / (128 (J + 1))`. -/
def etaMs (n p : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ p / (128 * ((PublicDepth.levels n : ℝ) + 1))

/-- Visit cutoff `L_ms = max{1, ⌈log₂(1 / η) / 2⌉}`. -/
def LMs (n p : ℕ) : ℕ :=
  max 1 ⌈Real.logb 2 (1 / etaMs n p) / 2⌉₊

/-- Matrix error allowance `e_mat = min{1/128, η / (2^{12} (L_ms + 1)^2 max{1, L_q})}`. -/
def eMatMs (n p : ℕ) : ℝ :=
  min (1 / 128 : ℝ)
    (etaMs n p / (2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 *
      max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))))

/-- Root operator-norm input tolerance `τ = 16^{-(J + 1)} e_mat`. -/
def tauMs (n p : ℕ) : ℝ :=
  (1 / 16 : ℝ) ^ (PublicDepth.levels n + 1) * eMatMs n p

/-- Proof-only stage record tolerance `η_stage = η / 16`. -/
def etaStage (n p : ℕ) : ℝ :=
  etaMs n p / 16

/-- Proof-only terminal record tolerance `ν_term = η / (16 max{1, L_q})`. -/
def nuTerm (n p : ℕ) : ℝ :=
  etaMs n p / (16 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)))

/-- Proof-only level budget `B_ms(i) = 16^{-(i+1)} e + 2^{-(u + 5i)}`. -/
def budgetMs (u : ℕ) (e : ℝ) (i : ℕ) : ℝ :=
  (1 / 16 : ℝ) ^ (i + 1) * e + PrecisionSchedule.budget u i

theorem etaMs_pos (n p : ℕ) : 0 < etaMs n p := by
  unfold etaMs; positivity

theorem etaMs_le_one (n p : ℕ) : etaMs n p ≤ 1 := by
  unfold etaMs
  have h1 : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (1 : ℝ) ≤ 128 * ((PublicDepth.levels n : ℝ) + 1) := by
    have : (0 : ℝ) ≤ PublicDepth.levels n := Nat.cast_nonneg _
    linarith
  exact (div_le_one (by positivity)).2 (h1.trans h2)

theorem maxLip_pos : 0 < max (1 : ℝ) (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem eMatMs_nonneg (n p : ℕ) : 0 ≤ eMatMs n p := by
  unfold eMatMs
  exact le_min (by norm_num) (div_nonneg (etaMs_pos n p).le
    (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) maxLip_pos.le))

theorem eMatMs_le_128 (n p : ℕ) : eMatMs n p ≤ 1 / 128 :=
  min_le_left _ _

theorem eMatMs_le_ratio (n p : ℕ) :
    eMatMs n p ≤ etaMs n p / (2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 *
      max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) :=
  min_le_right _ _

theorem tauMs_le_budgetMs (u n p : ℕ) :
    tauMs n p ≤ budgetMs u (eMatMs n p) (PublicDepth.levels n) := by
  unfold tauMs budgetMs PrecisionSchedule.budget
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (u + 5 * PublicDepth.levels n) := by positivity
  linarith

theorem tauMs_le_three (n p : ℕ) : tauMs n p ≤ 3 := by
  unfold tauMs
  have h1 : (1 / 16 : ℝ) ^ (PublicDepth.levels n + 1) ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : eMatMs n p ≤ 1 / 128 := eMatMs_le_128 n p
  have h0 : 0 ≤ eMatMs n p := eMatMs_nonneg n p
  nlinarith

/-- Joint-output local block-error allowance `η₂₅₆ = 2^{-p} / (256 (J + 1))`. -/
def etaMs256 (n p : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ p / (256 * ((PublicDepth.levels n : ℝ) + 1))

/-- Joint-output visit cutoff `L₂₅₆ = max{1, ⌈log₂(1 / η₂₅₆) / 2⌉}`. -/
def LMs256 (n p : ℕ) : ℕ :=
  max 1 ⌈Real.logb 2 (1 / etaMs256 n p) / 2⌉₊

/-- Joint-output matrix error allowance
`e_mat,256 = min{1/128, η₂₅₆ / (2^{12} (L₂₅₆ + 1)^2 max{1, L_q})}`. -/
def eMatMs256 (n p : ℕ) : ℝ :=
  min (1 / 128 : ℝ)
    (etaMs256 n p / (2 ^ 12 * ((LMs256 n p : ℝ) + 1) ^ 2 *
      max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))))

/-- Joint-output root operator-norm input tolerance `τ₂₅₆ = 16^{-(J + 1)} e_mat,256`. -/
def tauMs256 (n p : ℕ) : ℝ :=
  (1 / 16 : ℝ) ^ (PublicDepth.levels n + 1) * eMatMs256 n p

theorem etaMs256_pos (n p : ℕ) : 0 < etaMs256 n p := by
  unfold etaMs256; positivity

theorem etaMs256_le_etaMs (n p : ℕ) : etaMs256 n p ≤ etaMs n p := by
  have hpos : (0 : ℝ) < (PublicDepth.levels n : ℝ) + 1 := by positivity
  have hEq : etaMs256 n p = etaMs n p / 2 := by
    unfold etaMs256 etaMs; field_simp; ring
  rw [hEq]; linarith [etaMs_pos n p]

theorem LMs_le_LMs256 (n p : ℕ) : LMs n p ≤ LMs256 n p := by
  unfold LMs LMs256
  apply max_le_max_left 1
  apply Nat.ceil_mono
  apply div_le_div_of_nonneg_right _ (by norm_num)
  have hηpos : 0 < etaMs n p := etaMs_pos n p
  apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
  exact one_div_le_one_div_of_le (etaMs256_pos n p) (etaMs256_le_etaMs n p)

theorem eMatMs256_lt_eMatMs (n p : ℕ) : eMatMs256 n p < eMatMs n p := by
  have hM := maxLip_pos
  have hM1 : (1 : ℝ) ≤ max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) := le_max_left _ _
  have hL : ((LMs n p : ℝ) + 1) ^ 2 ≤ ((LMs256 n p : ℝ) + 1) ^ 2 := by
    have h1 : (LMs n p : ℝ) ≤ (LMs256 n p : ℝ) := by exact_mod_cast LMs_le_LMs256 n p
    have h0 : (0 : ℝ) ≤ LMs n p := Nat.cast_nonneg _
    nlinarith
  have hL1 : (1 : ℝ) ≤ ((LMs n p : ℝ) + 1) ^ 2 := by
    have h0 : (0 : ℝ) ≤ LMs n p := Nat.cast_nonneg _
    nlinarith
  set den128 := 2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 *
      max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))
  set den256 := 2 ^ 12 * ((LMs256 n p : ℝ) + 1) ^ 2 *
      max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))
  have hden : den128 ≤ den256 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hM.le
  have hdenPos : 0 < den128 := mul_pos (mul_pos (by positivity) (by positivity)) hM
  have hdenGe1 : (1 : ℝ) ≤ den128 := by
    have h4096 : (1 : ℝ) ≤ 2 ^ 12 := by norm_num
    have h12 : (1 : ℝ) ≤ 2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  have hEta128 : etaMs n p ≤ 1 / 128 := by
    unfold etaMs
    have hp : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hJ : (1 : ℝ) ≤ (PublicDepth.levels n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ PublicDepth.levels n := Nat.cast_nonneg _
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hRatioLe : etaMs n p / den128 ≤ 1 / 128 :=
    (div_le_self (etaMs_pos n p).le hdenGe1).trans hEta128
  have hEeq : eMatMs n p = etaMs n p / den128 := min_eq_right hRatioLe
  have hEtaLt : etaMs256 n p < etaMs n p := by
    have hpos : (0 : ℝ) < (PublicDepth.levels n : ℝ) + 1 := by positivity
    have hEq : etaMs256 n p = etaMs n p / 2 := by
      unfold etaMs256 etaMs; field_simp; ring
    rw [hEq]; linarith [etaMs_pos n p]
  have h256Le : eMatMs256 n p ≤ etaMs256 n p / den256 := min_le_right _ _
  calc eMatMs256 n p
      ≤ etaMs256 n p / den256 := h256Le
    _ ≤ etaMs256 n p / den128 :=
        div_le_div_of_nonneg_left (etaMs256_pos n p).le hdenPos hden
    _ < etaMs n p / den128 := div_lt_div_of_pos_right hEtaLt hdenPos
    _ = eMatMs n p := hEeq.symm

theorem eMatMs256_le_eMatMs (n p : ℕ) : eMatMs256 n p ≤ eMatMs n p :=
  (eMatMs256_lt_eMatMs n p).le

/-- The larger `128`-based operator-norm radius `tauMs n p` strictly subsumes the `256`-based
joint-output allocation `tauMs256 n p` uniformly for all `n, p`. -/
theorem tauMs256_lt_tauMs (n p : ℕ) : tauMs256 n p < tauMs n p := by
  unfold tauMs256 tauMs
  exact mul_lt_mul_of_pos_left (eMatMs256_lt_eMatMs n p) (by positivity)

/-- Non-strict form `tauMs256 n p ≤ tauMs n p`, so every endpoint accepting
`‖Exec.cm X.get - U‖ ≤ tauMs n p` applies automatically to every input within `tauMs256 n p`. -/
theorem tauMs256_le_tauMs (n p : ℕ) : tauMs256 n p ≤ tauMs n p :=
  (tauMs256_lt_tauMs n p).le

/-! ## Section 2: Accuracy, comparator, and physical-design probability for `budgetMs` -/

theorem budgetMs_step (u : ℕ) (e : ℝ) (i : ℕ) :
    16 * budgetMs u e (i + 1) + (1 / 2 : ℝ) ^ (PrecisionSchedule.tol u i) = budgetMs u e i := by
  unfold budgetMs
  have h1 := PrecisionSchedule.shrink u i
  have h2 : 16 * ((1 / 16 : ℝ) ^ (i + 1 + 1) * e) = (1 / 16 : ℝ) ^ (i + 1) * e := by
    rw [pow_succ]; ring
  linarith

theorem budgetMs_small_test {s n u : ℕ} (hs : s ≤ 2 ^ n) (hu : 8 ≤ u) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 128) (i : ℕ) :
    (2 * (s : ℝ)) * (1 / 2 : ℝ) ^ (n + 10) +
      (budgetMs u e (i + 1) + (1 / 2 : ℝ) ^ (PrecisionSchedule.tol u i) / 32) ≤ 1 / 64 := by
  have h3 : (2 * (s : ℝ)) * (1 / 2 : ℝ) ^ (n + 10) ≤ 1 / 512 := by
    have hs' : (s : ℝ) ≤ 2 ^ n := by exact_mod_cast hs
    calc (2 * (s : ℝ)) * (1 / 2 : ℝ) ^ (n + 10)
        ≤ (2 * (2 : ℝ) ^ n) * (1 / 2 : ℝ) ^ (n + 10) := by gcongr
      _ = 1 / 512 := by
          rw [pow_add]; norm_num; simp only [one_div, inv_pow]; field_simp; norm_num
  have h1 : PrecisionSchedule.budget u (i + 1) ≤ (1 / 2 : ℝ) ^ (13 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h2 : (1 / 2 : ℝ) ^ (PrecisionSchedule.tol u i) ≤ (1 / 2 : ℝ) ^ (9 : ℕ) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by unfold PrecisionSchedule.tol; omega)
  have h4 : (1 / 16 : ℝ) ^ (i + 1 + 1) * e ≤ (1 / 256 : ℝ) * (1 / 128) := by
    have hp : (1 / 16 : ℝ) ^ (i + 1 + 1) ≤ (1 / 16 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hmul := mul_le_mul hp he1 he0 (by norm_num)
    exact hmul.trans_eq (by norm_num)
  unfold budgetMs
  norm_num at h1 h2
  linarith

theorem actual_accuracy_ms (C : Config) (u n : ℕ) (hu : 8 ≤ u) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 128) (length : ℕ → ℕ) (lists : ℕ → List (Code C))
    (π : (i : ℕ) → Equiv.Perm (Split C i)) (X : ArrayAt C C.J) (U : Mat C C.J)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ) (hx : ‖Exec.cm X.get - U‖ ≤ budgetMs u e C.J)
    (hd : ∀ i < C.J, dim C (i + 1) ≤ 2 ^ n) (hs : ∀ i < C.J, 0 < C.drop (i + 1)) :
    let S := PrecisionSchedule.configure C u n length
    Accuracy (GateBank.bank S length lists π)
      (GateBank.mixer (C := S) length π) X U (budgetMs u e) := by
  let S := PrecisionSchedule.configure C u n length
  refine ⟨hx, hU, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    have h1 : (1 / 16 : ℝ) ^ (i + 1) * e ≤ 1 / 128 := by
      have hp : (1 / 16 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith
    have h2 : PrecisionSchedule.budget u i ≤ 1 / 2 := by
      unfold PrecisionSchedule.budget
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 1 ≤ u + 5 * i by omega)).trans_eq (pow_one _)
    unfold budgetMs; linarith
  · intro i _ w
    exact GateBank.mixer_unitary (C := S) length π i w
  · intro i hi
    have hl := Nat.clog_pos (b := 2) (by decide) (n := C.drop (i + 1) + 1)
      (by have := hs i hi; omega)
    change 4 * Nat.clog 2 (C.drop (i + 1) + 1) ≠ 0
    omega
  · intro i hi
    have hl : C.drop (i + 1) ≤ dim C (i + 1) := by change _ ≤ dim C i + _; omega
    exact budgetMs_small_test (hl.trans (hd i hi)) hu he0 he1 i
  · intro i _
    exact (budgetMs_step u e i).le
  · intro i A V reach _ good w A' choose
    have eq := (chosen_sound choose).2.1
    subst A'
    have hr := GateBank.working_accurate (C := S) length lists π i w A good
      (hd i reach.index_le) (n := n) (t := PrecisionSchedule.tol u i + 5) (le_refl _)
    refine hr.trans_eq ?_
    change (1 / 2 : ℝ) ^ (PrecisionSchedule.tol u i + 5) =
      (1 / 2 : ℝ) ^ (PrecisionSchedule.tol u i) / 32
    rw [pow_add]; ring

theorem bank_accuracy_ms (C : Config) (u n : ℕ) (hu : 8 ≤ u) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 128) (steps : ℕ → ℕ) (bits : ℕ)
    (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J) (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get - U‖ ≤ budgetMs u e C.J)
    (hd : ∀ i < C.J, dim C (i + 1) ≤ 2 ^ n) (hs : ∀ i < C.J, 0 < C.drop (i + 1))
    (tape : Pipeline.SeedPrefix) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    RecordHistory.Accuracy (fill S tape)
      (GateBank.mixer (C := C') steps (GateFactor.front C')) X U (budgetMs u e) :=
  actual_accuracy_ms C u n hu he0 he1 steps _ (GateFactor.front _) X U hU hin hd hs

/-- Generalized `PhysicalDesign.local_step` for any proof-only budget `B` satisfying `Accuracy`. -/
theorem local_step_of_acc (C : Config) (u n : ℕ) (steps : ℕ → ℕ) (bits : ℕ)
    (P : PhysicalDesign.Public C steps bits) (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J)
    (B : ℕ → ℝ)
    (hAcc : ∀ tape : Pipeline.SeedPrefix,
      RecordHistory.Accuracy (fill (PhysicalBank.setup (PrecisionSchedule.configure C u n steps) steps bits X) tape)
        (GateBank.mixer (C := PrecisionSchedule.configure C u n steps) steps
          (GateFactor.front (PrecisionSchedule.configure C u n steps))) X U B)
    (hd : ∀ i < C.J, dim C (i + 1) ≤ 2 ^ n) (hs : ∀ i < C.J, 0 < C.drop (i + 1))
    (p : Pipeline.SeedPrefix) (hp : p.length < C.J) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (GateFactor.front C')
    let target := PrefixComparator.target S F U
    FiniteHorizon.Step (data S target) ((C.K * (C.L + 1)) * C.J) p := by
  let C' := PrecisionSchedule.configure C u n steps
  let S := PhysicalBank.setup C' steps bits X
  let F := GateBank.mixer (C := C') steps (GateFactor.front C')
  let T := PrefixComparator.target S F U
  let D := data S T
  let i := level C' p
  let a := GateBank.wires C i
  let s := C.drop (i + 1)
  let k := Nat.clog 2 (s + 1)
  let t := 3 * k
  let words := PhysicalDesign.alphabetWords a (steps i)
  have hi : i < C.J := by change C.J - (p.length + 1) < C.J; omega
  have hs' : 0 < s := hs i hi
  have cut : LocalDesign.cutoff ≤ 2 ^ a := P.big i hi
  have small : 32768 * s ≤ 2 ^ a := P.thin i hi
  have hsQ : s ≤ 2 ^ a := by omega
  have hk : 0 < k := Nat.clog_pos (by decide) (by omega)
  have ht : (t - 1) + 1 = t := by dsimp [t]; omega
  have nwords : words.length = (SampledCodes.alphabet a).length ^ (steps i) := Walk.wordSeeds_size ..
  have hw : 0 < words.length := by
    rw [nwords]
    exact Nat.pow_pos ((SampledCodes.schedule (fun _ => a) (fun _ => steps i)).nonempty 0)
  have wp : D.ws p = words := rfl
  let WI := P.walk i hi
  let probAt : IsProbabilityMeasure WI.μ := WI.prob
  let invAt : WI.μ.IsMulRightInvariant := WI.inv
  let pr := proj (fun j : Fin s => j.castLE hsQ)
  let V := fun y => RecordHistory.split i (PrefixComparator.exactAt S F U p y)
  let Y := fun y => (input (activeLayout C' i) (V y)).submatrix (wordEquiv a).symm id
  have PP : pr * prᴴ = 1 :=
    proj_coisometry (fun _ _ h => Fin.ext (congrArg (fun z : Fin (2 ^ a) => z.val) h))
  have Yc (y) : ‖Y y‖ ≤ 1 := by
    have h := PrefixComparator.exact_contract S F U B hAcc hp y
    exact (norm_submatrix_le _ (wordEquiv _).symm.injective Function.injective_id).trans
      (GateFactor.input_contract _ _ h)
  have mats : (fun j : Fin words.length => PhysicalDesign.fetched C' steps i (words.get j)) =
        fun j : Fin words.length => PhysicalDesign.raw a (words.get j) := by
    funext j
    exact PhysicalDesign.fetch_eq C' steps i (words.get j) (List.get_mem ..) (P.packed i hi)
  have hdesign := WI.design
  change Channels.DiamondNormLE (TwirlChannel.walkTwirl (fun j : Fin words.length =>
      PhysicalDesign.raw a (words.get j)) t -
      TwirlChannel.lawTwirl WI.μ _ t _) (HaarCutoff.twirlTolerance s t) at hdesign
  rw [← mats] at hdesign
  let family (y : List (Phase C)) :=
    HaarMatrix.setup WI.μ s k (t - 1) (show 4096 ≤ 2 ^ a by
      change 2 ^ 20 ≤ 2 ^ a at cut
      exact (by decide : 4096 ≤ 2 ^ 20).trans cut) small hs' rfl ht pr (Y y) PP (Yc y)
      words hw (PhysicalDesign.fetched C' steps i) (by rw [ht]; exact hdesign)
  change FiniteHorizon.Step D _ p
  apply FiniteHorizon.step_of_design D _ p (2 ^ a) (t - 1) WI.μ (fun y _ => family y)
  · intro y _; exact wp.symm
  · intro y _ w
    exact PrefixComparator.exact_factor S steps U p y w hsQ
  · exact cut
  · refine ⟨hs', (by omega : s ≤ s + 1).trans (Nat.le_pow_clog (by decide) _), hk, ?_, ?_, ?_⟩
    · exact hw
    · rw [wp, nwords]
      exact P.seed i hi
    · exact SampledRecords.history_bits S T p
  · intro y _ w _
    exact PrefixComparator.coarse_close S F U B hAcc
      (PhysicalComparator.word_bound C u n steps bits X hd) hp y w

private theorem physical_terminal_ms (C : Config) (u n : ℕ) (hu : 8 ≤ u) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 128) (steps : ℕ → ℕ) (bits : ℕ)
    (P : PhysicalDesign.Public C steps bits)
    (X : ArrayAt C C.J) (U : RecordHistory.Mat C C.J)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get - U‖ ≤ budgetMs u e C.J)
    (hd : ∀ i < C.J, dim C (i + 1) ≤ 2 ^ n) (hs : ∀ i < C.J, 0 < C.drop (i + 1))
    (eb r : ℕ) (hj : C.J ≤ 2 ^ eb) :
    let C' := PrecisionSchedule.configure C u n steps
    let S := PhysicalBank.setup C' steps bits X
    let F := GateBank.mixer (C := C') steps (GateFactor.front C')
    let H := (C.K * (C.L + 1)) * C.J
    let bad := fun tape => @decide
      (¬JoinedHistory.AllPaths S F U (budgetMs u e) tape) (Classical.propDecidable _)
    2 ^ r * Pipeline.paths (List.range (2 ^ bits)) (H + eb + r + 2) (fun p => History.bit (bad p)) C.J [] ≤
      (((List.range (2 ^ bits)).length) ^ (H + eb + r + 2)) ^ C.J := by
  dsimp only
  let C' := PrecisionSchedule.configure C u n steps
  let S := PhysicalBank.setup C' steps bits X
  let F := GateBank.mixer (C := C') steps (GateFactor.front C')
  have hAcc := bank_accuracy_ms C u n hu he0 he1 steps bits X U hU hin hd hs
  exact JoinedHistory.terminal_failure S (PrefixComparator.target S F U) F U (budgetMs u e) hAcc
    ((C.K * (C.L + 1)) * C.J) eb r hj
    (fun p _ hp => local_step_of_acc C u n steps bits P X U (budgetMs u e) hAcc hd hs p hp)

/-- Failure-probability bound for `JoinedHistory.AllPaths` under `budgetMs`. -/
theorem seed_terminal_ms (C : Config) (C₀ n u r : ℕ) {e : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1 / 128) (mix : ScheduledBank.Mixing C₀)
    (X : ArrayAt (ScheduledBank.config C C₀ n) (ScheduledBank.config C C₀ n).J)
    (U : RecordHistory.Mat (ScheduledBank.config C C₀ n) (ScheduledBank.config C C₀ n).J)
    (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    (hin : ‖Exec.cm X.get - U‖ ≤ budgetMs (u + 8) e (ScheduledBank.config C C₀ n).J) :
    let D := ScheduledBank.config C C₀ n
    let g := ScheduledBank.steps D C₀
    let bits := ScheduledBank.seedBits C₀ n
    let D' := PrecisionSchedule.configure D (u + 8) n g
    let S := PhysicalBank.setup D' g bits X
    let F := GateBank.mixer (C := D') g (GateFactor.front D')
    let H := (D.K * (D.L + 1)) * D.J
    let eb := Nat.clog 2 (D.J + 1)
    let bad := fun tape => @decide
      (¬JoinedHistory.AllPaths S F U (budgetMs (u + 8) e) tape) (Classical.propDecidable _)
    2 ^ r * Pipeline.paths (List.range (2 ^ bits)) (H + eb + r + 2) (fun p => History.bit (bad p)) D.J [] ≤
      (((List.range (2 ^ bits)).length) ^ (H + eb + r + 2)) ^ D.J := by
  let D := ScheduledBank.config C C₀ n
  exact physical_terminal_ms D (u + 8) n (by omega) he0 he1
    (ScheduledBank.steps D C₀) (ScheduledBank.seedBits C₀ n)
    (ScheduledBank.parameters C C₀ n mix) X U hU hin
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad C C₀ n) n i hi).1)
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad C C₀ n) n i hi).2.2.2.1)
    (Nat.clog 2 (D.J + 1)) r ((Nat.le_succ D.J).trans (Nat.le_pow_clog (by decide) _))

/-! ## Section 3: Analytic record-precision and `RecursiveCircuit.Public` budgets -/

private theorem q_rounds_pos : 1 ≤ FixedTerminal.rounds PublicDepth.cutoff := by
  show 1 ≤ 2 * (Nat.sqrt (32768 ^ 2) + 1)
  omega

private theorem q_rounds_eq : FixedTerminal.rounds PublicDepth.cutoff = 65538 := by
  change 2 * (Nat.sqrt (32768 ^ 2) + 1) = 65538
  rw [Nat.sqrt_eq']

private theorem ampPoly_coeff_self (j : ℕ) : (ampPoly j).coeff j = (-4 : ℂ) ^ j := by
  have hpair : ∀ k : ℕ, (ampPoly k).coeff k = (-4 : ℂ) ^ k ∧
      (ampPoly (k + 1)).coeff (k + 1) = (-4 : ℂ) ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨by rw [ampPoly_zero]; simp, ?_⟩
      rw [ampPoly_one]
      simp
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec : ampPoly (k + 2) =
          Polynomial.C 2 * ampPoly (k + 1) - Polynomial.C 4 * (Polynomial.X * ampPoly (k + 1)) -
            ampPoly k := by
        rw [ampPoly_succ_succ]
        simp only [map_ofNat]
        ring
      rw [hrec]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hz1 : (ampPoly (k + 1)).coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (ampPoly_natDegree_le (k + 1)) (by omega))
      have hz0 : (ampPoly k).coeff (k + 2) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (ampPoly_natDegree_le k) (by omega))
      rw [hz1, hz0, ih.2]
      ring
  exact (hpair j).1

private theorem ampLip_ge_four_pow (q : ℕ) : (4 : ℝ) ^ q ≤ ampLip q := by
  have hne : (ampPoly q).coeff q ≠ 0 := by
    rw [ampPoly_coeff_self]
    exact pow_ne_zero q (by norm_num)
  have hdeg : q ≤ (ampPoly q).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  have hmem : q ∈ Finset.range ((ampPoly q).natDegree + 1) :=
    Finset.mem_range.2 (by omega)
  have hsingle := Finset.single_le_sum (f := fun m : ℕ => (2 * (m : ℝ) + 1) * ‖(ampPoly q).coeff m‖)
    (fun m _ => by positivity) hmem
  have hnorm : ‖(ampPoly q).coeff q‖ = (4 : ℝ) ^ q := by
    rw [ampPoly_coeff_self, norm_pow]
    have h4 : ‖(-4 : ℂ)‖ = 4 := by norm_num
    rw [h4]
  have h1 : (1 : ℝ) ≤ 2 * (q : ℝ) + 1 := by
    have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    linarith
  have hmul : (4 : ℝ) ^ q ≤ (2 * (q : ℝ) + 1) * ‖(ampPoly q).coeff q‖ := by
    rw [hnorm]
    exact le_mul_of_one_le_left (by positivity) h1
  exact hmul.trans hsingle

private theorem four_pow_LMs (n p : ℕ) :
    128 * (PublicDepth.levels n + 1) * 2 ^ p ≤ 4 ^ LMs n p := by
  have hη := etaMs_pos n p
  have hinv : 1 / etaMs n p = ((128 * (PublicDepth.levels n + 1) * 2 ^ p : ℕ) : ℝ) := by
    unfold etaMs
    rw [one_div_div, _root_.one_div_pow, div_div_eq_mul_div, div_one]
    push_cast
    ring
  have hx : Real.logb 2 (1 / etaMs n p) ≤ (2 * LMs n p : ℕ) := by
    have h1 := Nat.le_ceil (Real.logb 2 (1 / etaMs n p) / 2)
    have h2 : (⌈Real.logb 2 (1 / etaMs n p) / 2⌉₊ : ℝ) ≤ LMs n p := by
      exact_mod_cast le_max_right 1 _
    push_cast
    linarith
  have h3 : (2 : ℝ) ^ Real.logb 2 (1 / etaMs n p) ≤ (2 : ℝ) ^ ((2 * LMs n p : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity), Real.rpow_natCast, hinv] at h3
  have h4 : ((128 * (PublicDepth.levels n + 1) * 2 ^ p : ℕ) : ℝ) ≤ ((4 ^ LMs n p : ℕ) : ℝ) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    exact_mod_cast h3
  exact_mod_cast h4

private theorem clog_lipBound_le :
    Nat.clog 2 (RecursiveAccuracy.lipBound 65538 + 33) ≤ 200000 := by
  have hgen : ∀ k : ℕ, 7 ^ k ≤ 2 ^ (3 * k) := fun k => by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 7 ≤ 2 ^ 3) k
  apply Nat.clog_le_of_le_pow
  unfold RecursiveAccuracy.lipBound
  set k : ℕ := 65538 with hk
  have h7 : 7 ^ k ≤ 2 ^ (3 * k) := hgen k
  have h1 : 1 ≤ 2 ^ (3 * k) := Nat.one_le_pow _ _ (by decide)
  have hc : 2 * (k + 1) * (2 * k + 1) + 33 ≤ 2 ^ 35 := by rw [hk]; norm_num
  have hmul33 : 33 ≤ 33 * 2 ^ (3 * k) := Nat.le_mul_of_pos_right 33 (by omega)
  calc 2 * (k + 1) * (2 * k + 1) * 7 ^ k + 33
      ≤ 2 * (k + 1) * (2 * k + 1) * 2 ^ (3 * k) + 33 * 2 ^ (3 * k) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h7) hmul33
    _ = (2 * (k + 1) * (2 * k + 1) + 33) * 2 ^ (3 * k) := (Nat.add_mul _ _ _).symm
    _ ≤ 2 ^ 35 * 2 ^ (3 * k) := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (35 + 3 * k) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ 200000 := Nat.pow_le_pow_right (by decide) (by omega)

private theorem trunc_succ_le_LMs {n p p' : ℕ} (hp2 : p' ≤ p + 1) :
    trunc n p' + 1 ≤ 200005 * (LMs n p + 1) := by
  have h4 := four_pow_LMs n p
  have e4 : 4 ^ LMs n p = 2 ^ (2 * LMs n p) := by rw [pow_mul]; norm_num
  rw [e4] at h4
  have hJ : PublicDepth.levels n + 1 ≤ 2 ^ (2 * LMs n p) := by
    have : 1 ≤ 128 * 2 ^ p := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc PublicDepth.levels n + 1 ≤ 128 * (PublicDepth.levels n + 1) * 2 ^ p := by nlinarith
      _ ≤ _ := h4
  have hp : 2 ^ (p + 7) ≤ 2 ^ (2 * LMs n p) := by
    have : 1 ≤ PublicDepth.levels n + 1 := by omega
    calc 2 ^ (p + 7) = 128 * 1 * 2 ^ p := by ring
      _ ≤ 128 * (PublicDepth.levels n + 1) * 2 ^ p := by gcongr
      _ ≤ _ := h4
  have hc : Nat.clog 2 (PublicDepth.levels n + 1) ≤ 2 * LMs n p := Nat.clog_le_of_le_pow hJ
  have hp' : p + 7 ≤ 2 * LMs n p := (Nat.pow_le_pow_iff_right (by norm_num)).1 hp
  have hoff := RecursiveAccuracy.offset_bound (FixedTerminal.rounds PublicDepth.cutoff)
    (PublicDepth.levels n)
  rw [q_rounds_eq] at hoff
  have hlip := clog_lipBound_le
  unfold trunc RecursiveAccuracy.depth
  rw [q_rounds_eq]
  omega

private theorem lipBound_ge_32 :
    32 ≤ RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) := by
  have hq := q_rounds_pos
  unfold RecursiveAccuracy.lipBound
  have h7 : 7 ≤ 7 ^ FixedTerminal.rounds PublicDepth.cutoff := by
    calc 7 = 7 ^ 1 := by norm_num
      _ ≤ 7 ^ FixedTerminal.rounds PublicDepth.cutoff := Nat.pow_le_pow_right (by norm_num) hq
  have h12 : 12 ≤ 2 * (FixedTerminal.rounds PublicDepth.cutoff + 1) *
      (2 * FixedTerminal.rounds PublicDepth.cutoff + 1) := by nlinarith
  nlinarith

private theorem maxLip_le_lipBound :
    max (1 : ℝ) (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) ≤
      (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) : ℝ) := by
  have h32 : (32 : ℝ) ≤ RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) := by
    exact_mod_cast lipBound_ge_32
  have hamp : ampLip (FixedTerminal.rounds PublicDepth.cutoff) ≤
      (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) : ℝ) := by
    simpa [RecursiveAccuracy.lipBound] using ampLip_le (FixedTerminal.rounds PublicDepth.cutoff)
  exact max_le (by linarith) hamp

private theorem offset_two_pow_ge (n : ℕ) :
    32 * (PublicDepth.levels n + 1) ≤
      2 ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
  have h32 := lipBound_ge_32
  have hcl := Nat.le_pow_clog (b := 2) (by decide)
    (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) + 32 * PublicDepth.levels n + 1)
  unfold RecursiveAccuracy.offset
  omega

private theorem offset_two_pow_ge_maxLip (n : ℕ) :
    max (1 : ℝ) (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) ≤
      (2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
  have hcl : RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) ≤
      2 ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
    have h1 := Nat.le_pow_clog (b := 2) (by decide)
      (RecursiveAccuracy.lipBound (FixedTerminal.rounds PublicDepth.cutoff) + 32 * PublicDepth.levels n + 1)
    unfold RecursiveAccuracy.offset
    omega
  exact maxLip_le_lipBound.trans (by exact_mod_cast hcl)

private theorem eps_le_half_etaMs {n p p' : ℕ} (hp : p ≤ p') :
    eps (precision n p') ≤ etaMs n p / 2 := by
  have hoff : 32 * (PublicDepth.levels n + 1) ≤
      2 ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) :=
    offset_two_pow_ge n
  have hpow : p + RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) + 3 ≤
      precision n p' := by
    unfold precision trunc RecursiveAccuracy.depth
    omega
  have h1 : eps (precision n p') ≤
      (1 / 2 : ℝ) ^ (p + RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
  have h2 : (256 * ((PublicDepth.levels n : ℝ) + 1)) ≤
      8 * (2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
    have hR : (32 * (PublicDepth.levels n + 1) : ℝ) ≤
        (2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
      exact_mod_cast hoff
    linarith
  have h3 : (1 / 2 : ℝ) ^ (p + RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) + 3) ≤
      etaMs n p / 2 := by
    unfold etaMs
    rw [pow_add, pow_add]
    have hpos1 : (0 : ℝ) < 128 * ((PublicDepth.levels n : ℝ) + 1) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
      positivity
    rw [div_div, le_div_iff₀ (by positivity)]
    have e8 : (1 / 2 : ℝ) ^ (3 : ℕ) = 1 / 8 := by norm_num
    rw [e8]
    calc (1 / 2 : ℝ) ^ p *
          (1 / 2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) *
          (1 / 8) * (128 * ((PublicDepth.levels n : ℝ) + 1) * 2)
        = (1 / 2 : ℝ) ^ p *
          ((1 / 2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) *
            ((256 * ((PublicDepth.levels n : ℝ) + 1)) / 8)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ p *
          ((1 / 2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) *
            ((8 * (2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n)) / 8)) := by
          gcongr
      _ = (1 / 2 : ℝ) ^ p := by
          simp only [one_div, inv_pow]
          field_simp
  exact h1.trans h3

private theorem eps_le_inv_eight_maxLip {n p p' : ℕ} (hp : p ≤ p') :
    eps (precision n p') ≤
      1 / (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) := by
  have hpow : RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) + 3 ≤
      precision n p' := by
    unfold precision trunc RecursiveAccuracy.depth
    omega
  have h1 : eps (precision n p') ≤
      (1 / 2 : ℝ) ^ (RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) + 3) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpow
  have hM := offset_two_pow_ge_maxLip n
  have hMpos := maxLip_pos
  have h2 : (1 / 2 : ℝ) ^ (RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) + 3) ≤
      1 / (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) := by
    rw [pow_add]
    have e8 : (1 / 2 : ℝ) ^ (3 : ℕ) = 1 / 8 := by norm_num
    rw [e8, le_div_iff₀ (by positivity)]
    calc (1 / 2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) *
          (1 / 8) * (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)))
        = (1 / 2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) *
          max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) *
          (2 : ℝ) ^ RecursiveAccuracy.offset (FixedTerminal.rounds PublicDepth.cutoff) (PublicDepth.levels n) := by
          gcongr
      _ = 1 := by simp only [one_div, inv_pow]; field_simp
  exact h1.trans h2

private theorem cancel_h (a : ℕ) : (S a) ^ 3 * h a = eps a / 65536 := by
  have heps : ∀ k, eps k = (S k)⁻¹ := fun k => by simp [eps, S, one_div]
  rw [heps, h, heps]; unfold S bits
  rw [show 4 * a = a * 4 by omega, pow_add, pow_mul]
  have hpos : (0 : ℝ) < 2 ^ a := by positivity
  field_simp
  ring

private theorem grow_h (a : ℕ) :
    h a ≤ S a * h a ∧ S a * h a ≤ (S a) ^ 2 * h a ∧ (S a) ^ 2 * h a ≤ (S a) ^ 3 * h a := by
  have s : (1 : ℝ) ≤ S a := one_le_pow₀ (by norm_num)
  have p : (0 : ℝ) ≤ h a := by unfold h eps; positivity
  have v1 : S a ≤ (S a) ^ 2 := by nlinarith
  have v2 : (S a) ^ 2 ≤ (S a) ^ 3 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) s
  exact ⟨le_mul_of_one_le_left p s, mul_le_mul_of_nonneg_right v1 p,
    mul_le_mul_of_nonneg_right v2 p⟩

private theorem phase_sum_le (C : Config) (a : ℕ) (pub : Values C a) :
    Real.pi / 2 ^ C.Bbits + 2 * (C.Bbits - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ C.prec)) ≤
      228 * h a := by
  rw [pub.bbits, pub.prec]
  have h0 : 0 < h a := by unfold h eps; positivity
  have hsq : (1 / 2 : ℝ) ^ (2 * bits a) = h a * h a := by rw [two_mul, pow_add]; rfl
  have hn : (bits a - 1 : ℕ) ≤ 2 ^ (bits a) := (Nat.sub_le ..).trans Nat.lt_two_pow_self.le
  have hnR : ((bits a - 1 : ℕ) : ℝ) ≤ S (bits a) := by unfold S; exact_mod_cast hn
  have hid : S (bits a) * h a = 1 := by
    have hs : 0 < S (bits a) := by unfold S; positivity
    unfold h eps S; simp only [one_div, inv_pow]; exact mul_inv_cancel₀ (by positivity)
  have hh : ((bits a - 1 : ℕ) : ℝ) * h a ≤ 1 := by
    calc ((bits a - 1 : ℕ) : ℝ) * h a ≤ S (bits a) * h a := mul_le_mul_of_nonneg_right hnR h0.le
      _ = 1 := hid
  have hpre : ((bits a - 1 : ℕ) : ℝ) * (28 * (h a * h a)) ≤ 28 * h a := by
    have := mul_le_mul_of_nonneg_right hh h0.le
    linarith
  have hπ := Real.pi_pos
  have ht : ((bits a - 1 : ℕ) : ℝ) * (Real.pi * (28 * (h a * h a))) ≤ Real.pi * (28 * h a) := by
    have := mul_le_mul_of_nonneg_left hpre hπ.le
    linarith
  have hfield : Real.pi / 2 ^ (bits a) = Real.pi * h a := by
    unfold h eps; simp only [one_div, inv_pow]; ring
  rw [hsq, hfield]
  have hπ' := mul_le_mul_of_nonneg_right Real.pi_lt_four.le h0.le
  linarith

private theorem count_err_le (C : Config) (a count : ℕ) (pub : Values C a)
    (hc : (count : ℝ) ≤ 2 * (S a) ^ 2) :
    Real.sqrt (2 * (count : ℝ) / C.Q) ≤ 2 * S a * h a := by
  have qpos : (0 : ℝ) < C.Q := by rw [pub.q]; positivity
  apply Real.sqrt_le_iff.2
  refine ⟨by unfold S h eps; positivity, ?_⟩
  rw [div_le_iff₀ qpos, pub.q]
  push_cast
  have hsq : (2 : ℝ) ^ (2 * bits a) = (S (bits a)) ^ 2 := by rw [Nat.mul_comm, pow_mul]; rfl
  rw [hsq]
  have hid : S (bits a) * h a = 1 := by
    unfold h eps S; simp only [one_div, inv_pow]; exact mul_inv_cancel₀ (by positivity)
  calc 2 * (count : ℝ) ≤ 4 * (S a) ^ 2 := by linarith
    _ = 4 * (S a) ^ 2 * (S (bits a) * h a) ^ 2 := by rw [hid]; ring
    _ = (2 * S a * h a) ^ 2 * (S (bits a)) ^ 2 := by ring

private theorem scaledPhase_h (a K : ℕ) :
    (4 : ℝ) ^ K * (30 * (1 / 2 : ℝ) ^ (bits a + 2 * K)) = 30 * h a := by
  rw [pow_add, pow_mul]
  change _ = 30 * (1 / 2 : ℝ) ^ (bits a)
  have hh : ((1 / 2 : ℝ) ^ 2) ^ K = (4 ^ K : ℝ)⁻¹ := by rw [← inv_pow]; norm_num
  rw [hh]
  field_simp

/-- `TerminalFamily.Budget` at `budgetMs (u n p' + 8) (eMatMs n p) 0` and `nuTerm n p`. -/
theorem terminal_budget_ms (C₀ n p p' : ℕ) (hp1 : p ≤ p') :
    TerminalFamily.Budget (final C₀ n p') PublicDepth.cutoff
      (budgetMs (u n p' + 8) (eMatMs n p) 0) (nuTerm n p) := by
  let C := final C₀ n p'
  let a := precision n p'
  have prm := RecursiveSchedule.parameters C₀ n p'
  have hT0 := prm.terminal
  have pub : Values C a :=
    RecordPrecision.configured (RecordPrecision.scheduled
      (RecordPrecision.fields (template n a (trunc n p')) a) C₀ n)
      (u n p' + 8) n (ScheduledBank.steps (scheduled C₀ n p') C₀)
  have hd : C.d₀ ≤ 2 ^ a :=
    (PublicDepth.bounded n _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n _))
  have dc : (C.d₀ : ℝ) ≤ S a := by unfold S; exact_mod_cast hd
  have hS : (1 : ℝ) ≤ S a := one_le_pow₀ (by norm_num)
  have hc : ((Fintype.card (Fin C.d₀ ⊕ Unit)) : ℝ) ≤ 2 * (S a) ^ 2 := by
    simp; nlinarith only [dc, hS, sq_nonneg (S a - 1)]
  have hph := phase_sum_le C a pub
  have hcnt := count_err_le C a _ pub hc
  have hr0 := RecordPrecision.root_input (u n p' + 8) a (Nat.le_add_right _ _)
  have he0 := eMatMs_nonneg n p
  have he1 := eMatMs_le_128 n p
  have hB0_nonneg : 0 ≤ budgetMs (u n p' + 8) (eMatMs n p) 0 := by
    unfold budgetMs; linarith [hr0.1]
  have hB0_le_one : budgetMs (u n p' + 8) (eMatMs n p) 0 ≤ 1 := by
    unfold budgetMs
    have hha : h a ≤ 1 / 65536 := by
      unfold h eps
      exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (show 16 ≤ bits a by unfold bits; omega)).trans_eq (by norm_num)
    linarith [hr0.2]
  -- Bound the `h a` part via `231 * S a * h a = (231/65536) * (eps a)^3`.
  obtain ⟨g0, _, _⟩ := grow_h a
  have hSah : S a * h a = (eps a) ^ 3 / 65536 := by
    have hc3 := cancel_h a
    have hSpos : (0 : ℝ) < S a := by unfold S; positivity
    have heps : eps a = (S a)⁻¹ := by simp [eps, S, one_div]
    rw [heps] at hc3 ⊢
    field_simp at hc3 ⊢
    linarith
  have h1 := eps_le_half_etaMs (n := n) hp1
  have h2 := eps_le_inv_eight_maxLip (n := n) hp1
  have h3 : eps a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have heps0 : 0 ≤ eps a := by unfold eps; positivity
  have hcube : (eps a) ^ 3 ≤ (etaMs n p / 2) * (1 / (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)))) := by
    have hsq : (eps a) ^ 2 ≤ (etaMs n p / 2) * (1 / (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)))) := by
      rw [sq]; exact mul_le_mul h1 h2 heps0 (div_nonneg (etaMs_pos n p).le (by norm_num))
    calc (eps a) ^ 3 = (eps a) ^ 2 * eps a := by ring
      _ ≤ (eps a) ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
      _ = (eps a) ^ 2 := mul_one _
      _ ≤ _ := hsq
  have hPart1 : 231 * (S a * h a) ≤ (nuTerm n p) / 2 := by
    rw [hSah]
    have hMpos := maxLip_pos
    have hEta := etaMs_pos n p
    unfold nuTerm
    have h231 : 231 * ((eps a) ^ 3 / 65536) ≤
        231 * (((etaMs n p / 2) * (1 / (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))))) / 65536) := by
      gcongr
    refine h231.trans ?_
    have hcoef : (231 : ℝ) / (2 * 8 * 65536) ≤ 1 / (16 * 2) := by norm_num
    have hpos : 0 ≤ etaMs n p / max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) := by positivity
    calc 231 * (((etaMs n p / 2) * (1 / (8 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))))) / 65536)
        = (231 / (2 * 8 * 65536)) * (etaMs n p / max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) := by ring
      _ ≤ (1 / (16 * 2)) * (etaMs n p / max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) :=
          mul_le_mul_of_nonneg_right hcoef hpos
      _ = etaMs n p / (16 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) / 2 := by ring
  -- Bound the `eMatMs` part: `((1/16)^1 * eMatMs n p) / 2 = eMatMs n p / 32 ≤ nuTerm n p / 2`.
  have hPart2 : (1 / 16 : ℝ) ^ (0 + 1) * eMatMs n p / 2 ≤ nuTerm n p / 2 := by
    have hMpos := maxLip_pos
    have hL1 : (1 : ℝ) ≤ ((LMs n p : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ LMs n p := Nat.cast_nonneg _
      nlinarith
    have hrat := eMatMs_le_ratio n p
    have hdiv : eMatMs n p ≤ etaMs n p / (2 ^ 12 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) := by
      refine hrat.trans ?_
      apply div_le_div_of_nonneg_left (etaMs_pos n p).le (by positivity)
      nlinarith
    unfold nuTerm
    have hpos : 0 ≤ etaMs n p / max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) :=
      div_nonneg (etaMs_pos n p).le hMpos.le
    calc (1 / 16 : ℝ) ^ (0 + 1) * eMatMs n p / 2
        = eMatMs n p / 32 := by norm_num; ring
      _ ≤ (etaMs n p / (2 ^ 12 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)))) / 32 := by
          gcongr
      _ = (1 / (32 * 4096)) * (etaMs n p / max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) := by ring
      _ ≤ (1 / 32) * (etaMs n p / max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) :=
          mul_le_mul_of_nonneg_right (by norm_num) hpos
      _ = etaMs n p / (16 * max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff))) / 2 := by ring
  refine ⟨hT0.dim, hT0.label, hT0.record, hB0_nonneg, hB0_le_one,
    hT0.prec, hT0.bits, hT0.phase, hT0.coarse,
    by unfold nuTerm; exact div_nonneg (etaMs_pos n p).le (mul_nonneg (by norm_num) maxLip_pos.le), ?_⟩
  have heq : budgetMs (u n p' + 8) (eMatMs n p) 0 / 2 =
      (1 / 16 : ℝ) ^ (0 + 1) * eMatMs n p / 2 + PrecisionSchedule.budget (u n p' + 8) 0 / 2 := by
    unfold budgetMs; ring
  rw [heq]
  linarith [hph, hcnt, hr0.2, g0, hPart1, hPart2]

/-- `StageRecordGood.Budget` at `budgetMs (u n p' + 8) (eMatMs n p)` and `etaStage n p`. -/
theorem stage_budget_ms (C₀ n p p' : ℕ) (hp1 : p ≤ p') (hp2 : p' ≤ p + 1)
    (i : ℕ) (hi : i < (final C₀ n p').J) :
    StageRecordGood.Budget (final C₀ n p') i
      (StageRecordGood.eIn (final C₀ n p') i (budgetMs (u n p' + 8) (eMatMs n p)))
      (etaStage n p) := by
  let C := final C₀ n p'
  let a := precision n p'
  have prm := RecursiveSchedule.parameters C₀ n p'
  have hS0 := prm.stages i hi
  have pub : Values C a :=
    RecordPrecision.configured (RecordPrecision.scheduled
      (RecordPrecision.fields (template n a (trunc n p')) a) C₀ n)
      (u n p' + 8) n (ScheduledBank.steps (scheduled C₀ n p') C₀)
  have hL : C.L + 1 ≤ 2 ^ a :=
    (Nat.succ_le_succ (Nat.le_add_left _ _)).trans Nat.lt_two_pow_self
  have hd : dim C (i + 1) ≤ 2 ^ a :=
    ((PublicDepth.stage (ScheduledBank.pad (config n p') C₀ n) n i hi).1).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n _))
  have hl : (C.L : ℝ) + 1 ≤ S a := by unfold S; exact_mod_cast hL
  have hsum : (dim C i : ℝ) + (C.drop (i + 1) : ℝ) ≤ S a := by unfold S; exact_mod_cast hd
  have hS : (1 : ℝ) ≤ S a := one_le_pow₀ (by norm_num)
  have hP : 0 < h a := by unfold h eps; positivity
  obtain ⟨g0, g1, g2⟩ := grow_h a
  have g3 := cancel_h a
  -- Split `e_total = e_ms + e₀` where `e_ms = (1/16)^(i+2) * eMatMs n p ≤ eMatMs n p / 256`
  set e₀ := StageRecordGood.eIn C i (PrecisionSchedule.budget (u n p' + 8)) with he₀def
  set em := (1 / 16 : ℝ) ^ (i + 1 + 1) * eMatMs n p with hemdef
  have hsplit : StageRecordGood.eIn C i (budgetMs (u n p' + 8) (eMatMs n p)) = em + e₀ := by
    dsimp only [em, e₀]; unfold StageRecordGood.eIn budgetMs; ring
  have hinc := RecordPrecision.incoming (scheduled C₀ n p') (u n p' + 8) n a
    (ScheduledBank.steps (scheduled C₀ n p') C₀) i (Nat.le_add_right _ _)
  have he₀0 : 0 ≤ e₀ := hinc.1
  have he₀2 : e₀ ≤ 2 * h a := hinc.2
  have hem0 : 0 ≤ em := mul_nonneg (by positivity) (eMatMs_nonneg n p)
  have hem_le : em ≤ eMatMs n p / 256 := by
    have hp : (1 / 16 : ℝ) ^ (i + 1 + 1) ≤ (1 / 16 : ℝ) ^ (2 : ℕ) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hmul := mul_le_mul_of_nonneg_right hp (eMatMs_nonneg n p)
    exact hmul.trans_eq (by norm_num; ring)
  -- Bound `(C.L + 1)^2 ≤ 200005^2 * (LMs n p + 1)^2`.
  have hCL_le : (C.L : ℝ) + 1 ≤ 200005 * ((LMs n p : ℝ) + 1) := by
    have hN : trunc n p' + 1 ≤ 200005 * (LMs n p + 1) := trunc_succ_le_LMs hp2
    exact_mod_cast hN
  have hCL_sq : ((C.L : ℝ) + 1) ^ 2 ≤ (200005 : ℝ) ^ 2 * ((LMs n p : ℝ) + 1) ^ 2 := by
    calc ((C.L : ℝ) + 1) ^ 2 ≤ (200005 * ((LMs n p : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hCL_le 2
      _ = (200005 : ℝ) ^ 2 * ((LMs n p : ℝ) + 1) ^ 2 := by ring
  -- Bound the `em` contribution to `colError`: `2 * (C.L + 1)^2 * em ≤ etaMs n p / 131072`.
  have hEmCol : 2 * ((C.L : ℝ) + 1) ^ 2 * em ≤ etaMs n p / 131072 := by
    have hM200 : (200005 : ℝ) ^ 2 ≤ max 1 (ampLip (FixedTerminal.rounds PublicDepth.cutoff)) := by
      have h18 : (200005 : ℝ) ^ 2 ≤ (4 : ℝ) ^ (18 : ℕ) := by norm_num
      have hpow : (4 : ℝ) ^ (18 : ℕ) ≤ (4 : ℝ) ^ (65538 : ℕ) :=
        pow_le_pow_right₀ (by norm_num) (by decide)
      have hamp : (4 : ℝ) ^ (65538 : ℕ) ≤ ampLip (FixedTerminal.rounds PublicDepth.cutoff) := by
        rw [q_rounds_eq]
        exact ampLip_ge_four_pow 65538
      exact (h18.trans (hpow.trans hamp)).trans (le_max_right _ _)
    have hrat : eMatMs n p ≤ etaMs n p / (2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 * (200005 : ℝ) ^ 2) := by
      refine (eMatMs_le_ratio n p).trans ?_
      apply div_le_div_of_nonneg_left (etaMs_pos n p).le (by positivity)
      exact mul_le_mul_of_nonneg_left hM200 (by positivity)
    have hposL : (0 : ℝ) < ((LMs n p : ℝ) + 1) ^ 2 := by positivity
    calc 2 * ((C.L : ℝ) + 1) ^ 2 * em
        ≤ 2 * ((200005 : ℝ) ^ 2 * ((LMs n p : ℝ) + 1) ^ 2) * (eMatMs n p / 256) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hCL_sq (by norm_num)) hem_le hem0 (by positivity)
      _ ≤ 2 * ((200005 : ℝ) ^ 2 * ((LMs n p : ℝ) + 1) ^ 2) *
          ((etaMs n p / (2 ^ 12 * ((LMs n p : ℝ) + 1) ^ 2 * (200005 : ℝ) ^ 2)) / 256) := by gcongr
      _ = etaMs n p / 524288 := by field_simp; ring
      _ ≤ etaMs n p / 131072 := by linarith [etaMs_pos n p]
  -- Bound `colError C i e₀ ≤ 36 * (S a)^3 * h a`.
  have hphase : StageRecordGood.phaseError C i ≤ 30 * S a * h a := by
    unfold StageRecordGood.phaseError
    have hz := scaledPhase_h a C.K
    rw [← pub.zbits] at hz
    rw [hz]
    have ds0 : (0 : ℝ) ≤ dim C i := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_right (by linarith : (C.drop (i + 1) : ℝ) ≤ S a) hP.le
    change (C.drop (i + 1) : ℝ) * (30 * h a) ≤ _
    linarith
  have hcol0 : StageRecordGood.colError C i e₀ ≤ 36 * (S a) ^ 3 * h a := by
    have hL2 : ((C.L : ℝ) + 1) ^ 2 ≤ (S a) ^ 2 := pow_le_pow_left₀ (by positivity) hl _
    have t1 := mul_le_mul hL2 he₀2 he₀0 (sq_nonneg (S a))
    have t2 := mul_le_mul_of_nonneg_right (by linarith : 1 + (C.drop (i + 1) : ℝ) + (dim C i : ℝ) ≤ 2 * S a) hP.le
    have t3 : StageRecordGood.phaseError C i + (1 + (C.drop (i + 1) : ℝ) + (dim C i : ℝ)) * h a ≤
        32 * (S a * h a) := by linarith
    have pn : 0 ≤ StageRecordGood.phaseError C i := by unfold StageRecordGood.phaseError; positivity
    have nn : 0 ≤ StageRecordGood.phaseError C i + (1 + (C.drop (i + 1) : ℝ) + (dim C i : ℝ)) * h a := by
      positivity
    have t4 := mul_le_mul hL2 t3 nn (sq_nonneg (S a))
    unfold StageRecordGood.colError
    rw [pub.row]
    change 2 * ((C.L : ℝ) + 1) ^ 2 * e₀ +
      ((C.L : ℝ) + 1) ^ 2 * (StageRecordGood.phaseError C i +
        (1 + (C.drop (i + 1) : ℝ) + (dim C i : ℝ)) * h a) ≤ _
    linarith only [t1, t4, g2]
  have hcolSplit : StageRecordGood.colError C i (em + e₀) =
      2 * ((C.L : ℝ) + 1) ^ 2 * em + StageRecordGood.colError C i e₀ := by
    unfold StageRecordGood.colError; ring
  have hph := phase_sum_le C a pub
  have hcnt_le : ((Fintype.card ((Fin (C.L + 1) × Fin (dim C i)) ⊕ Unit)) : ℝ) ≤ 2 * (S a) ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    push_cast
    have ds0 : (0 : ℝ) ≤ dim C i := Nat.cast_nonneg _
    have ss0 : (0 : ℝ) ≤ C.drop (i + 1) := Nat.cast_nonneg _
    have h₁ := mul_le_mul hl (by linarith : (dim C i : ℝ) ≤ S a) ds0 (by unfold S; positivity)
    change ((C.L : ℝ) + 1) * (dim C i : ℝ) + 1 ≤ _
    nlinarith only [h₁, hS, sq_nonneg (S a - 1)]
  have hcnt := count_err_le C a _ pub hcnt_le
  have heps_half := eps_le_half_etaMs (n := n) hp1
  have hEta1 := etaMs_le_one n p
  have hEta0 := (etaMs_pos n p).le
  have hInt : StageRecordGood.intervalError C i (em + e₀) ≤ etaStage n p / 8 := by
    unfold StageRecordGood.intervalError etaStage
    rw [hcolSplit]
    linarith only [hph, hcnt, hcol0, hEmCol, g0, g1, g2, g3, heps_half, hEta0]
  have hCol13 : StageRecordGood.colError C i (em + e₀) ≤ 1 / 3 := by
    have hnonneg : 0 ≤ Real.pi / 2 ^ C.Bbits +
        2 * (C.Bbits - 1 : ℕ) * (Real.pi * (28 * (1 / 2 : ℝ) ^ C.prec)) +
        Real.sqrt (2 * Fintype.card ((Fin (C.L + 1) × Fin (dim C i)) ⊕ Unit) / C.Q) := by
      have := Real.pi_pos; positivity
    have hInt' : StageRecordGood.intervalError C i (em + e₀) ≤ etaMs n p / 128 := by
      unfold etaStage at hInt; linarith
    unfold StageRecordGood.intervalError at hInt'
    linarith
  have hSmall : (C.L : ℝ) * (em + e₀) < 1 := by
    have hCL1 : (C.L : ℝ) ≤ ((C.L : ℝ) + 1) ^ 2 := by
      have : (0 : ℝ) ≤ C.L := Nat.cast_nonneg _; nlinarith
    have hm1 : (C.L : ℝ) * em ≤ 2 * ((C.L : ℝ) + 1) ^ 2 * em := by
      have : (C.L : ℝ) * em ≤ ((C.L : ℝ) + 1) ^ 2 * em := mul_le_mul_of_nonneg_right hCL1 hem0
      nlinarith [mul_nonneg (sq_nonneg ((C.L : ℝ) + 1)) hem0]
    have hm2 : (C.L : ℝ) * e₀ < 1 / 2 := by
      have h1 : (C.L : ℝ) * e₀ ≤ S a * (2 * h a) :=
        mul_le_mul (by linarith) he₀2 he₀0 (by unfold S; positivity)
      have he1 : eps a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith only [h1, g1, g2, g3, he1]
    linarith
  rw [hsplit]
  exact ⟨hSmall, hS0.zbits, hS0.zprec, hS0.zerror, hS0.prec, hS0.bits, hS0.phase, hS0.coarse,
    hCol13, hInt⟩

/-- `RecursiveCircuit.Public` for `final C₀ n p'` at `(nuTerm n p, etaStage n p, etaStage n p / 8)`. -/
theorem public_ms (C₀ n p p' : ℕ) (hp1 : p ≤ p') :
    RecursiveCircuit.Public (final C₀ n p') PublicDepth.cutoff
      (nuTerm n p) (etaStage n p) (etaStage n p / 8) := by
  let C := final C₀ n p'
  let a := precision n p'
  have prm := RecursiveSchedule.parameters C₀ n p'
  have hP0 := prm.circuit
  have hPosEta : 0 < etaStage n p := by unfold etaStage; exact div_pos (etaMs_pos n p) (by norm_num)
  have hPosNu : 0 ≤ nuTerm n p := by
    unfold nuTerm; exact div_nonneg (etaMs_pos n p).le (mul_nonneg (by norm_num) maxLip_pos.le)
  have hcertQ : 8 * (2 ^ C.K₁ : ℝ) / (etaStage n p / 8) ^ 2 ≤ C.Q := by
    have hK1 : C.K₁ = 2 * a + 2 := rfl
    have hQ : C.Q = 2 ^ (2 * bits a) := rfl
    rw [hK1, hQ]
    have h1 := eps_le_half_etaMs (n := n) hp1
    -- `etaStage n p / 8 = etaMs n p / 128`, and `eps a = (1/2)^a ≤ etaMs n p / 2`,
    -- so `1 / (etaStage n p / 8) = 128 / etaMs n p ≤ 64 / eps a = 64 * 2^a = 2^(a + 6)`.
    have hinv : (etaStage n p / 8)⁻¹ ≤ (2 : ℝ) ^ (a + 6) := by
      have hpos1 : 0 < etaStage n p / 8 := by positivity
      rw [inv_le_iff_one_le_mul₀ hpos1]
      have he : (2 : ℝ) ^ (a + 6) = 64 * (2 : ℝ) ^ a := by rw [pow_add]; norm_num; ring
      have heps2 : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a = 1 := by simp only [one_div, inv_pow]; field_simp
      unfold etaStage
      have hmul := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ) ^ a by positivity)
      change (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ a ≤ (etaMs n p / 2) * (2 : ℝ) ^ a at hmul
      rw [heps2] at hmul
      rw [he]
      linarith
    have hsq : ((etaStage n p / 8)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ (a + 6)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hinv 2
    have hle : 8 * (2 ^ (2 * a + 2) : ℝ) / (etaStage n p / 8) ^ 2 ≤ (2 : ℝ) ^ (4 * a + 17) := by
      rw [div_eq_mul_inv, ← inv_pow]
      calc 8 * (2 ^ (2 * a + 2) : ℝ) * ((etaStage n p / 8)⁻¹) ^ 2
          ≤ 8 * (2 ^ (2 * a + 2) : ℝ) * ((2 : ℝ) ^ (a + 6)) ^ 2 := by gcongr
        _ = (2 : ℝ) ^ (4 * a + 17) := by
            rw [← pow_mul, show (a + 6) * 2 = 2 * a + 12 by omega]
            have e8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [e8, ← pow_add, ← pow_add,
              show 3 + (2 * a + 2) + (2 * a + 12) = 4 * a + 17 by omega]
    have hpow : (2 : ℝ) ^ (4 * a + 17) ≤ (2 : ℝ) ^ (2 * bits a) :=
      pow_le_pow_right₀ (by norm_num) (by unfold bits; omega)
    have hQcast : ((2 ^ (2 * bits a) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * bits a) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [hQcast]
    exact hle.trans hpow
  refine ⟨hP0.small, hP0.label, hP0.record, hPosNu, hPosEta.le, fun i hi => ?_⟩
  have hst := hP0.stage i hi
  exact ⟨hst.prime, hst.sP, hst.LP, hst.wrap, hst.posL, hst.size, hPosEta,
    hst.capacity, hst.row, hst.record, div_pos hPosEta (by norm_num), le_rfl, hcertQ⟩

/-- Total recursive circuit error bound `err ≤ (1 / 2)^p / 64` for both `p' = p` and `p' = p + 1`. -/
theorem err_ms_le (C₀ n p p' : ℕ) (hp1 : p ≤ p') :
    err (final C₀ n p') PublicDepth.cutoff (nuTerm n p) (etaStage n p) (final C₀ n p').J ≤
      (1 / 2 : ℝ) ^ p / 64 := by
  let q := FixedTerminal.rounds PublicDepth.cutoff
  let J := PublicDepth.levels n
  have hJeq : (final C₀ n p').J = J := rfl
  have hLeq : (final C₀ n p').L = trunc n p' := rfl
  rw [hJeq]
  unfold err
  rw [hLeq]
  have hMpos := maxLip_pos
  have hLip0 : 0 ≤ ampLip q := by unfold ampLip; positivity
  have hTerm : ampLip q * nuTerm n p ≤ etaMs n p / 16 := by
    unfold nuTerm
    have h1 : ampLip q ≤ max 1 (ampLip q) := le_max_right _ _
    calc ampLip q * (etaMs n p / (16 * max 1 (ampLip q)))
        = (ampLip q / max 1 (ampLip q)) * (etaMs n p / 16) := by ring
      _ ≤ 1 * (etaMs n p / 16) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith [etaMs_pos n p])
          exact (div_le_one hMpos).2 h1
      _ = etaMs n p / 16 := one_mul _
  -- `(1 / 2) ^ (2 * trunc n p') ≤ etaStage n p = etaMs n p / 16`
  have hTail : (1 / 2 : ℝ) ^ (2 * trunc n p') ≤ etaStage n p := by
    have h1 := eps_le_half_etaMs (n := n) hp1
    have h2 : (1 / 2 : ℝ) ^ (2 * trunc n p') ≤
        (1 / 2 : ℝ) ^ (2 * (p + RecursiveAccuracy.offset q J + 3)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        (by dsimp only [q, J]; unfold trunc RecursiveAccuracy.depth; omega)
    have hoff := offset_two_pow_ge n
    have hoffR : (32 * ((J : ℝ) + 1)) ≤ (2 : ℝ) ^ RecursiveAccuracy.offset q J := by
      exact_mod_cast hoff
    have h3 : (1 / 2 : ℝ) ^ (2 * (p + RecursiveAccuracy.offset q J + 3)) ≤ etaStage n p := by
      unfold etaStage etaMs
      rw [div_div, le_div_iff₀ (by positivity)]
      have heq : (1 / 2 : ℝ) ^ (2 * (p + RecursiveAccuracy.offset q J + 3)) =
          ((1 / 2 : ℝ) ^ p) ^ 2 * ((1 / 2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 * (1 / 64) := by
        rw [show 2 * (p + RecursiveAccuracy.offset q J + 3) =
            (p + p) + (RecursiveAccuracy.offset q J + RecursiveAccuracy.offset q J) + 6 by omega,
          pow_add, pow_add, pow_add, pow_add]
        norm_num; ring
      rw [heq]
      have hp1le : (1 / 2 : ℝ) ^ p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hJge : (1 : ℝ) ≤ (J : ℝ) + 1 := by have : (0 : ℝ) ≤ J := Nat.cast_nonneg _; linarith
      have hsq : 1024 * ((J : ℝ) + 1) ≤ ((2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 := by
        calc 1024 * ((J : ℝ) + 1) ≤ 1024 * ((J : ℝ) + 1) ^ 2 := by nlinarith
          _ = (32 * ((J : ℝ) + 1)) ^ 2 := by ring
          _ ≤ ((2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hoffR 2
      have h2048 : 128 * ((J : ℝ) + 1) * 16 ≤ 64 * ((2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 := by
        linarith
      calc ((1 / 2 : ℝ) ^ p) ^ 2 * ((1 / 2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 * (1 / 64) *
            (128 * ((J : ℝ) + 1) * 16)
          = (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p *
            (((1 / 2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 *
              ((128 * ((J : ℝ) + 1) * 16) / 64)) := by ring
        _ ≤ (1 / 2 : ℝ) ^ p * 1 *
            (((1 / 2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 *
              ((64 * ((2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2) / 64)) := by
            have hA : (1 / 2 : ℝ) ^ p * (1 / 2 : ℝ) ^ p ≤ (1 / 2 : ℝ) ^ p * 1 :=
              mul_le_mul_of_nonneg_left hp1le (by positivity)
            have hB : ((1 / 2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 *
                ((128 * ((J : ℝ) + 1) * 16) / 64) ≤
                ((1 / 2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2 *
                ((64 * ((2 : ℝ) ^ RecursiveAccuracy.offset q J) ^ 2) / 64) := by gcongr
            exact mul_le_mul hA hB (by positivity) (by positivity)
        _ = (1 / 2 : ℝ) ^ p := by
            simp only [one_div, inv_pow]
            field_simp
    exact h2.trans h3
  have hStage : (J : ℝ) * (16 * ((1 / 2 : ℝ) ^ (2 * trunc n p') + etaStage n p)) ≤
      2 * (J : ℝ) * etaMs n p := by
    have h1 : 16 * ((1 / 2 : ℝ) ^ (2 * trunc n p') + etaStage n p) ≤ 2 * etaMs n p := by
      unfold etaStage at hTail ⊢; linarith
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
    nlinarith
  have hSum : etaMs n p / 16 + 2 * (J : ℝ) * etaMs n p ≤ (1 / 2 : ℝ) ^ p / 64 := by
    have hEta0 := (etaMs_pos n p).le
    have hle : etaMs n p / 16 + 2 * (J : ℝ) * etaMs n p ≤ 2 * ((J : ℝ) + 1) * etaMs n p := by
      linarith
    refine hle.trans_eq ?_
    unfold etaMs
    have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    field_simp; ring
  linarith

/-! ## Section 4: Logical Theorem J.1 endpoints under `tauMs n p` -/

/-- Every complete seed tape on which `JoinedHistory.AllPaths` holds under `budgetMs` satisfies
the logical joint-output event `JointOutputSchedule.event` at the verbatim manuscript operator-norm
tolerance `‖Exec.cm X.get - U‖ ≤ tauMs n p`. -/
theorem event_of_allPaths_ms {k rank : ℕ} (s : Bilinear.Scheme k rank)
    (correct : Bilinear.BaseIdentity s) (hk : 1 < k) (C₀ n p : ℕ)
    (X : Data C₀ n p) (U : Target C₀ n p)
    (hU : U ∈ unitaryGroup _ ℂ) (hin : ‖Exec.cm X.get - U‖ ≤ tauMs n p)
    {ε : ℝ} (hp : (1 / 2 : ℝ) ^ p ≤ ε) :
    let D := scheduled C₀ n p
    let C := final C₀ n p
    let g := ScheduledBank.steps D C₀
    let B := budgetMs (u n p + 8) (eMatMs n p)
    let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) X
    let F := GateBank.mixer (C := C) g (GateFactor.front C)
    ∀ t : Pipeline.SeedPrefix, t.length = D.J →
      JoinedHistory.AllPaths S F U B t →
      event s hk C₀ n p X U ε t := by
  let D := scheduled C₀ n p
  let C := final C₀ n p
  let g := ScheduledBank.steps D C₀
  let B := budgetMs (u n p + 8) (eMatMs n p)
  let bits := ScheduledBank.seedBits C₀ n
  let S := PhysicalBank.setup C g bits X
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
  let F := GateBank.mixer (C := C) g (GateFactor.front C)
  have hinB : ‖Exec.cm X.get - U‖ ≤ B D.J := hin.trans (tauMs_le_budgetMs (u n p + 8) n p)
  dsimp only
  intro t ht ha
  have H := bank_accuracy_ms D (u n p + 8) n (by omega) (eMatMs_nonneg n p) (eMatMs_le_128 n p)
    g bits X U hU hinB
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1)
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).2.2.2.1) t
  have G := StageRecordPaths.of_allPaths S t g H
    (terminal_budget_ms C₀ n p p le_rfl)
    (fun i hi => stage_budget_ms C₀ n p p le_rfl (by omega) i hi) ha ht
  have hPub := public_ms C₀ n p p le_rfl
  have herr := err_ms_le C₀ n p p le_rfl
  have hs8 : 4 * Real.sqrt 2 ≤ 8 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h4 : 4 * Real.sqrt 2 * err C PublicDepth.cutoff (nuTerm n p) (etaStage n p) C.J ≤
      (1 / 2 : ℝ) ^ p := by
    have h0 : 0 ≤ err C PublicDepth.cutoff (nuTerm n p) (etaStage n p) C.J := by
      unfold err; have := hPub.nu; have := hPub.eta
      have : 0 ≤ ampLip (FixedTerminal.rounds PublicDepth.cutoff) := by unfold ampLip; positivity
      positivity
    calc 4 * Real.sqrt 2 * err C PublicDepth.cutoff (nuTerm n p) (etaStage n p) C.J
        ≤ 8 * ((1 / 2 : ℝ) ^ p / 64) := mul_le_mul hs8 herr h0 (by norm_num)
      _ ≤ (1 / 2 : ℝ) ^ p := by
          have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
          linarith
  exact JointOutputRoot.whole s correct hk g (fill S t) _ hPub X U hU G (h4.trans hp)

/-- General bilinear-scheme bad-tape bound under the verbatim manuscript operator tolerance
`‖Exec.cm X.get - U‖ ≤ tauMs n p`. -/
theorem supplied_manuscript_tol {k rank : ℕ} (s : Bilinear.Scheme k rank)
    (correct : Bilinear.BaseIdentity s) (hk : 1 < k) (C₀ n p r : ℕ)
    (mix : ScheduledBank.Mixing C₀) (X : Data C₀ n p) (U : Target C₀ n p)
    (hU : U ∈ unitaryGroup _ ℂ) (hin : ‖Exec.cm X.get - U‖ ≤ tauMs n p)
    {ε : ℝ} (hp : (1 / 2 : ℝ) ^ p ≤ ε) :
    2 ^ r * badCount C₀ n p r (event s hk C₀ n p X U ε) ≤
      2 ^ (RecursiveTape.fairBits C₀ n p r) := by
  let D := scheduled C₀ n p
  let B := budgetMs (u n p + 8) (eMatMs n p)
  have hinB : ‖Exec.cm X.get - U‖ ≤ B D.J := hin.trans (tauMs_le_budgetMs (u n p + 8) n p)
  have imp := event_of_allPaths_ms s correct hk C₀ n p X U hU hin hp
  have ub := seed_terminal_ms (config n p) C₀ n (u n p) r (eMatMs_nonneg n p) (eMatMs_le_128 n p)
    mix X U hU hinB
  rw [← RecursiveTape.denominator]
  exact (Nat.mul_le_mul_left (2 ^ r) (ElemJ1.count_le' _ _ D.J _ _ imp D.J [] (by simp))).trans ub

/-- **Logical Theorem J.1 on the single all-phase-histories event `JoinedHistory.AllPaths` at
the verbatim manuscript operator-norm tolerance `‖Exec.cm X.get - U‖ ≤ tauMs n p`**: from published
mixing premises (`Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`,
`Published.BHH_Theorem5_Item1`), every complete tape satisfying `AllPaths` satisfies
`JointOutputSchedule.event` for every certified bilinear scheme and `(1 / 2)^p ≤ ε`, and
`AllPaths` itself fails with probability at most `δ` whenever `(1 / 2)^r ≤ δ`. -/
theorem allPaths_manuscript_tol
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) :
    ∃ C₀ : ℕ, ∀ (n p : ℕ) (X : Data C₀ n p) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ‖Exec.cm X.get - U‖ ≤ tauMs n p →
      let D := scheduled C₀ n p
      let C := final C₀ n p
      let g := ScheduledBank.steps D C₀
      let B := budgetMs (u n p + 8) (eMatMs n p)
      let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) X
      let F := GateBank.mixer (C := C) g (GateFactor.front C)
      (∀ {k rank : ℕ} (s : Bilinear.Scheme k rank), Bilinear.BaseIdentity s → ∀ (hk : 1 < k)
        {ε : ℝ}, (1 / 2 : ℝ) ^ p ≤ ε →
        ∀ t : Pipeline.SeedPrefix, t.length = D.J →
          JoinedHistory.AllPaths S F U B t → event s hk C₀ n p X U ε t) ∧
      (∀ (r : ℕ) {δ : ℝ}, (1 / 2 : ℝ) ^ r ≤ δ →
        (Nat.cast (badCount C₀ n p r (fun t => JoinedHistory.AllPaths S F U B t)) : ℝ) /
          2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ) := by
  obtain ⟨C₀, ⟨mix⟩⟩ := Published.mixingHolds_of_published hB hBG hBHH5
  refine ⟨C₀, fun n p X U hU hin => ?_⟩
  intro D C g B S F
  refine ⟨fun s correct hk ε hp =>
    event_of_allPaths_ms s correct hk C₀ n p X U hU hin hp, fun r δ hr => ?_⟩
  have hinB : ‖Exec.cm X.get - U‖ ≤ B D.J := hin.trans (tauMs_le_budgetMs (u n p + 8) n p)
  have ub := seed_terminal_ms (config n p) C₀ n (u n p) r (eMatMs_nonneg n p) (eMatMs_le_128 n p)
    mix X U hU hinB
  have hcount : 2 ^ r * badCount C₀ n p r (fun t => JoinedHistory.AllPaths S F U B t) ≤
      2 ^ (RecursiveTape.fairBits C₀ n p r) := by
    rw [← RecursiveTape.denominator]
    exact (Nat.mul_le_mul_left (2 ^ r)
      (ElemJ1.count_le' _ _ D.J _ _ (fun _ _ ha => ha) D.J [] (by simp))).trans ub
  refine le_trans ?_ hr
  rw [one_div, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm]
  have hR := (Nat.cast_le (α := ℝ)).mpr hcount
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hR

/-- Closed-mixing logical Theorem J.1 probability endpoint under `‖Exec.cm X.get - U‖ ≤ tauMs n p`. -/
theorem probability_manuscript_tol_closed (h : ClosedMixing.MixingHolds) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ‖Exec.cm X.get - U‖ ≤ tauMs n p →
      ∀ {ε δ : ℝ}, (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p X U ε) : ℝ) /
        2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  obtain ⟨C₀, ⟨mix⟩⟩ := h
  refine ⟨C₀, fun n p r X U hU hin ε δ hp hr => ?_⟩
  have hn := supplied_manuscript_tol Strassen.formula
    (Bilinear.base_of_certificate _ Strassen.certificate) (by decide) C₀ n p r mix X U hU hin hp
  refine le_trans ?_ hr
  rw [one_div, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast hn

/-- **Logical Theorem J.1 probability endpoint under the verbatim manuscript operator-norm
tolerance `‖Exec.cm X.get - U‖ ≤ tauMs n p`**, from published mixing premises (`Cited.Boykin_Sec3`,
`Published.BourgainGamburd_Theorem1`, `Published.BHH_Theorem5_Item1`). -/
theorem probability_manuscript_tol
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) :
    ∃ C₀ : ℕ, ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
      ‖Exec.cm X.get - U‖ ≤ tauMs n p →
      ∀ {ε δ : ℝ}, (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
      (badCount C₀ n p r (event Strassen.formula (by decide) C₀ n p X U ε) : ℝ) /
        2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  probability_manuscript_tol_closed (Published.mixingHolds_of_published hB hBG hBHH5)

end

end LinearQuerySynthesis.RandomSubcubic.ManuscriptTol

/-! ## Section 5: Combined logical quantum + product endpoint under `tauMs n p` -/

namespace LinearQuerySynthesis.RandomSubcubic.Published

noncomputable section

open Matrix Exec OracleRecords RecordHistory RecursiveSchedule RecursiveCircuit JointOutputSchedule
open ComplexStageSchedule ComplexStageKernel ComplexWireChain Bilinear BilinearEmit IndexCost
open Exponent ComplexStageExponent ManuscriptTol

/-- **Combined logical Theorem J.1 quantum probability and `N^{9/4 + γ}` certified product-kernel
endpoint under the verbatim manuscript operator tolerance `‖Exec.cm X.get - U‖ ≤ tauMs n p`**
(zero `DenseInputGuarantee.Near` assumption), from `Cited.Boykin_Sec3`,
`BourgainGamburd_Theorem1`, `BHH_Theorem5_Item1`, `Exponent.RationalNineQuarters`, and `γ > 0`. -/
theorem quantum_and_product_of_published_ms
    (hB : Cited.Boykin_Sec3)
    (hBG : BourgainGamburd_Theorem1)
    (hBHH5 : BHH_Theorem5_Item1)
    (extRank : Exponent.RationalNineQuarters) (γ : ℝ) (hg : 0 < γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9 / 4 + γ)) (C S : ℕ) (B : ℝ),
      0 < B ∧
      (∀ (n p i : ℕ), i < PublicDepth.levels n →
        let A := shape C₀ n p i
        let q := Rational.clear f.formula
        let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
          (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) f.side) (by simpa [pow_two] using f.dense))) C S
        Certified K ∧ (K.cost : ℝ) ≤
          2 * (f.k * (xsize n) : ℕ) ^ 2 * (coeff q C S * (ysize C₀ n p) : ℕ) + 1 +
          B * ((xsize n : ℕ) : ℝ) ^ (9 / 4 + γ) * ((ysize C₀ n p : ℕ) : ℝ) ^ 3) ∧
      ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm X.get - U‖ ≤ tauMs n p →
        ∀ (ε δ : ℝ), (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
        (badCount C₀ n p r
            (event (Rational.clear f.formula) f.side C₀ n p X U ε) : ℝ) /
          2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ := by
  obtain ⟨C₀, ⟨mix⟩⟩ := mixingHolds_of_published hB hBG hBHH5
  obtain ⟨f, C, S, B, -, hBpos, hKern⟩ := SameFormula.quantum_and_product extRank γ hg
  refine ⟨C₀, f, C, S, B, hBpos, fun n p i hi => hKern C₀ n p i hi,
    fun n p r X U hU hin ε δ hp hr => ?_⟩
  have br := supplied_manuscript_tol (Rational.clear f.formula)
    (Bilinear.base_of_certificate _ (Rational.certificate_clear _ f.coeffs)) f.side
    C₀ n p r mix X U hU hin hp
  refine le_trans ?_ hr
  rw [one_div, inv_pow, ← one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  rw [one_mul, mul_comm]
  exact_mod_cast br

/-- Same combined logical quantum + product endpoint under `tauMs n p`, parameterized directly by
`Cited.AVZ_Theorem_1_1`. -/
theorem quantum_and_product_of_published_ms_avz
    (hB : Cited.Boykin_Sec3)
    (hBG : BourgainGamburd_Theorem1)
    (hBHH5 : BHH_Theorem5_Item1)
    (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hg : 0 < γ) :
    ∃ (C₀ : ℕ) (f : Exponent.Fixed (9 / 4 + γ)) (C S : ℕ) (B : ℝ),
      0 < B ∧
      (∀ (n p i : ℕ), i < PublicDepth.levels n →
        let A := shape C₀ n p i
        let q := Rational.clear f.formula
        let K := A.kernel q f.side (Nat.zero_lt_of_lt (lt_of_lt_of_le
          (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) f.side) (by simpa [pow_two] using f.dense))) C S
        Certified K ∧ (K.cost : ℝ) ≤
          2 * (f.k * (xsize n) : ℕ) ^ 2 * (coeff q C S * (ysize C₀ n p) : ℕ) + 1 +
          B * ((xsize n : ℕ) : ℝ) ^ (9 / 4 + γ) * ((ysize C₀ n p : ℕ) : ℝ) ^ 3) ∧
      ∀ (n p r : ℕ) (X : Data C₀ n p) (U : Target C₀ n p),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm X.get - U‖ ≤ tauMs n p →
        ∀ (ε δ : ℝ), (1 / 2 : ℝ) ^ p ≤ ε → (1 / 2 : ℝ) ^ r ≤ δ →
        (badCount C₀ n p r
            (event (Rational.clear f.formula) f.side C₀ n p X U ε) : ℝ) /
          2 ^ (RecursiveTape.fairBits C₀ n p r) ≤ δ :=
  quantum_and_product_of_published_ms hB hBG hBHH5
    (Cited.rationalNineQuarters_of_published avz) γ hg

end

end LinearQuerySynthesis.RandomSubcubic.Published

/-! ## Section 6: Elementary Theorem J.1 with direct physical readout under `tauMs n p` -/

namespace LinearQuerySynthesis.RandomSubcubic.MixingBridge

noncomputable section

open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit ElemJ1 ManuscriptTol
attribute [local instance] RecursiveCircuit.nzDim

/-- **Elementary Theorem J.1 on the single all-phase-histories event `JoinedHistory.AllPaths`
with explicit `Elem.amp3Ops dW ops`, direct physical partial-trace readout on `dW`
(`ElemJ1.usesE_phys`), published mixing premises, and the verbatim manuscript operator-norm
tolerance `‖Exec.cm Xd.get - U‖ ≤ ManuscriptTol.tauMs n p`** (the exact `p` tolerance, not
`p + 1`): every complete tape satisfying `AllPaths` simultaneously satisfies `usesE_phys` (for
every certified bilinear scheme), and `AllPaths` itself has bad-tape count at most
`2^{fairBits - r}` for every `r`. -/
theorem j1_elementary_amp3_phys_allPaths_of_published_ms (hRz : Elem.RzSynth)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    let B := budgetMs (u n (p + 1) + 8) (eMatMs n p)
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X)),
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ tauMs n p →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        let F := GateBank.mixer (C := C) g (GateFactor.front C)
        (∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
          (t : Pipeline.SeedPrefix), t.length = D.J →
          JoinedHistory.AllPaths S F U B t →
          usesE_phys (final_top C₀ n (p + 1)) dW
            (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)
            aW ops U ((1 / 2 : ℝ) ^ p)) ∧
        ∀ r : ℕ,
          2 ^ r * badCount C₀ n (p + 1) r (fun t => JoinedHistory.AllPaths S F U B t) ≤
            2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) := by
  obtain ⟨C₀, ⟨mix⟩⟩ := Published.mixingHolds_of_published hB hBG hBHH5
  obtain ⟨c, k, h⟩ := ElemJ1.j1_elementary_localGood_of_top hRz C₀ (ElemJ1.topSpecT C₀)
  refine ⟨C₀, c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro Xd U hU hin
  let D := scheduled C₀ n (p + 1)
  let C := final C₀ n (p + 1)
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
  let g := ScheduledBank.steps D C₀
  let B := budgetMs (u n (p + 1) + 8) (eMatMs n p)
  let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
  have hinB : ‖Exec.cm Xd.get - U‖ ≤ B D.J :=
    hin.trans (tauMs_le_budgetMs (u n (p + 1) + 8) n p)
  have hPub := public_ms C₀ n p (p + 1) (Nat.le_succ p)
  have herr : (1 / 2 : ℝ) ^ (p + 5) + err C PublicDepth.cutoff (nuTerm n p) (etaStage n p) C.J ≤
      (1 / 2 : ℝ) ^ p / 8 := by
    have h1 := err_ms_le C₀ n p (p + 1) (Nat.le_succ p)
    have h2 : (1 / 2 : ℝ) ^ (p + 5) = (1 / 2 : ℝ) ^ p / 32 := by rw [pow_add]; norm_num; ring
    have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
    linarith
  refine ⟨fun s hs hk t ht ha => ?_, fun r => ?_⟩
  · have H := bank_accuracy_ms D (u n (p + 1) + 8) n (by omega)
      (eMatMs_nonneg n p) (eMatMs_le_128 n p) g (ScheduledBank.seedBits C₀ n) Xd U hU hinB
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n (p + 1)) C₀ n) n i hi).1)
      (fun i hi => (PublicDepth.stage (ScheduledBank.pad (config n (p + 1)) C₀ n) n i hi).2.2.2.1) t
    have G := StageRecordPaths.of_allPaths S t g H
      (terminal_budget_ms C₀ n p (p + 1) (Nat.le_succ p))
      (fun i hi => stage_budget_ms C₀ n p (p + 1) (Nat.le_succ p) le_rfl i hi) ha ht
    exact usesE_phys_of_block (final_top C₀ n (p + 1)) dW aW _ ops U hU
      (h10 s hs hk hPub herr (SampledCodeBank.fill S t) Xd U hU G)
  · have ub := seed_terminal_ms (config n (p + 1)) C₀ n (u n (p + 1)) r
      (eMatMs_nonneg n p) (eMatMs_le_128 n p) mix Xd U hU hinB
    rw [← RecursiveTape.denominator]
    exact ub

/-- Same elementary all-phase-histories Theorem J.1 endpoint under `tauMs n p`, parameterized
directly by `Cited.VMW_PolyTimeGen`. -/
theorem j1_elementary_amp3_phys_allPaths_of_published_ms_vmw (hVMW : Cited.VMW_PolyTimeGen)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    let B := budgetMs (u n (p + 1) + 8) (eMatMs n p)
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X)),
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ tauMs n p →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        let F := GateBank.mixer (C := C) g (GateFactor.front C)
        (∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
          (t : Pipeline.SeedPrefix), t.length = D.J →
          JoinedHistory.AllPaths S F U B t →
          usesE_phys (final_top C₀ n (p + 1)) dW
            (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)
            aW ops U ((1 / 2 : ℝ) ^ p)) ∧
        ∀ r : ℕ,
          2 ^ r * badCount C₀ n (p + 1) r (fun t => JoinedHistory.AllPaths S F U B t) ≤
            2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  j1_elementary_amp3_phys_allPaths_of_published_ms (Cited.rzSynth_of_vmwPolyTimeGen hVMW) hB hBG hBHH5

/-- **Elementary Theorem J.1 with explicit `Elem.amp3Ops dW ops`, direct physical partial-trace
readout on `dW` (`ElemJ1.usesE_phys`), published mixing premises, and the verbatim manuscript
operator-norm tolerance `‖Exec.cm Xd.get - U‖ ≤ ManuscriptTol.tauMs n p`** (the exact `p`
tolerance, not `p + 1`). -/
theorem j1_elementary_amp3_phys_of_published_ms (hRz : Elem.RzSynth)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X)),
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ tauMs n p →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE_phys (final_top C₀ n (p + 1)) dW
              (fastBitE s hk (SampledCodeBank.fill
                (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ops U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) := by
  obtain ⟨C₀, c, k, h⟩ := j1_elementary_amp3_phys_allPaths_of_published_ms hRz hB hBG hBHH5
  refine ⟨C₀, c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro kk rank s hs hk r Xd U hU hin
  obtain ⟨himp, hub⟩ := h10 Xd U hU hin
  exact (Nat.mul_le_mul_left (2 ^ r)
    (count_le' _ _ (scheduled C₀ n (p + 1)).J _ _ (himp s hs hk)
      (scheduled C₀ n (p + 1)).J [] (by simp))).trans (hub r)

/-- **Elementary Theorem J.1 with explicit `Elem.amp3Ops dW ops`, direct physical partial-trace
readout on `dW` (`ElemJ1.usesE_phys`), `Cited.VMW_PolyTimeGen`, published mixing premises, and
the verbatim manuscript operator-norm tolerance `‖Exec.cm Xd.get - U‖ ≤ ManuscriptTol.tauMs n p`.** -/
theorem j1_elementary_amp3_phys_of_published_ms_vmw (hVMW : Cited.VMW_PolyTimeGen)
    (hB : Cited.Boykin_Sec3)
    (hBG : Published.BourgainGamburd_Theorem1)
    (hBHH5 : Published.BHH_Theorem5_Item1) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p + 1)
    let C := final C₀ n (p + 1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p + 1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2 * C.J + 1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X)),
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p + 1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ tauMs n p →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE_phys (final_top C₀ n (p + 1)) dW
              (fastBitE s hk (SampledCodeBank.fill
                (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ops U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  j1_elementary_amp3_phys_of_published_ms (Cited.rzSynth_of_vmwPolyTimeGen hVMW) hB hBG hBHH5

end

end LinearQuerySynthesis.RandomSubcubic.MixingBridge

/-! ## Section 7: Classical cost contract at `tauMs n p` -/

namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile

open Matrix SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
open JointOutputSchedule RecursiveCircuit

attribute [local instance] instQ

/-- Public Theorem J.1 logical-oracle classical gate-count and single-address evaluation contract
for `PhysicalBank.oracle` under the verbatim manuscript operator-norm tolerance
`‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ ManuscriptTol.tauMs n p`, conditionally only on
`Cited.AVZ_Theorem_1_1` and `γ > 0` (distinct from generation cost in `SubcubicFile.G6.classical_claim_machine` / `G6.kernel_emitted_machine` and from the elementary `ElemJ1.fastBitE` oracle with `Kh + bF` extra mask bits). -/
theorem manuscript_costs_of_tauMs (avz : Cited.AVZ_Theorem_1_1) (γ : ℝ) (hγ : 0 < γ) :
    ∃ (f : Fixed (9 / 4 + γ)) (cf S : ℕ), SameFormula.Works f ∧
    ∀ C₀ : ℕ, ∃ (K : ℝ) (c : ℕ), ∀ (n p r : ℕ) (U : Target C₀ n p), U ∈ unitaryGroup _ ℂ →
    ∀ (y : D (scheduled C₀ n p) → D (scheduled C₀ n p) → DyC (inputBits C₀ n p)),
    ‖Exec.cm (DenseInputGuarantee.data y).get - U‖ ≤ ManuscriptTol.tauMs n p →
    ∀ x : Fin (scheduled C₀ n p).J → Fin (RecursiveTape.candidates C₀ n p r) →
      Fin (2 ^ ScheduledBank.seedBits C₀ n),
    let C := final C₀ n p
    let X := DenseInputGuarantee.data y
    let es := exponent C₀ n p
    let t := table x
    let R := recipe f cf S C₀ n p X t
    let gl := gateList C es X (bodies R) (terminal R)
    let G := gl.length
    let width := EvaluateBit.width (AssembledBit.K C + AssembledBit.A C) G
    WF (AssembledBit.K C + AssembledBit.A C) gl ∧
    (G : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c ∧
    ∀ a, let ans := EvaluateBit.evaluate width G (encoded C es X (bodies R) (terminal R)).val
          (PublishedBit.cells a)
      ans.val = PhysicalBank.oracle C (walk C₀ n p) (ScheduledBank.seedBits C₀ n) X t a ∧
      (ans.cost : ℝ) ≤ K * ((2 : ℝ) ^ n) ^ (9 / 4 + γ) * (((1 + n + p + r : ℕ) : ℝ)) ^ c := by
  obtain ⟨f, cf, S, works, hC⟩ := manuscript_costs_operator avz γ hγ
  refine ⟨f, cf, S, works, fun C₀ => ?_⟩
  obtain ⟨K, c, hAll⟩ := hC C₀
  exact ⟨K, c, fun n p r U hU y htau x => hAll n p r U hU y (htau.trans (ManuscriptTol.tauMs_le_three n p)) x⟩

end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
