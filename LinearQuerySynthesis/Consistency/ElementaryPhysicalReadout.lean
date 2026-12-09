import LinearQuerySynthesis.Consistency.ElemJ1V7Main
import LinearQuerySynthesis.Consistency.MixingBridge.MixingClosure
import LinearQuerySynthesis.Consistency.VMWPolyTimeGen
import LinearQuerySynthesis.Elem.MainEG
import LinearQuerySynthesis.Assembly

/-!
# Direct physical partial-trace readout for elementary Theorem J.1

Derives the one-traversal discarded-workspace diamond-norm guarantee directly on the elementary
circuit's own designated data wires `dW` (tracing out all remaining wires of `X`, with no
auxiliary `OutputReadout.read` basis permutation or fresh data register), paired with the
three-traversal clean-workspace and joint-channel guarantees for `Elem.amp3Ops dW ops`:

* `RandomSubcubic.ElemJ1.usesE_phys`: direct physical partial-trace guarantee on `Elem.cleanV dW`,
  clean isometry error on `Elem.cleanV (Elem.dWA dW)`, and joint output channel diamond error.
* `RandomSubcubic.ElemJ1.usesE_phys_of_block`: derives `usesE_phys` at `(1 / 2)^p` from a
  clean-block operator-norm bound `≤ (1 / 2)^p / 8`.
* `RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published`: published-premise
  elementary Theorem J.1 with explicit `Elem.amp3Ops dW ops` and direct physical partial trace.
* `RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published_vmw`: same theorem with
  `Elem.RzSynth` discharged from `Cited.VMW_PolyTimeGen`.

Every declaration depends only on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

open scoped Matrix Matrix.Norms.L2Operator

set_option autoImplicit false
set_option synthInstance.maxSize 8192

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1

noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim

/-- Direct physical output guarantees for an elementary circuit `ops` on `X` (one traversal) and
its three-traversal circuit `Elem.amp3Ops dW ops` on `X ⊕ Elem.Sc dW`, with designated data wires
`dW : Fin n ↪ X` and no auxiliary `OutputReadout.read` permutation or fresh register:
1. Discarding all non-`dW` wires of `ops` approximates `U` in diamond norm within `ε`.
2. `Elem.amp3Ops dW ops` approximates `Elem.cleanJ (Elem.dWA dW) * U'` within operator norm `ε / 2`.
3. The joint output channel of `Elem.amp3Ops dW ops` approximates `Elem.cleanJ (Elem.dWA dW) * U'`
   in diamond norm within `ε`. -/
def usesE_phys {X : Type} [Fintype X] [DecidableEq X] {n d A : ℕ} [NeZero d]
    (hd : d = 2 ^ n) (dW : Fin n ↪ X) (f : (Fin A → ZMod 2) → ZMod 2) (aW : Fin A ↪ X)
    (ops : List (Elem.EOp Unit 1 X)) (U : Matrix (Fin d) (Fin d) ℂ) (ε : ℝ) : Prop :=
  let M := Elem.EOps.eval (bitQuery aW f) ops
  let M3 := Elem.EOps.eval (bitQuery (aW.trans (Elem.inlEmb (B := Elem.Sc dW))) f)
    (Elem.amp3Ops dW ops)
  let U' : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    U.submatrix (finCongr hd).symm (finCongr hd).symm
  Channels.HasDiscardedWorkspaceError (Elem.cleanV dW M) U' ε ∧
    ‖Elem.cleanV (Elem.dWA dW) M3 - Elem.cleanJ (Elem.dWA dW) * U'‖ ≤ ε / 2 ∧
    Channels.DiamondNormLE
      (Channels.conjMap (Elem.cleanV (Elem.dWA dW) M3) -
        Channels.conjMap (Elem.cleanJ (Elem.dWA dW) * U')) ε

/-- A clean-block operator-norm bound `≤ (1 / 2)^p / 8` on the designated data wires `dW` implies
all three direct physical output guarantees `usesE_phys` at `(1 / 2)^p`. -/
theorem usesE_phys_of_block {X : Type} [Fintype X] [DecidableEq X] {n d A : ℕ} [NeZero d]
    (hd : d = 2 ^ n) (dW : Fin n ↪ X) (aW : Fin A ↪ X) (f : (Fin A → ZMod 2) → ZMod 2)
    (ops : List (Elem.EOp Unit 1 X)) (U : Matrix (Fin d) (Fin d) ℂ) (hU : U ∈ unitaryGroup (Fin d) ℂ)
    {p : ℕ} (hB : ‖(Matrix.of fun a a' => Elem.EOps.eval (bitQuery aW f) ops (eD dW hd a)
        (eD dW hd a')) - U‖ ≤ (1 / 2 : ℝ) ^ p / 8) :
    usesE_phys hd dW f aW ops U ((1 / 2 : ℝ) ^ p) := by
  subst hd
  have hp0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ p := by positivity
  set M := Elem.EOps.eval (bitQuery aW f) ops with hMdef
  have hM : M ∈ unitaryGroup _ ℂ := Elem.EOps.eval_mem_unitaryGroup _ _
  have hblk : ‖(Elem.cleanJ dW)ᴴ * Elem.cleanV dW M - U‖ ≤ (1 / 2 : ℝ) ^ p / 8 := by
    rw [Elem.cleanJ_mul_cleanV]
    exact hB
  -- One traversal: direct physical partial trace of all non-`dW` wires of `X`.
  have hVi : (Elem.cleanV dW M)ᴴ * Elem.cleanV dW M = 1 := Elem.cleanV_isometry dW hM
  have h1 : Channels.HasDiscardedWorkspaceError (Elem.cleanV dW M) U ((1 / 2 : ℝ) ^ p) := by
    have hD := channel_error_le_four_mul (Elem.cleanV dW M) hVi 0 ⟨U, hU⟩
      (α := (1 / 2 : ℝ) ^ p / 4)
      (by rw [Elem.workspaceKraus_cleanV]; exact hblk.trans (by linarith))
    rwa [show 4 * ((1 / 2 : ℝ) ^ p / 4) = (1 / 2 : ℝ) ^ p by ring] at hD
  -- Three traversals: clean-workspace isometry error.
  have hcl := Elem.amp3_clean dW (bitQuery aW f) ops hU hblk
  set M3 := Elem.EOps.eval (bitQuery (aW.trans (Elem.inlEmb (B := Elem.Sc dW))) f)
    (Elem.amp3Ops dW ops) with hM3def
  have hM3e : Elem.EOps.eval (fun t y => bitQuery aW f t (y ∘ Sum.inl)) (Elem.amp3Ops dW ops) = M3 :=
    rfl
  rw [hM3e] at hcl
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have h2 : ‖Elem.cleanV (Elem.dWA dW) M3 - Elem.cleanJ (Elem.dWA dW) * U‖ ≤ (1 / 2 : ℝ) ^ p / 2 := by
    refine hcl.trans ?_
    have := mul_le_mul_of_nonneg_right hs2 hp0
    nlinarith
  -- Three traversals: joint output channel diamond error.
  have hM3 : M3 ∈ unitaryGroup _ ℂ := Elem.EOps.eval_mem_unitaryGroup _ _
  have hV := Elem.cleanV_isometry (Elem.dWA dW) hM3
  have hJU : (Elem.cleanJ (Elem.dWA dW) * U)ᴴ * (Elem.cleanJ (Elem.dWA dW) * U) = 1 := by
    have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using hU.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Elem.cleanJ (Elem.dWA dW))ᴴ,
      Elem.cleanJ_isometry (Elem.dWA dW), Matrix.one_mul, hUU]
  have h3 := isometric_channel_error (norm_le_one_of_isometry hV) (norm_le_one_of_isometry hJU) h2
  rw [show 2 * ((1 / 2 : ℝ) ^ p / 2) = (1 / 2 : ℝ) ^ p by ring] at h3
  exact ⟨h1, h2, h3⟩

/-- Elementary Theorem J.1 with explicit `Elem.amp3Ops dW ops` and direct physical partial-trace
readout `usesE_phys`, under `ClosedMixing.MixingHolds`. -/
theorem j1_elementary_amp3_phys_closed (hRz : Elem.RzSynth) (hM : ClosedMixing.MixingHolds) :
    ∃ C₀ c k : ℕ, ∀ n p : ℕ,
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
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p + 1) + 8) D.J →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE_phys (final_top C₀ n (p + 1)) dW
              (fastBitE s hk (SampledCodeBank.fill
                (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ops U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) := by
  obtain ⟨C₀, ⟨mix⟩⟩ := hM
  obtain ⟨c, k, h⟩ := j1_elementary_block_of_top hRz C₀ (topSpecT C₀)
  refine ⟨C₀, c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro kk rank s hs hk r Xd U hU hin
  obtain ⟨hi, hc⟩ := h10 s hs hk Xd U hU hin
  exact (Nat.mul_le_mul_left (2 ^ r) (count_le' _ _ (scheduled C₀ n (p + 1)).J _ _
    (fun t ht ha => usesE_phys_of_block (final_top C₀ n (p + 1)) dW aW _ ops U hU (hi t ht ha))
    (scheduled C₀ n (p + 1)).J [] (by simp))).trans (hc r mix)

end

end LinearQuerySynthesis.RandomSubcubic.ElemJ1

namespace LinearQuerySynthesis.RandomSubcubic.MixingBridge

noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit ElemJ1
attribute [local instance] RecursiveCircuit.nzDim

/-- **Elementary Theorem J.1 with explicit `Elem.amp3Ops dW ops`, direct physical partial-trace
readout on `dW` (`ElemJ1.usesE_phys`, no `OutputReadout.read`), and published mixing premises**
(`Cited.Boykin_Sec3`, `Published.BourgainGamburd_Theorem1`, `Published.BHH_Theorem5_Item1`). -/
theorem j1_elementary_amp3_phys_of_published (hRz : Elem.RzSynth)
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
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p + 1) + 8) D.J →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE_phys (final_top C₀ n (p + 1)) dW
              (fastBitE s hk (SampledCodeBank.fill
                (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ops U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  ElemJ1.j1_elementary_amp3_phys_closed hRz (Published.mixingHolds_of_published hB hBG hBHH5)

/-- **Elementary Theorem J.1 with explicit `Elem.amp3Ops dW ops`, direct physical partial-trace
readout on `dW` (`ElemJ1.usesE_phys`), machine-costed rotation synthesis
(`Cited.VMW_PolyTimeGen`), and published mixing premises.** -/
theorem j1_elementary_amp3_phys_of_published_vmw (hVMW : Cited.VMW_PolyTimeGen)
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
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p + 1) + 8) D.J →
        2 ^ r * badCount C₀ n (p + 1) r (fun t =>
            usesE_phys (final_top C₀ n (p + 1)) dW
              (fastBitE s hk (SampledCodeBank.fill
                (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW ops U ((1 / 2 : ℝ) ^ p)) ≤
          2 ^ (RecursiveTape.fairBits C₀ n (p + 1) r) :=
  j1_elementary_amp3_phys_of_published (Cited.rzSynth_of_vmwPolyTimeGen hVMW) hB hBG hBHH5

end

end LinearQuerySynthesis.RandomSubcubic.MixingBridge

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1

/-- Re-export of `MixingBridge.j1_elementary_amp3_phys_of_published` in `RandomSubcubic.ElemJ1`. -/
abbrev j1_elementary_amp3_phys_of_published :=
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published

/-- Re-export of `MixingBridge.j1_elementary_amp3_phys_of_published_vmw` in
`RandomSubcubic.ElemJ1`. -/
abbrev j1_elementary_amp3_phys_of_published_vmw :=
  LinearQuerySynthesis.RandomSubcubic.MixingBridge.j1_elementary_amp3_phys_of_published_vmw

end LinearQuerySynthesis.RandomSubcubic.ElemJ1
