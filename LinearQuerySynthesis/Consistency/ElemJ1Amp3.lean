import LinearQuerySynthesis.Consistency.ElemJ1V7Main
import LinearQuerySynthesis.Consistency.ElemJ1V7Cor
import LinearQuerySynthesis.Consistency.ElemJ1V7SU

/-! # Theorem J.1 for the public schedule and its closed mixing specializations -/

open scoped Matrix Matrix.Norms.L2Operator

namespace LinearQuerySynthesis.RandomSubcubic.ElemJ1
noncomputable section
open Matrix Channels OracleRecords JointOutputSchedule RecursiveSchedule RecordPrecision
  RecordHistory RecursiveCircuit
attribute [local instance] RecursiveCircuit.nzDim
set_option synthInstance.maxSize 8192

/--
 **Theorem J.1 in elementary gates on the all-phase-histories event, the three-traversal circuit
named** (`j1_elementary_allPaths_of_top` at the top-level product `topSpecT C₀`).
-/
theorem j1_elementary_allPaths (hRz : Elem.RzSynth) (C₀ : ℕ) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        (∀ t : Pipeline.SeedPrefix, t.length = D.J →
          JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
            (PrecisionSchedule.budget (u n (p+1) + 8)) t →
          usesE (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)
            aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ∧
        ∀ r : ℕ, ScheduledBank.Mixing C₀ →
          2^r * badCount C₀ n (p+1) r (fun t =>
            JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
              (PrecisionSchedule.budget (u n (p+1) + 8)) t) ≤
            2^(RecursiveTape.fairBits C₀ n (p+1) r) :=
  j1_elementary_allPaths_of_top hRz C₀ (topSpecT C₀)

/--
 **Theorem J.1 in elementary gates, the three-traversal circuit named** (`j1_elementary_amp3_of_top`
at the top-level product `topSpecT C₀`).
-/
theorem j1_elementary_amp3 (hRz : Elem.RzSynth) (C₀ : ℕ) : ∃ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (r : ℕ) (_ : ScheduledBank.Mixing C₀) (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        2^r * badCount C₀ n (p+1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ≤
          2^(RecursiveTape.fairBits C₀ n (p+1) r) :=
  j1_elementary_amp3_of_top hRz C₀ (topSpecT C₀)

/-- `j1_elementary_allPaths` at the walk constant of `ClosedMixing.MixingHolds`, the mixing premise of
the count discharged. -/
theorem j1_elementary_allPaths_closed (hRz : Elem.RzSynth) (hM : ClosedMixing.MixingHolds) :
    ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        (∀ t : Pipeline.SeedPrefix, t.length = D.J →
          JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
            (PrecisionSchedule.budget (u n (p+1) + 8)) t →
          usesE (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)
            aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ∧
        ∀ r : ℕ,
          2^r * badCount C₀ n (p+1) r (fun t =>
            JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
              (PrecisionSchedule.budget (u n (p+1) + 8)) t) ≤
            2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨C₀, ⟨mix⟩⟩ := hM
  obtain ⟨c, k, h⟩ := j1_elementary_allPaths hRz C₀
  refine ⟨C₀, c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  refine ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  intro kk rank s hs hk Xd U hU hin
  obtain ⟨hi, hc⟩ := h10 s hs hk Xd U hU hin
  exact ⟨hi, fun r => hc r mix⟩

/-- `j1_elementary_amp3` at the walk constant of `ClosedMixing.MixingHolds`, the mixing premise
discharged (as `j1_elementary_closed`). -/
theorem j1_elementary_amp3_closed (hRz : Elem.RzSynth) (hM : ClosedMixing.MixingHolds) :
    ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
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
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        2^r * badCount C₀ n (p+1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ≤
          2^(RecursiveTape.fairBits C₀ n (p+1) r) := by
  obtain ⟨C₀, ⟨mix⟩⟩ := hM
  obtain ⟨c, k, h⟩ := j1_elementary_amp3 hRz C₀
  refine ⟨C₀, c, k, fun n p => ?_⟩
  obtain ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h n p
  exact ⟨Kh, bF, X, i1, i2, aW, dW, ops, e, e3, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    fun s hs hk r Xd U hU hin => h10 s hs hk r mix Xd U hU hin⟩

/-- `j1_elementary_allPaths_closed` under the published premises (`Published.mixing_of_publishedSU`). -/
theorem j1_elementary_allPaths_publishedSU (hRz : Elem.RzSynth) (hB : Published.BHHSU)
    (hU : Published.CliffordTUniversal) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
      Elem.EOps.looks (Elem.amp3Ops dW ops) = 3 * Elem.EOps.looks ops ∧
      (∀ t tgt, Elem.EOp.look t tgt ∈ ops → ∀ j, tgt 0 ≠ aW j) ∧
      (∀ o ∈ Elem.amp3Ops dW ops, (∃ eg, o = Elem.EOp.g eg) ∨
        ∃ t tgt, Elem.EOp.look t tgt ∈ ops ∧ o = Elem.EOp.look t (tgt.trans Elem.inlEmb)) ∧
      Fintype.card (X ⊕ Elem.Sc dW) ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates ops ≤ c * (n + p + 1) ^ k ∧
      Elem.EOps.gates (Elem.amp3Ops dW ops) ≤ c * (n + p + 1) ^ k ∧
      ∀ {kk rank : ℕ} (s : Bilinear.Scheme kk rank) (_ : Bilinear.BaseIdentity s) (hk : 1 < kk)
        (Xd : ArrayAt C C.J) (U : Mat C C.J),
        U ∈ unitaryGroup _ ℂ →
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        let S := PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd
        (∀ t : Pipeline.SeedPrefix, t.length = D.J →
          JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
            (PrecisionSchedule.budget (u n (p+1) + 8)) t →
          usesE (fastBitE s hk (SampledCodeBank.fill S t) Xd Kh bF)
            aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ∧
        ∀ r : ℕ,
          2^r * badCount C₀ n (p+1) r (fun t =>
            JoinedHistory.AllPaths S (GateBank.mixer (C := C) g (GateFactor.front C)) U
              (PrecisionSchedule.budget (u n (p+1) + 8)) t) ≤
            2^(RecursiveTape.fairBits C₀ n (p+1) r) :=
  j1_elementary_allPaths_closed hRz (Published.mixing_of_publishedSU hB hU)

/-- `j1_elementary_amp3_closed` under the published premises (`Published.mixing_of_publishedSU`, as
`j1_elementary_publishedSU`). -/
theorem j1_elementary_amp3_publishedSU (hRz : Elem.RzSynth) (hB : Published.BHHSU)
    (hU : Published.CliffordTUniversal) : ∃ C₀ c k : ℕ, ∀ n p : ℕ,
    let D := scheduled C₀ n (p+1)
    let C := final C₀ n (p+1)
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n (p+1)).Q)
    let g := ScheduledBank.steps D C₀
    ∃ (Kh bF : ℕ) (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (aW : Fin ((C.K₁ + (C.K₂ + (Kh + bF))) + addrW (2*C.J+1) (dim C C.J) (card C C.J)) ↪ X)
      (dW : Fin n ↪ X) (ops : List (Elem.EOp Unit 1 X))
      (e : Fin (dim C C.J) ↪ Elem.St X) (e3 : Fin (dim C C.J) ↪ Elem.St (X ⊕ Elem.Sc dW)),
      DataPort dW e ∧ DataPort (dW.trans Elem.inlEmb) e3 ∧
      Elem.EOps.looks ops ≤ singleBudget C₀ n (p+1) ∧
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
        ‖Exec.cm Xd.get - U‖ ≤ PrecisionSchedule.budget (u n (p+1) + 8) D.J →
        2^r * badCount C₀ n (p+1) r (fun t =>
            usesE (fastBitE s hk (SampledCodeBank.fill
              (PhysicalBank.setup C g (ScheduledBank.seedBits C₀ n) Xd) t) Xd Kh bF)
              aW Elem.inlEmb ops (Elem.amp3Ops dW ops) e e3 U ((1/2 : ℝ)^p)) ≤
          2^(RecursiveTape.fairBits C₀ n (p+1) r) :=
  j1_elementary_amp3_closed hRz (Published.mixing_of_publishedSU hB hU)

/-- The target public statement, obtained by applying the public top specification. -/
theorem j1_elementary_of_amp3 : type_of% @j1_elementary :=
  @j1_elementary

end
end LinearQuerySynthesis.RandomSubcubic.ElemJ1
