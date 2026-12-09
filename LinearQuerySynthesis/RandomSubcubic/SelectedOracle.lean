import LinearQuerySynthesis.RandomSubcubic.Appendix
import LinearQuerySynthesis.RandomSubcubic.HaarMatrix

/-! Concrete local hypotheses for a single target. The design and its word
map are public at a given depth/prefix: neither may depend on the particular
history being tested. The incoming contraction and numerical approximation may.
No probability, operator-norm tail, integrability, or Markov estimate for a
fixed input block is a field of this structure. -/
namespace LinearQuerySynthesis.RandomSubcubic.SelectedOracle
noncomputable section
open MeasureTheory History Pipeline HaarMatrix
open scoped Matrix Matrix.Norms.L2Operator
variable {W Y : Type}

local instance (d : ℕ) : MeasurableSpace (GroupM d) := borel _
local instance (d : ℕ) : BorelSpace (GroupM d) := ⟨rfl⟩

structure Inputs (D : Certified.Data W Y) (H : ℕ) where
  q : SeedPrefix → ℕ
  g : SeedPrefix → ℕ
  μ : (p : SeedPrefix) → Measure (GroupM (q p))
  prob : ∀ p, IsProbabilityMeasure (μ p)
  inv : ∀ p, (μ p).IsMulRightInvariant
  P : (p : SeedPrefix) → Matrix (Fin (D.s p)) (Fin (q p)) ℂ
  Ymat : (p : SeedPrefix) → Y → Matrix (Fin (q p)) (Fin (D.s p)) ℂ
  word : (p : SeedPrefix) → W → Matrix (Fin (q p)) (Fin (q p)) ℂ
  fits : ∀ p, Certified.Good D p → 4096 ≤ q p ∧ LocalDesign.cutoff ≤ q p ∧
    32768*D.s p ≤ q p ∧ 0 < D.s p ∧ D.k p = Nat.clog 2 (D.s p+1) ∧ g p+1 = 3*D.k p
  sizes : ∀ p, Certified.Good D p → 0 < (D.ws p).length ∧ 4*(D.ws p).length ≤ 2^D.bits ∧
    (D.hist p).length ≤ 2^H
  project : ∀ p, Certified.Good D p → P p * (P p)ᴴ = 1
  contract : ∀ p, Certified.Good D p → ∀ y ∈ D.hist p, ‖Ymat p y‖ ≤ 1
  exactTarget : ∀ p, Certified.Good D p → ∀ y ∈ D.hist p, ∀ w,
    D.exactBlock p y w = P p * word p w * Ymat p y
  coarse : ∀ p, Certified.Good D p → ∀ y ∈ D.hist p, ∀ w ∈ D.ws p,
    ‖Exec.cm (D.coarseBlock p y w).get - D.exactBlock p y w‖ ≤ 1/64
  walkDesign : ∀ p, Certified.Good D p →
    letI := prob p
    Channels.DiamondNormLE
      (TwirlChannel.walkTwirl (fun i : Fin (D.ws p).length => word p ((D.ws p).get i)) (g p+1) -
       TwirlChannel.lawTwirl (μ p) (fun u : GroupM (q p) => u.val) (g p+1)
         (HaarMatrix.integral (μ p) (g p+1)))
      (HaarCutoff.twirlTolerance (D.s p) (g p+1))

/-- Expose the moment and accuracy hypotheses for the actual finite selector,
so the same design proof applies to any Boolean event implied by its good tapes. -/
theorem certifiedHyp (D : Certified.Data W Y) {H : ℕ} (I : Inputs D H) :
    Certified.Hyp D H := by
  let probAt (p : SeedPrefix) : IsProbabilityMeasure (I.μ p) := I.prob p
  let invAt (p : SeedPrefix) : (I.μ p).IsMulRightInvariant := I.inv p
  let S (p : SeedPrefix) (hp : Certified.Good D p) (y : Y) (hy : y ∈ D.hist p) :=
    HaarMatrix.setup (I.μ p) (D.s p) (D.k p) (I.g p) (I.fits p hp).1
      (I.fits p hp).2.2.1 (I.fits p hp).2.2.2.1 (I.fits p hp).2.2.2.2.1
      (I.fits p hp).2.2.2.2.2 (I.P p) (I.Ymat p y) (I.project p hp) (I.contract p hp y hy)
      (D.ws p) (I.sizes p hp).1 (I.word p) (I.walkDesign p hp)
  refine ⟨?_, I.coarse, ?_⟩
  · intro p hp
    obtain ⟨_,_,_,hs,hk,_⟩ := I.fits p hp
    obtain ⟨hw,hb,hh⟩ := I.sizes p hp
    exact ⟨hs, by rw [hk]; exact (by omega : D.s p ≤ D.s p+1).trans (Nat.le_pow_clog (by decide) _),
      by rw [hk]; exact Nat.clog_pos (by decide) (by omega), hw, hb, hh⟩
  · intro p hp y hy
    have h := LocalDesign.mean (S p hp y hy) (I.fits p hp).2.1
    change (64:ℝ)^(3*D.k p) * ((D.ws p).map fun w =>
      ScreenMatrix.moment (I.P p * I.word p w * I.Ymat p y) (3*D.k p)).sum ≤ (2*(D.s p:ℝ)+1)*((D.ws p).length:ℝ) at h
    simpa only [I.exactTarget p hp y hy] using h

/-- Probability bound for all addressed selected-word outputs of the actual
rational screen. The published t-design guarantee is explicit in Inputs.walkDesign.
This theorem is about the selector: the full Fourier-record and quantum-circuit
compiler are not fields of its conclusion. -/
theorem simultaneous (D : Certified.Data W Y) {H : ℕ} (I : Inputs D H)
    (e r J : ℕ) (hj : J ≤ 2^e) :
    let seeds := List.range (2^D.bits)
    let R := H+e+r+2
    let bad := fun p => @decide (∃ ys, Addressed.Legal D p ys ∧
      ¬ ∃ xs, Addressed.read D p ys = some xs ∧ Addressed.Contracts D p ys xs)
       (Classical.propDecidable _)
    2^r * paths seeds R (fun p => bit (bad p)) J [] ≤ (seeds.length^R)^J := by
  exact Addressed.oracle_transcripts D (certifiedHyp D I) e r J hj

end
end LinearQuerySynthesis.RandomSubcubic.SelectedOracle
