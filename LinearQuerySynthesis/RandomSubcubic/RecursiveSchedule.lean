import LinearQuerySynthesis.RandomSubcubic.RecursiveGrid
/-! The quantitative all-target theorem for the rounded input. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
noncomputable section
open Matrix OracleRecords RecordHistory SampledCodeBank RecursiveCircuit RecordPrecision
open scoped Matrix Matrix.Norms.L2Operator
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 220000
set_option maxRecDepth 12000

def Sizing (base : Config) (C₀ n a : ℕ) : Prop :=
  let D := ScheduledBank.config base C₀ n
  let C := PrecisionSchedule.configure D (bits a+8) n (ScheduledBank.steps D C₀)
  RecursiveConfidence.Parameters C (PrecisionSchedule.budget (bits a+8)) PublicDepth.cutoff
      (eps a) (eps a) (eps a/8)

theorem genericSizing (C₀ n a L : ℕ) (hn : n≤a) (hL : L+1≤2^a) (hLp : 1≤L) :
    Sizing (rawConfig n a L) C₀ n a := by
  let base := rawConfig n a L
  let D := ScheduledBank.config base C₀ n
  let C := PrecisionSchedule.configure D (bits a+8) n (ScheduledBank.steps D C₀)
  have val0 := RecordPrecision.fields (template n a L) a
  have vals : Values C a := RecordPrecision.configured (RecordPrecision.scheduled val0 C₀ n)
    (bits a+8) n (ScheduledBank.steps D C₀)
  have H := publicGrid C a n vals hn hL hLp rfl rfl
    (le_max_left (5*bits a+2) (ScheduledBank.wordBits C₀ n))
    (PublicDepth.terminal_range (ScheduledBank.pad base C₀ n) n).2 (PublicDepth.bounded n _)
    (fun i hi => (PublicDepth.stage (ScheduledBank.pad base C₀ n) n i hi).1)
    (Nat.find_spec (primeExists n L))
  exact bundle base C₀ n (bits a+8) a hn (Nat.le_add_right _ _) val0 hL H

theorem parameters (C₀ n p : ℕ) : Sizing (config n p) C₀ n (precision n p) :=
  genericSizing C₀ n (precision n p) (trunc n p) (Nat.le_add_right _ _)
    ((Nat.succ_le_succ (Nat.le_add_left _ _)).trans (Nat.lt_two_pow_self)) (trunc_pos n p)

/-- Unnormalised bad-tape count at the requested precision for a rounded
arbitrary input target. All tensor registers (including scratch), candidates,
work buffers and the raw Boolean function are the same mathematical objects
as in the complete recursive circuit. -/
theorem compiled {k rank : ℕ} (sch : Bilinear.Scheme k rank) (hq : Bilinear.BaseIdentity sch)
    (hk : 1<k) (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀)
    (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J) (hU : U∈unitaryGroup _ ℂ) :
    let D := scheduled C₀ n p
    let g := ScheduledBank.steps D C₀
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let bits := ScheduledBank.seedBits C₀ n
    let X := rounded C₀ n p U
    let S := PhysicalBank.setup C g bits X
    let R := D.K*(D.L+1)*D.J+Nat.clog 2 (D.J+1)+r+2
    let bad := fun t => @decide (¬RecursiveAccuracy.Passes sch hk g (fill S t) PublicDepth.cutoff
      (11010048*n+786462) p X U) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) R (fun t => History.bit (bad t)) D.J [] ≤
      (((List.range (2^bits)).length)^R)^D.J :=
  RecursiveAccuracy.compiled (config n p) sch hq hk C₀ n (u n p) r p (precision n p) mix
    (rounded C₀ n p U) U hU (rounded_error C₀ n p U) (eps (precision n p)/8)
    le_rfl (Nat.le_add_left _ _) (parameters C₀ n p)

/-- A fully specified multiplier. The sole external mathematical input is a
uniform diamond-distance bound on the finite public word walk's t-copy twirl
versus the right-invariant Haar twirl, for the explicit walk length, order and
tolerance in `ScheduledBank.Mixing`. No per-target or per-stage oracle
existence hypothesis is used. -/
theorem strassen (C₀ n p r : ℕ) (mix : ScheduledBank.Mixing C₀)
    (U : Mat (scheduled C₀ n p) (scheduled C₀ n p).J) (hU : U∈unitaryGroup _ ℂ) :
    let D := scheduled C₀ n p
    let g := ScheduledBank.steps D C₀
    let C := final C₀ n p
    letI : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
    let bits := ScheduledBank.seedBits C₀ n
    let X := rounded C₀ n p U
    let S := PhysicalBank.setup C g bits X
    let R := D.K*(D.L+1)*D.J+Nat.clog 2 (D.J+1)+r+2
    let bad := fun t => @decide (¬RecursiveAccuracy.Passes Strassen.formula (by decide) g (fill S t) PublicDepth.cutoff
      (11010048*n+786462) p X U) (Classical.propDecidable _)
    2^r * Pipeline.paths (List.range (2^bits)) R (fun t => History.bit (bad t)) D.J [] ≤
      (((List.range (2^bits)).length)^R)^D.J :=
  compiled Strassen.formula (Bilinear.base_of_certificate _ Strassen.certificate) (by decide)
    C₀ n p r mix U hU

end
end LinearQuerySynthesis.RandomSubcubic.RecursiveSchedule
