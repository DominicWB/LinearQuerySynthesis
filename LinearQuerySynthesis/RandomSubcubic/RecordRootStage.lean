import LinearQuerySynthesis.RandomSubcubic.RecordRootSchedule
/-! One public, numerically guarded descent fed only by the ordinary finite
state of the local compiler. Stage sizes, code, flag and output positions
are independent of that state. -/
namespace LinearQuerySynthesis.RandomSubcubic.RecordRoot
noncomputable section
open SLC Exec WiredProduct OracleRecords ComplexWireChain ComplexFeedbackInput RecursiveSchedule
open WiredPhaseAddressIndex ComplexScheduledLevel

structure Recipe (C : Config) where
  k : ℕ
  r : ℕ
  formula : Bilinear.Scheme k r
  hk : 1<k
  hr : 0<r
  coeff : ℕ
  S : ℕ
  lists : ℕ → List (Code C)
  perm : (j : ℕ) → Equiv.Perm (Split C j)

def recipeLevel {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i : ℕ) :
    Args (final C₀ n p) i :=
  let C := final C₀ n p
  let d := dim C (i+1)
  let W := AssembledBit.W C
  let e := exponent C₀ n p (i+1)
  ⟨R.k,R.r,R.formula,R.hk,R.hr,R.coeff,R.S,R.lists,R.perm,
   num (z d W e),num (o d W e),e,matrix d W e⟩

def numerical {C₀ n p : ℕ} (R : Recipe (final C₀ n p)) (i : ℕ) (ds : List (Code (final C₀ n p))) :=
  let C := final C₀ n p
  let F := recipeLevel R i
  let d := dim C (i+1)
  let W := AssembledBit.W C
  let e := exponent C₀ n p (i+1)
  let base := cap d W e
  let Q := AddressedStep.src F.layout base W (word (@reg d W e))
  Q.qG++WiredScreenStep.gates F.stage (base+Q.qG.length) Q.qr ds (ScheduledAddress.wide C₀ n p)

/-- Complete quantified gate semantics on any representable local state.
Two inputs to the arithmetic remain explicit: the chosen finite formula and
the list of candidate words. No access routine for the current matrix, tag,
register or phase is a premise. -/
theorem descent {C₀ n p i : ℕ} (R : Recipe (final C₀ n p)) (hi : i<(final C₀ n p).J)
    (ds : List (Code (final C₀ n p))) (ct : Certified (recipeLevel R i).K)
    (x : WiredChainOracle.State (final C₀ n p) (i+1))
    (valid : admissible (final C₀ n p) (exponent C₀ n p) (i+1) x) :
    letI : NeZero (final C₀ n p).Q := inferInstanceAs (NeZero (config n p).Q)
    let C := final C₀ n p
    let F := recipeLevel R i
    let e := exponent C₀ n p (i+1)
    let d := dim C (i+1)
    let W := AssembledBit.W C
    let base := cap d W e
    let Q := AddressedStep.src F.layout base W (word (@reg d W e))
    let after := base+Q.qG.length
    let V := ScheduledAddress.wide C₀ n p
    let G := numerical R i ds
    let res := WiredScreenStep.reference F.layout x.1 ds
      (point C i x.2.2 (ScheduledAddress.validIndex C i x.2.2 valid.2))
    let out := run (state C (exponent C₀ n p) (i+1) x) base G
    let flag := WiredScreenStep.live F.stage after Q.qr ds V
    WF base G ∧ G.length≤SignedDivision.width Q.d+(2+42*(SignedDivision.width Q.d)^2)+1+
       WiredScreenStep.budget F.stage after Q.qr ds V (ComplexStageSchedule.G C₀ n) ∧
      flag<base+G.length ∧ (out flag=1 ↔ res.isSome) ∧
      ArrayAtPins (exponent C₀ n p i+4) (base+G.length) (exponent C₀ n p i) 2
        (res.getD (QArr.ofMat 0)) (WiredScreenStep.output F.stage after Q.qr ds V) out := by
  let C := final C₀ n p
  let _ : NeZero C.Q := inferInstanceAs (NeZero (config n p).Q)
  let F := recipeLevel R i
  let d := dim C (i+1)
  let W := AssembledBit.W C
  let e := exponent C₀ n p (i+1)
  let base := cap d W e
  obtain ⟨zz,oo,_,_,_,rr,rb,range,a⟩ := request C (exponent C₀ n p) (i+1) hi x valid
  have hw : 0<W := by change 0<11*(_)+1;omega
  have result := ScheduledAddress.step F hi x.1 ds (e+4) base W (state C (exponent C₀ n p) (i+1) x)
    (grid_le hi) ct (Enum.equiv (z d W e)).isLt (Enum.equiv (o d W e)).isLt zz oo a
    _ (word (@reg d W e)) hw rr rb range valid.2
  rw [child_grid hi]
  exact result

end
end LinearQuerySynthesis.RandomSubcubic.RecordRoot
