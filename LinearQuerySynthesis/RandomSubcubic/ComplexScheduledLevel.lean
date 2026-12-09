import LinearQuerySynthesis.RandomSubcubic.ComplexStageExponent
import LinearQuerySynthesis.RandomSubcubic.WiredScreenNumber

/-! Instantiate both numerical engine APIs on the same authenticated public
kernel and the actual scheduled walk rows. At the stage entrance the only
data invariant is the source's ordinary signed array plus its passed cap.
No per-candidate width, syntactic layout, or intermediate array is supplied. -/
namespace LinearQuerySynthesis.RandomSubcubic.ComplexScheduledLevel
open OracleRecords RecursiveSchedule ComplexStageSchedule ComplexStageKernel ComplexFeedbackFull ComplexFeedback
open ComplexFeedbackInput ComplexWireChain WiredProduct WiredScreenCandidate SLC Exec Bilinear
set_option maxHeartbeats 1500000
noncomputable section
variable {C₀ n p i : ℕ}
abbrev D (C₀ n p : ℕ) := final C₀ n p

structure Args (C : Config) (i : ℕ) where
  k : ℕ
  r : ℕ
  formula : Scheme k r
  hk : 1<k
  hr : 0<r
  coeff : ℕ
  S : ℕ
  lists : ℕ → List (Code C)
  perm : (j : ℕ) → Equiv.Perm (Split C j)
  z : ℕ
  o : ℕ
  e : ℕ
  pins : ArrayPins (dim C (i+1))

namespace Args
variable (F : Args (D C₀ n p) i)
abbrev A := shape C₀ n p i
abbrev K := (shape C₀ n p i).kernel F.formula F.hk F.hr F.coeff F.S
def g := ScheduledBank.steps (RecursiveSchedule.scheduled C₀ n p) C₀
def bank := GateBank.bank (D C₀ n p) (g (C₀:=C₀) (n:=n) (p:=p)) F.lists F.perm
def layout : Public (D C₀ n p) :=
  let A := shape C₀ n p i
  ⟨F.bank,i,F.e,U n p+2,A.vSlot,F.z,F.o,A.c,F.K,(A.guards ..).2.1,WiredRowsInput.pins (U n p+2+2) F.z F.pins⟩
def stage : WiredScreenNumber.Stage F.layout := ⟨F.K,(shape C₀ n p i).c,((shape C₀ n p i).guards ..).1⟩

theorem resources (hi : i<PublicDepth.levels n) :
    (∀ u, F.layout.work u≤F.layout.outW) ∧ F.layout.e≤F.layout.b ∧
    F.layout.s≤2^F.layout.c ∧
    (∀ u, (F.layout.U+1)*((F.layout.e+F.layout.e)+((F.layout.work u+F.layout.work u+F.layout.c)+F.layout.c))≤F.K.w) ∧
    ∀ base grid us,
      let l := F.stage.lay base grid us
      ComplexFeedbackFull.guard l.e (max F.layout.outW 1) F.stage.c l.m ≤ F.stage.kernel.w ∧
      l.b+mag (max F.layout.outW 1) F.stage.c l.m+4 ≤ (U n p)+32*U n p*(U n p+G C₀ n)+4 := by
  let A := shape C₀ n p i
  have a (u) : F.layout.work u≤F.layout.outW := rowWidth C₀ n p i hi F.lists F.perm u
  have r := A.guards F.formula F.hk F.hr F.coeff F.S
  obtain ⟨bd,nxt,_,_⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have hu : 1≤U n p := (by omega : 1≤128+n).trans (cap n p)
  have mm := (bd.width hu).2
  have fine : F.layout.e≤F.layout.b := by
    change n+10≤(RecursiveSchedule.u n p+8+5*i+1+5)+n+ScheduledBank.steps _ C₀ i+7
    omega
  refine ⟨a,fine,r.2.2.2.1,fun u => r.2.2.2.2.2 _ (a u),?_⟩
  intro base grid us
  refine ⟨r.2.2.2.2.1,?_⟩
  change nextBits C₀ n p i + mag A.v A.c A.m +4≤_
  change mag A.v A.c A.m + 2 ≤ _ at mm
  omega

/-- The complete screen input record is constructed: every gate list needed
by the first-passing mux is derived from one ordinary two-component array. -/
def input {W base : ℕ} {x : Mem} {X : ArrayAt (D C₀ n p) (i+1)}
    (hi : i<PublicDepth.levels n) (he : F.e≤U n p) (ct : Certified F.K)
    (hz : F.z<base) (ho : F.o<base) (z0 : x F.z=0) (o1 : x F.o=1)
    (a : ArrayAtPins W base F.e 2 X F.pins x) (us : List (Code (D C₀ n p))) :
    F.layout.Input X base x us := by
  obtain ⟨ww,fine,hs,hw,_⟩ := F.resources hi
  refine ⟨W,2,F.pins,rfl,ct,hz,ho,z0,o1,fine,hs,hw,a.fits,by change F.e+2≤U n p+2;omega,a.pos,?_,?_,fun u _ => ww u⟩
  · intro u j b
    have h := a.words u j b
    have eq : WiredRowsInput.lane (ComplexWire.encode F.e X.get) u j b = DyadicM10b.word F.e (coordQ (X.get u j) b) := by fin_cases b <;> rfl
    simp only [←eq] at h
    exact h
  · change 1≤WiredRowsFinish.width _ _ _
    unfold WiredRowsFinish.width;omega

end Args
end
end LinearQuerySynthesis.RandomSubcubic.ComplexScheduledLevel
