import LinearQuerySynthesis.Consistency.SubcubicCounts.FrontFrame
import LinearQuerySynthesis.RandomSubcubic.RecordRootWidthCost

/-! Definitions and lemmas for `LinearQuerySynthesis.Consistency.SubcubicCounts.FrontBounds` (`bW`, `bQd`, `bTW`, `bTcap`, `bww`, `bKW`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen WiredProduct WiredChain OracleRecords ComplexWireChain
open RecursiveSchedule RecordRoot RecordDispatchStage RecordLevelBody Exponent
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8192

attribute [local instance] instQ

namespace FrontCount
open WiredScreenNumber

/-! ### Public bounds -/

def bW (C₀ n p : ℕ) := AssembledBit.W (final C₀ n p)
def bQd (C₀ n p : ℕ) := 11*(bW C₀ n p+1)+1
def bTW (n p : ℕ) := (RecordRoot.V n p+2)+2*(2*RecordRoot.V n p+3)+3*(4*ComplexStageSchedule.U n p)+10
def bTcap (n p : ℕ) := (RecordRoot.V n p+1)*bTW n p+
  (2+32*bTW n p^2*(38*2^n*((RecordRoot.V n p+1)+(2*RecordRoot.V n p+3)+1)))+1
def bww (C₀ n p : ℕ) :=
  (ComplexStageSchedule.U n p+2)+(ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n)+
    2*ComplexStageSchedule.G C₀ n+4
def bKW (C₀ n p co : ℕ) :=
  co*(64*ComplexStageSchedule.U n p*(ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n)+n+3)
def btr (C₀ n p : ℕ) :=
  (4*ComplexStageSchedule.U n p)*(4*ComplexStageSchedule.U n p+2*bww C₀ n p+2*ComplexStageSchedule.U n p+6)+n+5
def bRF (C₀ n p co : ℕ) :=
  (2^n)^2*(72*bww C₀ n p^2*(ComplexStageSchedule.G C₀ n+1)+6*bKW C₀ n p co)+6*btr C₀ n p^2*(2^n+5)
def bMux (C₀ n p : ℕ) := 1+((2*RecordRoot.V n p+2)+(5*(4*RecordRoot.V n p+16)+2+RecordRoot.Gbit C₀ n))+
  (2*2^n*2^n)*(3*ComplexStageSchedule.U n p+3*ComplexStageSchedule.G C₀ n)
def bV (C₀ n p : ℕ) := ComplexStageSchedule.U n p+
  32*ComplexStageSchedule.U n p*(ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n)+4
def bGd (C₀ n p : ℕ) :=
  (2^n*(2^n*2))*(bV C₀ n p+ComplexStageSchedule.U n p+5)+3+
  6*(bV C₀ n p+ComplexStageSchedule.U n p+5)^2*(12*(2^n*(2^n*2))+1)+1+
  (2^n*(2^n*2))*(ComplexStageSchedule.U n p+4)
def bcap (n p : ℕ) := (2^n*(2^n*2))*(2*ComplexStageSchedule.U n p+9)+3+
  6*(2*ComplexStageSchedule.U n p+9)^2*(12*(2^n*(2^n*2))+1)+1
/-- Bound of `quad` with at most `m` candidates and kernel width coefficient `co`. -/
def EQ (C₀ n p m co : ℕ) :=
  bQd C₀ n p+(2+42*bQd C₀ n p^2)+1+
  (bTcap n p+2+m*(bRF C₀ n p co+3*bMux C₀ n p)+(2^n*2^n+2^n*2^n)*(6*bKW C₀ n p co)+bGd C₀ n p)+
  (bW C₀ n p+3+132*bW C₀ n p^2)+bcap n p
/-- Bound of `lin` with at most `m` candidates. -/
def EP (n p m : ℕ) := m*(4*ComplexStageSchedule.U n p)+3*ComplexStageSchedule.U n p+2

/-- The public constants of the final configuration (the steps of `RecordRoot.sched_address`). -/
theorem consts (C₀ n p : ℕ) :
    (final C₀ n p).K ≤ 2*RecordRoot.V n p+3 ∧ (final C₀ n p).L ≤ RecordRoot.V n p ∧
      (final C₀ n p).K₁ ≤ 2*RecordRoot.V n p+2 ∧
      (final C₀ n p).K₂ ≤ 5*(4*RecordRoot.V n p+16)+2+RecordRoot.Gbit C₀ n := by
  let C := final C₀ n p
  let a := precision n p
  have hj : C.J≤131072*n := PublicDepth.linear n
  have ht := input_width n p
  have he : Nat.clog 2 (PublicDepth.levels n+1) ≤ PublicDepth.levels n+1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have aa : a≤RecordRoot.V n p := by
    change n+trunc n p≤_
    unfold RecordRoot.V
    change PublicDepth.levels n ≤ 131072*n at hj
    omega
  have bw := ScheduledBank.wordBits_bound C₀ n
  change ScheduledBank.wordBits C₀ n≤RecordRoot.Gbit C₀ n at bw
  have bnd : RecordPrecision.bits a≤4*RecordRoot.V n p+16 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 aa) 16
  refine ⟨Nat.add_le_add_right (Nat.mul_le_mul_left 2 aa) 3, (Nat.le_add_left _ n).trans aa,
    Nat.add_le_add_right (Nat.mul_le_mul_left 2 aa) 2, ?_⟩
  change max (5*RecordPrecision.bits a+2) (ScheduledBank.wordBits C₀ n)≤_
  exact max_le ((Nat.add_le_add_right (Nat.mul_le_mul_left 5 bnd) 2).trans (Nat.le_add_right ..))
    (bw.trans (Nat.le_add_left ..))

theorem log2_le {s n : ℕ} (h : s ≤ 2^n) : s.log2 ≤ n := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [Nat.log2_zero]
  · have := (Nat.log2_lt hs.ne').mpr (h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)))
    omega

section frame
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem dims (hi : i<(final C₀ n p).J) :
    dim (final C₀ n p) i + (final C₀ n p).drop (i+1) ≤ 2^n :=
  (PublicDepth.stage (ScheduledBank.pad (config n p) C₀ n) n i hi).1

theorem W_le : H.W ≤ bW C₀ n p := le_rfl

theorem Qd_le (hi : i<(final C₀ n p).J) : SignedDivision.width H.Q.d ≤ bQd C₀ n p := by
  have h := phase_work H.Q hi le_rfl
  have w := W_le H
  unfold SignedDivision.width bQd
  change H.Q.d ≤ H.W+1 at h
  omega

theorem template_le (hi : i<(final C₀ n p).J) (base : ℕ) :
    (Stage.template H.F.layout base).cap ≤ bTcap n p := by
  obtain ⟨k,l,-,-⟩ := consts C₀ n p
  obtain ⟨bd,-,-,-⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have hd := dims hi
  let T := Stage.template H.F.layout base
  have hs : T.s ≤ 2^n := by change (final C₀ n p).drop (i+1) ≤ _; omega
  have hk : T.K ≤ 2*RecordRoot.V n p+3 := k
  have hl : T.L ≤ RecordRoot.V n p := l
  have hW : T.W ≤ bTW n p := by
    have ph : T.e ≤ 4*ComplexStageSchedule.U n p := bd.ePhase
    have sz : (T.L+2).size ≤ T.L+2 := Nat.size_le.mpr Nat.lt_two_pow_self
    change (T.L+2).size+2*T.K+3*T.e+10 ≤ _
    unfold bTW
    omega
  change (T.L+1)*T.W + (2+32*T.W^2*(38*T.s*((T.L+1)+T.K+1)))+1 ≤ _
  unfold bTcap
  gcongr

theorem KW_le (hi : i<(final C₀ n p).J) :
    H.F.K.W ≤ bKW C₀ n p (ComplexStageSchedule.coeff H.recipe.formula H.recipe.coeff H.recipe.S) :=
  ComplexStageSchedule.kernelWidth C₀ n p i hi H.recipe.formula H.recipe.hk H.recipe.hr
    H.recipe.coeff H.recipe.S

theorem rows_le (hi : i<(final C₀ n p).J) (co : ℕ) (hco : H.F.K.W ≤ bKW C₀ n p co) :
    WiredScreenCost.rowsAndFlags H.F.layout (ComplexStageSchedule.G C₀ n) ≤ bRF C₀ n p co := by
  obtain ⟨bd,-,-,-⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have hd := dims hi
  have Sd : H.F.layout.d ≤ 2^n := hd
  have Ss : H.F.layout.s ≤ 2^n := by change (final C₀ n p).drop (i+1) ≤ _; omega
  have hlog : H.F.layout.s.log2 ≤ n := log2_le Ss
  have hb : H.F.layout.b ≤ ComplexStageSchedule.U n p+ComplexStageSchedule.G C₀ n := bd.eMixed
  have he : H.F.layout.e ≤ ComplexStageSchedule.U n p := bd.eTest
  have hc : H.F.layout.c ≤ ComplexStageSchedule.U n p := bd.c
  have hu : H.F.layout.U ≤ 4*ComplexStageSchedule.U n p := by
    have := bd.degreeScreen
    change (ComplexStageSchedule.shape C₀ n p i).u ≤ _
    omega
  have hw : H.F.layout.w = ComplexStageSchedule.U n p+2 := rfl
  have hww : WiredScreenCost.ww H.F.layout (ComplexStageSchedule.G C₀ n) ≤ bww C₀ n p := by
    unfold WiredScreenCost.ww bww
    omega
  have htr : WiredScreenCost.traceW H.F.layout (ComplexStageSchedule.G C₀ n) ≤ btr C₀ n p := by
    unfold WiredScreenCost.traceW btr
    gcongr
  have hKW : H.F.layout.K.W ≤ bKW C₀ n p co := hco
  unfold WiredScreenCost.rowsAndFlags bRF
  gcongr

theorem mux_le (hi : i<(final C₀ n p).J) : WiredScreenCost.muxWidth H.F.layout ≤ bMux C₀ n p := by
  obtain ⟨-,-,g1,g2⟩ := consts C₀ n p
  obtain ⟨bd,-,-,-⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have Sd : H.F.layout.d ≤ 2^n := dims hi
  have ho : H.F.layout.outW ≤ 3*ComplexStageSchedule.U n p+3*ComplexStageSchedule.G C₀ n := bd.vSlot
  unfold WiredScreenCost.muxWidth WiredChoice.width WiredChoice.matrixWidth bMux
  gcongr

theorem guard_le (hi : i<(final C₀ n p).J) :
    WiredScreenGuard.budget (dim (final C₀ n p) i) H.V (ComplexStageSchedule.nextBits C₀ n p i) ≤
      bGd C₀ n p := by
  obtain ⟨-,nb,-,-⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have hd : dim (final C₀ n p) i ≤ 2^n := by have := dims hi; omega
  have hV : H.V ≤ bV C₀ n p := le_rfl
  unfold WiredScreenGuard.budget WiredArrayCap.dimW WiredArrayCap.N bGd
  dsimp only
  gcongr

theorem cap_le (hi : i<(final C₀ n p).J) : H.capCharge ≤ bcap n p := by
  have hd : H.d ≤ 2^n := dims hi
  have he : H.e ≤ ComplexStageSchedule.U n p := grid_le (by omega : i+1 ≤ (final C₀ n p).J)
  have hx : WiredArrayCap.dimW (H.e+4) H.e ≤ 2*ComplexStageSchedule.U n p+9 := by
    unfold WiredArrayCap.dimW; omega
  unfold ChildFrame.capCharge bcap WiredArrayCap.N
  dsimp only
  gcongr

theorem quad_le (hi : i<(final C₀ n p).J) (co : ℕ) (hco : H.F.K.W ≤ bKW C₀ n p co) (m : ℕ)
    (hm : H.ds.length ≤ m) : FrontCount.quad H ≤ EQ C₀ n p m co := by
  have a1 := Qd_le H hi
  have a2 := template_le H hi (H.base+H.Q.qG.length)
  have a3 := rows_le H hi co hco
  have a4 := mux_le H hi
  have hd := dims hi
  have Sd : H.F.layout.d ≤ 2^n := hd
  have Ss : H.F.layout.s ≤ 2^n := by change (final C₀ n p).drop (i+1) ≤ _; omega
  have a5 := guard_le H hi
  have a6 := W_le H
  have a7 := cap_le H hi
  unfold FrontCount.quad EQ
  gcongr

theorem lin_le (hi : i<(final C₀ n p).J) (m : ℕ) (hm : H.ds.length ≤ m) :
    FrontCount.lin H ≤ EP n p m := by
  obtain ⟨bd,-,-,-⟩ := ComplexStageSchedule.scheduled C₀ n p i hi
  have hu : H.F.layout.U+1 ≤ 4*ComplexStageSchedule.U n p := bd.degreeScreen
  have hm' : (ComplexStageSchedule.shape C₀ n p i).m ≤ 3*ComplexStageSchedule.U n p := by
    have := bd.degreeFeedback; omega
  unfold FrontCount.lin EP
  gcongr

end frame
end FrontCount
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile
