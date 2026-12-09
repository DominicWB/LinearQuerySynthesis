import LinearQuerySynthesis.Consistency.SubcubicWriter.W5w.G6Poly

/-! Supporting definitions and lemmas (`wB`, `cB'`, `tol_le`, `cnt_le`, `wid_le`, `kpow_le`, ...). -/
namespace LinearQuerySynthesis.RandomSubcubic.SubcubicFile
noncomputable section
open SLC Exec Gen OracleRecords RecursiveSchedule RecordRoot RecordDispatchStage ComplexStageSchedule

namespace G6

/-- Bound of the word widths of a front (`frontWid`). -/
def wB (C₀ n p co : ℕ) : ℕ :=
  let u := U n p
  let g := G C₀ n
  let rb := (u+2)+(u+g)+2*g+4
  AssembledBit.W (final C₀ n p)+AssembledBit.D (final C₀ n p)+u+u+FrontCount.bQd C₀ n p+2*u+(u+g)+u+(u+2)+
    (3*u+3*g)+u+ScheduledAddress.wide C₀ n p+FrontCount.bKW C₀ n p co+64*u*(u+g)+u+rb+FrontCount.bTW n p+
    (6*(4*u)+(4*u)*(u+u)+((4*u)*((rb+rb+u)+u)+(4*u)*(u+u))+n+5)+1

/-- Bound of the counts of a front (`frontCnt`) with at most `m` candidates. -/
def cB' (C₀ n p m : ℕ) : ℕ :=
  m+4*U n p+3*U n p+G C₀ n+n+(2*RecordRoot.V n p+3)+RecordRoot.V n p+(2*RecordRoot.V n p+2)+
    (5*(4*RecordRoot.V n p+16)+2+RecordRoot.Gbit C₀ n)+4

section frame
variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p))

theorem tol_le (hi : i<(final C₀ n p).J) : H.C.tolerance i+1 ≤ 2*U n p := by
  obtain ⟨bd,-,-,-⟩ := scheduled C₀ n p i hi
  have hm := bd.degreeFeedback
  change Exec.stepIters ((final C₀ n p).tolerance i+1)+1 ≤ 3*U n p at hm
  unfold Exec.stepIters at hm
  change (final C₀ n p).tolerance i+1 ≤ 2*U n p
  omega

theorem cnt_le (hi : i<(final C₀ n p).J) : FrontTwin.frontCnt H ≤ cB' C₀ n p H.ds.length := by
  obtain ⟨bd,-,-,-⟩ := scheduled C₀ n p i hi
  obtain ⟨k,l,g1,g2⟩ := FrontCount.consts C₀ n p
  have k' : H.C.K ≤ 2*RecordRoot.V n p+3 := k
  have l' : H.C.L ≤ RecordRoot.V n p := l
  have g1' : H.C.K₁ ≤ 2*RecordRoot.V n p+2 := g1
  have g2' : H.C.K₂ ≤ 5*(4*RecordRoot.V n p+16)+2+RecordRoot.Gbit C₀ n := g2
  have pw : power H.C i+1 ≤ 4*U n p := bd.degreeScreen
  have si : Exec.stepIters (H.C.tolerance i+1)+1 ≤ 3*U n p := bd.degreeFeedback
  have st : ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤ G C₀ n :=
    (ScheduledBank.stage_bounds (config n p) C₀ n i hi).2.1
  have wi : GateBank.wires H.C i ≤ n := FrontCount.log2_le (dim_le (by omega : i+1 ≤ (final C₀ n p).J))
  unfold FrontTwin.frontCnt cB'
  omega

theorem wid_le (hi : i<(final C₀ n p).J) :
    FrontTwin.frontWid H ≤ wB C₀ n p (coeff H.recipe.formula H.recipe.coeff H.recipe.S) := by
  obtain ⟨bd,nb,-,-⟩ := scheduled C₀ n p i hi
  have hU : 1 ≤ U n p := by have := ComplexStageSchedule.cap n p; omega
  have kw := (bd.width hU).1
  have qd := FrontCount.Qd_le H hi
  have KW := FrontCount.KW_le H hi
  have tl := tol_le H hi
  have e1 : H.e ≤ U n p := grid_le (by omega : i+1 ≤ (final C₀ n p).J)
  have e0 : exponent C₀ n p i ≤ U n p := grid_le (by omega : i ≤ (final C₀ n p).J)
  have mx : H.C.mixBits i ≤ U n p+G C₀ n := bd.eMixed
  have tb : H.C.testBits i ≤ U n p := bd.eTest
  have ow : H.F.layout.outW ≤ 3*U n p+3*G C₀ n := bd.vSlot
  have lc : H.F.layout.c ≤ U n p := bd.c
  have pw : power H.C i+1 ≤ 4*U n p := bd.degreeScreen
  have st : ScheduledBank.steps (scheduled C₀ n p) C₀ i ≤ G C₀ n :=
    (ScheduledBank.stage_bounds (config n p) C₀ n i hi).2.1
  have hs : H.C.drop (i+1) ≤ 2^n := le_trans (Nat.le_add_left _ _) (FrontCount.dims hi)
  have sl : (H.C.drop (i+1)).log2 ≤ n := FrontCount.log2_le hs
  have lw : H.F.layout.w = U n p+2 := rfl
  have Kw : H.F.K.w ≤ 64*U n p*(U n p+G C₀ n) := kw
  have sb : Exec.stepBits (dim H.C i) (H.C.drop (i+1)) (H.C.tolerance i+1) ≤ U n p := nb
  have rw' : WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (ScheduledBank.steps (scheduled C₀ n p) C₀ i) ≤
      (U n p+2)+(U n p+G C₀ n)+2*G C₀ n+4 := by
    unfold WiredRowsFinish.width; rw [lw]; omega
  have tw : (WiredScreenNumber.Stage.template H.F.layout 0).W ≤ FrontCount.bTW n p := by
    obtain ⟨k,l,-,-⟩ := FrontCount.consts C₀ n p
    let T := WiredScreenNumber.Stage.template H.F.layout 0
    have hk : T.K ≤ 2*RecordRoot.V n p+3 := k
    have hl : T.L ≤ RecordRoot.V n p := l
    have ph : T.e ≤ 4*U n p := bd.ePhase
    have sz : (T.L+2).size ≤ T.L+2 := Nat.size_le.mpr Nat.lt_two_pow_self
    change (T.L+2).size+2*T.K+3*T.e+10 ≤ _
    unfold FrontCount.bTW
    omega
  have ws : WiredScreen.width (H.C.drop (i+1)) (WiredScreen.gramE (H.C.testBits i) (power H.C i)) (power H.C i)
      (WiredScreen.numBits (H.C.testBits i)
        (WiredRowsFinish.width H.F.layout.w (H.C.mixBits i) (ScheduledBank.steps (scheduled C₀ n p) C₀ i))
        H.F.layout.c (power H.C i)) ≤
      6*(4*U n p)+(4*U n p)*(U n p+U n p)+((4*U n p)*((((U n p+2)+(U n p+G C₀ n)+2*G C₀ n+4)+
        ((U n p+2)+(U n p+G C₀ n)+2*G C₀ n+4)+U n p)+U n p)+(4*U n p)*(U n p+U n p))+n+5 := by
    have pu : power H.C i ≤ 4*U n p := by omega
    unfold WiredScreen.width WiredScreen.numBits WiredScreen.gramMag WiredScreen.gramE
    gcongr
  have hw : H.W = AssembledBit.W (final C₀ n p) := rfl
  have hD : AssembledBit.D H.C = AssembledBit.D (final C₀ n p) := rfl
  have hv : H.V = ScheduledAddress.wide C₀ n p := rfl
  have qd' : H.Q.d ≤ FrontCount.bQd C₀ n p := by unfold SignedDivision.width at qd; omega
  unfold FrontTwin.frontWid wB
  dsimp only
  omega

theorem kpow_le (hi : i<(final C₀ n p).J) : H.F.K.k^H.F.K.h ≤ H.recipe.k*(4*2^n) := by
  have pad := ComplexStageKernel.Shape.padding (shape C₀ n p i) H.recipe.hk
  have hd := FrontCount.dims hi
  have e : (shape C₀ n p i).d+(shape C₀ n p i).s ≤ 2^n := hd
  have m : max 1 (4*((shape C₀ n p i).d+(shape C₀ n p i).s)) ≤ 4*2^n := by
    have := Nat.one_le_two_pow (n:=n); omega
  exact pad.trans (Nat.mul_le_mul_left _ m)

theorem dim_le' (hi : i<(final C₀ n p).J) : FrontTwin.frontDim H ≤ 2*2^n+1 := by
  have a := dim_le (C₀:=C₀) (n:=n) (p:=p) (j:=i+1) (by omega)
  have b := FrontCount.dims hi
  unfold FrontTwin.frontDim
  change dim (final C₀ n p) (i+1)+(final C₀ n p).drop (i+1)+1 ≤ _
  omega

/--  **the work measure of one level front**, bounded by its counts, the kernel and the widths. -/
theorem work_le (hi : i<(final C₀ n p).J) :
    FrontTwin.frontWork H ≤ cB' C₀ n p H.ds.length^4*
      ((H.recipe.k*(4*2^n)+1)^2*(FrontCount.bKW C₀ n p (coeff H.recipe.formula H.recipe.coeff H.recipe.S)+1)+
        H.F.K.cost+(2*2^n+1)^2*(wB C₀ n p (coeff H.recipe.formula H.recipe.coeff H.recipe.S)+1)^4) := by
  unfold FrontTwin.frontWork FrontTwin.frontKer
  have a := cnt_le H hi
  have b := kpow_le H hi
  have c := FrontCount.KW_le H hi
  have d := dim_le' H hi
  have e := wid_le H hi
  gcongr

/--  **the literal width** (the trace-test constants) is polynomial: at most `24U + 8U²`. -/
theorem lit_le (hi : i<(final C₀ n p).J) : FrontTwin.frontLit H ≤ 6*(4*U n p)+(4*U n p)*(U n p+U n p) := by
  obtain ⟨bd,-,-,-⟩ := scheduled C₀ n p i hi
  have pw : power H.C i+1 ≤ 4*U n p := bd.degreeScreen
  have tb : H.C.testBits i ≤ U n p := bd.eTest
  have pu : power H.C i ≤ 4*U n p := by omega
  have g : WiredScreen.gramE (H.C.testBits i) (power H.C i) = power H.C i*(H.C.testBits i+H.C.testBits i) := rfl
  unfold FrontTwin.frontLit
  rw [g]
  gcongr

end frame
end G6
end
end LinearQuerySynthesis.RandomSubcubic.SubcubicFile

