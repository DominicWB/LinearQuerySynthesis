import LinearQuerySynthesis.Consistency.RowLayout.W5bg.LayoutBudget
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.TableCore
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5bc IBC.LP.TN
open TwinRC RowTwin RowTwin.RowNumbers OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section

def Wlayout (g : ℕ) (S : RecordWordRowJoined.Layout) : ℕ :=
  g*(W5bf.rowY S*(rowSm S+1)^4)

def BLayout (g : ℕ) (S : RecordWordRowJoined.Layout) : ℕ :=
  (Wlayout g S).size+g*(rowFitW S+1)

def Tables (S : RecordWordRowJoined.Layout) (aP aM : ℕ) (m : Mem) : Prop :=
  HeapAt m aP (encL (W5bf.preListS S)) ∧ HeapAt m aM (encL (Gen.RowT.mgL S.R))

theorem scheduledGeneric (k : ℕ) (args : List Atom)
    (input : RecordWordRowJoined.Layout → ℕ → ℕ → List ℤ)
    (size : ∀ S aP aM, (input S aP aM).length=k) (hlen : args.length=k) (hws : ∀ a ∈ args, a.WS 118) (hmax : argsLmax args=0)
    (eval : ∀ C₀ n p i aP aM, argVals (tableEnv (inp C₀ n p i) aP aM) args =
      input (rowLay C₀ n p i) aP aM)
    (T : LProg) (g : ℕ) (value : RecordWordRowJoined.Layout → List ℤ)
    (core : ∀ (S : RecordWordRowJoined.Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W → S.R.K₁≤S.R.W → S.R.K₂≤S.R.W →
      PT T (input S aP aM) (Tables S aP aM) (value S) (Wlayout g S) (BLayout g S))
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    IsTwin ((derP (letsP W5bc.L4 (tableProg (T.call k 118 args)))).call 12 27 takeArgs) 27
      (fun xs _=> xs=partArgs C₀ n p i b) (fun _ _=>value (rowLay C₀ n p i))
      (fun _=>tailWork C₀ n p i (liftC g) 15)
      (fun _=>(b+tailWork C₀ n p i (liftC g) 15).size+liftC g*(tailSmall C₀ n p i+1)) := by
  let S := rowLay C₀ n p i
  let I := inp C₀ n p i
  let V := Wlayout g S
  let Tm := tailWork C₀ n p i (liftC g) 15
  let B := (b+Tm).size+liftC g*(tailSmall C₀ n p i+1)
  obtain ⟨time,fit,df,vT⟩ := bounds_sched C₀ n p i g V hi le_rfl
  obtain ⟨hI,hBig,_⟩ := publicBounds C₀ n p i hi
  have hB : I.Big < 2^B :=
    hBig.trans_le (Nat.pow_le_pow_right (by decide) (df.trans (Nat.le_add_left _ _)))
  have bf : BLayout g S ≤ B := by
    have sz := Nat.size_le_size (vT.trans (Nat.le_add_left Tm b))
    exact Nat.add_le_add sz fit
  have Sbud : RecursiveCircuit.StageBud (final C₀ n p) i _ _ :=
    RecursiveCircuit.Public.stage (RecursiveConfidence.Parameters.circuit (parameters C₀ n p)) i hi
  have hk : S.P≤2^(S.KM+S.A) := (RecordRowKinds.pub_final C₀ n p i hi).pK.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have hp : 1≤S.R.W := by
    have eqw : S.R.W = I.W := (width_eq _ _ _).symm
    rw [eqw]; unfold Inp.W;omega
  have h1 : S.R.K₁≤S.R.W := by
    have eqw : S.R.W = I.W := (width_eq _ _ _).symm
    rw [eqw];change I.K₁≤I.W;unfold Inp.W;omega
  have h2 : S.R.K₂≤S.R.W := by
    have eqw : S.R.W = I.W := (width_eq _ _ _).symm
    rw [eqw];change I.K₂≤I.W;unfold Inp.W;omega
  have tw := tableGeneric k args input size hlen hws hmax eval C₀ n p i hI hB (fun aP aM =>
    pt_mono (core S aP aM Sbud.prime hk hp h1 h2) le_rfl bf)
  apply tw.callT (args:=takeArgs) rfl (by simp [takeArgs,Atom.WS])
  · rintro _ _ _ rfl;rfl
  · intro _ _ _ _;omega
  · intro Z _ _ _ _ hZ
    exact ⟨hZ,by simp [takeArgs,Atom.Lit]⟩


theorem scheduledLayout (T : LProg) (g : ℕ) (value : RecordWordRowJoined.Layout → List ℤ)
    (core : ∀ (S : RecordWordRowJoined.Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W →
      PT T (W5bf.eC S aP aM) (Tables S aP aM) (value S) (Wlayout g S) (BLayout g S))
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    IsTwin ((derP (letsP W5bc.L4 (tableProg (T.call 10 118 args10)))).call 12 27 takeArgs) 27
      (fun xs _=> xs=partArgs C₀ n p i b) (fun _ _=>value (rowLay C₀ n p i))
      (fun _=>tailWork C₀ n p i (liftC g) 15)
      (fun _=>(b+tailWork C₀ n p i (liftC g) 15).size+liftC g*(tailSmall C₀ n p i+1)) := by
  apply scheduledGeneric 10 args10 W5bf.eC (fun _ _ _=>rfl) rfl (by simp [args10,Atom.WS]) rfl args10_layout
    T g value _ C₀ n p i b hi
  exact fun S aP aM hp hk hW _ _=>core S aP aM hp hk hW

theorem layGs_of {T : LProg} {g : ℕ}
    (core : ∀ (S : RecordWordRowJoined.Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W →
      PT T (W5bf.eC S aP aM) (Tables S aP aM) (encGtL S.gs) (Wlayout g S) (BLayout g S)) :
    RowTwin.layGs_twinJ_statement := by
  refine ⟨(derP (letsP W5bc.L4 (tableProg (T.call 10 118 args10)))).call 12 27 takeArgs,liftC g,15,?_⟩
  exact scheduledLayout T g (fun S=>encGtL S.gs) core

end
end LinearQuerySynthesis.RandomSubcubic.W5bgF
