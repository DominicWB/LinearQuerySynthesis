import LinearQuerySynthesis.Consistency.RowLayout.W5bg.ScheduledLayout
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.TableCore
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5bc IBC.LP.TN
open TwinRC RowTwin RowTwin.RowNumbers OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section

theorem scheduled13 (T : LProg) (g : ℕ) (value : RecordWordRowJoined.Layout → List ℤ)
    (core : ∀ (S : RecordWordRowJoined.Layout) (aP aM : ℕ), S.P.Prime → S.P≤2^(S.KM+S.A) → 1≤S.R.W → S.R.K₁≤S.R.W → S.R.K₂≤S.R.W →
      PT T (e13 S aP aM) (Tables S aP aM) (value S) (Wlayout g S) (BLayout g S))
    (C₀ n p i b : ℕ) (hi : i < (final C₀ n p).J) :
    IsTwin ((derP (letsP W5bc.L4 (tableProg (T.call 13 118 args13)))).call 12 27 takeArgs) 27
      (fun xs _=> xs=partArgs C₀ n p i b) (fun _ _=>value (rowLay C₀ n p i))
      (fun _=>tailWork C₀ n p i (liftC g) 15)
      (fun _=>(b+tailWork C₀ n p i (liftC g) 15).size+liftC g*(tailSmall C₀ n p i+1)) := by
  exact scheduledGeneric 13 args13 e13 (fun _ _ _=>rfl) rfl (by simp [args13,args10,Atom.WS]) rfl args13_layout
    T g value core C₀ n p i b hi
end
end LinearQuerySynthesis.RandomSubcubic.W5bgF
