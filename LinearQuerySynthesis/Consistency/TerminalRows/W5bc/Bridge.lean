import LinearQuerySynthesis.Gen.AExpr
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.Derive
import LinearQuerySynthesis.Consistency.TerminalRows.W5be.RowBnd
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
open IBC IBC.LP IBC.LP.W5bc OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin
attribute [-instance] Refined.instEnumPiFin
noncomputable section

def ofC (C : Config) (i q : ℕ) : Inp :=
  ⟨C.L,C.K,C.K₁,C.K₂,C.Q,C.Bbits,C.prime,C.drop (i+1),dim C i,AssembledBit.D C,card C i,q⟩

theorem low_eq (C : Config) (i q : ℕ) : (ofC C i q).low = WiredPhaseAddressIndex.low C i :=
  (ReadsR.low_eq' C i).symm

theorem ok (C : Config) [NeZero C.Q] (i q : ℕ) (pub : RecordRowKinds.Pub C i q) (hi : i < C.J) :
    (ofC C i q).Ok := by
  refine ⟨pub.q,pub.p2,pub.pK,pub.LK,dimR_pos C.drop C.positive i, AssembledBit.card_pos C i, ?_⟩
  rw [low_eq]
  have hc := ReadsR.card_le_D C hi
  rw [ReadsR.card_succ_eq, ReadsR.count_eq] at hc
  simpa only [ofC, Nat.mul_assoc] using hc

theorem clog_pred_size (P : ℕ) : Nat.clog 2 P = (P-1).size := by
  solve_by_elim only [@_root_.LinearQuerySynthesis.Gen.clog_eq_size, *]

theorem aq_eq (C : Config) (i q : ℕ) : (ofC C i q).Aq = RecordRowKinds.Aq C i q := by
  unfold Inp.Aq Inp.bigQ
  rw [low_eq]
  rfl

theorem width_eq (C : Config) (i q : ℕ) : (ofC C i q).W = RecordRowKinds.W C i q := by
  unfold Inp.W RecordRowKinds.W
  rw [ReadsR.Ks_eq, ReadsR.pF_eq, clog_pred_size, aq_eq]
  rfl

theorem nums_eq (C₀ n p i : ℕ) :
    (ofC (final C₀ n p) i (SubcubicFile.rowQ n p)).rowNums = rowNums C₀ n p i := by
  unfold Inp.rowNums rowNums
  rw [width_eq]
  simp only [Inp.divs, Inp.inMod, low_eq]
  rfl

theorem mg_eq (C₀ n p i : ℕ) :
    (ofC (final C₀ n p) i (SubcubicFile.rowQ n p)).mgL = Gen.RowT.mgL (rowPar C₀ n p i) := by
  unfold Inp.mgL Inp.mg Inp.tD
  rw [aq_eq]
  congr 1

end
end LinearQuerySynthesis.RandomSubcubic.RowTwin.RowNumbers
