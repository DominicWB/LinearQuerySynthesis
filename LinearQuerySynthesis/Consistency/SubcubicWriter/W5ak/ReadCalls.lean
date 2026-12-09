import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ak.ReadSlots

set_option autoImplicit false
set_option maxRecDepth 8192
namespace LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ak SLC TwinRC GateTwin ColumnKinds W5akF W5akR W5akC W5akP W5akA W5akM
open OracleRecords RecursiveSchedule BodyTwin RecordRoot
attribute [-instance] Refined.instEnumPiFin
attribute [local instance] ColKinds.instQ
noncomputable section

theorem readCall {Tq Tr Tm : LProg} {Cq Cr Cm : ℕ} (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (C₀ n p i b aR : ℕ) (args : List Atom) (pos D M B : ℕ)
    (ha : argVals (E62 C₀ n p i b aR) args = [(pos:ℤ),(AssembledBit.W (final C₀ n p):ℤ),(D:ℤ),(M:ℤ),(aR:ℤ)])
    (aln : args.length=5) (aws : ∀ a∈args,a.WS 62) (az : argsLmax args=0)
    (hf : frB Cq Cr Cm pos (AssembledBit.W (final C₀ n p)) D M ≤ B) :
    PT ((frP Tq Tr Tm).call 5 62 args) (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i))
      (encGtL (frV pos (AssembledBit.W (final C₀ n p)) D M (regW C₀ n p i)))
      (KF Cq Cr Cm*(AssembledBit.W (final C₀ n p)+1)^3) B := by
  have h := W5ak.pt_call (L:=E62 C₀ n p i b aR) (Q:=QR aR (regW C₀ n p i))
    (fr_pt hq hr hm pos _ D M aR (regW C₀ n p i) (cRegP_length _ _ _)) args aln
    (by rw [E62_len];exact aws) (fun _ hp=>⟨ha,hp.2⟩) (fun _ _=>rfl)
  exact pt_mono h le_rfl (max_le hf (by rw [az];exact Nat.zero_le _))

set_option maxHeartbeats 1200000 in
theorem triple_pt {Tq Tr Tm : LProg} {Cq Cr Cm : ℕ} (hq : QuotT Tq Cq) (hr : RefsT Tr Cr) (hm : RemT Tm Cm)
    (C₀ n p i b aR B : ℕ) (hi : i < (final C₀ n p).J)
    (hfit : ∀ pos D M, pos ≤ pos₄ (final C₀ n p) (exponent C₀ n p) i b →
       D≤ card (final C₀ n p) (i+1) → M≤card (final C₀ n p) (i+1) →
       frB Cq Cr Cm pos (AssembledBit.W (final C₀ n p)) D M ≤ B) :
    PT (tripleP (frP Tq Tr Tm)) (E62 C₀ n p i b aR) (QR aR (regW C₀ n p i))
      (encGtL (rT C₀ n p i b) ++ (encGtL (rO C₀ n p i b) ++ encGtL (rL C₀ n p i b)))
      (3*(KF Cq Cr Cm*(AssembledBit.W (final C₀ n p)+1)^3)) B := by
  let C := final C₀ n p
  let es := exponent C₀ n p
  obtain ⟨d1,m1,d2,m2,d3,m3⟩ := reads_le C i
  have hs : Enum.card (TgtT C i) = dim C (i+1)+C.L := tgt_eq _ _
  obtain ⟨p1,p2,p3⟩ := positions C es i b
  have ht := readCall hq hr hm C₀ n p i b aR targetA (pos₁ C es i b) (FieldRead.Div.target C i) (Enum.card (TgtT C i)) B
    (targetVals C₀ n p i b aR) rfl (by simp [targetA,Atom.WS]) rfl (hfit _ _ _ p1 d1 (by rw [hs];exact m1))
  have ho := readCall hq hr hm C₀ n p i b aR offsetA (pos₂ C es i b) (FieldRead.Div.wct C i) C.Q B
    (offsetVals C₀ n p i b aR) rfl (by simp [offsetA,Atom.WS]) rfl (hfit _ _ _ p2 d2 m2)
  have hl := readCall hq hr hm C₀ n p i b aR labelA (pos₃ C es i b) (lDiv C i) (2^C.K₁) B
    (labelVals C₀ n p i b aR) rfl (by simp [labelA,Atom.WS]) rfl (hfit _ _ _ p3 d3 m3)
  obtain ⟨e1,e2,e3⟩ := reads_frV C₀ n p i b hi
  let hQ : W5ak.HMono (QR aR (regW C₀ n p i)) := W5ak.hmono_and W5ak.hmono_true (W5ak.hmono_heapAt _ _)
  have seq := pt_seq hQ.stableM ht (pt_seq hQ.stableM ho hl)
  rw [e1,e2,e3]
  exact pt_mono seq (by omega) (by simp)

end
end LinearQuerySynthesis.RandomSubcubic.ColTwin.A2Public
