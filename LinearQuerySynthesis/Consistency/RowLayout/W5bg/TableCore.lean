import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.LayoutInputs
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Core
import LinearQuerySynthesis.Consistency.RowLayout.W5bn.RowBounds
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag IBC.LP.W5bc IBC.LP.TN
open RowTwin RowTwin.RowNumbers OracleRecords RecordRoot RecordDispatchStage RecursiveSchedule BodyTwin

attribute [-instance] Refined.instEnumPiFin
noncomputable section

def args10 : List Atom := [TW5.av 83,TW5.av 7,TW5.av 0,TW5.av 6,TW5.av 1,TW5.av 58,TW5.av 110,TW5.av 114,TW5.av 117,TW5.av 115]
def args13 : List Atom := args10 ++ [TW5.av 111,TW5.av 2,TW5.av 3]

def e13 (S : RecordWordRowJoined.Layout) (aP aM : ℕ) : List ℤ :=
  W5bf.eC S aP aM ++ [((S.D.o+S.R.oD:ℕ):ℤ),(S.R.K₁:ℤ),(S.R.K₂:ℤ)]

theorem tableEnv_len (I : Inp) (aP aM : ℕ) : (tableEnv I aP aM).length=118 := by
  simp [tableEnv,copyLevels,e112_len]

private theorem slot83 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 83 0 = ((I.W:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot7 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 7 0 = ((I.s:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot0 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 0 0 = ((I.L:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot6 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 6 0 = ((I.P:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot1 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 1 0 = ((I.K:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot58 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 58 0 = ((I.A:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot110 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 110 0 = ((I.o:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  have h := getD_app I.e85 (encL I.E4n) 25
  rw [Inp.e85_len] at h
  exact h.trans rfl

private theorem slot114 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 114 0 = ((aP:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  have h := getD_app I.e112 (copyLevels aP (encL I.preList) ++ copyLevels aM (encL I.mgL)) 2
  rw [e112_len] at h
  exact h.trans rfl

private theorem slot117 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 117 0 = ((aM:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  have h := getD_app I.e112 (copyLevels aP (encL I.preList) ++ copyLevels aM (encL I.mgL)) 5
  rw [e112_len] at h
  exact h.trans rfl

private theorem slot115 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 115 0 = (((encL I.mgL).length:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  have h := getD_app I.e112 (copyLevels aP (encL I.preList) ++ copyLevels aM (encL I.mgL)) 3
  rw [e112_len] at h
  exact h.trans rfl

private theorem slot111 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 111 0 = ((I.o+I.oD:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  have h := getD_app I.e85 (encL I.E4n) 26
  rw [Inp.e85_len] at h
  exact h.trans rfl

private theorem slot2 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 2 0 = ((I.K₁:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

private theorem slot3 (I : Inp) (aP aM : ℕ) :
    (tableEnv I aP aM).getD 3 0 = ((I.K₂:ℕ):ℤ) := by
  unfold tableEnv
  rw [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by rw [e112_len];decide)]
  unfold Inp.e112
  rw [List.getD_append _ _ _ _ (by rw [Inp.e85_len];decide)]
  rfl

set_option maxRecDepth 10000 in
theorem args10_eval (I : Inp) (aP aM : ℕ) : argVals (tableEnv I aP aM) args10 =
    [(I.W:ℤ),(I.s:ℤ),(I.L:ℤ),(I.P:ℤ),(I.K:ℤ),(I.A:ℤ),(I.o:ℤ),(aP:ℤ),(aM:ℤ),((encL I.mgL).length:ℤ)] := by
  simp only [args10,argVals,List.map_cons,List.map_nil,Atom.ev,slot83,slot7,slot0,slot6,slot1,slot58,slot110,slot114,slot117,slot115]

set_option maxRecDepth 10000 in
theorem extra_eval (I : Inp) (aP aM : ℕ) : argVals (tableEnv I aP aM) [TW5.av 111,TW5.av 2,TW5.av 3] =
    [((I.o+I.oD:ℕ):ℤ),(I.K₁:ℤ),(I.K₂:ℤ)] := by
  simp only [argVals,List.map_cons,List.map_nil,Atom.ev,slot111,slot2,slot3]

theorem args10_layout (C₀ n p i aP aM : ℕ) :
    argVals (tableEnv (inp C₀ n p i) aP aM) args10 = W5bf.eC (rowLay C₀ n p i) aP aM := by
  rw [args10_eval]
  simp only [encL,List.length_map]
  rw [show (inp C₀ n p i).mgL = _ from mg_eq C₀ n p i]
  rw [show (inp C₀ n p i).W = _ from width_eq (final C₀ n p) i (SubcubicFile.rowQ n p)]
  rfl

theorem args13_layout (C₀ n p i aP aM : ℕ) :
    argVals (tableEnv (inp C₀ n p i) aP aM) args13 = e13 (rowLay C₀ n p i) aP aM := by
  change argVals _ args10 ++ argVals _ [_,_,_] = _
  rw [args10_layout,extra_eval]
  rfl

theorem tableGeneric (k : ℕ) (args : List Atom)
    (input : RecordWordRowJoined.Layout → ℕ → ℕ → List ℤ)
    (size : ∀ S aP aM, (input S aP aM).length=k) (hlen : args.length=k) (hws : ∀ a ∈ args, a.WS 118) (hmax : argsLmax args=0)
    (eval : ∀ C₀ n p i aP aM, argVals (tableEnv (inp C₀ n p i) aP aM) args =
      input (rowLay C₀ n p i) aP aM)
    (C₀ n p i : ℕ) {B V : ℕ} {T : LProg} {O : List ℤ} (hh : (inp C₀ n p i).Ok)
    (hB : (inp C₀ n p i).Big < 2^B)
    (core : ∀ aP aM, PT T (input (rowLay C₀ n p i) aP aM)
       (fun m => HeapAt m aP (encL (W5bf.preListS (rowLay C₀ n p i))) ∧
         HeapAt m aM (encL (Gen.RowT.mgL (rowLay C₀ n p i).R))) O V B) :
    let I := inp C₀ n p i
    IsTwin (derP (letsP W5bc.L4 (tableProg (T.call k 118 args)))) 12
      (fun xs _=>xs=I.V) (fun _ _=>O)
      (fun _=>I.Wd+(27+(94+7*(encL I.preList).length+((2+I.L*7)+7*(encL I.mgL).length+V+10)+10))) (fun _=>B) := by
  intro I
  apply parse_pt hh hB
  have h := table_pt hh hB (B:=B) (C:=B) (T:=T.call k 118 args) (V:=V) (out:=O) (fun aP aM=>by
    have h0 := pt_call (L:=tableEnv I aP aM)
      (Q:=fun m=>(True ∧ HeapAt m aP (encL I.preList)) ∧ HeapAt m aM (encL I.mgL))
      (core aP aM) args (by rw [hlen,size]) (by rw [tableEnv_len];exact hws)
      (fun _ h => ⟨eval _ _ _ _ _ _,by
        have he : I.preList = W5bf.preListS (rowLay C₀ n p i) := pre_eq _ _ _ _
        have hm : I.mgL = Gen.RowT.mgL (rowLay C₀ n p i).R := mg_eq _ _ _ _
        exact ⟨he ▸ h.1.2,hm ▸ h.2⟩⟩) (fun _ _=>rfl)
    rw [tableEnv_len,size] at h0
    exact pt_mono h0 le_rfl (max_le le_rfl (by simp [hmax])))
  exact W5ag.of_pt_true h le_rfl (by simp)


end
end LinearQuerySynthesis.RandomSubcubic.W5bgF
