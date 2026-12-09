import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.PrePublic
import LinearQuerySynthesis.Consistency.TerminalRows.W5bc.MgPublic
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.Setup
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag IBC.LP.W5bc IBC.LP.TN

def first85 : List Atom := (List.range 85).map TW5.av

set_option maxRecDepth 4096 in
theorem first85_lmax : argsLmax first85 = 0 := by decide

theorem first85_ws (k : ℕ) (hk : 85 ≤ k) : ∀ a ∈ first85, a.WS k := by
  intro a ha
  simp only [first85,List.mem_map,List.mem_range] at ha
  obtain ⟨j,hj,rfl⟩ := ha
  simp [Atom.WS]; omega

theorem first85_eval (pref suffix : List ℤ) (h : pref.length = 85) :
    argVals (pref ++ suffix) first85 = pref := by
  apply List.ext_getElem
  · simp [argVals,first85,h]
  · intro j h₁ h₂
    simp only [argVals,first85,List.map_map,List.getElem_map,List.getElem_range,Function.comp_apply,Atom.ev]
    rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left h₂]

def tableProg (T : LProg) : LProg :=
  matP 112 (shiftP (outsP preAt) 112 1)
    (matP 115 (shiftP (mgT.call 85 115 first85) 115 1) T)

abbrev copyLevels (a : ℕ) (v : List ℤ) : List ℤ :=
  [(v.length : ℤ), ((a+v.length : ℕ) : ℤ), (a : ℤ)]

abbrev tableEnv (I : Inp) (aP aM : ℕ) : List ℤ :=
  I.e112 ++ copyLevels aP (encL I.preList) ++ copyLevels aM (encL I.mgL)

theorem e112_len (I : Inp) : I.e112.length=112 := by
  rw [Inp.e112,List.length_append,Inp.e85_len]
  rfl

set_option maxHeartbeats 600000 in
theorem table_pt {I : Inp} {B V C : ℕ} {T : LProg} {out : List ℤ} (hI : I.Ok) (hB : I.Big < 2^B)
    (body : ∀ aP aM, PT T (tableEnv I aP aM)
      (fun m => (True ∧ HeapAt m aP (encL I.preList)) ∧ HeapAt m aM (encL I.mgL)) out V C) :
    PT (tableProg T) I.e112 (fun _=>True) out
      (94+7*(encL I.preList).length+((2+I.L*7)+7*(encL I.mgL).length+V+10)+10) (max B C) := by
  have p := hI.preOut B (hI.B2 hB)
  have p' : PT (outsP preAt) I.e112 (fun _ => True) (encL I.preList) 94 B :=
    weaken p (fun _ _ _ hp => hp.1) (fun _ _ _ _ => rfl) (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
  have h := pt_mat hmono_true p' (fun aP => by
    let E := I.e112 ++ copyLevels aP (encL I.preList)
    have le : E.length = 115 := by simp [E,copyLevels,e112_len]
    have he : argVals E first85 = I.e85 := by
      unfold E Inp.e112
      rw [List.append_assoc]
      apply first85_eval _ _ Inp.e85_len
    have m := pt_call (L := E) (Q := fun m => True ∧ HeapAt m aP (encL I.preList))
      (hI.mgT_twin hB) first85 (by simp [first85]) (first85_ws _ (by omega)) (fun _ _ => he) (fun _ _ => rfl)
    have h0 := first85_lmax
    rw [h0,Nat.max_zero] at m
    have hm := pt_mat (hmono_and hmono_true (hmono_heapAt _ _)) m (body aP)
    rw [le] at hm
    exact hm)
  have le := e112_len I
  rw [le] at h
  exact pt_mono h (by omega) (by omega)

theorem parse_pt {I : Inp} {B V : ℕ} {T : LProg} {out : List ℤ} (hI : I.Ok) (hB : I.Big < 2^B)
    (body : IsTwin T 112 (fun xs _=>xs=I.e112) (fun _ _=>out) (fun _=>V) (fun _=>B)) :
    IsTwin (derP (letsP W5bc.L4 T)) 12 (fun xs _=>xs=I.V) (fun _ _=>out)
      (fun _=>I.Wd+(27+V)) (fun _=>B) := by
  apply hI.der_twin hB
  apply lets_twin' W5bc.L4 I.e85 (show I.e85.length=85 from rfl) (WB:=V) (BB:=B)
    (by rw [hI.env4]; exact body) (by simp [W5bc.L4,LetsWS,Atom.WS]) _ B le_rfl le_rfl
  rw [hI.env4]
  exact drop_encL (k:=85) rfl (hI.E4n_lt hB)

end LinearQuerySynthesis.RandomSubcubic.W5bgF
