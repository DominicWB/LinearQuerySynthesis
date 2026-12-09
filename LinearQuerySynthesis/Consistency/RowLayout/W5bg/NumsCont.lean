import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bf.Kit
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PrefixCtx
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.NumsCode
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.ScheduledLayout
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC SLC RowTwin RecordWordRowJoined
open LinearQuerySynthesis.RandomSubcubic.W5bf (encGtL_length)

def numsCont (TC : LProg) : LProg :=
  .count (shiftP (TC.call 10 17 [av 0,av 1,av 2,av 3,av 4,av 5,av 6,av 7,av 8,av 9]) 17 1)
    (numsCode.call 5 18 [av 0,av 2,av 6,av 16,av 17])

def numsCap (S : Layout) := S.gs.length+(S.R.L+2)*S.R.W+S.R.L+4
def numsOut (S : Layout) := encL [S.freqEnd,S.pins.length+S.D.gateList.length]

theorem numsCont_pt {TC : LProg} {V B : ℕ}
    (S : Layout) (aP aM aE : ℕ)
    (core : PT TC (W5bf.eC S aP aM) (tableQ S aP aM) (encGtL S.gs) V B)
    (hB : (numsCap S).size ≤ B) :
    PT (numsCont TC) (ctxEnv S aP aM aE)
      (fun m=>tableQ S aP aM m ∧ HeapAt m aE (preCells S)) (numsOut S) (4+V+14) B := by
  let E := ctxEnv S aP aM aE
  let Q : Mem→Prop := fun m=>tableQ S aP aM m ∧ HeapAt m aE (preCells S)
  let E' := E++[(((encGtL S.gs).length:ℕ):ℤ)]
  have hq : HMono Q := hmono_and (hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)) (hmono_heapAt _ _)
  have cc := pt_call (L:=E) (Q:=Q) core [av 0,av 1,av 2,av 3,av 4,av 5,av 6,av 7,av 8,av 9] rfl
    (by rw [show E.length=17 from rfl];simp [Atom.WS]) (fun _ h=>⟨rfl,h.1⟩) (fun _ _=>rfl)
  have yc := numsCode_pt S.R.W S.R.L S.D.o S.D.gs.length S.gs.length S.F.gateList.length B (numsCap S) Q
    (Joined.gs_length S) le_rfl hB
  have ff := pt_call (L:=E') (Q:=Q) yc [av 0,av 2,av 6,av 16,av 17] rfl
    (by rw [show E'.length=18 from rfl];simp [Atom.WS])
    (fun _ h=>⟨by simp [argVals,Atom.ev,E',E,e13,W5bf.eC,copyLevels,numsEnv,LinearQuerySynthesis.RandomSubcubic.W5bf.encGtL_length],h⟩)
    (fun _ _=>rfl)
  have ff' := pt_mono (pt_eq ff (o':=numsOut S) (by
    unfold numsOut
    rw [Joined.freqEnd_eq,Joined.pins_length,Joined.gateList_length,Nat.add_assoc])) le_rfl
    (B':=B) (max_le le_rfl (by simp [argsLmax,Atom.lmax]))
  have cc' := pt_mono cc le_rfl (B':=B) (max_le le_rfl (by simp [argsLmax,Atom.lmax]))
  rw [show E'.length=18 from rfl] at ff'
  have h := pt_count hq cc' ff'
  rw [show E.length=17 from rfl] at h
  exact pt_mono h (by omega) (by simp)

end LinearQuerySynthesis.RandomSubcubic.W5bgF
