import LinearQuerySynthesis.Consistency.RowLayout.W5ag.Lib
import LinearQuerySynthesis.Consistency.TerminalRows.W5ag.Lib
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.TableCore
import LinearQuerySynthesis.Consistency.RowLayout.W5bg.PairPins
set_option autoImplicit false
namespace LinearQuerySynthesis.RandomSubcubic.W5bgF
open IBC IBC.LP IBC.LP.TW5 IBC.LP.W5ag TwinRC SLC RowTwin

def prefixCtx (TW body : LProg) : LProg :=
  matP 13 (shiftP (W5bf.preP.call 3 13 [av 7,av 8,av 9]) 13 1)
    (.count (shiftP (TW.call 4 16 [av 0,av 6,av 15,av 13]) 16 1) body)

abbrev preCells (S : RecordWordRowJoined.Layout) := TwinLX.encLEs (S.D.es.map Refined.LX.LE.e)
abbrev preW (S : RecordWordRowJoined.Layout) := 2*2+7*2+11582*(Gen.RowT.rowOps S.R+1)+10
abbrev preB (S : RecordWordRowJoined.Layout) :=
  (17*IBC.LP.TC.rwM S.R S.D.q S.D.m S.D.u S.D.ok S.D.o).size+47
abbrev circuitW (S : RecordWordRowJoined.Layout) (CW : ℕ) :=
  CW*(S.D.o+(preCells S).length+1)*(S.R.W+1)^2

abbrev ctxEnv (S : RecordWordRowJoined.Layout) (aP aM aE : ℕ) :=
  e13 S aP aM ++ copyLevels aE (preCells S) ++ [(((encGtL S.D.gs).length:ℕ):ℤ)]

abbrev tableQ (S : RecordWordRowJoined.Layout) (aP aM : ℕ) (m : Mem) :=
  HeapAt m aP (encL (W5bf.preListS S)) ∧ HeapAt m aM (encL (Gen.RowT.mgL S.R))

theorem prefixCtx_pt {TW body : LProg} {CW WB BB : ℕ} {O : List ℤ}
    (hTW : ∀ (W n : ℕ) (es : List WExp) (aE : ℕ),
      IsTwin TW 4 (fun xs m => xs = [(W : ℤ), (n : ℤ), (aE : ℤ),
            ((TwinLX.encLEs (es.map Refined.LX.LE.e)).length : ℤ)] ∧
          HeapAt m aE (TwinLX.encLEs (es.map Refined.LX.LE.e)) ∧ LetsOK es n ∧ 1 ≤ W)
        (fun _ _ => encGtL (wcirc W n (letsProg n es)))
        (fun _ => CW * (n + (TwinLX.encLEs (es.map Refined.LX.LE.e)).length + 1) * (W + 1) ^ 2)
        (fun _ => CW))
    (S : RecordWordRowJoined.Layout) (aP aM : ℕ) (hW : 1≤S.R.W)
    (child : ∀ aE, PT body (ctxEnv S aP aM aE)
        (fun m => tableQ S aP aM m ∧ HeapAt m aE (preCells S)) O WB BB) :
    PT (prefixCtx TW body) (e13 S aP aM) (tableQ S aP aM) O
      (preW S + 7*(preCells S).length + (4+circuitW S CW+WB)+10) (max (preB S) (max CW BB)) := by
  have hq : HMono (tableQ S aP aM) := hmono_and (hmono_heapAt _ _) (hmono_heapAt _ _)
  have hp := pt_call (L:=e13 S aP aM) (Q:=tableQ S aP aM)
    (W5bf.preLets_pt S aP aM) [av 7,av 8,av 9] rfl (by simp [Atom.WS,e13,W5bf.eC])
    (fun _ h=>⟨rfl,h⟩) (fun _ _=>rfl)
  have zp : argsLmax [av 7,av 8,av 9] = 0 := by decide
  rw [zp,Nat.max_zero] at hp
  have h := pt_mat hq hp (fun aE=>by
    let E := e13 S aP aM ++ copyLevels aE (preCells S)
    have hu : HMono (fun m=>tableQ S aP aM m ∧ HeapAt m aE (preCells S)) := hmono_and hq (hmono_heapAt _ _)
    have hw := pt_call (L:=E) (Q:=fun m=>tableQ S aP aM m ∧ HeapAt m aE (preCells S))
      (hTW S.R.W S.D.o S.D.es aE) [av 0,av 6,av 15,av 13] rfl (by simp [Atom.WS,E,e13,W5bf.eC,copyLevels])
      (fun _ hm=>⟨rfl,hm.2,W5bf.letsOK_D S,hW⟩) (fun _ _=>rfl)
    have zw : argsLmax [av 0,av 6,av 15,av 13] = 0 := by decide
    rw [zw,Nat.max_zero] at hw
    have c := pt_count hu hw (child aE)
    rw [show E.length=16 from rfl] at c
    exact c)
  rw [show (e13 S aP aM).length=13 from rfl] at h
  exact h

end LinearQuerySynthesis.RandomSubcubic.W5bgF
