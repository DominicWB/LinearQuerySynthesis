import LinearQuerySynthesis.Consistency.SubcubicWriter.W5aw.HSplit

set_option autoImplicit false

/-!
The five ports of the feedback plan `portsEnc H b grid` (`A, B, C, D` gathered from the selected
array's realification port, `Z` the phase array's realification port), over the 30 parameters
`hgArgs` (levels `0`–`29`). Levels:
* `30` `aP + 1`, `31` `aP + 1 + K` (the address of the selector's slices, `slices_heapAt`);
* `32`–`34`: the aligned selected array `aPins` (`aligned_twin_concrete`) copied to the heap;
* `35`–`37`: its realification port `aPort` (`gport_twin` at `base`) copied to the heap;
* `38`–`40`: the phase refs (`phaseRefs_twin_stmt`) copied to the heap;
* `41`–`43`: the aligned phase array `zPins` (`aligned_twin_concrete`) copied to the heap;
* `44`–`46`: the table `0, 1, …, D - 1` copied to the heap;
* `47` `aT + s`, `48` `aT + dim i` (the four row and column tables are sub-lists of that table,
  `tables`, `heapAt_sub`);
* then four `gather_twin_concrete` calls (`A, B, C, D`) and `gport_twin` at `offA` on `zPins` (`Z`).
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace HorG

open IBC IBC.LP SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open IBC.LP.HorE Exec Gen ComplexWireChain ComplexFeedback ComplexFeedbackRoute ComplexFeedbackInput
open ComplexFeedbackFull HorW

/-! ## The program -/

/-- The four gathers and the phase port (level `49`). -/
def portsG (TQ TG : LProg) : LProg :=
  .seq (TQ.call 7 49 [.var 0, .var 2, .var 2, .var 8, .var 37, .var 47, .var 46])
    (.seq (TQ.call 7 49 [.var 0, .var 2, .var 1, .var 8, .var 37, .var 47, .var 48])
      (.seq (TQ.call 7 49 [.var 0, .var 1, .var 2, .var 8, .var 37, .var 46, .var 46])
        (.seq (TQ.call 7 49 [.var 0, .var 1, .var 1, .var 8, .var 37, .var 46, .var 48])
          (TG.call 7 49 [.var 1, .var 8, .var 8, .var 15, .lit 0, .lit 1, .var 43]))))

/-- The table `0, …, D - 1` (level `44`). -/
def tabP : LProg := .loop (.var 0) (outsP [.var 44])

/-- Levels `44`–`48`. -/
def portsT (TQ TG : LProg) : LProg :=
  matP 44 (shiftP tabP 44 1) (.bind .add (.var 46) (.var 1) (.bind .add (.var 46) (.var 2) (portsG TQ TG)))

/-- Levels `41`–`43`: the aligned phase array. -/
def portsZ (TA TQ TG : LProg) : LProg :=
  matP 41 (shiftP (TA.call 7 41 [.var 6, .var 7, .var 8, .lit 0, .var 1, .var 29, .var 40]) 41 1)
    (portsT TQ TG)

/-- Levels `38`–`40`: the phase refs. -/
def portsR (TA TR TQ TG : LProg) : LProg :=
  matP 38 (shiftP (TR.call 9 38 [.var 20, .var 21, .var 22, .var 23, .var 24, .var 25, .var 26, .var 27,
    .var 28]) 38 1) (portsZ TA TQ TG)

/-- Levels `35`–`37`: the realification port of the selected array. -/
def portsQ (TA TR TQ TG : LProg) : LProg :=
  matP 35 (shiftP (TG.call 7 35 [.var 0, .var 8, .var 8, .var 14, .lit 0, .lit 1, .var 34]) 35 1)
    (portsR TA TR TQ TG)

/-- Levels `32`–`34`: the aligned selected array. -/
def portsA (TA TR TQ TG : LProg) : LProg :=
  matP 32 (shiftP (TA.call 7 32 [.var 5, .var 7, .var 8, .lit 0, .var 0, .var 4, .var 31]) 32 1)
    (portsQ TA TR TQ TG)

/-- **The program of P3.** -/
def portsP (TA TR TQ TG : LProg) : LProg :=
  .bind .add (.var 19) (.lit 1) (.bind .add (.var 30) (.var 3) (portsA TA TR TQ TG))

/-! ## The values copied to the heap and the environments -/

section Envs

variable {C₀ n p i : ℕ} (H : ChildFrame C₀ n p i (final C₀ n p)) (b aK aP aG : ℕ) (grid : List ℕ)

/-- The aligned selected array. -/
noncomputable def oA : List ℤ := encAP (hlay H b grid).aPins
/-- Its realification port. -/
noncomputable def oQ : List ℤ := encPort H.F.K.W (hlay H b grid).aPort
/-- The phase refs. -/
noncomputable def oR : List ℤ := encAP (hlay H b grid).zp
/-- The aligned phase array. -/
noncomputable def oZ : List ℤ := encAP (hlay H b grid).zPins
/-- The table `0, …, D - 1`. -/
def oT : List ℤ := encL (List.range' 0 H.d)

/-- The three numbers `matP` binds. -/
def mt (o : List ℤ) (a : ℕ) : List ℤ := [(o.length : ℤ), ((a + o.length : ℕ) : ℤ), (a : ℤ)]

noncomputable def e32 : List ℤ :=
  hgArgs H b aK aP aG grid ++ [((aP + 1 : ℕ) : ℤ)] ++ [((aP + 1 + (H.C.K₁ + H.C.K₂) : ℕ) : ℤ)]

noncomputable def e35 (aA : ℕ) : List ℤ := e32 H b aK aP aG grid ++ mt (oA H b grid) aA
noncomputable def e38 (aA aQ : ℕ) : List ℤ := e35 H b aK aP aG grid aA ++ mt (oQ H b grid) aQ
noncomputable def e41 (aA aQ aR : ℕ) : List ℤ := e38 H b aK aP aG grid aA aQ ++ mt (oR H b grid) aR
noncomputable def e44 (aA aQ aR aZ : ℕ) : List ℤ := e41 H b aK aP aG grid aA aQ aR ++ mt (oZ H b grid) aZ
noncomputable def e47 (aA aQ aR aZ aT : ℕ) : List ℤ :=
  e44 H b aK aP aG grid aA aQ aR aZ ++ mt (oT H) aT
noncomputable def e49 (aA aQ aR aZ aT : ℕ) : List ℤ :=
  e47 H b aK aP aG grid aA aQ aR aZ aT ++ [((aT + H.C.drop (i + 1) : ℕ) : ℤ)] ++ [((aT + dim H.C i : ℕ) : ℤ)]

/-- The heap after the five copies. -/
def Q47 (aA aQ aR aZ aT : ℕ) (m : Mem) : Prop :=
  ((((HgHeap H b aK aP aG grid m ∧ HeapAt m aA (oA H b grid)) ∧ HeapAt m aQ (oQ H b grid)) ∧
    HeapAt m aR (oR H b grid)) ∧ HeapAt m aZ (oZ H b grid)) ∧ HeapAt m aT (oT H)

end Envs

end HorG

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
