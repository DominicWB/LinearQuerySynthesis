import LinearQuerySynthesis.Consistency.SubcubicWriter.W5ac.BPure

set_option autoImplicit false

/-!
The candidate builder runs at the parameters `xs = frontArgs H aK aU ++ [aS, b, j]` (41 numbers,
`BuildQ` of `G1dSub`). Levels `0 … 35` are the public numbers `frontPub H`, `36 aK`, `37 aU`, `38 aS`,
`39 b`, `40 j`. The common prefix `preP`:

| levels | value |
| --- | --- |
| 41 42 43 | the row table `0, …, s - 1` copied to the heap (length, end, address `aR`) |
| 44 45 46 | `j (K₁ + K₂)`, the address `aU + j (K₁ + K₂)` of the code word, the source width `w + 2` |
| 47 | `3 * decode.length` (counted output of `decode_twin`) |
| 48 … 52 | `rs.length`, `2 * rs.length`, `w + b`, `w + b + 2 * rs.length`, the working width `v = work u` |
| 53 | `3 * front.length` (counted output of `front_twin`) |
| 54 55 56 | the coarse port `L.P` copied to the heap (`port_twin`; address `aA`) |
| 57 … 60 | `front.length`, the screen base `b + front.length`, `3 * K.gs.length`, the kernel output table `aT` |

`makeP` then writes the front and the complete screen; `laneP` writes the flag, the code word and
the full words resized to `outW`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace FrontTwin

namespace BuildB

open IBC IBC.LP IBC.LP.BuildB SLC TwinRC HornerTwin OracleRecords RecursiveSchedule RecordRoot
open ComplexFeedbackInput ComplexWireChain

/-! ## Programs -/

/-- The row table `0, …, s - 1` (`s` at level 3). -/
def rowT : LProg := .loop (.var 3) (.out (.var 41))

/--  The arguments of the candidate twins (`candArgs`). -/
def candA : List Atom :=
  [.var 1, .var 24, .var 23, .var 25, .var 3, .var 2, .var 16, .var 17, .var 6, .var 19, .var 28, .var 39,
    .lit 0, .lit 1, .var 46, .var 45, .var 38, .var 43]

/--  The arguments of the complete screen. -/
def compA : List Atom :=
  [.var 58, .lit 0, .lit 1, .var 18, .var 17, .var 52, .var 21, .var 3, .var 28, .var 27, .var 30, .var 56,
    .var 36, .var 60]

/-- **The common prefix** (table above), then `tail` at depth 61. -/
def preP (Tdec Tfront Tport tail : LProg) : LProg :=
  matP 41 (shiftP rowT 41 1) <|
  .bind .mul (.var 40) (.var 25) <|
  .bind .add (.var 37) (.var 44) <|
  .bind .add (.var 19) (.lit 2) <|
  .count (Tdec.call 4 48 [.var 24, .var 23, .var 25, .var 45]) <|
  .bind .div (.var 47) (.lit 3) <|
  .bind .add (.var 48) (.var 48) <|
  .bind .add (.var 19) (.var 16) <|
  .bind .add (.var 50) (.var 49) <|
  .bind .add (.var 51) (.lit 4) <|
  .count (Tfront.call 18 54 candA) <|
  matP 54 (shiftP (Tport.call 18 54 candA) 54 1) <|
  .bind .div (.var 53) (.lit 3) <|
  .bind .add (.var 39) (.var 57) <|
  .bind .mul (.var 30) (.lit 3) <|
  .bind .add (.var 36) (.var 59) tail

/--  **The gates of one candidate**: the front, then the complete screen. -/
def makeP (Tdec Tfront Tport Tcomp : LProg) : LProg :=
  preP Tdec Tfront Tport (.seq (Tfront.call 18 61 candA) (Tcomp.call 14 61 compA))

/--  **The lane of one candidate**: the flag, the code word, the full words at width `outW`. -/
def laneP (Tdec Tfront Tport Tflag Tfull : LProg) : LProg :=
  preP Tdec Tfront Tport
    (.seq (Tflag.call 14 61 compA) (.seq (outHP.call 2 61 [.var 45, .var 25]) (Tfull.call 19 61 (candA ++ [.var 20]))))

/-! ## The states of one candidate -/

noncomputable section

variable {C₀ n p i : ℕ}

/-- The code word of index `j`. -/
abbrev cu (H : ChildFrame C₀ n p i (final C₀ n p)) (j : ℕ) : Code (final C₀ n p) := H.ds.getD j 0

/-- The candidate's row layout. -/
abbrev LL (H : ChildFrame C₀ n p i (final C₀ n p)) (b j : ℕ) : WiredRowsCandidate.Layout (final C₀ n p) :=
  H.F.layout.layout b (cu H j)

/-- The code width. -/
abbrev KK (H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ := H.C.K₁ + H.C.K₂

/-- The walk length of level `i`. -/
abbrev stp (_H : ChildFrame C₀ n p i (final C₀ n p)) : ℕ := ScheduledBank.steps (scheduled C₀ n p) C₀ i

/-- The number of row layers of candidate `j`. -/
abbrev nr (H : ChildFrame C₀ n p i (final C₀ n p)) (b j : ℕ) : ℕ := (LL H b j).rs.length

/-- The length of the front of candidate `j`. -/
abbrev fr (H : ChildFrame C₀ n p i (final C₀ n p)) (b j : ℕ) : ℕ := (LL H b j).front.length

/-- The parameters of the builder. -/
def X0 (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j : ℕ) : List ℤ :=
  frontArgs H aK aU ++ [(aS : ℤ), (b : ℤ), (j : ℤ)]

/-- The heap of the builder (`BuildQ`). -/
def Q0 (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS : ℕ) (m : Mem) : Prop :=
  FrontHeap H aK aU m ∧ HeapAt m aS (RowsTwin.encWords (WiredRows.cells H.d H.d) H.F.layout.source)

/-- The row table. -/
def rowV (H : ChildFrame C₀ n p i (final C₀ n p)) : List ℤ := encL (List.range (H.C.drop (i + 1)))

def Q1 (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS aR : ℕ) (m : Mem) : Prop :=
  Q0 H aK aU aS m ∧ HeapAt m aR (rowV H)

/-- The coarse port of candidate `j`. -/
def portV (H : ChildFrame C₀ n p i (final C₀ n p)) (b j : ℕ) : List ℤ := encPort H.F.K.W (LL H b j).P

def Q2 (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j aR aA : ℕ) (m : Mem) : Prop :=
  Q1 H aK aU aS aR m ∧ HeapAt m aA (portV H b j)

/-- The decoded gate word of candidate `j`. -/
def decV (H : ChildFrame C₀ n p i (final C₀ n p)) (j : ℕ) : List ℤ :=
  RowsTwin.encGs (GateFields.decode (GateBank.wires H.C i) (stp H) (cu H j))

/-- The front of candidate `j`. -/
def frV (H : ChildFrame C₀ n p i (final C₀ n p)) (b j : ℕ) : List ℤ := encGtL (LL H b j).front

/-- **The fit width** of the builder at constant `K₀`. -/
def Btot (H : ChildFrame C₀ n p i (final C₀ n p)) (b K₀ : ℕ) : ℕ :=
  (frontNum H + b + K₀ * candW H).size + frontLit H + K₀

section Lists

variable (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j : ℕ)

def L1 (aR : ℕ) : List ℤ :=
  X0 H aK aU aS b j ++ [((rowV H).length : ℤ), ((aR + (rowV H).length : ℕ) : ℤ), (aR : ℤ)]

def L2 (aR : ℕ) : List ℤ :=
  L1 H aK aU aS b j aR ++ [((j * KK H : ℕ) : ℤ)] ++ [((aU + j * KK H : ℕ) : ℤ)] ++
    [((H.F.layout.w + 2 : ℕ) : ℤ)]

def L3 (aR : ℕ) : List ℤ := L2 H aK aU aS b j aR ++ [((decV H j).length : ℤ)]

def L4 (aR : ℕ) : List ℤ :=
  L3 H aK aU aS b j aR ++ [((nr H b j : ℕ) : ℤ)] ++ [((nr H b j + nr H b j : ℕ) : ℤ)] ++
    [((H.F.layout.w + H.C.mixBits i : ℕ) : ℤ)] ++
    [((H.F.layout.w + H.C.mixBits i + (nr H b j + nr H b j) : ℕ) : ℤ)] ++
    [((H.F.layout.work (cu H j) : ℕ) : ℤ)]

def L5 (aR : ℕ) : List ℤ := L4 H aK aU aS b j aR ++ [((frV H b j).length : ℤ)]

def L6 (aR aA : ℕ) : List ℤ :=
  L5 H aK aU aS b j aR ++ [((portV H b j).length : ℤ), ((aA + (portV H b j).length : ℕ) : ℤ), (aA : ℤ)] ++
    [((fr H b j : ℕ) : ℤ)] ++ [((b + fr H b j : ℕ) : ℤ)] ++ [((H.F.K.gs.length * 3 : ℕ) : ℤ)] ++
    [((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)]

end Lists

/-! ## Known values (tests of the parameter layout) -/

section Test

variable (H : ChildFrame C₀ n p i (final C₀ n p)) (aK aU aS b j aR aA : ℕ)

example : (X0 H aK aU aS b j).length = 41 := by simp [X0, frontArgs_length]

example : ((LL H b j).z₀ : ℤ) = 0 := rfl
example : ((LL H b j).z₁ : ℤ) = 1 := rfl
example : (LL H b j).z₀ = 0 := rfl

example : argVals (L6 H aK aU aS b j aR aA) compA =
    [((b + fr H b j : ℕ) : ℤ), 0, 1, ((H.F.layout.U : ℕ) : ℤ),
      ((H.F.layout.e : ℕ) : ℤ), ((H.F.layout.work (cu H j) : ℕ) : ℤ), ((H.F.layout.c : ℕ) : ℤ),
      ((H.F.layout.s : ℕ) : ℤ), ((H.F.layout.K.W : ℕ) : ℤ), ((H.F.layout.K.k ^ H.F.layout.K.h : ℕ) : ℤ),
      ((H.F.layout.K.gs.length : ℕ) : ℤ), (aA : ℤ), (aK : ℤ), ((aK + H.F.K.gs.length * 3 : ℕ) : ℤ)] := by
  simp only [argVals, compA, List.map_cons, List.map_nil, Atom.ev, L6, L5, L4, L3, L2, L1, X0, frontArgs,
    frontPub, encL, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero]
  rfl

example (t : ℕ) : argVals (L4 H aK aU aS b j aR ++ [(t : ℤ)]) candA =
    RowsTwin.candArgs (LL H b j) (GateBank.wires H.C i) (stp H) (H.F.layout.w + 2) (aU + j * KK H) aS aR := by
  simp only [argVals, candA, List.map_cons, List.map_nil, Atom.ev, L4, L3, L2, L1, X0, frontArgs,
    frontPub, encL, List.cons_append, List.nil_append, List.getD_cons_succ, List.getD_cons_zero,
    RowsTwin.candArgs]
  rfl

end Test

end

end BuildB

end FrontTwin

end RandomSubcubic

end LinearQuerySynthesis
