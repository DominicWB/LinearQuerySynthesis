import LinearQuerySynthesis.Consistency.SubcubicWriter.W5au.TopKit

set_option autoImplicit false

/-!
# The reader block of a stage, free of plans (`SP`)

From the numbers of a plan (`Pm`: the stage's small fields and the shape column count) and the heap
words `T`, `N` (the terminal index and label pins) and the floor and phase tables, `SP` computes the
reader parameters (`Pm.D`, `Pm.wp`, `Pm.aw`, `Pm.Wd`, `Pm.wA`, `2^bB`; the bit sizes by the kit's
`size_twin`), resizes `T`, `N` to the index width (the kit's `resize_twin`) and calls a connector twin.
`S_pt`: its twin at one argument list, for any connector-like value `V`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace PlanTwin

namespace W5au

open IBC IBC.LP IBC.LP.TW5 IBC.LP.TW5.ZK IBC.LP.W5au SLC TwinRC

/-! ## The numbers -/

/-- The plan numbers the reader parameters depend on. -/
structure Pm where
  L : ℕ
  k : ℕ
  n : ℕ
  ea : ℕ
  ez : ℕ
  b : ℕ
  va : ℕ
  vz : ℕ
  Qs : ℕ
  bB : ℕ
  K₁ : ℕ
  K₂ : ℕ
  prec : ℕ

namespace Pm

variable (p : Pm)

def args : List ℤ :=
  [(p.L : ℤ), (p.k : ℤ), (p.n : ℤ), (p.ea : ℤ), (p.ez : ℤ), (p.b : ℤ), (p.va : ℤ), (p.vz : ℤ), (p.Qs : ℤ),
    (p.bB : ℤ), (p.K₁ : ℤ), (p.K₂ : ℤ), (p.prec : ℤ)]

def D : ℕ := (p.L + 1) * p.k
def e : ℕ := max p.ea (max p.ez p.b)
def m : ℕ := 17 * (2 * (p.n + p.e) + p.va + p.vz + 2)
def w : ℕ := p.m + p.L * (p.n + p.m + 2) + 3
def wp : ℕ := p.D.size + p.Qs + p.L.size + 2 * p.w + 8
def aw : ℕ := p.wp + p.bB + p.K₁ + p.K₂ + p.Qs + p.D.size + 1
def Wd : ℕ := (p.aw + 2) * 40 + 2
def wA : ℕ := 2 * p.w + (p.prec + 3) * (p.bB + 1) + 10
def X : ℕ := p.L + p.k + p.n + p.ea + p.ez + p.b + p.va + p.vz + p.Qs + p.bB + p.K₁ + p.K₂ + p.prec + 1
def Xmax : ℕ := 25000 * (p.X * p.X)

/-- The values of the first chain (levels `25 … 41`). -/
def vs1 : List ℕ :=
  [p.L + 1, p.D, p.b - p.ez, max p.ez p.b, max p.ez p.b - p.ea, p.e, p.n + p.e, 2 * (p.n + p.e),
    2 * (p.n + p.e) + p.va, 2 * (p.n + p.e) + p.va + p.vz, 2 * (p.n + p.e) + p.va + p.vz + 2, p.m,
    p.n + p.m, p.n + p.m + 2, p.L * (p.n + p.m + 2), p.m + p.L * (p.n + p.m + 2), p.w]

/-- The values of the second chain (levels `50 … 68`). -/
def vs2 : List ℕ :=
  [p.D.size + p.Qs, p.D.size + p.Qs + p.L.size, 2 * p.w, p.D.size + p.Qs + p.L.size + 2 * p.w, p.wp,
    p.wp + p.bB, p.wp + p.bB + p.K₁, p.wp + p.bB + p.K₁ + p.K₂, p.wp + p.bB + p.K₁ + p.K₂ + p.Qs,
    p.wp + p.bB + p.K₁ + p.K₂ + p.Qs + p.D.size, p.aw, p.aw + 2, (p.aw + 2) * 40, p.Wd, p.prec + 3,
    p.bB + 1, (p.prec + 3) * (p.bB + 1), 2 * p.w + (p.prec + 3) * (p.bB + 1), p.wA]

end Pm

/-- The first chain: `D`, `e`, `m`, `w`. -/
def chain1 : List (Op × Atom × Atom) :=
  [(.add, .var 0, .lit 1), (.mul, .var 25, .var 1), (.monus, .var 5, .var 4), (.add, .var 4, .var 27),
    (.monus, .var 28, .var 3), (.add, .var 3, .var 29), (.add, .var 2, .var 30), (.add, .var 31, .var 31),
    (.add, .var 32, .var 6), (.add, .var 33, .var 7), (.add, .var 34, .lit 2), (.mul, .var 35, .lit 17),
    (.add, .var 2, .var 36), (.add, .var 37, .lit 2), (.mul, .var 0, .var 38), (.add, .var 36, .var 39),
    (.add, .var 40, .lit 3)]

/-- The second chain: `w'`, `aw`, the index width, the phase width. -/
def chain2 : List (Op × Atom × Atom) :=
  [(.add, .var 45, .var 8), (.add, .var 50, .var 49), (.mul, .var 41, .lit 2), (.add, .var 51, .var 52),
    (.add, .var 53, .lit 8), (.add, .var 54, .var 9), (.add, .var 55, .var 10), (.add, .var 56, .var 11),
    (.add, .var 57, .var 8), (.add, .var 58, .var 45), (.add, .var 59, .lit 1), (.add, .var 60, .lit 2),
    (.mul, .var 61, .lit 40), (.add, .var 62, .lit 2), (.add, .var 12, .lit 3), (.add, .var 9, .lit 1),
    (.mul, .var 64, .var 65), (.add, .var 52, .var 66), (.add, .var 67, .lit 10)]

/-- **The reader block** (25 parameters: `Pm.args`, then `Q, base, z, o, q₁, q₂, aT, |T|, aN, |N|, aF,
aA`). -/
def SP (TS TR TC : LProg) : LProg :=
  bindsP chain1 (
  matP 42 (shiftP (TS.call 2 42 [.var 26, .var 26]) 42 1) (
  .hget (.var 44) (
  matP 46 (shiftP (TS.call 2 46 [.var 0, .var 0]) 46 1) (
  .hget (.var 48) (
  bindsP chain2 (
  matP 69 (shiftP (powP.call 1 69 [.var 9]) 69 1) (
  .bind .add (.var 71) (.var 9) (
  .hget (.var 72) (
  matP 74 (shiftP (TR.call 3 74 [.var 19, .var 20, .var 63]) 74 1) (
  matP 77 (shiftP (TR.call 3 77 [.var 21, .var 22, .var 63]) 77 1) (
  TC.call 19 80 [.var 26, .var 60, .var 13, .var 73, .var 10, .var 11, .var 14, .var 15, .var 16, .var 17,
    .var 18, .var 76, .var 63, .var 79, .var 63, .var 23, .var 54, .var 24, .var 68])))))))))))

/-! ## The inputs of a reader block -/

structure SIn where
  p : Pm
  Q : ℕ
  base : ℕ
  z : ℕ
  o : ℕ
  q₁ : ℕ
  q₂ : ℕ
  aT : ℕ
  aN : ℕ
  aF : ℕ
  aA : ℕ
  Tw : List ℕ
  Nw : List ℕ
  F : ℕ → List ℕ
  A : ℕ → List ℕ

namespace SIn

variable (s : SIn)

def args : List ℤ :=
  s.p.args ++ [(s.Q : ℤ), (s.base : ℤ), (s.z : ℤ), (s.o : ℤ), (s.q₁ : ℤ), (s.q₂ : ℤ), (s.aT : ℤ),
    (s.Tw.length : ℤ), (s.aN : ℤ), (s.Nw.length : ℤ), (s.aF : ℤ), (s.aA : ℤ)]

/-- The heap of a reader block. -/
def Mem0 (mm : Mem) : Prop :=
  HeapAt mm s.aT (encL s.Tw) ∧ HeapAt mm s.aN (encL s.Nw) ∧ TabHeap s.p.D s.F s.A s.aF s.p.wp s.aA s.p.wA mm

/-- The connector the block calls. -/
def conn : WiredChain.Circuit :=
  RecordTerminalPort.connector s.p.D s.p.aw s.Q (2 ^ s.p.bB) s.p.K₁ s.p.K₂ s.base s.z s.o s.q₁ s.q₂
    (WiredScreen.resize s.Tw s.p.Wd) (WiredScreen.resize s.Nw s.p.Wd) s.F s.A

end SIn

/-! ## Connector-like rows -/

/-- The kit's `size_twin`. -/
def RowSize : Prop := ∃ (T : LProg) (c : ℕ), ∀ (x m : ℕ), x < 2 ^ m →
    IsTwin T 2 (fun xs _ => xs = [(x : ℤ), (m : ℤ)]) (fun _ _ => [(x.size : ℤ)])
      (fun _ => c * (m + 1)) (fun _ => c)

/-- The kit's `resize_twin`. -/
def RowResize : Prop := ∃ (T : LProg) (c : ℕ), ∀ (ws : List ℕ) (V a : ℕ),
    IsTwin T 3 (fun xs m => xs = [(a : ℤ), (ws.length : ℤ), (V : ℤ)] ∧ HeapAt m a (encL ws))
      (fun _ _ => encL (WiredScreen.resize ws V)) (fun _ => c * (V + 1)) (fun _ => c)

/-- A connector-like row. -/
def RowConn (V : WiredChain.Circuit → List ℤ) : Prop :=
  ∃ (T : LProg) (c j : ℕ), ∀ (d a Q B K₁ K₂ base z o q₁ q₂ aT aN aF wF aA wA : ℕ)
    (Tw Nw : List ℕ) (F A : ℕ → List ℕ), K₂ ≤ RecordTerminalPayload.width a →
    IsTwin T 19 (fun xs m => xs = connArgs d a Q B K₁ K₂ base z o q₁ q₂ aT Tw.length aN Nw.length aF wF aA wA ∧
        HeapAt m aT (encL Tw) ∧ HeapAt m aN (encL Nw) ∧ TabHeap d F A aF wF aA wA m)
      (fun _ _ => V (RecordTerminalPort.connector d a Q B K₁ K₂ base z o q₁ q₂ Tw Nw F A))
      (fun _ => connWork d a K₁ K₂ c j) (fun _ => (base + Q + B + connWork d a K₁ K₂ c j).size + c)

end W5au

end PlanTwin

end RandomSubcubic

end LinearQuerySynthesis
