import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib
import LinearQuerySynthesis.Consistency.SubcubicWriter.W5q.AngGen

set_option autoImplicit false

/-!
The bits below `W` of the half-angle root numerators `rootRe b K`, `rootIm b K`, computed
bit-serially: every number of the chain is held as a list of `L = b + 4` bits (least significant
first) on the heap, so every value the program binds is a bit, a counter or an address.

* `tabP` (6 parameters `a s v0 v1 e len`): pushes `len` cells, cell `j` is
  `((j < s ? (j = 0 ? v0: v1): heap[a + j - s]) + [j = e]) % 2` (shift in, copy, set one bit).
* `borP` (`aT aD L`): the borrow chain `β₀ = 0`, `β_{j+1} = [T_j < D_j + β_j]` (`L + 1` cells).
* `selP` (`aT aD aB q L`): the cells `(T_j + q (D_j + β_j)) % 2` (`T - q D` when `q` is the no-borrow bit).
* `iterB` (`L s aSrc M f aDv i`): one restoring step on the state `R ++ Y` at the top of the heap:
  `T = R 2^s + low`, `D = 4 Y + 1` (`f = 1`) or the divisor at `aDv` (`f = 0`), `q = [D ≤ T]`,
  then `R' = T - q D`, `Y' = 2 Y + q` at the top.
* `restoreP` (`L s aSrc M f aDv`): zero state, `M` restoring steps (`s = 2`: square root of the bits at
  `aSrc`; `s = 1`: division by the divisor at `aDv`).
* `hstepP` (`b L`): one half-angle step on the state `C ++ S` at the top of the heap
  (`C' = Nat.sqrt ((2^b + C) 2^b / 2)`, `S' = S 2^b / (2 C')`, and `S' = 0` at `b = 0`).
* `outbP` (`a L W`): writes `W` bits of the list at `a` (zero past `L`).
* `rootP` (`b K W`): the twin.
-/

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace W5aa

open Exec Gen

/-! ### The table program -/

/-- At depth `d`: push `(v + [j = e]) % 2` (`j` at level `6`, `e` at level `4`). -/
def tabTail (d : ℕ) (v : Atom) : LProg :=
  .bind .eq (.var 6) (.var 4) <| .bind .add v (.var d) <| .bind .mod (.var (d + 1)) (.lit 2) <|
    .push (.var (d + 2))

/-- The body of the table loop (counter `j` at level `6`). -/
def tabBody : LProg :=
  .bind .lt (.var 6) (.var 1) <|
    .ite (.var 7)
      (.bind .eq (.var 6) (.lit 0) <| .ite (.var 8) (tabTail 9 (.var 2)) (tabTail 9 (.var 3)))
      (.bind .sub (.var 6) (.var 1) <| .bind .add (.var 0) (.var 8) <| .hget (.var 9) <|
        tabTail 11 (.var 10))

/-- **The table program** (parameters `a s v0 v1 e len`). -/
def tabP : LProg := .loop (.var 5) tabBody

/-- The cell `j` of a table. -/
def tabV (l : List ℤ) (s : ℕ) (v0 v1 e : ℤ) (j : ℕ) : ℤ :=
  ((if j < s then (if j = 0 then v0 else v1) else l.getD (j - s) 0) + (if (j : ℤ) = e then 1 else 0)) % 2

/-- The cells of a table. -/
def tabL (l : List ℤ) (s : ℕ) (v0 v1 e : ℤ) (len : ℕ) : List ℤ := (List.range len).map (tabV l s v0 v1 e)

/-! ### The borrow chain -/

/--  The body of the borrow chain (`iterP` at depth `3`: counter `3`, state `6`). -/
def borBody : LProg :=
  .bind .add (.var 0) (.var 3) <| .hget (.var 7) <| .bind .add (.var 1) (.var 3) <| .hget (.var 9) <|
    .bind .add (.var 10) (.var 6) <| .bind .lt (.var 8) (.var 11) <| .push (.var 12)

/-- **The borrow chain** (parameters `aT aD L`). -/
def borP : LProg := .seq (.push (.lit 0)) (W5q.iterP 3 (.var 2) borBody)

/-- The borrow into position `j`. -/
def borV (T D : List ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => if T.getD j 0 < D.getD j 0 + borV T D j then 1 else 0

/-- The cells of the borrow chain. -/
def borL (T D : List ℤ) (L : ℕ) : List ℤ := (List.range (L + 1)).map (borV T D)

/-! ### The selection -/

/-- The body of the selection (counter `j` at level `5`). -/
def selBody : LProg :=
  .bind .add (.var 0) (.var 5) <| .hget (.var 6) <| .bind .add (.var 1) (.var 5) <| .hget (.var 8) <|
    .bind .add (.var 2) (.var 5) <| .hget (.var 10) <| .bind .add (.var 9) (.var 11) <|
    .bind .mul (.var 3) (.var 12) <| .bind .add (.var 7) (.var 13) <| .bind .mod (.var 14) (.lit 2) <|
    .push (.var 15)

/-- **The selection** (parameters `aT aD aB q L`). -/
def selP : LProg := .loop (.var 4) selBody

/-- The cells of the selection. -/
def selL (T D B : List ℤ) (q : ℤ) (L : ℕ) : List ℤ :=
  (List.range L).map fun j => (T.getD j 0 + q * (D.getD j 0 + B.getD j 0)) % 2

/-! ### One restoring step -/

/-- **One restoring step** (parameters `L s aSrc M f aDv i`). -/
def iterB : LProg :=
  .hlen <| .bind .sub (.var 3) (.var 6) <| .bind .sub (.var 8) (.lit 1) <| .bind .mul (.var 1) (.var 9) <|
  .bind .add (.var 2) (.var 10) <| .hget (.var 11) <| .bind .add (.var 11) (.var 1) <|
  .bind .sub (.var 13) (.lit 1) <| .hget (.var 14) <| .bind .add (.var 0) (.var 0) <|
  .bind .sub (.var 7) (.var 16) <| .bind .sub (.var 7) (.var 0) <|
  .seq (tabP.call 6 19 [.var 17, .var 1, .var 12, .var 15, .lit (-1), .var 0]) <|
  .bind .mul (.var 4) (.var 18) <| .bind .sub (.lit 1) (.var 4) <| .bind .mul (.var 20) (.var 5) <|
  .bind .add (.var 19) (.var 21) <| .bind .add (.var 4) (.var 4) <|
  .seq (tabP.call 6 24 [.var 22, .var 23, .lit 1, .lit 0, .lit (-1), .var 0]) <|
  .bind .add (.var 7) (.var 0) <|
  .seq (borP.call 3 25 [.var 7, .var 24, .var 0]) <|
  .bind .add (.var 24) (.var 0) <| .bind .add (.var 25) (.var 0) <| .hget (.var 26) <|
  .bind .sub (.lit 1) (.var 27) <|
  .seq (selP.call 5 29 [.var 7, .var 24, .var 25, .var 28, .var 0]) <|
  tabP.call 6 29 [.var 18, .lit 1, .var 28, .lit 0, .lit (-1), .var 0]

/-- **Restoring iteration** (parameters `L s aSrc M f aDv`): zero state, then `M` steps. -/
def restoreP : LProg :=
  .seq (tabP.call 6 6 [.lit 0, .var 0, .lit 0, .lit 0, .lit (-1), .var 0]) <|
  .seq (tabP.call 6 6 [.lit 0, .var 0, .lit 0, .lit 0, .lit (-1), .var 0]) <|
  .loop (.var 3) iterB

/-! ### One half-angle step -/

/-- **One half-angle step** (parameters `b L`) on the state `C ++ S` at the top of the heap. -/
def hstepP : LProg :=
  .hlen <| .bind .add (.var 1) (.var 1) <| .bind .sub (.var 2) (.var 3) <| .bind .sub (.var 2) (.var 1) <|
  .seq (tabP.call 6 6 [.var 4, .lit 0, .lit 0, .lit 0, .var 0, .var 1]) <|
  .bind .add (.var 0) (.var 1) <|
  .seq (tabP.call 6 7 [.var 2, .var 0, .lit 0, .lit 0, .lit (-1), .var 6]) <|
  .bind .add (.var 2) (.var 1) <| .bind .add (.var 7) (.lit 1) <| .bind .add (.var 0) (.lit 1) <|
  .seq (restoreP.call 6 10 [.var 1, .lit 2, .var 8, .var 9, .lit 1, .lit 0]) <|
  .hlen <| .bind .sub (.var 10) (.var 1) <|
  .seq (tabP.call 6 12 [.var 11, .lit 1, .lit 0, .lit 0, .lit (-1), .var 1]) <|
  .seq (tabP.call 6 12 [.var 5, .var 0, .lit 0, .lit 0, .lit (-1), .var 6]) <|
  .bind .add (.var 10) (.var 1) <|
  .seq (restoreP.call 6 13 [.var 1, .lit 1, .var 12, .var 6, .lit 0, .var 10]) <|
  .hlen <| .bind .sub (.var 13) (.var 1) <| .bind .eq (.var 0) (.lit 0) <| .bind .mul (.var 15) (.var 1) <|
  .seq (tabP.call 6 17 [.var 11, .lit 0, .lit 0, .lit 0, .lit (-1), .var 1]) <|
  tabP.call 6 17 [.var 14, .var 16, .lit 0, .lit 0, .lit (-1), .var 1]

/-! ### Output and the twin -/

/-- **`W` bits of the list at `a`**, zero past `L` (parameters `a L W`). -/
def outbP : LProg :=
  .loop (.var 2) <| .bind .lt (.var 3) (.var 1) <|
    .ite (.var 4) (.bind .add (.var 0) (.var 3) <| .hget (.var 5) <| .out (.var 6)) (.out (.lit 0))

/-- The bits of `±2^b` (`K = 0, 1`) and of `0`. -/
def lowP : LProg :=
  .seq (.loop (.var 2) <| .bind .eq (.var 1) (.lit 0) <|
      .ite (.var 6) (.bind .eq (.var 5) (.var 0) (.out (.var 7))) (.bind .le (.var 0) (.var 5) (.out (.var 7))))
    (.loop (.var 2) (.out (.lit 0)))

/-- The half-angle chain and its bits (`K ≥ 2`). -/
def chainP : LProg :=
  .seq (tabP.call 6 5 [.lit 0, .var 3, .lit 0, .lit 0, .lit (-1), .var 3]) <|
  .seq (tabP.call 6 5 [.lit 0, .var 3, .lit 0, .lit 0, .var 0, .var 3]) <|
  .bind .sub (.var 1) (.lit 2) <|
  .seq (.loop (.var 5) (hstepP.call 2 7 [.var 0, .var 3])) <|
  .hlen <| .bind .add (.var 3) (.var 3) <| .bind .sub (.var 6) (.var 7) <| .bind .sub (.var 6) (.var 3) <|
  .seq (outbP.call 3 10 [.var 8, .var 3, .var 2]) (outbP.call 3 10 [.var 9, .var 3, .var 2])

/-- **The root bits twin** (parameters `b K W`). -/
def rootP : LProg :=
  .bind .add (.var 0) (.lit 4) <| .bind .lt (.var 1) (.lit 2) <| .ite (.var 4) lowP chainP

end W5aa

end LP

end IBC

end LinearQuerySynthesis
