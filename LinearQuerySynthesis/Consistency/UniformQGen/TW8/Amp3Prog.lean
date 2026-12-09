import LinearQuerySynthesis.Consistency.UniformQGen.TW8.Amp3Val
import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinIface

/-!
`amp3P Tn` (four parameters `n, p, a, len`) writes the three-call circuit of `amp3OpsP` from the
numbers `Tn` writes (the `numsE` list of row T-nums, called on `n, p`) and the numbered calls at heap
address `a` (`len` entries of width 4):

1. `matP 4`: run `Tn`, copy its output to the heap; read the width `W` and the data `D`.
2. `matP 12`: write `qL W D` (a loop over `k < W` with a membership count over `D`), copy it to the
   heap at `Qa`.
3. Bind `W + 2`, `2 |Q|`, `W + 2 + 2|Q|`, `W + 3 + 2|Q|`, the target `W + 4 + 2|Q|`, `W + 1`.
4. Write the call, the first phase oracle, the adjoint call, the second phase oracle, the call.

Gate templates are lists of `EG ℕ` on binding levels, written four numbers per gate (`gA`).

Levels at the main body (depth 21): `0 n, 1 p, 2 a, 3 len, 4 |nums|, 5, 6 N0, 7, 8 W, 9, 10 |D|,
11 D0, 12 |Q|, 13, 14 Qa, 15 W+2, 16 2|Q|, 17 W+2+2|Q|, 18 W+3+2|Q|, 19 tgt, 20 W+1`.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace Refined

namespace RS

namespace GenA2

namespace Amp3T

open SLC Elem Elem.GenQ NumL IBC IBC.LP

/-- **A gate template** on binding levels, written as four atoms (`encN (fun _ => 0) 1` of the gate
on the values of the levels). -/
def gA : EG ℕ → List Atom
  | .H i => [.lit 0, .var i, .lit 0, .lit 0]
  | .T i => [.lit 1, .var i, .lit 0, .lit 0]
  | .Tdg i => [.lit 2, .var i, .lit 0, .lit 0]
  | .CNOT c t => [.lit 3, .var c, .var t, .lit 0]

/-- The template of a list of gates. -/
def gsA (gs : List (EG ℕ)) : List Atom := gs.flatMap gA

/-- Write a list of gate templates. -/
def gP (gs : List (EG ℕ)) : LProg := outsP (gsA gs)

/-- The variable atom of a level. -/
abbrev v (i : ℕ) : Atom := .var i

/-! ### Step 2: the clean-test wires -/

/-- Membership step (depth 15, level 14 = `j`): writes one cell when `D[j] = k` (level 12). -/
def memB : LProg :=
  .bind .add (v 11) (v 14) (.hget (v 15) (.bind .eq (v 16) (v 12) (.ite (v 17) (.out (.lit 0)) .skip)))

/-- One candidate `k` (depth 13, level 12): written when no data cell equals it. -/
def candB : LProg := .count (.loop (v 10) memB) (.ite (v 13) .skip (.out (v 12)))

/-- `qL W D` (depth 12). -/
def qP : LProg := .seq (.loop (v 8) candB) (.bind .add (v 8) (.lit 1) (outsP [v 8, v 12]))

/-! ### Step 4: the circuit (depth 21) -/

/-- The calls: the heap slice `a, …, a + 4 len - 1`, then `H W`, `H (W + 1)`. -/
def callP : LProg :=
  .seq (.bind .mul (v 3) (.lit 4) (outHP.call 2 22 [v 2, v 21])) (gP [.H 8, .H 20])

/-- The adjoint: `H (W + 1)`, `H W`, then the calls backwards with `T ↔ T†` (`adjNLP`, `K = 1`). -/
def adjP : LProg := .seq (gP [.H 20, .H 8]) (adjNLP.call 3 21 [v 2, v 3, .lit 1])

/-- A triple of input `j` (depth 22, level 21 = `j`): binds `Q[j]` (23), `W + 2 + 2j` (25), `W + 3 + 2j`
(26), `W + 4 + 2j` (27), then writes the template. -/
def triB (tm : List (EG ℕ)) : LProg :=
  .bind .add (v 14) (v 21) <| .hget (v 22) <| .bind .mul (v 21) (.lit 2) <| .bind .add (v 15) (v 24) <|
  .bind .add (v 25) (.lit 1) <| .bind .add (v 25) (.lit 2) <| gP tm

/-- The lowered forward triple, and the lowered reversed triple. -/
def fwdT : List (EG ℕ) := [.CNOT 23 26] ++ xW 26 ++ ccxW 25 26 27

def revT : List (EG ℕ) := ccxW 25 26 27 ++ xW 26 ++ [.CNOT 23 26]

/-- The copy gates of the two phase oracles. -/
def copy0 : List (EG ℕ) := [.CNOT 17 19]

def copy1 : List (EG ℕ) := [.CNOT 17 18] ++ xW 18 ++ [.CNOT 18 19] ++ xW 18 ++ [.CNOT 17 18]

/-- Bennett's construction of a phase oracle, lowered. -/
def benP (cp : List (EG ℕ)) : LProg :=
  .seq (gP (xW 15)) (.seq (.loop (v 12) (triB fwdT))
    (.seq (gP cp) (.seq (revLoopP (v 12) 21 (triB revT)) (gP (xW 15)))))

/-- A phase oracle. -/
def phP (cp : List (EG ℕ)) : LProg := .seq (benP cp) (.seq (gP (zW 19)) (benP cp))

/-- The circuit (depth 21). -/
def mainP : LProg := .seq callP (.seq (phP copy0) (.seq adjP (.seq (phP copy1) callP)))

/-- The constants of step 3 (depth 15). -/
def body2 : LProg :=
  .bind .add (v 8) (.lit 2) <| .bind .mul (v 12) (.lit 2) <| .bind .add (v 15) (v 16) <|
  .bind .add (v 17) (.lit 1) <| .bind .add (v 17) (.lit 2) <| .bind .add (v 8) (.lit 1) mainP

/-- Reading the numbers (depth 7, level 6 = `N0`). -/
def body1 : LProg :=
  .bind .add (v 6) (.lit 1) <| .hget (v 7) <| .bind .add (v 6) (.lit 9) <| .hget (v 9) <|
  .bind .add (v 6) (.lit 10) <| matP 12 (shiftP qP 12 1) body2

/-- **The twin of `amp3OpsP`**, from a twin `Tn` of the numbers. -/
def amp3P (Tn : LProg) : LProg := matP 4 (shiftP (Tn.call 2 4 [v 0, v 1]) 4 1) body1

/-! ### Known answer (synthetic numbers) -/

/-- A synthetic numbers program: pushes a junk cell, writes `[0, W, 0, …, 0, |D|] ++ D ++ [0]`. -/
def fakeN (W : ℕ) (D : List ℕ) : LProg :=
  .seq (.push (.lit 7)) (outsP (([0, (W : ℤ), 0, 0, 0, 0, 0, 0, 0, (D.length : ℤ)] ++ encL D ++ [0]).map .lit))

def osK : List (NOp Unit) := [.g (.H 0), .g (.T 1), .g (.CNOT 2 3), .look () [5], .g (.Tdg 4), .g (.CNOT 3 0)]

def runK (W : ℕ) (D : List ℕ) (os : List (NOp Unit)) (pre : List ℤ) : List ℤ :=
  ((amp3P (fakeN W D)).run [3, 4, 2, (os.length : ℤ)] ⟨pre, [9, 9] ++ encNL (fun _ => 0) 1 os⟩).buf

def wantK (W : ℕ) (D : List ℕ) (os : List (NOp Unit)) (pre : List ℤ) : List ℤ :=
  pre ++ encNL (fun _ => 0) 1 (amp3V W D os)


end Amp3T

end GenA2

end RS

end Refined

end LinearQuerySynthesis
