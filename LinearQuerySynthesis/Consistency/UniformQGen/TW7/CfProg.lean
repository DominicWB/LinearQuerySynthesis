import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

/-!
The list program `cfTwinP` (parameters `[n, p]`) writes `encCF (cfE n p)` through the integer forms
of `CfMath`. It is built from the shared library: `foldSP` (folds with the state on the heap),
`matP` (a `let`: `letP` binds the first cell of an output), `outsP`, `call`, `loop`.

Generic pieces (parameters in brackets):
* `powP [base, e]` writes `[base ^ e]`;
* `clogP [x, K]` writes the state of `clogStep x` after `K` steps;
* `schedP [n, K]` writes `[schStep^[K] (2 ^ n)]`;
* `isqP [y, K]` writes the state of `isqStep y` after `K` steps (first cell `Nat.sqrt y`);
* `chebP [M, D2]` writes the state of `chebStep M D2` after `53` steps;
* `bisP [D2, D, L0, K]` writes the state of `bisStep D2` after `K` steps (first cell `cfL`);
* `gvP [R, d, k, K]` writes the Givens pair `k`.
The entry point `cfTwinP` calls `cfS2` through `cfS10`, together with `gvAllP` and `gvLP`; every stage passes on only the values it
needs (`call`), so its parameters are an exact list.
-/

set_option autoImplicit false

namespace LinearQuerySynthesis

namespace IBC

namespace LP

namespace CfP

open Exec Gen

/-- **`let`**: run `T`, copy its output to the heap and run `body` with its first cell bound at level
`k + 3` (levels `k, k + 1, k + 2`: length, heap length, address). -/
def letP (k : ℕ) (T body : LProg) : LProg := matP k (shiftP T k 1) (.hget (.var (k + 2)) body)

local notation "v" i => Atom.var i
local notation "c" z => Atom.lit z

/-! ### Folds -/

/-- Step of `powP` (depth 5: `[base, e, i, a, len]`). -/
def powStep : LProg :=
  .hget (v 3) (.bind .mul (v 5) (v 0) (outsP [v 6]))

/-- `[base, e]` ↦ `[base ^ e]`. -/
def powP : LProg := foldSP 2 (v 1) (outsP [c 1]) powStep

/-- Step of `clogP` (depth 5: `[x, K, i, a, len]`). -/
def clogStepP : LProg :=
  .hget (v 3) (.bind .add (v 3) (c 1) (.hget (v 6)
    (.bind .lt (v 7) (v 0) (.bind .add (v 5) (v 8) (.bind .mul (v 7) (c 2) (outsP [v 9, v 10]))))))

/-- `[x, K]` ↦ the state of `clogStep x` after `K` steps from `(0, 1)`. -/
def clogP : LProg := foldSP 2 (v 1) (outsP [c 0, c 1]) clogStepP

/-- Step of `schedP` (depth 5: `[n, K, i, a, len]`). -/
def schedStepP : LProg :=
  .hget (v 3) (.bind .le (c 256) (v 5) (.bind .div (v 5) (c 128) (.bind .mul (v 6) (v 7)
    (.bind .sub (v 5) (v 8) (outsP [v 9])))))

/-- `[n, K]` ↦ `[schStep^[K] (2 ^ n)]`. -/
def schedP : LProg := foldSP 2 (v 1) (powP.call 2 2 [c 2, v 0]) schedStepP

/-- Step of `isqP` (depth 5: `[y, K, i, a, len]`). -/
def isqStepP : LProg :=
  .hget (v 3) (.bind .add (v 3) (c 1) (.hget (v 6)
    (.bind .add (v 5) (v 7) (.bind .div (v 8) (c 2) (.bind .mul (v 9) (v 9) (.bind .le (v 10) (v 0)
      (.bind .sub (v 9) (v 5) (.bind .mul (v 11) (v 12) (.bind .add (v 5) (v 13)
        (.bind .sub (v 7) (v 9) (.bind .mul (v 11) (v 15) (.bind .add (v 9) (v 16)
          (outsP [v 14, v 17])))))))))))))

/-- `[y, K]` ↦ the state of `isqStep y` after `K` steps from `(0, y + 1)`. -/
def isqP : LProg := foldSP 2 (v 1) (.bind .add (v 0) (c 1) (outsP [c 0, v 2])) isqStepP

/-- Step of `chebP` (depth 5: `[M, D2, i, a, len]`). -/
def chebStepP : LProg :=
  .hget (v 3) (.bind .add (v 3) (c 1) (.hget (v 6)
    (.bind .mul (v 0) (v 7) (.bind .mul (c 2) (v 8) (.bind .mul (v 1) (v 5) (.bind .sub (v 9) (v 10)
      (outsP [v 7, v 11])))))))

/-- `[M, D2]` ↦ the state of `chebStep M D2` after `53` steps from `(1, M)`. -/
def chebP : LProg := foldSP 2 (c 53) (outsP [c 1, v 0]) chebStepP

/-- The end of a bisection step (depth 4: `[lo, hi, mid, t]`): `(mid, hi)` if `t ≤ 0`, else `(lo, mid)`. -/
def bisTailP : LProg :=
  .bind .le (v 3) (c 0) (.bind .sub (v 2) (v 0) (.bind .mul (v 4) (v 5) (.bind .add (v 0) (v 6)
    (.bind .sub (v 1) (v 2) (.bind .mul (v 4) (v 8) (.bind .add (v 2) (v 9) (outsP [v 7, v 10])))))))

/-- Step of `bisP` (depth 7: `[D2, D, L0, K, i, a, len]`). -/
def bisStepP : LProg :=
  .hget (v 5) (.bind .add (v 5) (c 1) (.hget (v 8) (.bind .add (v 7) (v 9) (.bind .div (v 10) (c 2)
    (letP 12 (chebP.call 2 12 [v 11, v 0]) (bisTailP.call 4 16 [v 7, v 9, v 11, v 15]))))))

/-- `[D2, D, L0, K]` ↦ the state of `bisStep D2` after `K` steps from `(L0, D)`. -/
def bisP : LProg := foldSP 4 (v 3) (outsP [v 2, v 1]) bisStepP

/-! ### Givens pairs -/

/-- `[gA, G']` ↦ `[gA, round (G' / 16)]`. -/
def gv3P : LProg :=
  .bind .mul (c 2) (v 1) (.bind .add (v 2) (c 16) (.bind .div (v 3) (c 32) (outsP [v 0, v 4])))

/-- `[R, m, K, G]`: the first entry from `G`, then the second square root. -/
def gv2P : LProg :=
  .bind .mul (c 2) (v 3) (.bind .add (v 4) (c 16) (.bind .div (v 5) (c 32)
    (.bind .sub (v 1) (c 1) (.bind .mul (v 7) (v 0) (.bind .div (v 8) (v 1)
      (letP 10 (isqP.call 2 10 [v 9, v 2]) (gv3P.call 2 14 [v 6, v 13])))))))

/-- `[R, d, k, K]` ↦ the Givens pair `k`. -/
def gvP : LProg :=
  .bind .sub (v 1) (v 2) (.bind .div (v 0) (v 4)
    (letP 6 (isqP.call 2 6 [v 5, v 3]) (gv2P.call 4 10 [v 0, v 4, v 3, v 9])))

/-- `[r, d, R4]`: the pairs `k < d - 1`. -/
def gvLP : LProg :=
  .bind .mul (v 0) (c 2) (.bind .add (v 3) (c 9) (.bind .monus (v 1) (c 1)
    (.loop (v 5) (gvP.call 4 7 [v 2, v 1, v 6, v 4]))))

/-- `[r, d]`: `4 ^ (r + 4)`, then the pairs. -/
def gvAllP : LProg :=
  .bind .add (v 0) (c 4) (letP 3 (powP.call 2 3 [c 4, v 2]) (gvLP.call 3 7 [v 0, v 1, v 6]))

/-! ### Stages -/

/-- `[r, d, attA, T]`: `attB`, the two attenuation entries, the pairs. -/
def cfS10 : LProg :=
  .bind .mul (c 2) (v 3) (.bind .mul (c 1024) (c 1024) (.bind .add (v 4) (v 5) (.bind .mul (c 2) (v 5)
    (.bind .div (v 6) (v 7) (.seq (outsP [v 2, v 8]) (gvAllP.call 2 9 [v 0, v 1]))))))

/-- `[r, d, Q, X, R40]`: `attA`, then `T = √Y2`. -/
def cfS9 : LProg :=
  .bind .mul (c 2) (v 3) (.bind .add (v 5) (v 4) (.bind .mul (c 2) (v 4) (.bind .div (v 6) (v 7)
    (.bind .mul (v 2) (v 2) (.bind .mul (v 3) (v 3) (.bind .sub (v 9) (v 10) (.bind .div (v 11) (v 2)
      (.bind .monus (v 12) (c 0) (.bind .add (v 0) (c 20) (.bind .mul (v 14) (c 2) (.bind .add (v 15) (c 1)
        (letP 17 (isqP.call 2 17 [v 13, v 16]) (cfS10.call 4 21 [v 0, v 1, v 8, v 20])))))))))))))

/-- `[r, d, Q, S1, A1]`: `X`, then `2 ^ (r + 40)`. -/
def cfS8 : LProg :=
  .bind .mul (c 2) (v 4) (.bind .mul (v 5) (v 3) (.bind .add (v 0) (c 40)
    (letP 8 (powP.call 2 8 [c 2, v 7]) (cfS9.call 5 12 [v 0, v 1, v 2, v 6, v 11]))))

/-- `[r, d, Q, S1]`: `A1 = √(d Q)`. -/
def cfS7 : LProg :=
  .bind .mul (v 1) (v 2) (.bind .add (v 0) (c 20) (.bind .mul (v 5) (c 2) (.bind .add (v 6) (c 8)
    (letP 8 (isqP.call 2 8 [v 4, v 7]) (cfS8.call 5 12 [v 0, v 1, v 2, v 3, v 11])))))

/-- `[r, d, D2, L, Q]`: `S1 = √y1`. -/
def cfS6 : LProg :=
  .bind .mul (v 3) (v 3) (.bind .sub (v 2) (v 5) (.bind .mul (v 6) (v 4) (.bind .div (v 7) (v 2)
    (.bind .monus (v 8) (c 0) (.bind .add (v 0) (c 20) (.bind .mul (v 10) (c 2) (.bind .add (v 11) (c 1)
      (letP 13 (isqP.call 2 13 [v 9, v 12]) (cfS7.call 4 17 [v 0, v 1, v 4, v 16])))))))))

/-- `[r, d, D2, L]`: `Q = 4 ^ b`. -/
def cfS5 : LProg :=
  .bind .add (v 0) (c 20) (letP 5 (powP.call 2 5 [c 4, v 4]) (cfS6.call 5 9 [v 0, v 1, v 2, v 3, v 8]))

/-- `[r, d, b + 1, P]`: `D`, `D2`, `L0`, then `L` by bisection. -/
def cfS4 : LProg :=
  .bind .mul (c 2000) (v 3) (.bind .mul (v 4) (v 4) (.bind .mul (c 1997) (v 3)
    (letP 7 (bisP.call 4 7 [v 5, v 4, v 6, v 2]) (cfS5.call 4 11 [v 0, v 1, v 5, v 10]))))

/-- `[r, d]`: `P = 2 ^ (b + 1)`. -/
def cfS3 : LProg :=
  .bind .add (v 0) (c 21) (letP 3 (powP.call 2 3 [c 2, v 2]) (cfS4.call 4 7 [v 0, v 1, v 2, v 6]))

/-- `[n, p, c]`: `r`, then `d = d₀ n`. -/
def cfS2 : LProg :=
  .bind .mul (v 2) (c 2) (.bind .add (v 1) (v 3) (.bind .add (v 4) (c 97) (.bind .mul (v 0) (c 180)
    (letP 7 (schedP.call 2 7 [v 0, v 6]) (cfS3.call 2 11 [v 5, v 10])))))

/-- **The twin of row T-cf** (`[n, p]`). -/
def cfTwinP : LProg :=
  .bind .add (v 0) (v 1) (.bind .add (v 2) (c 1) (.bind .mul (v 3) (c 16384) (.bind .add (v 2) (c 15)
    (letP 6 (clogP.call 2 6 [v 4, v 5]) (cfS2.call 3 10 [v 0, v 1, v 9])))))

end CfP

end LP

end IBC

end LinearQuerySynthesis
