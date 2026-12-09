import LinearQuerySynthesis.Consistency.TerminalRows.W5ar.StackLen
import LinearQuerySynthesis.Consistency.TerminalRows.W5s.CLib4
import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubD1
import LinearQuerySynthesis.Consistency.TerminalRows.W5n.G3SubD2
set_option autoImplicit false

/-!
`RecordTerminalStack.circuit s a K₁ K₂ base z o q₁ q₂ ps Ts Ns = ⟨G ++ c.code, c.out⟩` with
`G = s.gates base ps` (the front, (d1)) and `c` the connector (d2) at `base + |G|`, fed with the front's
words `s.F base`, `s.A base`. So `encCirc stack = encGtL G ++ encCirc c`. The program `topP`:

1. computes from `termArgs C es` the front parameters `s = prm C es` (`M = E + 3`, the floor width
   `wf = fexp + 2M + 4`), the field exponent `a = fexp C = K₁ + K₂ + Bbits + clog₂ (2 (d₀+1)(Q+1)) + 1`,
   `B = 2^Bbits`, the phase width `wA = 2M + (prec+3)(Bbits+1) + 10` and the column width `w = E + 4`.
   Powers of two: `pw2P` writes `2^0, …, 2^N` (`N = d₀ + prec + Bbits + 2`), copied to the heap;
   `clog₂ x` is the number of marks `clogP` writes (one per `i < N` with `2^i < x`), which is exact when
   `clog₂ x ≤ N` — true under the invariant `C.Q = 2 ^ C.prec`;
2. calls `tailP`, which counts the front's gates (`|encGtL G| = 3 |G|`), copies the front's words to
   the heap, writes the front's gates and then calls the connector at `base + |G|`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace TermTwin

namespace E3

open IBC IBC.LP TW5

/-- Write `1, 2, 4, …, 2^N` (parameters `[N]`; each step doubles the last output cell). -/
def pw2P : LProg :=
  .seq (.out (al 1))
    (.loop (av 0) (.blen (.bind .sub (av 2) (al 1) (.bget (av 3) (.bind .mul (av 4) (al 2) (.out (av 5)))))))

/-- One mark `0` per `i < N` with `2^i < x`, reading `2^i` at the heap cell `aw + i`
(parameters `[N, aw, x]`). -/
def clogP : LProg :=
  .loop (av 0) (.bind .add (av 1) (av 3) (.hget (av 4) (.bind .lt (av 5) (av 2)
    (.ite (av 6) (TW5.outs [al 0]) .skip))))

/-- **The tail** (parameters `tailArgs`, 23): count the front's gates, put the floor and phase words on
the heap, write the front's gates, then the connector. -/
def tailP (TF TFF TFA TC : LProg) : LProg :=
  matP 23 (shiftP (TF.call 10 23 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9]) 23 1)
  (.bind .div (av 23) (al 3)
  (.bind .add (av 7) (av 26)
  (matP 28 (shiftP (TFF.call 8 28 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 28 1)
  (matP 31 (shiftP (TFA.call 8 31 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7]) 31 1)
  (.seq (TF.call 10 34 [av 0, av 1, av 2, av 3, av 4, av 5, av 6, av 7, av 8, av 9])
    (TC.call 19 34 [av 0, av 10, av 1, av 11, av 12, av 13, av 27, av 14, av 15, av 16, av 17, av 18,
      av 19, av 20, av 21, av 6, av 30, av 22, av 33]))))))

/-- The parameters of `tailP`: the front's parameters, the column width and address, the field exponent,
`B`, the connector's numbers and the phase width. -/
def tailArgs (s : RecordTerminalFront.Params) (base w aP a B K₁ K₂ z o q₁ q₂ aT nT aN nN : ℕ) : List ℤ :=
  frontArgs s base ++ [(w : ℤ), (aP : ℤ), (a : ℤ), (B : ℤ), (K₁ : ℤ), (K₂ : ℤ), (z : ℤ), (o : ℤ), (q₁ : ℤ),
    (q₂ : ℤ), (aT : ℤ), (nT : ℤ), (aN : ℤ), (nN : ℤ), (WiredTerminalPhase.width s.M s.prec s.b : ℤ)]

/-- **The stack program** (parameters `termArgs C es ++ [base, z, o, q₁, q₂, aP, aT, |Ts|, aN, |Ns|]`). -/
def topP (TF TFF TFA TC : LProg) : LProg :=
  .bind .add (av 7) (al 3) <|
  .bind .add (av 7) (al 4) <|
  .bind .add (av 0) (av 5) <|
  .bind .add (av 21) (av 6) <|
  .bind .add (av 22) (al 2) <|
  matP 24 (shiftP (pw2P.call 1 24 [av 23]) 24 1) <|
  .bind .add (av 0) (al 1) <|
  .bind .add (av 2) (al 1) <|
  .bind .mul (av 27) (av 28) <|
  .bind .mul (al 2) (av 29) <|
  matP 31 (shiftP (clogP.call 3 31 [av 23, av 26, av 30]) 31 1) <|
  .bind .add (av 3) (av 4) <|
  .bind .add (av 34) (av 6) <|
  .bind .add (av 35) (av 31) <|
  .bind .add (av 36) (al 1) <|
  .bind .mul (al 2) (av 19) <|
  .bind .add (av 37) (av 38) <|
  .bind .add (av 39) (al 4) <|
  .bind .add (av 26) (av 6) <|
  .hget (av 41) <|
  .bind .add (av 5) (al 3) <|
  .bind .add (av 6) (al 1) <|
  .bind .mul (av 43) (av 44) <|
  .bind .add (av 38) (av 45) <|
  .bind .add (av 46) (al 10) <|
  (tailP TF TFF TFA TC).call 23 48 [av 0, av 2, av 7, av 19, av 5, av 6, av 40, av 9, av 20, av 14, av 37,
    av 42, av 3, av 4, av 10, av 11, av 12, av 13, av 15, av 16, av 17, av 18, av 47]

end E3

end TermTwin

end RandomSubcubic

end LinearQuerySynthesis
