import LinearQuerySynthesis.Consistency.SubcubicWriter.W5n.G5Defs

set_option autoImplicit false

/-!
Modules (parameters in brackets):
* `powP [a, c]`: push `1, a, a², …, a^c`;
* `digStep [L, r, s₂]`: from the heap top pair `(i, V)`, push `(i / L, V r + x)`, `x` the letter of the
  digit `i % L` (`SampledCodes.slot`, or `0` when `s₂ = 0`); `digLoop [g, L, r, s₂]`: `g` steps;
* `bitStep []`: write the low bit of the heap top, push the rest; `bitLoop [K]`: `K` steps;
* `seedStep [Bq, M, g, L, r, s₂, K, addr]`: the seed at `addr`, its residue, `g` digit steps, `K` bits;
* `presentP2 [m, g, R, K, P₂, base]`: a level on the tape: `R`, then the `R` seeds at `base, …`;
* `levelStep [J, K, R, t, aT, aW, P₂, i]`: level `i` (depth `J - (i + 1)`);
* `codesP2 [J, K, sb, R, t, aT, aW]`: `P₂ = 2^sb`, then the `J` levels.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace SampleTwin

open IBC IBC.LP TW5

/-- Push `1, a, …, a^c` (parameters `[a, c]`). -/
def powP : LProg := .seq (.push (al 1)) (.loop (av 1) (stepP 3 (av 0)))

/-- One digit step (parameters `[L, r, s₂]`). -/
def digStep : LProg :=
  .hlen (.bind .sub (av 3) (al 2) (.hget (av 4) (.bind .sub (av 3) (al 1) (.hget (av 6)
  (.bind .mod (av 5) (av 0) (.bind .div (av 5) (av 0)
  (.bind .div (av 8) (al 11) (.bind .mod (av 8) (al 11) (.bind .lt (av 11) (al 9)
  (.bind .sub (al 1) (av 12) (.bind .mul (av 13) (al 3) (.bind .sub (av 11) (av 14)
  (.bind .mul (av 10) (al 9) (.bind .add (av 16) (av 15) (.bind .mul (av 2) (av 17)
  (.bind .mul (av 7) (av 1) (.bind .add (av 19) (av 18)
  (.seq (.push (av 9)) (.push (av 20))))))))))))))))))))

/-- `g` digit steps (parameters `[g, L, r, s₂]`). -/
def digLoop : LProg := .loop (av 0) (digStep.call 3 5 [av 1, av 2, av 3])

/-- One bit step (no parameters). -/
def bitStep : LProg :=
  .hlen (.bind .sub (av 0) (al 1) (.hget (av 1) (.bind .mod (av 2) (al 2)
  (.seq (.out (av 3)) (.bind .div (av 2) (al 2) (.push (av 4)))))))

/-- `K` bit steps (parameters `[K]`). -/
def bitLoop : LProg := .loop (av 0) (bitStep.call 0 2 [])

/-- One seed (parameters `[Bq, M, g, L, r, s₂, K, addr]`). -/
def seedStep : LProg :=
  .hget (av 7) (.bind .lt (av 8) (av 0) (.bind .mod (av 8) (av 1) (.bind .mul (av 9) (av 10)
  (.seq (.push (av 11)) (.seq (.push (al 0))
  (.seq (digLoop.call 4 12 [av 2, av 3, av 4, av 5]) (bitLoop.call 1 12 [av 6])))))))

/-- A level on the tape (parameters `[m, g, R, K, P₂, base]`). -/
def presentP2 : LProg :=
  .seq (.out (av 2))
  (.bind .lt (av 0) (al 2) (.bind .sub (al 1) (av 6) (.bind .sub (av 0) (al 1)
  (.bind .mul (av 8) (al 11) (.bind .mul (av 7) (av 9) (.bind .add (av 10) (av 6)
  (.bind .mul (av 8) (al 9) (.bind .mul (av 7) (av 12) (.bind .add (av 13) (av 6)
  (.seq (powP.call 2 15 [av 11, av 1])
  (.hlen (.bind .sub (av 15) (al 1) (.hget (av 16) (.bind .div (av 4) (av 17) (.bind .mul (av 18) (av 17)
  (.loop (av 2) (.bind .add (av 5) (av 20)
    (seedStep.call 8 22 [av 19, av 17, av 1, av 11, av 14, av 7, av 3, av 21]))))))))))))))))))

/-- One level (parameters `[J, K, R, t, aT, aW, P₂, i]`). -/
def levelStep : LProg :=
  .bind .mul (av 7) (al 2) (.bind .add (av 5) (av 8) (.hget (av 9)
  (.bind .add (av 9) (al 1) (.hget (av 11) (.bind .sub (av 0) (av 7) (.bind .sub (av 13) (al 1)
  (.bind .lt (av 14) (av 3)
  (.ite (av 15)
    (.bind .sub (av 3) (al 1) (.bind .sub (av 16) (av 14) (.bind .mul (av 17) (av 2)
      (.bind .add (av 4) (av 18) (presentP2.call 6 20 [av 10, av 12, av 2, av 1, av 6, av 19])))))
    (.out (al 0))))))))))

/-- **The decoder** (parameters `[J, K, sb, R, t, aT, aW]`). -/
def codesP2 : LProg :=
  .seq (powP.call 2 7 [al 2, av 2])
  (.hlen (.bind .sub (av 7) (al 1) (.hget (av 8)
  (.loop (av 0) (levelStep.call 8 11 [av 0, av 1, av 3, av 4, av 5, av 6, av 9, av 10])))))

end SampleTwin

end RandomSubcubic

end LinearQuerySynthesis
