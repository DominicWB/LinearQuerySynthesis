import LinearQuerySynthesis.Consistency.UniformQGen.W3i.TwinLib

set_option autoImplicit false

/-!
Over the 31 parameters `hgArgs ++ [aR]` (the five ports `portsEnc` on the heap at `aR`):
* levels `31`–`41`: `d + d`, `s + s`, `(d+d) W`, `(s+s) W`, the port lengths `(d+d)((d+d)W)`,
  `(d+d)((s+s)W)`, `(s+s)((s+s)W)` and the port addresses `aB, aC, aD, aZ` (`encPort_length`);
* `42`–`44`, `45`–`47`: the two routed factors (`routeG_twin_concrete`, `routeP_twin_concrete`) copied to the heap;
* `48`–`50`: `d + s`, `side d s = d + s + d`, `side + side`;
* `gate_twin'` at `offZ` (the first kernel product), then
* `51`–`53`: `portOf_twin'` at `offZ` copied to the heap, `54`: `offZ + cost`, `55`: `m + 1`, and
  `powers_twin'` (`m + 1` kernel powers): `plan_split_concrete` / `plan_split'`.
-/

namespace LinearQuerySynthesis.RandomSubcubic.FrontTwin.HorG.Tail

open IBC IBC.LP

/-- The arguments of the two routing calls (level `42`). -/
def rtAtoms : List Atom :=
  [.var 2, .var 1, .var 8, .var 7, .lit 0, .lit 1, .var 30, .var 38, .var 39, .var 40, .var 41]

/-- The arguments of the first kernel product (level `51`). -/
def gtAtoms : List Atom :=
  [.var 16, .lit 0, .var 8, .var 9, .var 50, .var 50, .var 50, .var 44, .var 47, .var 17, .var 10]

/-- The arguments of the product's output port (level `51`). -/
def poAtoms : List Atom := [.var 16, .var 12, .var 8, .var 9, .var 50, .var 50, .var 18]

/-- The arguments of the kernel powers (level `56`). -/
def pwAtoms : List Atom :=
  [.var 54, .lit 0, .lit 1, .var 55, .var 49, .var 8, .var 9, .var 10, .var 53, .var 17, .var 18]

/-- Level `51` after the first product: the output port to the heap, `offZ + cost`, `m + 1`, the powers. -/
def restP (TO Tw : LProg) : LProg :=
  matP 51 (shiftP (TO.call 7 51 poAtoms) 51 1)
    (.bind .add (.var 16) (.var 11) (.bind .add (.var 13) (.lit 1) (Tw.call 11 56 pwAtoms)))

/-- Levels `48`–`50`, then the first product and `restP`. -/
def midP (Tg TO Tw : LProg) : LProg :=
  .bind .add (.var 2) (.var 1) (.bind .add (.var 48) (.var 2) (.bind .add (.var 49) (.var 49)
    (.seq (Tg.call 11 51 gtAtoms) (restP TO Tw))))

/-- Levels `42`–`47`: the two routed factors to the heap, then `midP`. -/
def routesP (TG TP Tg TO Tw : LProg) : LProg :=
  matP 42 (shiftP (TG.call 11 42 rtAtoms) 42 1)
    (matP 45 (shiftP (TP.call 11 45 rtAtoms) 45 1) (midP Tg TO Tw))

/-- **The program of `tail_twin`**: levels `31`–`41`, then `routesP`. -/
def tailP (TG TP Tg TO Tw : LProg) : LProg :=
  .bind .add (.var 2) (.var 2) (.bind .add (.var 1) (.var 1) (.bind .mul (.var 31) (.var 8)
  (.bind .mul (.var 32) (.var 8) (.bind .mul (.var 31) (.var 33) (.bind .mul (.var 31) (.var 34)
  (.bind .mul (.var 32) (.var 34) (.bind .add (.var 30) (.var 35) (.bind .add (.var 38) (.var 36)
  (.bind .add (.var 39) (.var 36) (.bind .add (.var 40) (.var 37) (routesP TG TP Tg TO Tw)))))))))))

end LinearQuerySynthesis.RandomSubcubic.FrontTwin.HorG.Tail
