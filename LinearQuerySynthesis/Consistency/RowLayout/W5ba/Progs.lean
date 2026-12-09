import LinearQuerySynthesis.Consistency.TerminalRows.W5af.RowSubJ
set_option autoImplicit false

/-!
* `fqPrmsP` (1a): over `[W, s, L, P, KM, A]`, writes the 19 numbers `Gen.FqT.prms ⟨W, s, L, P, KM, A⟩ 1 (L + 2)`.
  It pushes the table `2^0, 2^1, …, 2^(KM + 2A)` to the heap (doubling, `fqBody`), counts on the way the
  indices `j` with `2^j < P` (that count is `Nat.clog 2 P` when `P ≤ 2^(KM + A)`), reads `2^KM` and
  `2^tq` from the table and computes the rest by straight-line arithmetic (`fqRest`).
* `portMapP` (3): over `[rb, n2, fe, n1, a, len]`, one loop: the heap cell `t` at `a + i` to
  `rb + min (fe + min t n1) n2`.
-/

namespace LinearQuerySynthesis

namespace RandomSubcubic

namespace RowTwin

namespace W5ba

open IBC IBC.LP

/-! ### 1a -/

/-- The doubling step. Levels: `0..5` the parameters `W s L P KM A`, `6` the table base, `7` the
output length (of `count`), `8` `KM + A`, `9` `KM + 2A`, `10` the counter `j`. Reads `x = 2^j` at
`base + j`, writes a `0` when `x < P`, pushes `2x`. -/
def fqBody : LProg :=
  .bind .add (.var 6) (.var 10)
    (.hget (.var 11)
      (.bind .lt (.var 12) (.var 3)
        (.seq (.ite (.var 13) (.out (.lit 0)) .skip)
          (.bind .mul (.var 12) (.lit 2) (.push (.var 14))))))

/-- The loop: `KM + 2A` doubling steps. -/
def fqLoop : LProg :=
  .bind .add (.var 4) (.var 5) (.bind .add (.var 8) (.var 5) (.loop (.var 9) fqBody))

/-- The 19 written atoms (levels of `fqRest`). -/
def fqOuts : List Atom :=
  [.var 0, .var 1, .var 2, .var 3, .var 4, .var 9, .var 10, .var 15, .var 16, .var 17, .var 18, .var 20,
    .var 21, .var 22, .var 24, .var 26, .var 28, .lit 1, .var 16]

/-- The numbers. Levels: `0..5` the parameters, `6` the table base, `7` `c = clog 2 P`; then `8` base + KM,
`9` `2^KM`, `10` `tq = A + c`, `11` base + tq, `12` `2^tq`, `13` `2^tq + P`, `14` `2^tq + P - 1`,
`15` `(2^tq + P - 1) / P`, `16` `L + 2`, `17` `L + 4`, `18` `5L`, `19` `s (L + 4)`, `20` `oAc`, `21` `oD`,
`22` `oSt`, `23` `7L + s (L + 4) + 1`, `24` `nR`, `25` `L nR`, `26` `oFin`, `27` `oFin + s`, `28` `nQ`. -/
def fqRest : LProg :=
  .bind .add (.var 6) (.var 4) <| .hget (.var 8) <| .bind .add (.var 5) (.var 7) <|
  .bind .add (.var 6) (.var 10) <| .hget (.var 11) <| .bind .add (.var 12) (.var 3) <|
  .bind .sub (.var 13) (.lit 1) <| .bind .div (.var 14) (.var 3) <|
  .bind .add (.var 2) (.lit 2) <| .bind .add (.var 2) (.lit 4) <| .bind .mul (.var 2) (.lit 5) <|
  .bind .mul (.var 1) (.var 17) <| .bind .add (.var 18) (.var 19) <| .bind .add (.var 20) (.lit 1) <|
  .bind .add (.var 21) (.var 2) <| .bind .add (.var 22) (.var 2) <| .bind .add (.var 23) (.lit 2) <|
  .bind .mul (.var 2) (.var 24) <| .bind .add (.var 16) (.var 25) <| .bind .add (.var 26) (.var 1) <|
  .bind .add (.var 27) (.lit 1) <| TW5.outs fqOuts

/-- **The twin program of 1a** (6 parameters `W s L P KM A`). -/
def fqPrmsP : LProg :=
  .hlen (.seq (.push (.lit 1)) (.count fqLoop fqRest))

/-! ### Port remapping -/

/-- The loop body. Levels: `0..5` the parameters `rb n2 fe n1 a len`, `6` the counter `i`; `7` `a + i`,
`8` `t`, `9` `t ∸ n1`, `10` `min t n1`, `11` `u = fe + min t n1`, `12` `u ∸ n2`, `13` `min u n2`,
`14` `rb + min u n2`. -/
def pmBody : LProg :=
  .bind .add (.var 4) (.var 6) <| .hget (.var 7) <| .bind .monus (.var 8) (.var 3) <|
  .bind .sub (.var 8) (.var 9) <| .bind .add (.var 2) (.var 10) <| .bind .monus (.var 11) (.var 1) <|
  .bind .sub (.var 11) (.var 12) <| .bind .add (.var 0) (.var 13) <| .out (.var 14)

/-- **Port-remapping twin program** (applies two `WiredProduct.port` maps via `pmBody`; 6 parameters `rb n2 fe n1 a len`). -/
def portMapP : LProg := .loop (.var 5) pmBody

end W5ba

end RowTwin

end RandomSubcubic

end LinearQuerySynthesis
